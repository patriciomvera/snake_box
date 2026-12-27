import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s36809 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008900880973791243) (lf 7010429357724455305228) (lf 155653)) (node (lf 56628540203047) (lf 9150503880653881835548) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388872717) (lf 981884782781349942) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 136347898544234) (lf 1859795) (lf 1859795))) (node (node (lf 24740957921293) (lf 126453166161978) (lf 909828289731313684) (lf 24740957921293)) (node (lf 846773498580074636) (lf 1026915279751823404) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 186922681647124) (lf 126450951569466) (lf 186922681647124) (lf 186922681647124)) (node (lf 3547567) (lf 1130514567211335702) (lf 3547567) (lf 3547567))) (node (node (lf 14161240211) (lf 1035944469373550603) (lf 7010510435711887654948) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 7527091336166825705524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825498701915) (lf 1117004865827602504) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440955) (lf 138003608961118) (lf 3440955) (lf 3440955))) (node (node (lf 990878240020267148) (lf 7527046286976412385308) (lf 8191237178713918963774) (lf 990878240020267148)) (node (lf 15235375299) (lf 1008905279691817012) (lf 15235375299) (lf 15235375299)) (node (lf 130857387704486) (lf 8486466160781729382484) (lf 130857387704486) (lf 130857387704486)) (node (lf 3162479) (lf 6272586614173472079880) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1204359) (lf 954862086377865268) (lf 693631315408535564) (lf 1204359)) (node (lf 11208532105) (lf 8486484144393913319452) (lf 11208532105) (lf 11208532105)) (node (lf 5436465227) (lf 119852807749690) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 1130511267736879112) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046280383705464964) (lf 117657073008704) (lf 1071938082557460500) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 1008900880974020652) (lf 11745452199) (lf 11745452199)) (node (lf 6376054807) (lf 954875276826345536) (lf 6376054807) (lf 6376054807)) (node (lf 3293455) (lf 1130534358689366042) (lf 3293455) (lf 3293455))) (node (node (lf 810733704834072708) (lf 117656200593419) (lf 855785095410728998) (lf 810733704834072708)) (node (lf 105015642841239) (lf 98964502691892) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008928926708973774) (lf 1026940568519524424) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227975) (lf 138001863475268) (lf 3227975) (lf 3227975))) (node (node (lf 6509813789) (lf 810733701947621404) (lf 1071967769371410506) (lf 6509813789)) (node (lf 954875284410613892) (lf 954863182198292534) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076604459) (lf 1117009263874359380) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506553) (lf 7231871349203642138632) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483134469) (lf 98965375664180) (lf 882806691430170636) (lf 2483134469)) (node (lf 58827831877675) (lf 85770363551772) (lf 58827831877675) (lf 58827831877675)) (node (lf 1071978771065200842) (lf 954875276826345530) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 17249018041) (lf 1130514566540247052) (lf 17249018041) (lf 17249018041))) (node (node (lf 1433735) (lf 112159246352456) (lf 999900282413105174) (lf 1433735)) (node (lf 1450159) (lf 8265096202707324796972) (lf 1450159) (lf 1450159)) (node (lf 16644833492) (lf 981902372551442496) (lf 16644833492) (lf 16644833492)) (node (lf 3326241) (lf 1103492970520854566) (lf 3326241) (lf 3326241))) (node (node (lf 188437) (lf 1035951068658057312) (lf 909828291207708714) (lf 188437)) (node (lf 1414164371814629418) (lf 1008905279020531764) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181475939) (lf 8456585288) (lf 7181475939) (lf 7181475939)) (node (lf 3342673) (lf 5534653800828964536328) (lf 3342673) (lf 3342673))) (node (node (lf 6644097059) (lf 954848888547131420) (lf 6644097059) (lf 6644097059)) (node (lf 4899512329) (lf 1035927976698970166) (lf 4899512329) (lf 4899512329)) (node (lf 13503584176538449985582) (lf 1035945570495938646) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 85765799510027) (lf 882806691161735176) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 1237127) (lf 100064887291958) (lf 7674521155976508391444) (lf 1237127)) (node (lf 3020251173) (lf 819749694074175532) (lf 3020251173) (lf 3020251173)) (node (lf 5839167571) (lf 117654858416186) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563509310) (lf 1130507970007253012) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11879456909) (lf 136348770959432) (lf 1071939182069088278) (lf 11879456909)) (node (lf 12282388627) (lf 8412724198492798189612) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029609626) (lf 123153758814272) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244337) (lf 1130525563669954602) (lf 3244337) (lf 3244337))) (node (node (lf 119857237680266) (lf 1117019160485757030) (lf 882809992917844030) (lf 119857237680266)) (node (lf 96114251522628260181950494) (lf 8412670159695316156468) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 125909316706469) (lf 981896876067078220) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277151) (lf 666607518621007880) (lf 3277151) (lf 3277151))) (node (node (lf 11611185315) (lf 85770363207708) (lf 11611185315) (lf 11611185315)) (node (lf 99740291179273090748661770) (lf 8486421108292781178934) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974931) (lf 8486529217773582450784) (lf 974931) (lf 974931)) (node (lf 85771235967004) (lf 8781532959386884407304) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 286731) (lf 94567328989228) (lf 8191020978444014092300) (lf 286731)) (node (lf 1324114369164197927) (lf 8412670146501176623132) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 121510062301387) (lf 1008906380545622070) (lf 121510062301387) (lf 121510062301387)) (node (lf 2040053) (lf 1103464381204840456) (lf 2040053) (lf 2040053))) (node (node (lf 80999653353768227677749252) (lf 136347495383051) (lf 7674701299961603538964) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 94562832351276) (lf 4228259887) (lf 4228259887)) (node (lf 14832804051) (lf 8456585274) (lf 14832804051) (lf 14832804051)) (node (lf 3227913) (lf 1130534358420930582) (lf 3227913) (lf 3227913))) (node (node (lf 3557007381) (lf 981902375571374166) (lf 828759099465662500) (lf 3557007381)) (node (lf 65425170161687) (lf 8264961099116549947444) (lf 65425170161687) (lf 65425170161687)) (node (lf 69825364451415) (lf 1035944469373550664) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211583) (lf 138004682702958) (lf 3211583) (lf 3211583))) (node (node (lf 990895282651824268) (lf 774704904928591900) (lf 909831585313407038) (lf 990895282651824268)) (node (lf 55530505183301) (lf 1026919678201331764) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755045) (lf 981901275455766612) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342703) (lf 7231817306008113594376) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1335435) (lf 981883684142137396) (lf 7453223273088327909388) (lf 1335435)) (node (lf 12416589989) (lf 8486511165991677591580) (lf 12416589989) (lf 12416589989)) (node (lf 647243) (lf 7114063930) (lf 647243) (lf 647243)) (node (lf 16712130775) (lf 1130525561388253192) (lf 16712130775) (lf 16712130775))) (node (node (lf 647185) (lf 125351036977163) (lf 8191048005539336503318) (lf 647185)) (node (lf 16040452263) (lf 1116987273641525292) (lf 16040452263) (lf 16040452263)) (node (lf 16577716439) (lf 1035940071326974016) (lf 16577716439) (lf 16577716439)) (node (lf 3277079) (lf 134702523777060) (lf 3277079) (lf 3277079))) (node (node (lf 7822230220957683957892) (lf 1035947770123173978) (lf 999900283486847014) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 963869282075672628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610177982670) (lf 1035951066443415624) (lf 122610177982670) (lf 122610177982670)) (node (lf 3457353) (lf 138002266128458) (lf 3457353) (lf 3457353))) (node (node (lf 794653) (lf 819740898383806492) (lf 794653) (lf 794653)) (node (lf 1026937276964839556) (lf 1026920777309962294) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 876589) (lf 8486484176279750525014) (lf 876589) (lf 876589)) (node (lf 3416479) (lf 7010528434717234380808) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 100064886784054) (lf 7453340366678639755276) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 810742495222071340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396576851988690042896) (lf 1035940071326974010) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056413) (lf 1130534357749841932) (lf 2056413) (lf 2056413))) (node (node (lf 1187857) (lf 117656804573256) (lf 8191210135125922136086) (lf 1187857)) (node (lf 1450129) (lf 954857687458938924) (lf 1450129) (lf 1450129)) (node (lf 50033349713947) (lf 1117010363385823296) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211559) (lf 1130525563401519142) (lf 3211559) (lf 3211559))) (node (node (lf 153933104447496) (lf 123154631311456) (lf 7453340383171314171946) (lf 153933104447496)) (node (lf 12685058221) (lf 1116991671688036404) (lf 12685058221) (lf 12685058221)) (node (lf 15369789635) (lf 8486457149184428113996) (lf 15369789635) (lf 15369789635)) (node (lf 3490133) (lf 7231754255613330292744) (lf 3490133) (lf 3490133))) (node (node (lf 15235063971) (lf 85769020981276) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 954863182198407222) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911023) (lf 1008926170412744794) (lf 16040911023) (lf 16040911023)) (node (lf 85770967253020) (lf 101164197412872) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 9731907717) (lf 9328721978) (lf 7231817312605183361044) (lf 9731907717)) (node (lf 103915728511147) (lf 7822239236948668891180) (lf 103915728511147) (lf 103915728511147)) (node (lf 14430150867) (lf 1035947767908483130) (lf 14430150867) (lf 14430150867)) (node (lf 2105569) (lf 1130525562193559572) (lf 2105569) (lf 2105569))) (node (node (lf 14027202705) (lf 1026932871938015243) (lf 7453232287984164061210) (lf 14027202705)) (node (lf 169328347856916) (lf 8486529189186280128556) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832853205) (lf 125352782102592) (lf 14832853205) (lf 14832853205)) (node (lf 3375413) (lf 1130511270421233712) (lf 3375413) (lf 3375413))) (node (node (lf 1946378261) (lf 126452293746699) (lf 1071961177267748926) (lf 1946378261)) (node (lf 12819284142) (lf 954862085505450036) (lf 12819284142) (lf 12819284142)) (node (lf 134155788124324) (lf 9150593979034708475980) (lf 134155788124324) (lf 134155788124324)) (node (lf 3440993) (lf 6124994647185017716744) (lf 3440993) (lf 3440993))) (node (node (lf 125906229436579) (lf 981870486714122268) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410282221763) (lf 8412670160794827784246) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 9150621011627589025888) (lf 679987) (lf 679987)) (node (lf 85771236130844) (lf 8781559980984648679432) (lf 85771236130844) (lf 85771236130844))))) (node (node (node (node (lf 548899) (lf 819754097556504628) (lf 7453160222693544607756) (lf 548899)) (node (lf 12282355879) (lf 954848891365916700) (lf 12282355879) (lf 12282355879)) (node (lf 114912724033677) (lf 1035927976967716918) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 1103473177297993736) (lf 2023543) (lf 2023543))) (node (node (lf 95118293082253) (lf 9329164346) (lf 7674728321559367811092) (lf 95118293082253)) (node (lf 7449468971) (lf 981879282807078956) (lf 7449468971) (lf 7449468971)) (node (lf 14832804037) (lf 117653516124224) (lf 14832804037) (lf 14832804037)) (node (lf 3244301) (lf 1130500273828397082) (lf 3244301) (lf 3244301))) (node (node (lf 46732801187861) (lf 1008923973604081750) (lf 7453340379872779288612) (lf 46732801187861)) (node (lf 11437512780695877238806) (lf 819754096684089396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 105784551419033653416149022) (lf 981902372551442504) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375425) (lf 1130517868430622782) (lf 3375425) (lf 3375425))) (node (node (lf 778271) (lf 810733699665920028) (lf 8781650082664010203198) (lf 778271)) (node (lf 117111747289283) (lf 9150620987438333214772) (lf 117111747289283) (lf 117111747289283)) (node (lf 1621361843598311524) (lf 9150593983432754987092) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3506547) (lf 693629116385280008) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597603) (lf 1035926879402246196) (lf 828755799320117260) (lf 1597603)) (node (lf 828759099600830600) (lf 8486529180390187106332) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 909391) (lf 116553870278714) (lf 909391) (lf 909391)) (node (lf 16577650871) (lf 1103463281961631756) (lf 16577650871) (lf 16577650871))) (node (node (lf 647199) (lf 126453166161984) (lf 747680008495218710) (lf 647199)) (node (lf 35737416622125) (lf 8043699245025388494892) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101255893) (lf 963886874261880896) (lf 15101255893) (lf 15101255893)) (node (lf 3195163) (lf 134701181108260) (lf 3195163) (lf 3195163))) (node (node (lf 3691241495) (lf 119856096428122) (lf 7453340380972290916390) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 1035926877187342388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321437) (lf 1035953265466703944) (lf 15101321437) (lf 15101321437)) (node (lf 3260747) (lf 138002668781648) (lf 3260747) (lf 3260747))) (node (node (lf 794641) (lf 8264961085922410414108) (lf 794641) (lf 794641)) (node (lf 6912925763) (lf 100064014319670) (lf 6912925763) (lf 6912925763)) (node (lf 1957999) (lf 1008923971389489238) (lf 1957999) (lf 1957999)) (node (lf 3441023) (lf 8191120055436793167880) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221568645) (lf 963870385144250422) (lf 909804097522712588) (lf 13221568645)) (node (lf 95669055742090) (lf 7896017206044386557996) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027448525) (lf 981901273039798330) (lf 14027448525) (lf 14027448525)) (node (lf 2105533) (lf 1130493676355878932) (lf 2105533) (lf 2105533))) (node (node (lf 5435957261) (lf 123154631229512) (lf 882787997316579350) (lf 5435957261)) (node (lf 3959873587) (lf 963864885371519020) (lf 3959873587) (lf 3959873587)) (node (lf 1558295504352788506) (lf 1035947767908483136) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326247) (lf 1130534359494672422) (lf 3326247) (lf 3326247))) (node (node (lf 50031738740763) (lf 1035953267681312868) (lf 8191264189316566958122) (lf 50031738740763)) (node (lf 1564735) (lf 8043699249423435006004) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 8043744298613848326220) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490135) (lf 5534689829625983565832) (lf 3490135) (lf 3490135))) (node (node (lf 12013887651) (lf 954848888547180572) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1035927976699035702) (lf 1663051) (lf 1663051)) (node (lf 16040730801) (lf 9150612001129799385178) (lf 16040730801) (lf 16040730801)) (node (lf 981870486713761803) (lf 7674701293364533772296) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 221195) (lf 117657073008698) (lf 7453232284685629177876) (lf 221195)) (node (lf 103915460059277) (lf 8486322023603420708908) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698602707) (lf 1026943867054456890) (lf 14698602707) (lf 14698602707)) (node (lf 3227907) (lf 1130488178931875862) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 1117004865827602443) (lf 909828290133966874) (lf 10134659219)) (node (lf 99517816152213) (lf 1035922479409578028) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305037) (lf 136347495776320) (lf 15101305037) (lf 15101305037)) (node (lf 3522869) (lf 138000521297968) (lf 3522869) (lf 3522869))) (node (node (lf 1279038238836817932) (lf 8456585227) (lf 1071964475802632260) (lf 1279038238836817932)) (node (lf 1597507) (lf 963869283418030132) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 9150611993433217990732) (lf 7047274535) (lf 7047274535)) (node (lf 3457383) (lf 7010438362724686807048) (lf 3457383) (lf 3457383))) (node (node (lf 12148056197) (lf 85769021095964) (lf 12148056197) (lf 12148056197)) (node (lf 981897982156300426) (lf 8043744286519220420662) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007219) (lf 1035953265735155812) (lf 2007219) (lf 2007219)) (node (lf 94567328596012) (lf 1071931485487693832) (lf 94567328596012) (lf 94567328596012))))) (node (node (node (node (lf 1204357) (lf 98965106786356) (lf 7010456379322219577356) (lf 1204357)) (node (lf 127005875364007) (lf 963856089278496796) (lf 127005875364007) (lf 127005875364007)) (node (lf 990906280989769868) (lf 4832362554) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121147447) (lf 134702523547656) (lf 8121147447) (lf 8121147447))) (node (node (lf 112711552835717) (lf 112159514787904) (lf 909808495569223700) (lf 112711552835717)) (node (lf 11879702699) (lf 918828887084433452) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 126450682888256) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 1130514567479771162) (lf 3162383) (lf 3162383))) (node (node (lf 99516339626117) (lf 117654858416139) (lf 7453250308979743342630) (lf 99516339626117)) (node (lf 105015777091751) (lf 1008905279020417076) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195735) (lf 117654858416200) (lf 123710025195735) (lf 123710025195735)) (node (lf 3547567) (lf 1130534361105285182) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 8043591149838238384156) (lf 936856481612562500) (lf 4228112407)) (node (lf 117111747289221) (lf 1116991672091082804) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449960523) (lf 9150611997831264501844) (lf 7449960523) (lf 7449960523)) (node (lf 3408249) (lf 738665112659066888) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409359877) (lf 1116991672695062580) (lf 8781415867995595816972) (lf 1409359877)) (node (lf 101166882275464) (lf 1035913683316555804) (lf 101166882275464) (lf 101166882275464)) (node (lf 16040730831) (lf 125351037042746) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161192) (lf 1130494775330652172) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1433745) (lf 136347495432203) (lf 855785094336987158) (lf 1433745)) (node (lf 11215908654132681342992) (lf 918828889097732140) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136354475983060) (lf 1035944469373550656) (lf 136354475983060) (lf 136354475983060)) (node (lf 3440925) (lf 134702523793446) (lf 3440925) (lf 3440925))) (node (node (lf 100065692762246) (lf 119856096591962) (lf 909818391173873702) (lf 100065692762246)) (node (lf 16711622839) (lf 918833285130944564) (lf 16711622839) (lf 16711622839)) (node (lf 17248821457) (lf 126450951569480) (lf 17248821457) (lf 17248821457)) (node (lf 3178833) (lf 1130534363252768862) (lf 3178833) (lf 3178833))) (node (node (lf 1335331) (lf 819740902544556060) (lf 1335331) (lf 1335331)) (node (lf 1468229559387799624) (lf 963870381587300406) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 69826438324271) (lf 9150611998930776129622) (lf 69826438324271) (lf 69826438324271)) (node (lf 774704900767711243) (lf 7231916385199915925512) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 11074183301) (lf 100064887128118) (lf 6272568606372032331796) (lf 11074183301)) (node (lf 26941055131685) (lf 8486313016404165951532) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432081) (lf 116556688949306) (lf 14027432081) (lf 14027432081)) (node (lf 1153058959936684220) (lf 1103478675661520916) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 401425) (lf 126450682888203) (lf 8781559988681230073878) (lf 401425)) (node (lf 12282405043) (lf 8486484153190006341676) (lf 12282405043) (lf 12282405043)) (node (lf 122610245001371) (lf 1026943867054456896) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260715) (lf 1130511270018580522) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897477251082) (lf 1117018061242564708) (lf 101166881767472) (lf 85232590957989897477251082)) (node (lf 69823216705591) (lf 9150503893848021368884) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047258149) (lf 9150548943038434689100) (lf 7047258149) (lf 7047258149)) (node (lf 3490139) (lf 7231790284410349322248) (lf 3490139) (lf 3490139))) (node (node (lf 55528894275619) (lf 1026906483658850332) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829174300739) (lf 7822338321638029361206) (lf 58829174300739) (lf 58829174300739)) (node (lf 15973613744) (lf 1035947769519194202) (lf 15973613744) (lf 15973613744)) (node (lf 1026906486276390940) (lf 7453367386077380771848) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1269899) (lf 123154631229498) (lf 765693307493105684) (lf 1269899)) (node (lf 846773498580123812) (lf 94562832302124) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698569875) (lf 123153758814266) (lf 14698569875) (lf 14698569875)) (node (lf 3326211) (lf 1130500273559961622) (lf 3326211) (lf 3326211))) (node (node (lf 10403111059) (lf 1008922873824018516) (lf 7674755346455666966554) (lf 10403111059)) (node (lf 103915996881045) (lf 1116987274044571692) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832738461) (lf 963882476215304264) (lf 14832738461) (lf 14832738461)) (node (lf 3506487) (lf 134703731900490) (lf 3506487) (lf 3506487))) (node (node (lf 121506572230797) (lf 6641602571436743295004) (lf 114361558171728) (lf 121506572230797)) (node (lf 13624713411) (lf 981883681927544884) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 1035940072937799756) (lf 131407143526567) (lf 131407143526567)) (node (lf 3309929) (lf 8191029983444245594120) (lf 3309929) (lf 3309929))) (node (node (lf 125906229436549) (lf 7896125283639350624284) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921925) (lf 963870384271835190) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 125352782151780) (lf 2023603) (lf 2023603)) (node (lf 918828891312324652) (lf 6124985642184786214924) (lf 918828891312324652) (lf 918828891312324652)))))) (node (node (node (node (node (lf 286725) (lf 1026915282100977708) (lf 7231790286609372577804) (lf 286725)) (node (lf 1324087980348203042) (lf 918820094346887196) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 5436448781) (lf 8412724203990356328502) (lf 5436448781) (lf 5436448781)) (node (lf 1859763) (lf 1130480481410842632) (lf 1859763) (lf 1859763))) (node (node (lf 42333143965709) (lf 7114014731) (lf 936849887495585812) (lf 42333143965709)) (node (lf 1433647) (lf 1035922479140782124) (lf 1433647) (lf 1433647)) (node (lf 1531270608053633044) (lf 1117019159478976570) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3383707) (lf 1130517865746268182) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 116555346771979) (lf 7453232293481722200100) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 7822239241346715402292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825498701911) (lf 112158642372680) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473723) (lf 16443179112) (lf 3473723) (lf 3473723))) (node (node (lf 990895282651873428) (lf 7822194192156302082076) (lf 882809987549134910) (lf 990895282651873428)) (node (lf 1017928978064244931) (lf 9150593965840568942644) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 135255434215590) (lf 963886876946251860) (lf 135255434215590) (lf 135255434215590)) (node (lf 3244399) (lf 6493947543058389352456) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1335431) (lf 963869285364187188) (lf 8781343810401557757964) (lf 1335431)) (node (lf 12416589991) (lf 9150566931048665137180) (lf 12416589991) (lf 12416589991)) (node (lf 663631) (lf 123151745286202) (lf 663631) (lf 663631)) (node (lf 7986798647) (lf 1103492968507588616) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046286980976582794) (lf 119852807749643) (lf 6125012669280108625942) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 1026915279751938092) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856248672278) (lf 963882476215304256) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326223) (lf 1103473179177041956) (lf 3326223) (lf 3326223))) (node (node (lf 954848892909928580) (lf 117657073336406) (lf 882806693175001126) (lf 954848892909928580)) (node (lf 100617327796375) (lf 98960878862388) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269373654) (lf 1117012562409111624) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260743) (lf 1130534361507938372) (lf 3260743) (lf 3260743))) (node (node (lf 532511) (lf 9150395794262824747036) (lf 999913473465630800) (lf 532511)) (node (lf 1026932878448541828) (lf 963870381587251254) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13355938164155175485482) (lf 116556689129556) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3539321) (lf 7453232278088559411208) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630618117) (lf 100059450884107) (lf 909828289194442764) (lf 4630618117)) (node (lf 58827831894059) (lf 1116978477951549468) (lf 58827831894059) (lf 58827831894059)) (node (lf 1712209) (lf 981896874993221690) (lf 1712209) (lf 1712209)) (node (lf 1153058410315284664) (lf 1130517865075179532) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1695879) (lf 112159514787912) (lf 101165136936982) (lf 1695879)) (node (lf 11879686289) (lf 8412670155297269645356) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 1026938369496236096) (lf 1794139) (lf 1794139)) (node (lf 3178789) (lf 1130514568285077542) (lf 3178789) (lf 3178789))) (node (node (lf 1543675913) (lf 1035951066443415563) (lf 936849888971980842) (lf 1543675913)) (node (lf 1414164371814629402) (lf 1026919677798449204) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181492323) (lf 136347898544200) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 5682227753418909384712) (lf 3375445) (lf 3375445))) (node (node (lf 11208532131) (lf 981870486714007580) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 100062672191542) (lf 7047094345) (lf 7047094345)) (node (lf 13503584176538181550126) (lf 1117010363385987158) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 85771235573788) (lf 909828288926007304) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1368199) (lf 4295442443) (lf 675621314945531924) (lf 1368199)) (node (lf 26941055082509) (lf 819749694476828716) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 117656200593466) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884026638398) (lf 1103489670777962516) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14026940557) (lf 9060728904) (lf 7453223280784909303834) (lf 14026940557)) (node (lf 819754100241744018) (lf 8486511174787770613804) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 9224362949183415074970) (lf 1035953265466703936) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260721) (lf 138000118644778) (lf 3260721) (lf 3260721))) (node (node (lf 981870491076804746) (lf 1117019159478976523) (lf 909831590682116158) (lf 981870491076804746)) (node (lf 12819284142) (lf 8486457135990288580660) (lf 12819284142) (lf 12819284142)) (node (lf 134155788370116) (lf 9150566957436944203852) (lf 134155788370116) (lf 134155788370116)) (node (lf 3318163) (lf 8781316786604770230280) (lf 3318163) (lf 3318163))) (node (node (lf 12148056227) (lf 918820090991411228) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385788735498) (lf 918834386655871030) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 1026943867457142880) (lf 974899) (lf 974899)) (node (lf 1116978477548142603) (lf 7674755336560062316552) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 548875) (lf 1116987273641295883) (lf 666609717644263436) (lf 548875)) (node (lf 10847144912193109418018) (lf 8486457122796149047324) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 114912724082829) (lf 8486529194683838267446) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 1130485978969063432) (lf 2007269) (lf 2007269))) (node (node (lf 81000833945388945089052676) (lf 136348770959418) (lf 8191210134026410508308) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 918828887084367916) (lf 7449485359) (lf 7449485359)) (node (lf 14295916741) (lf 136347898544186) (lf 14295916741) (lf 14295916741)) (node (lf 3326217) (lf 1130493676758532122) (lf 3326217) (lf 3326217))) (node (node (lf 5704491029) (lf 981902375839809622) (lf 7010555471708161441828) (lf 5704491029)) (node (lf 11437260579116744491030) (lf 8412535051706494795828) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825364451407) (lf 116555346772040) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277119) (lf 1103489673596534846) (lf 3277119) (lf 3277119))) (node (node (lf 253979) (lf 6715425576528734748700) (lf 8191291221909447508030) (lf 253979)) (node (lf 55531042054213) (lf 9150611980239078457396) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498697) (lf 8412724220483030745172) (lf 57731273498697) (lf 57731273498697)) (node (lf 3482023) (lf 7453178234893030866952) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 1008905279020367883) (lf 828753600296828940) (lf 1597579)) (node (lf 11879620745) (lf 1008892085552283676) (lf 11879620745) (lf 11879620745)) (node (lf 6375989323) (lf 136347495432250) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 134699302060040) (lf 16712130743) (lf 16712130743))) (node (node (lf 253963) (lf 125353654517824) (lf 828753600967917590) (lf 253963)) (node (lf 16040583343) (lf 94566456295468) (lf 16040583343) (lf 16040583343)) (node (lf 14967038103) (lf 112157300195392) (lf 14967038103) (lf 14967038103)) (node (lf 3293463) (lf 1130507971080994852) (lf 3293463) (lf 3293463))) (node (node (lf 954862087519248516) (lf 1035947767908483083) (lf 101166210678822) (lf 954862087519248516)) (node (lf 9076653869361651925158) (lf 981883680853590068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 123152416637000) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 1130534361910591562) (lf 3162443) (lf 3162443))) (node (node (lf 6509797393) (lf 819740898920677404) (lf 6509797393) (lf 6509797393)) (node (lf 5839069251) (lf 1035927976698921014) (lf 5839069251) (lf 5839069251)) (node (lf 827469) (lf 981902374967394390) (lf 827469) (lf 827469)) (node (lf 3359103) (lf 7231889363602151653384) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9463472261) (lf 100064618414134) (lf 8191210129628363997196) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 810742495758942252) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396644407632502292496) (lf 112157300195386) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056381) (lf 1130485979774369812) (lf 2056381) (lf 2056381))) (node (node (lf 1140957193) (lf 119855827861576) (lf 855766399552307222) (lf 1140957193)) (node (lf 1466419) (lf 8043744281021662281772) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275530) (lf 117656200593472) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227943) (lf 134701315325990) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 1117015861950873696) (lf 855777394668585002) (lf 1269787)) (node (lf 12685058205) (lf 98964502806580) (lf 12685058205) (lf 12685058205)) (node (lf 15369789603) (lf 954875278302806092) (lf 15369789603) (lf 15369789603)) (node (lf 3539285) (lf 7453115184498247565320) (lf 3539285) (lf 3539285))) (node (node (lf 11476983971) (lf 1116978477548388380) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 963870381587365942) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407076245678) (lf 1008926171754922074) (lf 131407076245678) (lf 131407076245678)) (node (lf 85771235688476) (lf 1071957875511640072) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 79174032212100) (lf 112155286781963) (lf 7453178241490100633620) (lf 79174032212100)) (node (lf 97318390292621) (lf 7896026213243641315372) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 119853881704506) (lf 14698586323) (lf 14698586323)) (node (lf 3162371) (lf 134700107366420) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 1026932874555457612) (lf 7453250302382673575962) (lf 1204243)) (node (lf 1387137825643986964) (lf 1026915280154820652) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832853197) (lf 126450951569472) (lf 14832853197) (lf 14832853197)) (node (lf 3391797) (lf 1130514568956166192) (lf 3391797) (lf 3391797))) (node (node (lf 1946378253) (lf 126453166358630) (lf 909834889216999492) (lf 1946378253)) (node (lf 12819284142) (lf 8265105214304626065460) (lf 12819284142) (lf 12819284142)) (node (lf 1892455) (lf 1008918475173527628) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 6272568599774962565128) (lf 3490145) (lf 3490145))) (node (node (lf 12148121765) (lf 1008892084880998428) (lf 12148121765) (lf 12148121765)) (node (lf 120410416439491) (lf 8486457137089800208438) (lf 120410416439491) (lf 120410416439491)) (node (lf 1666396739890462770) (lf 1035951068054077536) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 810742500255236140) (lf 8191291192222633558024) (lf 810742500255236140) (lf 810742500255236140))))) (node (node (node (node (lf 9518817198302440800260) (lf 98959939239947) (lf 675616916899020812) (lf 9518817198302440800260)) (node (lf 15503581351) (lf 8043744272225569259548) (lf 15503581351) (lf 15503581351)) (node (lf 121510062301325) (lf 1035927978309894198) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523817079) (lf 1130494775062216712) (lf 8523817079) (lf 8523817079))) (node (node (lf 112710479126669) (lf 9060286528) (lf 882786897804951572) (lf 112710479126669)) (node (lf 4228243495) (lf 1026915279751872556) (lf 4228243495) (lf 4228243495)) (node (lf 14832803989) (lf 119852807815232) (lf 14832803989) (lf 14832803989)) (node (lf 3260685) (lf 138001058578458) (lf 3260685) (lf 3260685))) (node (node (lf 99516339626131) (lf 1026938371845161046) (lf 855774096133701668) (lf 99516339626131)) (node (lf 11437512784544503480342) (lf 98960341942324) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 105785658228184424664121374) (lf 1008923970718318664) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408193) (lf 1130525565012131902) (lf 3408193) (lf 3408193))) (node (node (lf 2080595991) (lf 7527082315773431414812) (lf 1071961172301643838) (lf 2080595991)) (node (lf 125907840311491) (lf 1035926878798266420) (lf 125907840311491) (lf 125907840311491)) (node (lf 1621353597059760200) (lf 1008922873220038740) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539315) (lf 7010501413119470108680) (lf 3539315) (lf 3539315)))) (node (node (node (lf 7158066364012550996100) (lf 1035926877187244043) (lf 7010528436916257636364) (lf 7158066364012550996100)) (node (lf 101166882275492) (lf 1026906484061798428) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449862223) (lf 117653516124218) (lf 7449862223) (lf 7449862223)) (node (lf 1117028512710705334) (lf 1130484879725854732) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 9961593105864873607178) (lf 7114063883) (lf 7453250300183650320406) (lf 9961593105864873607178)) (node (lf 35737416605713) (lf 8265060173910305767468) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711868629) (lf 981901273039798336) (lf 16711868629) (lf 16711868629)) (node (lf 3244315) (lf 1130534359360454692) (lf 3244315) (lf 3244315))) (node (node (lf 5838921751) (lf 1117012563684425818) (lf 8191210143922015158310) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 98963160563764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321425) (lf 125351439925320) (lf 15101321425) (lf 15101321425)) (node (lf 3293515) (lf 1130534362313244752) (lf 3293515) (lf 3293515))) (node (node (lf 794689) (lf 8412535038512355262492) (lf 794689) (lf 794689)) (node (lf 1468220762757857346) (lf 100060390490166) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 69826438324327) (lf 1008923972731666518) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506559) (lf 765686710423339016) (lf 3506559) (lf 3506559)))) (node (node (node (lf 10000375941) (lf 981884783653765174) (lf 8781559983183671934988) (lf 10000375941)) (node (lf 94569476931722) (lf 8043591158634331406380) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101206735) (lf 1008922871206674490) (lf 15101206735) (lf 15101206735)) (node (lf 2007261) (lf 1103473178103300116) (lf 2007261) (lf 2007261))) (node (node (lf 139273) (lf 125353386082376) (lf 7674755344256643710998) (lf 139273)) (node (lf 3691405347) (lf 9150548925446248644652) (lf 3691405347) (lf 3691405347)) (node (lf 12765570287405265141786) (lf 119853881704512) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162411) (lf 1130500274902138922) (lf 3162411) (lf 3162411))) (node (node (lf 50031738707987) (lf 1035953265466703883) (lf 909820590197129258) (lf 50031738707987)) (node (lf 35738356244535) (lf 8265060178308352278580) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876069) (lf 8412679180088710447180) (lf 1876069) (lf 1876069)) (node (lf 3359067) (lf 5682263782215928414216) (lf 3359067) (lf 3359067))) (node (node (lf 15235113123) (lf 963856087936139292) (lf 15235113123) (lf 15235113123)) (node (lf 58829174317131) (lf 100062672257078) (lf 58829174317131) (lf 58829174317131)) (node (lf 17248690353) (lf 1026940570264436826) (lf 17248690353) (lf 17248690353)) (node (lf 1008892087498440732) (lf 8191210127429340741640) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 352267) (lf 119855827861562) (lf 747678908983590932) (lf 352267)) (node (lf 97318390243469) (lf 819749697295401004) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 1035951066443415610) (lf 14430134467) (lf 14430134467)) (node (lf 3252619) (lf 1130493676490096662) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 1117004867103031372) (lf 936849887898239002) (lf 10403094675)) (node (lf 103916265447589) (lf 9150620983040286703660) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101304989) (lf 8456585280) (lf 15101304989) (lf 15101304989)) (node (lf 3359031) (lf 1130534360165761072) (lf 3359031) (lf 3359031))) (node (node (lf 86322065875085) (lf 9329164394) (lf 936859785516154954) (lf 86322065875085)) (node (lf 565315) (lf 963869284760207412) (lf 565315) (lf 565315)) (node (lf 61029808365607) (lf 1026932873683042380) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178857) (lf 7231799291609604079624) (lf 3178857) (lf 3178857))) (node (node (lf 15369412773) (lf 1116978477548503068) (lf 15369412773) (lf 15369412773)) (node (lf 981896882577490058) (lf 8412679167994082541622) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056439) (lf 9150621013826612281444) (lf 2056439) (lf 2056439)) (node (lf 94562295316491) (lf 5534689831825006821388) (lf 94562295316491) (lf 94562295316491))))) (node (node (node (node (lf 1335429) (lf 98965375221812) (lf 7231817308207136849932) (lf 1335429)) (node (lf 8486322024707295297670) (lf 9150548916650155622428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990904631520952460) (lf 112155286831162) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800679) (lf 138001058430984) (lf 8523800679) (lf 8523800679))) (node (node (lf 112711552966797) (lf 116557292929088) (lf 8781559987581718446100) (lf 112711552966797)) (node (lf 11879702695) (lf 954857684640268332) (lf 11879702695) (lf 11879702695)) (node (lf 6376054867) (lf 7114129472) (lf 6376054867) (lf 6376054867)) (node (lf 3211535) (lf 1130517866014703642) (lf 3211535) (lf 3211535))) (node (node (lf 117108525670533) (lf 1117010364392734806) (lf 8781415882289246978086) (lf 117108525670533)) (node (lf 105015777091735) (lf 1026919677798334516) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195727) (lf 1117010363385823304) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195205) (lf 1130517868833275972) (lf 3195205) (lf 3195205))) (node (node (lf 6375596055) (lf 8264952078723155656732) (lf 1071964470836527172) (lf 6375596055)) (node (lf 125907840311429) (lf 100059853570102) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449960491) (lf 1026937271729553492) (lf 7449960491) (lf 7449960491)) (node (lf 3424633) (lf 6272640657369000624136) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483101701) (lf 1116991671687872523) (lf 828759097855049740) (lf 2483101701)) (node (lf 101166882259080) (lf 9150620974244193681436) (lf 101166882259080) (lf 101166882259080)) (node (lf 14966972619) (lf 7114129466) (lf 14966972619) (lf 14966972619)) (node (lf 25233924214) (lf 1130496974353940492) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695889) (lf 136348770959424) (lf 882806692101259286) (lf 1695889)) (node (lf 1369129474381430800) (lf 9150503889449974857772) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 15034138836) (lf 116555346772032) (lf 15034138836) (lf 15034138836)) (node (lf 3490077) (lf 138001058676774) (lf 3490077) (lf 3490077))) (node (node (lf 117657878806662) (lf 1026943869403299936) (lf 8781559997477323096102) (lf 117657878806662)) (node (lf 16711622837) (lf 954862082686779444) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214564942032) (lf 1117019159478976584) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211601) (lf 134706147213416) (lf 3211601) (lf 3211601))) (node (node (lf 2617548835) (lf 85766202408988) (lf 2617548835) (lf 2617548835)) (node (lf 1468229559387799618) (lf 981884780365217846) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 69826438291535) (lf 1026938371241181270) (lf 69826438291535) (lf 69826438291535)) (node (lf 774704907143184412) (lf 7453277314084833198088) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 13221666949) (lf 1116992772475125814) (lf 828744804740546580) (lf 13221666949)) (node (lf 26941055131661) (lf 810742498040643628) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206673) (lf 981902372551442490) (lf 15101206673) (lf 15101206673)) (node (lf 69826438225983) (lf 1130500273425743892) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 663569) (lf 9060565064) (lf 8191291199919214952470) (lf 663569)) (node (lf 12148170915) (lf 981879283881033772) (lf 12148170915) (lf 12148170915)) (node (lf 120410684874907) (lf 1035951066443415616) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309867) (lf 1103492970789290026) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897410068490) (lf 125352782102539) (lf 7453340386469849055280) (lf 85232590957989897410068490)) (node (lf 69823216705583) (lf 918833288486420532) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 963882478899740748) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539291) (lf 7453151213295266594824) (lf 3539291) (lf 3539291))) (node (node (lf 55528894341157) (lf 1035913683047809052) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979639883) (lf 7896125297933001785398) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753461969072) (lf 1117012562409242714) (lf 140753461969072) (lf 140753461969072)) (node (lf 1035913685262712860) (lf 7674728314962298044424) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1400971) (lf 125351036928011) (lf 7453277320681902964756) (lf 1400971)) (node (lf 792728653582860428) (lf 918828887084318764) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 125351439925306) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 134702523662358) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 1008922871206674443) (lf 8191264180520473935898) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 819754092120686644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8265136760400524181660) (lf 1026932871938015304) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3522871) (lf 138002266783818) (lf 3522871) (lf 3522871))) (node (node (lf 103914386137229) (lf 6715389547731715719196) (lf 122058139566174) (lf 103914386137229)) (node (lf 14161584323) (lf 981883683269722164) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 1117004865827848268) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342697) (lf 675614717875765256) (lf 3342697) (lf 3342697))) (node (node (lf 8412526040113556504708) (lf 8265060165114212745244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921869) (lf 8265123229802647207990) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 1117018060370149476) (lf 2056419) (lf 2056419)) (node (lf 954857688062918700) (lf 6272559594774731063308) (lf 954857688062918700) (lf 954857688062918700)))))) (node (node (node (node (node (lf 548869) (lf 1035922479140667403) (lf 7453151215494289850380) (lf 548869)) (node (lf 1324114368627269666) (lf 8043735265026314502172) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 12248998395249496195084) (lf 8486511180285328752694) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1728691) (lf 1103463281693196296) (lf 1728691) (lf 1728691))) (node (node (lf 42333143932933) (lf 9329000506) (lf 101165002719252) (lf 42333143932933)) (node (lf 3288719403) (lf 94565114003500) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 126452293746746) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178761) (lf 1130525562327777302) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 116557561544788) (lf 828755800930730020) (lf 1220629)) (node (lf 1499191) (lf 7896026217641687826484) (lf 1499191) (lf 1499191)) (node (lf 69825498701903) (lf 1008922871206674504) (lf 69825498701903) (lf 69825498701903)) (node (lf 3506491) (lf 16845832296) (lf 3506491) (lf 3506491))) (node (node (lf 990895282651873420) (lf 8043555121041219354652) (lf 7674755366246876266558) (lf 990895282651873420)) (node (lf 1613893) (lf 1008905281033994292) (lf 1613893) (lf 1613893)) (node (lf 135255904018598) (lf 8265123246295321624660) (lf 135255904018598) (lf 135255904018598)) (node (lf 3285391) (lf 828747002958528520) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 963869285632622644) (lf 828752500785184780) (lf 1597575)) (node (lf 11879637129) (lf 981870489130188828) (lf 11879637129) (lf 11879637129)) (node (lf 6376005711) (lf 125351036977210) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 1130514566271811592) (lf 7986667575) (lf 7986667575))) (node (node (lf 7527046286980775231620) (lf 119856096297024) (lf 7010456384819777716246) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 1035922479140896812) (lf 16040452267) (lf 16040452267)) (node (lf 14967038163) (lf 1008918473160097856) (lf 14967038163) (lf 14967038163)) (node (lf 3211543) (lf 1130494776941264932) (lf 3211543) (lf 3211543))) (node (node (lf 954862087519248530) (lf 1008926169741606923) (lf 909828290939273254) (lf 954862087519248530)) (node (lf 105015642742935) (lf 918833285130879028) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269373646) (lf 119855223881800) (lf 123160269373646) (lf 123160269373646)) (node (lf 3293511) (lf 1130517869235929162) (lf 3293511) (lf 3293511))) (node (node (lf 237585) (lf 810733703289798684) (lf 237585) (lf 237585)) (node (lf 1026937276495052932) (lf 981884780365168694) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 876645) (lf 8265123247394833252438) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 747672311913824264) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 100064886734902) (lf 936849886958714892) (lf 2483200005)) (node (lf 58827831861283) (lf 6715425585324827770924) (lf 58827831861283) (lf 58827831861283)) (node (lf 53331750395977) (lf 1008918473160097850) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056411) (lf 1130525561656688652) (lf 2056411) (lf 2056411))) (node (node (lf 1695919) (lf 116557292929096) (lf 7453340372176197894166) (lf 1695919)) (node (lf 1450157) (lf 8486457131592242069548) (lf 1450157) (lf 1450157)) (node (lf 52232909905947) (lf 1035945568885194816) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195173) (lf 1103496269055787046) (lf 3195173) (lf 3195173))) (node (node (lf 188425) (lf 1035951068926492768) (lf 101166479114282) (lf 188425)) (node (lf 1414164371814563866) (lf 1035926877187407924) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7181459523) (lf 8265096220299510841420) (lf 7181459523) (lf 7181459523)) (node (lf 3391829) (lf 6272523563778688778248) (lf 3391829) (lf 3391829))) (node (node (lf 11476967587) (lf 1008892084880883740) (lf 11476967587) (lf 11476967587)) (node (lf 5436416009) (lf 1116992771199598646) (lf 5436416009) (lf 5436416009)) (node (lf 110621361574202983892762670) (lf 8412724223781565628506) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 85766202163211) (lf 936849886690279432) (lf 85766202163211) (lf 85766202163211)))) (node (node (node (lf 1122313) (lf 9328656442) (lf 6272586620770541846548) (lf 1122313)) (node (lf 3288703013) (lf 819749695013699628) (lf 3288703013) (lf 3288703013)) (node (lf 6107619411) (lf 1008926169741606970) (lf 6107619411) (lf 6107619411)) (node (lf 2105593) (lf 1130514567077117972) (lf 2105593) (lf 2105593))) (node (node (lf 11879456905) (lf 981896874993221643) (lf 828753601236353050) (lf 11879456905)) (node (lf 1482805) (lf 1008900881645305900) (lf 1482805) (lf 1482805)) (node (lf 9224371956382669815962) (lf 125351439925312) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309873) (lf 1130534359763107882) (lf 3309873) (lf 3309873))) (node (node (lf 119857170497674) (lf 1117019160754192486) (lf 936853188446388286) (lf 119857170497674)) (node (lf 1564854) (lf 954862084163272756) (lf 1564854) (lf 1564854)) (node (lf 134155788370084) (lf 981896877409255500) (lf 134155788370084) (lf 134155788370084)) (node (lf 3375457) (lf 5682272789415183171592) (lf 3375457) (lf 3375457))) (node (node (lf 15369281699) (lf 954848888547246108) (lf 15369281699) (lf 15369281699)) (node (lf 113813212455107) (lf 918834387998048310) (lf 113813212455107) (lf 113813212455107)) (node (lf 811091) (lf 9150612004428334268512) (lf 811091) (lf 811091)) (node (lf 1116978478823964700) (lf 8191264170624869285896) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 286739) (lf 1116987274916986924) (lf 8781316788803793485836) (lf 286739)) (node (lf 12282290339) (lf 954848890023739420) (lf 12282290339) (lf 12282290339)) (node (lf 112713566560397) (lf 1026920777712959542) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 1130488177992351752) (lf 2007253) (lf 2007253))) (node (node (lf 81000834017446539126980612) (lf 9060728890) (lf 855765300040679444) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 954857684640202796) (lf 3154468903) (lf 3154468903)) (node (lf 14295916693) (lf 112155286896704) (lf 14295916693) (lf 14295916693)) (node (lf 3178765) (lf 1130494776270176282) (lf 3178765) (lf 3178765))) (node (node (lf 3556941829) (lf 1008923973335646294) (lf 7453277329477995986980) (lf 3556941829)) (node (lf 11437512784544503578662) (lf 8486322028001467220020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364418639) (lf 1117009263874179144) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309887) (lf 1130511271360757822) (lf 3309887) (lf 3309887))) (node (node (lf 253975) (lf 810733698726395932) (lf 936853183077679166) (lf 253975)) (node (lf 55531042086981) (lf 1026919679543509044) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755017) (lf 8486511196778003169364) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359091) (lf 7674539163777948139528) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335443) (lf 1026919677798285323) (lf 7010510422517748121612) (lf 1335443)) (node (lf 12416491657) (lf 9150593952646429409308) (lf 12416491657) (lf 12416491657)) (node (lf 7449731147) (lf 8456241210) (lf 7449731147) (lf 7449731147)) (node (lf 16577781975) (lf 137997836943368) (lf 16577781975) (lf 16577781975))) (node (node (lf 385035) (lf 126452897726528) (lf 7010510428015306260502) (lf 385035)) (node (lf 8781505959783715651750) (lf 7822338316140471222316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16577650839) (lf 1117004865827602496) (lf 16577650839) (lf 16577650839)) (node (lf 3490073) (lf 1130514568150859812) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 1035947770391609434) (lf 1071957877524906022) (lf 1237015)) (node (lf 9076653869361651925142) (lf 1008905279020466228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338129) (lf 1117015860944044104) (lf 6510338129) (lf 6510338129)) (node (lf 3195211) (lf 1130525566220091472) (lf 3195211) (lf 3195211))) (node (node (lf 6510092317) (lf 7527091322972686172188) (lf 6510092317) (lf 6510092317)) (node (lf 6912811075) (lf 100062672142390) (lf 6912811075) (lf 6912811075)) (node (lf 827437) (lf 8412724221582542372950) (lf 827437) (lf 827437)) (node (lf 3383707) (lf 7453250292487068925960) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 954863182198259723) (lf 855760901994168332) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 7527082324569524437036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396644407632502259728) (lf 1117004865827602490) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105589) (lf 1130488178797658132) (lf 2105589) (lf 2105589))) (node (node (lf 139277) (lf 119856096297032) (lf 7674728322658879438870) (lf 139277)) (node (lf 3691421747) (lf 8412679162496524402732) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275482) (lf 1008926169741606976) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260711) (lf 137999850209318) (lf 3260711) (lf 3260711))) (node (node (lf 50029725442067) (lf 1117015860944044043) (lf 8781505956480817807402) (lf 50029725442067)) (node (lf 12684992669) (lf 7822338320538517733428) (lf 12684992669) (lf 12684992669)) (node (lf 15504007363) (lf 9150539935839179931724) (lf 15504007363) (lf 15504007363)) (node (lf 3359063) (lf 8190984947447971807240) (lf 3359063) (lf 3359063))) (node (node (lf 12013854883) (lf 85770363158556) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 1008906378532159542) (lf 57729796874249) (lf 57729796874249)) (node (lf 17248936145) (lf 8486529214475047567450) (lf 17248936145) (lf 17248936145)) (node (lf 918820095219302428) (lf 7231979435594699227144) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1138699) (lf 116553870163979) (lf 693635713455046676) (lf 1138699)) (node (lf 103915460059301) (lf 8043600165833586163756) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916739) (lf 1117012562409111610) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 137998642249748) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 1035940071326973963) (lf 765696606027989018) (lf 1812111379)) (node (lf 169328347742228) (lf 9150611975841031946284) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832853149) (lf 1117019159478976576) (lf 14832853149) (lf 14832853149)) (node (lf 3424565) (lf 1130517867491098672) (lf 3424565) (lf 3424565))) (node (node (lf 15944730714125) (lf 136347495776267) (lf 936856486981271620) (lf 15944730714125)) (node (lf 4362592305) (lf 8412679166894570913844) (lf 4362592305) (lf 4362592305)) (node (lf 7449944167) (lf 8486529206778466173004) (lf 7449944167) (lf 7449944167)) (node (lf 3514795) (lf 6493929528659879837704) (lf 3514795) (lf 3514795))) (node (node (lf 11611185285) (lf 1026906483658915868) (lf 11611185285) (lf 11611185285)) (node (lf 8043708269824413548682) (lf 954863183674900534) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056437) (lf 1117015860944126048) (lf 2056437) (lf 2056437)) (node (lf 819749699509993516) (lf 936823496263729160) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 1106053) (lf 98960341893131) (lf 6272586616372495335436) (lf 1106053)) (node (lf 15503646887) (lf 8412679153700431380508) (lf 15503646887) (lf 15503646887)) (node (lf 990906280989769924) (lf 100064014712886) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8121147495) (lf 1130496974085505032) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552868493) (lf 4832362507) (lf 7674755343157132083220) (lf 112711552868493)) (node (lf 7449468967) (lf 94565114052652) (lf 7449468967) (lf 7449468967)) (node (lf 14295802005) (lf 123151745351744) (lf 14295802005) (lf 14295802005)) (node (lf 3293453) (lf 1130507970409906202) (lf 3293453) (lf 3293453))) (node (node (lf 117108525670547) (lf 1035945571099918422) (lf 828755801064947750) (lf 117108525670547)) (node (lf 105015777091763) (lf 98960878813236) (lf 105015777091763) (lf 105015777091763)) (node (lf 105785658228184424395685918) (lf 1026938369496236104) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3440961) (lf 134702925938750) (lf 3440961) (lf 3440961))) (node (node (lf 4228112411) (lf 7822230220953321111580) (lf 909834883848290372) (lf 4228112411)) (node (lf 125908377182403) (lf 1116991671688314932) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282196222757368004680) (lf 8486529211176512684116) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3252619) (lf 7453223270889304653832) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 98963160465419) (lf 7453250294686092181516) (lf 1089541)) (node (lf 96768164659336) (lf 9150611967044938924060) (lf 96768164659336) (lf 96768164659336)) (node (lf 14027448523) (lf 119852807815226) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 1130485979237498892) (lf 2039929) (lf 2039929))) (node (node (lf 1187979) (lf 9329000512) (lf 7453277321781414592534) (lf 1187979)) (node (lf 11215908654132681342992) (lf 8412634126500250615852) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711950551) (lf 1008922871206674496) (lf 16711950551) (lf 16711950551)) (node (lf 3277083) (lf 1130496976098770982) (lf 3277083) (lf 3277083))) (node (node (lf 10256777044239291965458) (lf 119855828156506) (lf 855775195645329446) (lf 10256777044239291965458)) (node (lf 12416639157) (lf 1116991671687970868) (lf 12416639157) (lf 12416639157)) (node (lf 17248821471) (lf 1117018059967332424) (lf 17248821471) (lf 17248821471)) (node (lf 3342667) (lf 134705073422430) (lf 3342667) (lf 3342667))) (node (node (lf 6510092305) (lf 8486322014807327686684) (lf 6510092305) (lf 6510092305)) (node (lf 1468229558850879554) (lf 918834384642506806) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 61030076833839) (lf 8486529212276024311894) (lf 61030076833839) (lf 61030076833839)) (node (lf 3539327) (lf 828759097586614280) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11074117765) (lf 1035927978913873974) (lf 5682272796012252938260) (lf 11074117765)) (node (lf 95668988559498) (lf 8264952087519248678956) (lf 95668988559498) (lf 95668988559498)) (node (lf 15101206733) (lf 1026937269984591930) (lf 15101206733) (lf 15101206733)) (node (lf 2007229) (lf 1130494775867523092) (lf 2007229) (lf 2007229))) (node (node (lf 3288473609) (lf 125351037042699) (lf 8191264178321450680342) (lf 3288473609)) (node (lf 3959840803) (lf 8265123224305089069100) (lf 3959840803) (lf 3959840803)) (node (lf 122610245066955) (lf 1117012562409111616) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 138001058709546) (lf 3195179) (lf 3195179))) (node (node (lf 85231410240267290920763402) (lf 1035953267949748324) (lf 909828291610361904) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 8412634130898297126964) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778806309) (lf 8486466156383682871372) (lf 6778806309) (lf 6778806309)) (node (lf 3391835) (lf 6124985639985762959368) (lf 3391835) (lf 3391835))) (node (node (lf 8338730055520019054755) (lf 981870486714056732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50032947060803) (lf 1116992771199664182) (lf 50032947060803) (lf 50032947060803)) (node (lf 17181819088) (lf 1035947768177016922) (lf 17181819088) (lf 17181819088)) (node (lf 1008892084880637963) (lf 855758702970912776) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 614411) (lf 119852807700491) (lf 828755799856988180) (lf 614411)) (node (lf 103915728511117) (lf 819749698637578284) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134419) (lf 123152416636986) (lf 14430134419) (lf 14430134419)) (node (lf 3293443) (lf 1130494776001740822) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 112158642372619) (lf 7453340374375221149722) (lf 12013707411)) (node (lf 103916265447573) (lf 1116987273641803820) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832804045) (lf 136347898544192) (lf 14832804045) (lf 14832804045)) (node (lf 3408183) (lf 138001461477438) (lf 3408183) (lf 3408183))) (node (node (lf 103914386186389) (lf 136348502573176) (lf 999910180299456586) (lf 103914386186389)) (node (lf 5033730115) (lf 8412697181293080428596) (lf 5033730115) (lf 5033730115)) (node (lf 7449927719) (lf 1035940071595622476) (lf 7449927719) (lf 7449927719)) (node (lf 3211625) (lf 7453160220494521352200) (lf 3211625) (lf 3211625))) (node (node (lf 15369281669) (lf 85770363273244) (lf 15369281669) (lf 15369281669)) (node (lf 981897982089117834) (lf 8486466144289054965814) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023651) (lf 1035953267077333092) (lf 2023651) (lf 2023651)) (node (lf 94567328645164) (lf 5682263784414951669772) (lf 94567328645164) (lf 94567328645164))))) (node (node (node (node (lf 1597573) (lf 918833289358835764) (lf 7453178237092054122508) (lf 1597573)) (node (lf 11879637157) (lf 8265123215508996046876) (lf 11879637157) (lf 11879637157)) (node (lf 990906280989720716) (lf 116553870213178) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523800663) (lf 1130507969201946632) (lf 8523800663) (lf 8523800663))) (node (node (lf 6346382602072256233604) (lf 116553870213131) (lf 936830093333495828) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 963864884029227052) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470487) (lf 136347495497792) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244303) (lf 1130525562596212762) (lf 3244303) (lf 3244303))) (node (node (lf 117110136348821) (lf 1117010364661170262) (lf 828759099599880230) (lf 117110136348821)) (node (lf 101717107859607) (lf 1035926877187293236) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025162959) (lf 117656200593480) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162439) (lf 1130525565414785092) (lf 3162439) (lf 3162439))) (node (node (lf 6375858207) (lf 8412526031313100505116) (lf 999910174930747466) (lf 6375858207)) (node (lf 125908377182341) (lf 100060390441014) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181459499) (lf 9150621005030519259220) (lf 7181459499) (lf 7181459499)) (node (lf 3449251) (lf 828753600028393480) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 1116991672963498036) (lf 7010555458514021908492) (lf 4630585349)) (node (lf 1400875) (lf 1035913684658733084) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 136347495497786) (lf 16040714443) (lf 16040714443)) (node (lf 25233924200) (lf 1130500272888872972) (lf 25233924200) (lf 25233924200))) (node (node (lf 1433739) (lf 8456241163) (lf 909828289865531414) (lf 1433739)) (node (lf 11879702701) (lf 918828890439909420) (lf 11879702701) (lf 11879702701)) (node (lf 16644751572) (lf 1117009263874179136) (lf 16644751572) (lf 16644751572)) (node (lf 3522845) (lf 1130507971215212582) (lf 3522845) (lf 3522845))) (node (node (lf 963870385950048390) (lf 1026943867054456843) (lf 828759099868315690) (lf 963870385950048390)) (node (lf 136351858475188) (lf 963869282075738164) (lf 136351858475188) (lf 136351858475188)) (node (lf 1859683) (lf 126452293746760) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 138004682096744) (lf 3244369) (lf 3244369))) (node (node (lf 2885984291) (lf 85766739279900) (lf 2885984291) (lf 2885984291)) (node (lf 5436416069) (lf 1008906378532094006) (lf 5436416069) (lf 5436416069)) (node (lf 69826438291503) (lf 1035945569153761366) (lf 69826438291503) (lf 69826438291503)) (node (lf 810733698323546123) (lf 792708308187611144) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 13221798021) (lf 100064618856502) (lf 7010438369321756573716) (lf 13221798021)) (node (lf 3288703019) (lf 9150395803058917769260) (lf 3288703019) (lf 3288703019)) (node (lf 1008921229322190992) (lf 1008923970718318650) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884563640414) (lf 134702523645972) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5436219409) (lf 9329000520) (lf 936831192845123606) (lf 5436219409)) (node (lf 12148170899) (lf 9150566939844758159404) (lf 12148170899) (lf 12148170899)) (node (lf 9224371956933029675210) (lf 123152416636992) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178801) (lf 1130514568553513002) (lf 3178801) (lf 3178801))) (node (node (lf 120407060603027) (lf 126450951569419) (lf 855780693203468336) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 8043735278220454035508) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778560549) (lf 8265123241897275113548) (lf 6778560549) (lf 6778560549)) (node (lf 3162463) (lf 7674512142180183867400) (lf 3162463) (lf 3162463))) (node (node (lf 55528894275589) (lf 85769021030428) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979607107) (lf 8043699250522946633782) (lf 58829979607107) (lf 58829979607107)) (node (lf 17181573296) (lf 119855224012890) (lf 17181573296) (lf 17181573296)) (node (lf 1035913683047514123) (lf 8191237149027105013768) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 1663115) (lf 126452897726522) (lf 855785094202769428) (lf 1663115)) (node (lf 846773498580123788) (lf 981879282807029804) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 46734814781461) (lf 1117018059967332410) (lf 46734814781461) (lf 46734814781461)) (node (lf 3449251) (lf 1130507970141470742) (lf 3449251) (lf 3449251))) (node (node (lf 14161207443) (lf 1026937269984591883) (lf 8781559990880253329434) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 819754092523339828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826911) (lf 1035940071326974024) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 134704134553680) (lf 3359035) (lf 3359035))) (node (node (lf 121506572181645) (lf 774704902110019612) (lf 130854232637544) (lf 121506572181645)) (node (lf 15235326147) (lf 8412724202890844700724) (lf 15235326147) (lf 15235326147)) (node (lf 135255904018658) (lf 112158642618444) (lf 135255904018658) (lf 135255904018658)) (node (lf 3441003) (lf 8781325793804024987656) (lf 3441003) (lf 3441003))) (node (node (lf 1368103) (lf 8412634117704157593628) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 8412697182392592056374) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 1117019159479009382) (lf 2056403) (lf 2056403)) (node (lf 963864887317676076) (lf 6493920523659648335884) (lf 963864887317676076) (lf 963864887317676076)))))) (node (node (node (node (node (lf 155659) (lf 1035922481624170540) (lf 7674512144379207122956) (lf 155659)) (node (lf 1324114369164140578) (lf 8265096193911231774748) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 114912724082885) (lf 1008906379203444790) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224480056518695862450) (lf 1130484879457419272) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 42334217805837) (lf 136348502523962) (lf 7453340371076686266388) (lf 42334217805837)) (node (lf 3288719399) (lf 94566456180780) (lf 3288719399) (lf 3288719399)) (node (lf 186922681532436) (lf 136347495776314) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211529) (lf 137998776467478) (lf 3211529) (lf 3211529))) (node (node (lf 3556941843) (lf 116556688949259) (lf 7453250307880231714852) (lf 3556941843)) (node (lf 34638307581975) (lf 8043600170231632674868) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701855) (lf 1026937269984591944) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522875) (lf 134706147819630) (lf 3522875) (lf 3522875))) (node (node (lf 8117414155484147122316) (lf 8412490002516081475612) (lf 8191264200311683235902) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 8486529193584326639668) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720846502) (lf 8412697198885266473044) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3309935) (lf 7010456377123196321800) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1204363) (lf 981883680853491723) (lf 7010501415318493364236) (lf 1204363)) (node (lf 12416508041) (lf 8412724189696705167388) (lf 12416508041) (lf 12416508041)) (node (lf 7449747535) (lf 126450682822714) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 1130517864806744072) (lf 16712130791) (lf 16712130791))) (node (node (lf 253969) (lf 123151745286155) (lf 7453178242589612261398) (lf 253969)) (node (lf 12819226791) (lf 94565114118188) (lf 12819226791) (lf 12819226791)) (node (lf 14430134423) (lf 1026932871938015296) (lf 14430134423) (lf 14430134423)) (node (lf 3227927) (lf 1130500274499485732) (lf 3227927) (lf 3227927))) (node (node (lf 954862087049461892) (lf 1026940568519524363) (lf 936849888703545382) (lf 954862087049461892)) (node (lf 135801968320663) (lf 954862082686713908) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160269340878) (lf 1026943867054456904) (lf 123160269340878) (lf 123160269340878)) (node (lf 3342663) (lf 1130525565817438282) (lf 3342663) (lf 3342663))) (node (node (lf 532509) (lf 819740897981153308) (lf 532509) (lf 532509)) (node (lf 8412670172895966150788) (lf 1008906378532044854) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876621) (lf 8412697199984778100822) (lf 876621) (lf 876621)) (node (lf 3219847) (lf 8781397851398063046664) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 100059853537291) (lf 101164465848332) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 810742494819418156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553310987325458780586000) (lf 1026932871938015290) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105595) (lf 137998105378828) (lf 2105595) (lf 2105595))) (node (node (lf 927837190414745734) (lf 116553870278667) (lf 7674701301061115166742) (lf 927837190414745734)) (node (lf 11879686289) (lf 954857686116761644) (lf 11879686289) (lf 11879686289)) (node (lf 52232909840411) (lf 117654858416192) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 1130517866820010022) (lf 3162407) (lf 3162407))) (node (node (lf 172041) (lf 123152416636939) (lf 7231979454286396899370) (lf 172041)) (node (lf 1414162721943142426) (lf 98963160629300) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504023779) (lf 8412670172889455689804) (lf 15504023779) (lf 15504023779)) (node (lf 3424597) (lf 7010393326728413020168) (lf 3424597) (lf 3424597))) (node (node (lf 12013838499) (lf 1026906483658801180) (lf 12013838499) (lf 12013838499)) (node (lf 7047028745) (lf 918834384642572342) (lf 7047028745) (lf 7047028745)) (node (lf 16040911055) (lf 8486511200076538052698) (lf 16040911055) (lf 16040911055)) (node (lf 85771235622940) (lf 999900281473581064) (lf 85771235622940) (lf 85771235622940)))) (node (node (node (lf 1188989885118226436) (lf 9060286522) (lf 7010456383720266088468) (lf 1188989885118226436)) (node (lf 97318390292645) (lf 7527091331768779194412) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151171) (lf 1026940568519524410) (lf 5839151171) (lf 5839151171)) (node (lf 17249018081) (lf 1130517865612050452) (lf 17249018081) (lf 17249018081))) (node (node (lf 14026940553) (lf 981896878281670732) (lf 7010510430214329516058) (lf 14026940553)) (node (lf 169328347856932) (lf 1008900882987483180) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101305051) (lf 1117018059967332416) (lf 15101305051) (lf 15101305051)) (node (lf 3326257) (lf 1130507971886301232) (lf 3326257) (lf 3326257))) (node (node (lf 1286173) (lf 126452897923174) (lf 104465953521726) (lf 1286173)) (node (lf 1564846) (lf 9150539922645040398388) (lf 1564846) (lf 1564846)) (node (lf 1099004218327990436) (lf 1008918473831350348) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408225) (lf 6051207670890045292552) (lf 3408225) (lf 3408225))) (node (node (lf 125905692565667) (lf 963856087936204828) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 8265096208204882935862) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 1026943868799320160) (lf 811059) (lf 811059)) (node (lf 85770362912779) (lf 909801898499457032) (lf 85770362912779) (lf 85770362912779))))) (node (node (node (node (lf 548883) (lf 94566456066059) (lf 6272568601973985820684) (lf 548883)) (node (lf 15503515811) (lf 9150539909450900865052) (lf 15503515811) (lf 15503515811)) (node (lf 121510062301381) (lf 1026920779055136822) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007221) (lf 1130493675550572552) (lf 2007221) (lf 2007221))) (node (node (lf 81000834017453136398098442) (lf 8456192011) (lf 7453367392674450538516) (lf 81000834017453136398098442)) (node (lf 4228243499) (lf 963864884029161516) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 116553870278720) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 1130496975293464602) (lf 3195149) (lf 3195149))) (node (node (lf 5704687637) (lf 1008923970718318603) (lf 909828290805055524) (lf 5704687637)) (node (lf 11437512784544503578646) (lf 819754095341912116) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364418591) (lf 116556688949320) (lf 69825364418591) (lf 69825364418591)) (node (lf 3350935) (lf 1130514569895690302) (lf 3350935) (lf 3350935))) (node (node (lf 516127) (lf 810733699129049116) (lf 999903577860980798) (lf 516127)) (node (lf 97926681115941660810297348) (lf 1035926877456089140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738633) (lf 1008922871877861460) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391859) (lf 8191047997842755108872) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597587) (lf 1026919680415924276) (lf 7453232280287582666764) (lf 1597587)) (node (lf 12416589961) (lf 1008892086894460956) (lf 12416589961) (lf 12416589961)) (node (lf 778319) (lf 112155286896698) (lf 778319) (lf 778319)) (node (lf 16577781943) (lf 1130534357481406472) (lf 16577781943) (lf 16577781943))) (node (node (lf 647179) (lf 126450682822667) (lf 7453232285785140805654) (lf 647179)) (node (lf 1450033) (lf 7896125292435443646508) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951382) (lf 112158642372672) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162395) (lf 1130525563267301412) (lf 3162395) (lf 3162395))) (node (node (lf 3691175955) (lf 119853881704459) (lf 7231979452087373643814) (lf 3691175955)) (node (lf 9076626847213796245654) (lf 1026919677798383668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556818512) (lf 123153758814280) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244363) (lf 134704133898320) (lf 3244363) (lf 3244363))) (node (node (lf 532497) (lf 8043600157037493141532) (lf 532497) (lf 532497)) (node (lf 6912925769) (lf 1116992771199549494) (lf 6912925769) (lf 6912925769)) (node (lf 630829) (lf 8486511197877514797142) (lf 630829) (lf 630829)) (node (lf 3408255) (lf 7674611221371986198536) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074084997) (lf 963870384875814966) (lf 8191264172823892541452) (lf 11074084997)) (node (lf 783720904639398026) (lf 7822230229749414133804) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085573325) (lf 112158642372666) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105565) (lf 1103472078591655956) (lf 2105565) (lf 2105565))) (node (node (lf 3288473613) (lf 123154362794056) (lf 8191237156723686408214) (lf 3288473613)) (node (lf 3959857203) (lf 8486466138791496826924) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224209946) (lf 1026940568519524416) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309863) (lf 1103512761730449446) (lf 3309863) (lf 3309863))) (node (node (lf 50031738724379) (lf 123153758814219) (lf 882798992432857130) (lf 50031738724379)) (node (lf 103915929829532) (lf 7896125296833490157620) (lf 103915929829532) (lf 103915929829532)) (node (lf 15504007331) (lf 954875279644983372) (lf 15504007331) (lf 15504007331)) (node (lf 3424599) (lf 630578721601978376) (lf 3424599) (lf 3424599))) (node (node (lf 15235080355) (lf 85766739329052) (lf 15235080355) (lf 15235080355)) (node (lf 12101532530700077006856) (lf 1026920777310076982) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 17248936113) (lf 1026940568922259546) (lf 17248936113) (lf 17248936113)) (node (lf 954848892238331932) (lf 7453340364479616499720) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 106507) (lf 117653516009483) (lf 828753600833699860) (lf 106507)) (node (lf 95119232770189) (lf 8412535047308448284716) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 119855223881786) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 1130534358286712852) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 112159515033676) (lf 7453277323980437848090) (lf 1812127763)) (node (lf 101716973740181) (lf 1026915281496997932) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101305045) (lf 126452293746752) (lf 15101305045) (lf 15101305045)) (node (lf 3506485) (lf 1130525564072607792) (lf 3506485) (lf 3506485))) (node (node (lf 1946329101) (lf 136348770959466) (lf 107764488405060) (lf 1946329101)) (node (lf 175926223028272) (lf 8486466143189543338036) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616103) (lf 1026932872340865100) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391845) (lf 828744803935240200) (lf 3391845) (lf 3391845))) (node (node (lf 15369347237) (lf 1035913683047874588) (lf 15369347237) (lf 15369347237)) (node (lf 927853687049044106) (lf 954863185017077814) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007251) (lf 123153758896224) (lf 2007251) (lf 2007251)) (node (lf 94561892663307) (lf 999873891047030792) (lf 94561892663307) (lf 94561892663307))))) (node (node (node (node (lf 1138821) (lf 98965375156276) (lf 828747003226963980) (lf 1138821)) (node (lf 127005875298467) (lf 8486466129995403804700) (lf 127005875298467) (lf 127005875298467)) (node (lf 936861435992506508) (lf 1116992771602710582) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147479) (lf 1130500272620437512) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293049477) (lf 9328721984) (lf 8191264177221939052564) (lf 95118293049477)) (node (lf 7449600047) (lf 94566456229932) (lf 7449600047) (lf 7449600047)) (node (lf 9003002017000365523092) (lf 125351037042752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326221) (lf 1130511268944838682) (lf 3326221) (lf 3326221))) (node (node (lf 117110136283283) (lf 1035945568885194763) (lf 7010528451209908797478) (lf 117110136283283)) (node (lf 101717107957911) (lf 981883680853540916) (lf 101717107957911) (lf 101717107957911)) (node (lf 105785658223678075989245982) (lf 1035945568885194824) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522881) (lf 138001460822078) (lf 3522881) (lf 3522881))) (node (node (lf 6375596059) (lf 7896017197248293535772) (lf 8191291225207982391364) (lf 6375596059)) (node (lf 125908377247941) (lf 98964503085108) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621361843598295112) (lf 1026937270387376212) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3375481) (lf 8191093033839028895752) (lf 3375481) (lf 3375481)))) (node (node (node (lf 872488965) (lf 98965375500340) (lf 8191120057635816423436) (lf 872488965)) (node (lf 101166211170440) (lf 1026906485403975708) (lf 101166211170440) (lf 101166211170440)) (node (lf 14966989007) (lf 123151745351738) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161192) (lf 1130488178260787212) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1187975) (lf 136348502523968) (lf 792716004769005590) (lf 1187975)) (node (lf 1369121227842879504) (lf 8486421102795223040044) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16711950549) (lf 1026937269984591936) (lf 16711950549) (lf 16711950549)) (node (lf 3293467) (lf 1130500274633703462) (lf 3293467) (lf 3293467))) (node (node (lf 118209782145171) (lf 119855223881739) (lf 8191264187117543702566) (lf 118209782145171)) (node (lf 136901614297269) (lf 98964502741044) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305041) (lf 125352782102600) (lf 15101305041) (lf 15101305041)) (node (lf 3391821) (lf 138003608305758) (lf 3391821) (lf 3391821))) (node (node (lf 10625756967207314882576) (lf 819740901202378780) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 1468229559387750466) (lf 954863182198341686) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 69826438324303) (lf 1026938369899003990) (lf 69826438324303) (lf 69826438324303)) (node (lf 126452897726475) (lf 7010555456314998652936) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 13221601413) (lf 1035927979182309430) (lf 6124994653782087483412) (lf 13221601413)) (node (lf 1417261) (lf 8412526040109193527340) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 116555346772026) (lf 123709085556881) (lf 123709085556881)) (node (lf 1810621) (lf 1130496974890811412) (lf 1810621) (lf 1810621))) (node (node (lf 5435957257) (lf 126452897726536) (lf 909809595080851478) (lf 5435957257)) (node (lf 3959840787) (lf 8412697176895033917484) (lf 3959840787) (lf 3959840787)) (node (lf 122610245066907) (lf 119855223881792) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 1130507971483648042) (lf 3244331) (lf 3244331))) (node (node (lf 85232590831888008332066826) (lf 1117018059967332363) (lf 936849889374634032) (lf 85232590831888008332066826)) (node (lf 69823350956087) (lf 918833287144243252) (lf 69823350956087) (lf 69823350956087)) (node (lf 7047258181) (lf 963882477557563468) (lf 7047258181) (lf 7047258181)) (node (lf 3440987) (lf 828743704423596040) (lf 3440987) (lf 3440987))) (node (node (lf 1351717) (lf 1008892084880932892) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 100064014434358) (lf 58829979623499) (lf 58829979623499)) (node (lf 17181819056) (lf 9150621008329054142554) (lf 17181819056) (lf 17181819056)) (node (lf 1026906483658555403) (lf 8781505937789120135176) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 1155211) (lf 119856096297018) (lf 7453250299084138692628) (lf 1155211)) (node (lf 103915460010125) (lf 94562295431212) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 1117015860944044090) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 1130496975025029142) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 963886874261880843) (lf 8191210137324945391642) (lf 14161191059)) (node (lf 101716973625493) (lf 94566456573996) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832803997) (lf 954875276826345544) (lf 14832803997) (lf 14832803997)) (node (lf 3424567) (lf 134703329247300) (lf 3424567) (lf 3424567))) (node (node (lf 103914386186381) (lf 136348771008632) (lf 111063023288394) (lf 103914386186381)) (node (lf 614467) (lf 8486484157588052852788) (lf 614467) (lf 614467)) (node (lf 108203214782563847118798886) (lf 9150621000632472748108) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3228009) (lf 7674521149379438624776) (lf 3228009) (lf 3228009))) (node (node (lf 125906229502117) (lf 7822338307344378200092) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 963870382929657910) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 1117018059967381604) (lf 2023635) (lf 2023635)) (node (lf 94567060275244) (lf 6051198665889813790732) (lf 94567060275244) (lf 94567060275244))))) (node (node (node (node (lf 1138823) (lf 954862082686615563) (lf 8191048000041778364428) (lf 1138823)) (node (lf 12416508069) (lf 8412697168098940895260) (lf 12416508069) (lf 12416508069)) (node (lf 1695823) (lf 117653516058682) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 1103489669972656136) (lf 8523800631) (lf 8523800631))) (node (node (lf 7526974222789667537028) (lf 117653516058635) (lf 999880488116797460) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 981879282807144492) (lf 16040468655) (lf 16040468655)) (node (lf 7986733143) (lf 8456306752) (lf 7986733143) (lf 7986733143)) (node (lf 3260687) (lf 137999044902938) (lf 3260687) (lf 3260687))) (node (node (lf 117110136283269) (lf 117656804900950) (lf 7453277330577507614758) (lf 117110136283269)) (node (lf 135802102669463) (lf 98963160514612) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245099727) (lf 1008926169741606984) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211591) (lf 134703328591940) (lf 3211591) (lf 3211591))) (node (node (lf 253981) (lf 8486313007608072929308) (lf 8781650089261079969866) (lf 253981)) (node (lf 1026937276964839618) (lf 918834384642457654) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7181262891) (lf 1035944470984310868) (lf 7181262891) (lf 7181262891)) (node (lf 3473785) (lf 7010510420318724866056) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409392645) (lf 98964502642699) (lf 7453277316283856453644) (lf 1409392645)) (node (lf 32438747504683) (lf 1116978477548781596) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040845519) (lf 8456306746) (lf 16040845519) (lf 16040845519)) (node (lf 16712130745) (lf 1130507969470382092) (lf 16712130745) (lf 16712130745))) (node (node (lf 1695883) (lf 9329164352) (lf 936849887629803542) (lf 1695883)) (node (lf 11879702701) (lf 8043735273822407524396) (lf 11879702701) (lf 11879702701)) (node (lf 16644833494) (lf 116556688949312) (lf 16644833494) (lf 16644833494)) (node (lf 3277089) (lf 1130511269750145062) (lf 3277089) (lf 3277089))) (node (node (lf 117659959222406) (lf 1026943869671735392) (lf 7453277332776530870314) (lf 117659959222406)) (node (lf 34638576050203) (lf 981883680853655604) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 136347495776328) (lf 6913040483) (lf 6913040483)) (node (lf 3260753) (lf 5460866824533992112136) (lf 3260753) (lf 3260753))) (node (node (lf 2886000675) (lf 918820090991296540) (lf 2886000675) (lf 2886000675)) (node (lf 7047028805) (lf 1026920777310011446) (lf 7047028805) (lf 7047028805)) (node (lf 13503516619794991923246) (lf 9150621006130030886998) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 810733704162213916) (lf 855785093397463048) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1122439) (lf 100064014286859) (lf 7453160227091591118868) (lf 1122439)) (node (lf 24741897609229) (lf 810742499382820908) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1026938369496236090) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640382) (lf 138001058529300) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 9731940489) (lf 136348502523976) (lf 999881587628425238) (lf 9731940489)) (node (lf 12282388643) (lf 981879285223211052) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029675162) (lf 1117015860944044096) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211569) (lf 1130517867088445482) (lf 3211569) (lf 3211569))) (node (node (lf 85772310036618) (lf 126453166194790) (lf 882802290967740464) (lf 85772310036618)) (node (lf 96114251527134608588390430) (lf 8265096207105371308084) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13134550210374361710628) (lf 8412697194487219961932) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3211615) (lf 8191020976244990836744) (lf 3211615) (lf 3211615))) (node (node (lf 10773132750418740527108) (lf 1116978477548437532) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99739700883462732043010058) (lf 8412634131997808754742) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 1117012562812010586) (lf 974947) (lf 974947)) (node (lf 85769020735499) (lf 882780300735184904) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 1155085) (lf 126450682773515) (lf 882806691967041556) (lf 1155085)) (node (lf 846771849111306380) (lf 1008900880973905964) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 186922681647172) (lf 125352782102586) (lf 186922681647172) (lf 186922681647172)) (node (lf 3514795) (lf 1103489670912180246) (lf 3514795) (lf 3514795))) (node (node (lf 12013756563) (lf 1035944471588290644) (lf 828753601907441700) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 819754093060210740) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690034775) (lf 112157300195400) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391803) (lf 138002669437008) (lf 3391803) (lf 3391803))) (node (node (lf 846763051944411276) (lf 774704902646890524) (lf 7674728344649111994430) (lf 846763051944411276)) (node (lf 14161633475) (lf 8486511179185817124916) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 1117004866230616140) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457387) (lf 6125012661583527231496) (lf 3457387) (lf 3457387))) (node (node (lf 56628540137507) (lf 918820093004709916) (lf 56628540137507) (lf 56628540137507)) (node (lf 5167996941) (lf 8486484158687564480566) (lf 5167996941) (lf 5167996941)) (node (lf 2056371) (lf 1117019159881777254) (lf 2056371) (lf 2056371)) (node (lf 981879286095626284) (lf 828743704692031500) (lf 981879286095626284) (lf 981879286095626284)))))))
set_option maxRecDepth 524288 in
private def p36809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4be6059929b24d14bde3ca86ca8d131e5434452f58b423b0a94ec0b3253a04d2979c6990cdb19b436e82baa5e30b9c0e78342a5df1eb437e52a3a47e18e2347d2a30d1d4bb612492eb8daa4a8e95182b6a5d30b3c920d2410c714b9e06c92aaa5cb15d476152e38f4e1a3a970c5751d194b7e2b68ecca5bb038c96dc05501394b6612492d78d924b563d386d4a5374a6c36552d3a4ea176a968c18b02d602cc04592cf8d321e9434652cd80ae0282965c0cf04c60ada964c07700960272963c06100d64a5e3258649009601340c35275886a49d233dc727016619ec35146778d8e1b3c33686770d0a1c9494b46738ce64b1634e80b2a58702cc34c869d0cda19cc3428721252f4a5c03352c181660ed434e92bf8f2a1c8295ec26f04a14aee36787630e494ae621d8528a56f06e412a52b5a4da3c02959c1bf040949d603b864524e94ac61bb84a107754abe0168254a4c701e493152ad8c8e176a955c0b30d3219b436e82b6a55303ac07792571d1d4a9e04482b5254b1a3c951c7a70dbd4a8603e8435018d4a7e3ca86a6a53b1a9c94dc7950d391b9633b86e4a533064c0cb8e84a52f00141da52958b423a02949c07100e63a3a948c4a102694a3e3c286b4a51b191c2eb526583960952784c31906c9158e2b1927b1de5158e78485630c960abc13c91b985460d9a33ec67d0d8d3c268dc8f091c5d46e61b380c1237205149324f09845a3c22945c7a50d8d4a263d386b0a50f02e41b35285838a09528eac3f70c8a10342058f231e66108c1b983bd25023ce421d85250a5214ac24c91d4a5071e9438e52818846065c05986990d3a19b433987390e42111c27f83b2a4ff1ac493ec7a70d3549ee14e83668ac7158c784526f8d6a1e1439852678c8a497e03c8160a4b3497c0b580771c91158e1b3856306c946e60a381451cde3a2456bc0f10271158e9388ee50ac60a7477982591d660c6c744822d028a38ba354c6a90f0a1b3233ec7a50d09158e1b28ad70c8a158c56f8367054e0d9493392711dca17fc2f983511d120cbc92c83390c3a2b7432f91b3235d158e1b28ad724e23b949378367054e0d9457b8a8724ce158c33e85ff0be63a24197925906720cd42328af914be185c8d782cf23721e5c3d6878ca4e301ec9385279809601aa93ac40b07e149be93792670c8a3a2493a8f3906ce031415185291dca126492cd27901d603bc92c51e780fa479a93cc36506ce0c1414182a7026a3b4435581bf040649de33b86cea4eb142427e85630cfa17f42f984af0b4a2b42939c6cf016619dc35052638c8a498a938c2a304a149be784926d86360d92933d26706cd49ae03c9262a4d306fc10152678c8a02f41b292671d42059407c818d1d11499e0c9926595ae3a222b1c56306c9498e07c8164a4c30ad405986dd0f4a1a6292fc16702d205ac7378e4900a6027292ec0c106d5496e05c836a8ac7158c32385f30bda0ce43214a9f892a049a341d1b30c6d158e32386450bf617b41a885650ac6497492d85d50886471c54f8aab154e3cac30983d70cbe2a643d584550d062a843b285010a5d49762fd85ed0aca2aa492dcf3d0c8e175c11583c71c5d496675092578c8a492603c8164a36f184c8db467d86a22bbc33e8aed0c26197c3d586830f2e492256bc31b1e1119f6914864515ae2bbc1a892570cc61eac3d886830cfa1d0c3a784b5096e2b34561861d08ca128c0a08480a4af191456b8aef0a1212d4566525585560d9a37dc5d70bba10e42e546818d021bea90dc2e9039f486c37e41cd839a073c3035253890249463a4863b0cff19fc3d0524fa4724882926c613248648e691c87aaa4970d0c2f484cca4934894577409381261072923c6150b1a18da922c749059e19fc37782e8a487184c330520da41a1bf2920c2e9247f1e64375c7a90dd548f63cc863aa463183c918523b8f3619f438a836ea4731a0c3cb863aa46f19b439c8448a46b11842405229a4522b82919c4430bb548c616c82fca45f0314293522d820a0ba2915c6090cca190a914c1b31525489e2f482e8a44b184c31d5223838e00ca388c6830e21488630f86608de71eb4379521f8a5e1d143d48766a43b1eac90dc7ad0dd1486616682e8a42f13ac32c521582660c3a909c6b90e8f1e743a346ad8cfe1ab2908c7590eda1c12907c7430ea71eb43a9520d8f5a1e5a905c67d0dee0c3a3a6c7ad0e991bb63ce86eca41300b40178550a40f1894902c1330945480e150824ea40313d41cb8414a3ff14bc3cd879d0ed147f63058562a3f7187c1ab830ca3f3118423f51f7803200bc1d051f585e203d409051f3856e47c636391ef8f4a1b728f6c72323d71e1435451e9817e030c01941c7838e072430351e788760fd28f2c6290a45478e17b8120a3c317542ee829f23bf10fc06351dd89e210628edc05f00d51d763d2875ca3b303c409151d789e210728eac3b3088e474e38e91d18f4a1ce28e7ce25098e38a28e6c60f03e615a28e3c07d06f2471a8e5c05f2393039c03551c7880e10d41f651c583f207a401951c389f20d3432c51c189f219628dfc2a504a11dbe3d4876ea37b13c432c51bb87ae13428dcc5410bd546de31c91b58cbe46ce3cb91b18f5a1eaa8d7c6170c7546b630c863aa35711b42378032a3230b441a98340a26746442ba9132a353072c150821aa34f13fc8d2c4650995) (ReplayFast.packedGroup 6 0x3cc0c4534d86aa0dba9a5c29904a94d263d793478f521bfa9a2c7850db14d0e92b80f324c605140a38e4aa6831d043878696a67f1b6c3b18694a67b01dc070827325b54cee0e582a104a94ce699c8b650216268299cc109021e283233ac7630ce94cde742865b1d114cd600c804b0312058a998c46324a519fe33f8748a4cb184c31c51ef8f5e1d563d487548f371e743cd4ea78d4202ca3a2ce9524c639f237dc7a90e8917b60a082e8847f0b3c1744161847e17b498d8ea724c61bec73e818d1dce4cc432586490c8a05940b0802d004200bc079818924ca3b5c8f793351e324cdc20f842d07ea3c3a99bc28500e64b9a99ace7d0c9217cc32385fd265210e421f8f111e2614ec257852d094236c2994c647018e038c2ee51ef9dce3b5c142807301b24cc432280c507ea3c3c8f782a91d7a06fc97651ef9dce3b5c142807301b247bc78c5265a4c639f40c680d90c8a19b412a809b018a0a0c15283f11e323c3c03a91ef885a4aaa37dd2630df64ccc998864b0bfe17cc199832d0422499410f827912e51bee998864b0bfe17cc4b9871106660cb410892650df53a9e98d8e95265247bc388c7111d4e32228f7d31b1d2a4ca499946d38da647bc15a5329a65217b4748931b1d2a0a2411f830504223a3499a82a51d42063c1b680d9116610c493053359d1e4a4c0df92d9a5b249a2994d31b0bda08fc9948e952662499499a897392e62a1299ac64b04f2087c74953338e2230a2998c64b00f601dc13e8808a65749a410192b71d1d4ca698d8e8d0bda3a4474a8289047e063c1b680d9185222cc67982b524c20d64370841f0f2a1b2c104930f0b763a82993c71117591bee10f82788bdb08fc98d82c50bda3a5437d897395ee0d5454a45ed8df617fc2f9926312e6088c19985ed0e234ccc60a8355178517b62fd85ed12e608a42b292630bfe17cc11183331d563c5c99387110ab23032388c6fb055e0b443888342a64f0b1454a471186de1bf638886fc92e7498c2ff85f3065a1bec4b98bc319e60d6477a49738bfe17cc19686fb1dea0d541a98c148df70b14542423fa6361bec11f8c890bda17ec4b98e951d2608a4745856518f6076c58f833518523a9e1ab8bac92e732242ff85f324c64ca49318c890bfe17cc1118333175a30a41ab89728df708fc64485ed0bfe17ec2f9931b264e498c99586fb1dce30a41ab8bad06660cd410f8b1f1d4e15940ed8c7a8df71bec614531fa47e0b9a37dd32b24c632242ff85f30c8e4c7c1ab8bad0666085410886faa63f095c33692631cfa3b5c12c825b1d5638fc116931d263e3872995d263191217fc2f99329865a30a45d683571de94c9e7498e91047e4c6c74a88851912095c3229329017203149938e8b04b2098c7478e3704a60a9400d8ea10142196c74e85250c8e11542ed5327847e4c6c748888504ae087c1168e0d01aa4c9c7468e951d220a244418c8926563a3a994c289047e220c4428c8904ae0944747825926523a2c706821f01aa3a34995c1bf049a1b5c36a87950f4e1b2c36f926906ae0aea992c61d0a06198211fd31b047e3a5412b866d264a3b5a587c2cf05cd25ce182897304ae19b476b8ef52656096412f8ee71c7e08bc5878e1ca65b3c3c2168f188cdb01e4336532b9dea01e412b8eab045a08a470e8ee7161e38fc12d8ed7264f07141294b0fa4c639f498e931e92e74c641b5423fa66608fa336c25306eb00b492b423f847e0d4458786fd0f5a1ba42ff85f30cda25cc1aa932706ea498c998437584ae3a3c1ba807b265925ce11f835104ae25cc99592631d1e0dd4996c1b904a54c9e2f685fb17860cd459982e703ae159499c466d847e0d442ff85f305aa19b2587c5ff0be64c9c1a8823f068e0b54168866d859e0dd4931932b06aa19b499a926300f2192c2f686450bfe17cc1968b0f05fa03cc0b2466d8c9617b42ff8b3317860cd417d437584ae19143238e8f00f6094c128801b006207140e580b9018a0a0c14c82a507ea3a2c7468e911d423a64131820300ea10b471b86cf01421d8c1fb873307c20dd474b84110bb508fe11f932d26664cdc1aa933b1d264ca410f82291c1a3a3474880d524d219b4363533b9d163a4c2f685fb0aca2f0c99cc3351666076c67253378bda17ec60a93391d164cec19a9336a677192c2f685ff0bf60bec99b53399d2608a4748836d19e54cde5cb81db0aca37e2996d32d26670d641a98cf2a65b498c1a885ff0be64cac1aa932d26664cd610f833317854cce93185ff0be64cc61968bc2a65f1bc438c87a30c754cb62f685fb0aca16b4672532b8bda17fc2fd85f3182a0cb4199821f0aca16b46fc5327868a4c96992931b264d4ca6117822d1d22096474553279d2a38749318e7d264e38fc98e81411cc14c9e12f825b1d5608ac77353258c8a4c6c991ce9500f2498c73e932182ca03cc98fc1431cc14c7603c864501e605cc0b1531b86ce4c661559317853a4a3298ac2d106b20d0a3d5c7ad0f56490a989ce8f0b423a628e7d1cf1c194c4656e850915a54c3e2fd85f3261b160c2e5530b8872031a984c43f0a494aa677092a92523066c948530786ee004a982c42f25554c0e18d836aa593037c9644e4d9c9a38cc0b48e369c9b05bc0b58e4c9ca339440a08e72a603018418d8138a5e30b3c97852ff84924bf6059927d0da94bee0df85750415)) (q (ReplayFast.packedGroup 6 0x131c0cb815300e21914983932907e20fd41fb837106f24fbc7768f1b01aa10bc9de540387824f4a9fac3c125854ca67928eeb1d86035c21281bf01661a6434d87a50f4e1b7436a82b70b520932983d28101824c1a940c4c725024ca421c93f527f71914a0753298c9219149fd940300fa4ca2a0acc3f0a0230daa01d28128054ff632385dca7f74a049fd84c7032e01c420f843d1e1e4ff4792836b27b2035c18280ef09424a74142927b1dd54fee26393f527ee0d9c76b5281898e054c3229281088610e42e585d10ad64ee49fd87f1281f01f4a05c3f5004a4ffa3f8c4390ba24ee4a0987f1018e018c98747f19dd6192c3f853fb832e01c49f093df1dc610bc0658289275d4ee603d82550046502a940c6490c8a4a0403e843d26534fec1f85281a5020a3c99484c7032e054c03893d91e4a03bc06b842501661a6434d869d0f4a1e9c3ca86850e721ac436a872102aa503c79280d7017e02ec1e293a52772091a940c4c7032e01c43229281260e01f421e802507e94ca626381530c96018499484390ba2502c9ff8edd1dd6504c06387f180ee390413e825b0fe1504e7758edd0c96038ca08ce4104fa4e8e12d93a2a7ff191403e93ff07e1502e325807b04a2095406381c527f14ca603081530c921914983828f281601f421e83f107ea031c1bc93290839502e263819700e23c9406b842501661a6434e87a50f2a1ce4390940b281f172c2b5940d884a035c1e2844d09fe0ee2a05c071098e3c9406b8197084a02cc34e87950e421a6c3d386d50d621a643d287390d0a018405f80bb078a4e9412393b902aa03ac007940987664fb624c813aa773059c324825727720274051805708294ee679284250c9210647208087189e14042235307832e4fb2940cf25084a4faa0a9c15102a64a049dc80c105564c1c78953b9a77250161b38f12a7730cfc9838ee10046007c12a5281829e054403893b92502110ca028283053e0aac15293a71dae10bc77380cb006e096c9678088a80b4a0421c8645280a01f41f883f508b2501e01280c6a80b4ee4a01c4c727eb0d9c7875281a77201c4324864527ea01f421e83f107ea0fdc1b88379083a01fca01828305564a049d35403a7ea01f4322843d07e219249fdc3f506f2107401280c72653038499453f5a772131c92a8f0ea773131c322833f27ea008c00f80250182030c12a93b8a60f01c4325833f1dc201ec99d82a504a24fdc12a8ec91e4e06e40e282931d5e00ec9838f2d08724fea983c0d7084202cc34d87a70cde4c1aa00c3250b054ff678782ab27f94ffe22c80c6a7fb4c0c77d53fb818e17449fcc0e305014fde03d82a504aa00c4322843d07e94fd619f815127db10bc26380710c8a4fb4221843927e23b749f0807d07e2034c01b83f725a24fce14493dea7e310e42fd85f300f64cec152930ca7db10bc26380710c9219149f5807d087a0fc41fa83f700620dc41bc841d00fe4fb49f793e1054a09529f7c0712503035c1e29280a7db0a0c14480c704aa038476953eb9dba3c94069807b26760a9412a83c51d8607141498ead27a302cc01d93d0a7d33ce42508e88a7cf17f42f984af0c8a3b5c73b8ee11dca128432d8daaa7cb391493a8f2ca7c7392493a8f32a74f3c4c7888e3f098e4e9a9f0cee11c763b7c26392751db94f7e76985d11dbd4f7619f815a8d471a8c05953db867e4ec62d083dd27614f6674284c71d014f5e3ca8670a6db4e1476b82911e314cde949864526da31bc0ad80ef266d4db69b6833f1cee3b8432d84a10a2d4f5632385d4a7a702cc9e8c6990f4a1a1403353cf892a13029e6c3f707e14f2e0b48e56a7930fdc22353c7878e088c78253c5806a019a9e1c16126263a829e0c5a107c54efe322865b098e28929c2c28f27094ef605986990f4a1a149ddc03d0782019a9dcc3f51db9474629691d0a76f3c2478053b58d121cf29d9c16b13794ec612585af07c10f76147833f001e00440ad83dd04994ebe1e392c2a75b128494e53ab886210a479553a98d3202ca9d3d2751e1d4e960018066a7470db419f8a76a7434e1c1448ed6a73f02cc95586990f4a1b749c08ed704b23aaa9ced2931d1e4e6e0df9272a5e702cc1b692f2a7330f142265397867e31929cad395052a0a5c75e53959da20a4c78c537f8aea4dfa9c9c65b067e166c6445273a4e608123c7c7a90f1e17aa9bdc64526f60d4c1ab8c6ea72319145dd8cd706b230828f1c05923c54e3e19f835ca71b14cc788538b893214ac29153899dca099c759490f8c9217cc32385fd00e601bc03a8e3b1dba49d425084af0a763b7c296890ea70f0a3c1428ee6a70b0a5c772538381aa4e061b682baa6ff0f041da537d8a5a113294dd29b04114dee3228c0106aa2e929bcc7850e154dde14e836aa4fb004c059927d0cdd4dd63b186daa50b01ec942537381e24dba9b8c29f0b954db69b68ea084cf0714133536f80c212ac09d536d867e3b929b3c19500e24d9a9b5c1c504f94da614c8eb4a60303c498047278e1e1c9a135c07704d609429b3c35d02aa1c343b186b6a59f4b3c05953658f4e4d8e34d80b2a4ff0cfc059927f02a94746059844d23a21a629b0c29f0ba94d7e769833f1dcd4d7603d933a84cf01ec1338252a6b71a243485359867e091a9abc46509fe13329aac073048d4d4e2e393518bf617cc2be534fa4ae) (q (ReplayFast.packedGroup 6 0x50541dc837109fe4f241f946a1a79a507a339c64723a61752156c6731e42054c35082ad0d4e035406580d7274e0a7496646a782a63c8433986a1055a01f432280c507ea0de41b88283085e065c03880b30d3a1e54390931702a6158c75e937f1e190ab611e835105820ab2350cf21111a1a8406a80cb01ae4e9c93d92cc8d43054c9468153085e01c40cb8673111a158c14880b30d3a1e5436587210d321e9439c8f2123a63cf435386a0a6a715d493d8ebc8d4301c40cb829101661a841b38ebc8d431a843b1878705224d4a9f7c30506d5474e03e864523a53cf61488ec71e2206fc2ba836b060a082a446c1531e4219cc0cb8071067e3cf432392a9111a176a954c43527f5223632d8645111a01f432492a907e20fd406393fb27c30de4070841ca553191c21a85d49e7b3cf406580d727c53cf676881bf051e17cc32285fb0b0e01f421780b30d321a6c34e87a50f4e1e5434287390daa1c841238f3d1de64eec12d83791c9210341f94f3d8c8a01f42178f3d0d4e3ccc8e9c43501d2501c1fa46a7878a1a9a79ecc850e1715c479e46a780fa191428485010766111c1b883f707e519ce0a9870b0ce64d74a028ed68ce7054c38585631e4201f4217819700e2191433986a7018a0a0c151829907ea3af477383790aea03549fa8f0c8d4f19cc0a9870b0ac63c84a1086a71e330d9c9ca46a78c8a01f412a803107e60fdc1fa843504a2095c217819700e2191c05986990f4a1a34a0e45638ac63c62339c70b1e42054c217819700e23b9475a8ed7052a474ca1086730d4d474e0a98ee51d6a0a54790807d0c8a03141f883f507ee0dc41bc93ef28051a9e353836b060a4aa473b93031da91c2e790807d085e065c038864523a6031414183f506f21c2c9ae829b1db23b4c01e83c101aa4f4a385cf2100fa19148e980c507ea00c414180c127c20a64129870b01aa035c966d40f24ea3bb2385c25702a617cc3228f2100fa0fd41bc802f07e210bc0cb80710bfa02cc34c869f0f4a1e14342870b2776196c9569275259a0d84182845518f213fc6318139095d4b3603880b30d321e94346807d0c8a0fc41fb814f011e38e42ba92cca7774eec79153e19e4201f432291d3018a0fd41b883f107ee0a0c0a98ee527de504c06593e0a3a73c840a9942123a64d742178071032e4e1405986a10ec61e1c772865b0b8615b477154238b4e1122a10c07d0192035406580d727c2095401180c7086a3bb41358e42a3a7054c1a893950c8a3c8403e842f032e01c432380b30d321e9434691d32826094412a825700620fd41f9843507ee50762ed826b283a507e01b808ca83b390c71c83c5282f15d496154138cb6054c2178071032e0d449ca80b30d421d8c3c38eb526a715d42e151d380fa01c43228ee504a2095412b8031038a0fcc75983f723aa00ec0468e489e43131c8e9941f098e4d4c76e81531e41502e24c813ea6a7054c2178071032e474c14184c705323bac06a9416a59b02cc35087630f0e170a8e9d1d302a6131c79592cd26a6502c76e833f0cb6224444680c701d2504a9a9c153098e3cac9668edd052210bc0cb8071283a02cc06a8eeb24f63c3c19f865b26a63ca42b68c84a83b054c26392cd1dba502ca0dc6a10ec61e1c7958291085e196c79585c30ada3ca29c9cf2b0bf617cca0e52cd82a6131c795842f032e01c496680d501963bac1358e40a3a7054c263939328363b748e9941fa6323c3aa0ec58725ca3212a0dc42f00e2065c79280d70506505e05986a10ec61e1c79582a305323c3c775865b0b8216a49555393898e3c9406b81531e5610bc0cb8071259a3b749c9940b9e1e501693d928ca7273cac19f865b1e4a1924323853b0a5a31e2966c07b2676095476181b9052a4b9493951d3898e3c869c98f2a82a701c432281531e424b3403e843d07e24fdc1fa83f71dc20dc41bc8f1d007a0f048e98f2d24ea391406593d105060a7c1548eef1d92096c0df824700ce1a2436b53d180fa10f4322940aa3a701c406b842323a60a0c1558f13032a4f4a8e9c42301ae172c2b5844923a65052966cf2100e23c9c9668283053e0aa415582a51dde3b247898ee101aa06fc0ca842924e615c479b52cda59a10e47908f2700e201942e88eef27723cdc77093d1032a4a64789930306d60c9411c53d1850a172c2b5930781aa10a49d752cd9e423c9c0388f2d01ae10849668283053e0aac1528eef1e263b840ca825d25554b367908f2d259a4f447709307032a5012983c5cb0ad63c8479394171e264c1ca0cc42106ee5052a0bc5cb0ad6108406b8071051e02cc34d869d0f4e1e5435886d50e420f74a0ac3c507694f46323807b04a2095401180c7277b0b1c2ee52cd9e423c9c79692cd28094c1e793842101ae01c439087950d3a02cc142927b1ddd4b3679083c5017602fc21080d702a601c40ca92811dc20a3c05986990d361e943d387390daa11241fb83d707f20fec1258f1d1c8a095c9665281a676095476481c505264f447574f21a60e4a0406280bd098e065c0a980710c8a4ef41f8840708aa50541e383c11e41503e06a80cb1c79500e0cb807127c23b640658037085e500a9dec2a9053e0a0c7758ec31e524ca606a842f0ae24eba983d28105560a0c06280bd098e19149838f0f1e220fc41fa83f706e24fba983d28105520a7c14180c5017a) (ReplayFast.packedGroup 6 0x3c8c8ea93e3078206149d953bb8c8a0534156843b0a4a14a424c807d07ea0de41b883f107ee1b0c147819500e202cc34c869d0f4a1e5439c872127754f1603e864507ea0de401283f10536474c06380e123ad4eee75983b3078214cc78d42ad829a4e9415653b188aa17729d2c645083e14942148423276d0ab6361828f00e20654059869d0f2a1c8434d87a70e5a1b54358833f029a191415683dd274a14a4292849927724ec41d953b9878a4ede2998f24a7631b5403880110b3609329d2c6c3051e01c40ca80b30d361e9c35886d50e5a0ab41ee86990f4a1ce4342833f029a10dc79283c5274a508c12653a7800a019a1eec33f051e065403893b0855b1b0c19f8647055a4e9c1ee8f2b05521fc42ee43dd8d860a3c038819501661a743ca87210d361e9c36a86b1029a19141ee93b7018a0aa4294852509320ecc1e29316a74f0ab4361828f00e20654059869d0f2a1b2c9d38ec3256615c479453a78d860a3c038819501661a743ca87210d361e9c36a86b10d321e9439c86dd067e053432283dd274e4aa4292853327023bb2156c6c3051e01c40ca80b30d321e9439c833f029a1914156829b276e3cac21f87f10a4a3c942959398a76f1b0c1478071032a02cc34e87950e421a6c3d386d50d621a643d287390d0a0cfc0a6864507ba4d6c1e28eb307660fdc1eb83fb09324f14442824b0a52095c05d843f01423922156c14d0bf617cc9db8f2b087e0ab29dbc6c3051e01c40ca80b30d3a1e54390869b0f4e1b5435886990f4a1ce419f814d0c8a0f749d392a926b6149414f9316a74f19141e28eb307660f5c24c824d0a5206fc21f8ed0a6b7191495485290a4a12641dd856b0b964c5e2998f32a55310dc21f8f329d6719141e283b32716111a361c195029a01c432286c300fa10ec1f883f507ee00c41bc8eb31db24fdc12982570862108c79193e3277600f49ad808c9db301f4322843b07ea0de40a5864b0c923b64218842307823b9476f927527a238ec0c2829f02d63b4c75fc36d139d3ace322843b0a52126403e83f506f20dc41a88eb326764fdc9ca80b30d321a743d287950d0a1c849dd83b307760f042ba8ebe9d67191421d85250a5601f41fa837906e20fc41fb8ed9262e0f0438e87210f4a1e5439c869d088e02cc76f828327a24e12361c14d25524eac7598297032a053403880b30d321a743d287950e721c84361937fa6ba3b749ae864506ee4c5c21b8edf078a11349c583b2a62f1914294852509320ecc1e292988d873acc0a6931700f60a5c038819501661a743ca86cb0e421b0c76192e5040a08240dc8011060a0c1c12a83bb1d020304a0546c380e202cc34e87950e4219141bb937f0d860314294852509320ecc1e28a9f8a663b1a361c07b0d361e9c33786990f4a1b0c342807104a2095412b801b005a06e40e28ea50076004c0ef806701da0b941e08e55153e3afa9bfc37700f602cc34e87950e4219142ba83bb093214a40628255037249ca98bc29700e20654059869d0f2a1c8476e8eb50c8a0ddc2ba83bb2832126476f84370a513ace0a692a91e564eac772807b26760d449ca819500e202cc34c869d0f4a1e5434287210c8a0ddc75983c51e6610dc95ec5330a493ace03d86450766019c24c8037007614a47248eb3018a4af295ac69d0f2a1b2c772807b26763b441a8939527120a640dd82550406008c0168305060e04e474452a9832a01c4322843f0a4a14ac95a935d259a4aa4771871d0e420f1c3d287950e721a7422693f301654ad67848eb7256a4b3621484231dba4fc47924eb785120a4c75b52b5832a01c4059869d0f2a1c8495452ad8c8e0a949dc85dca553191421f85290932149478e837707760ecc2b583c50b960a9494cc5331dbd3c7676e93f127d53c2621f86a18bf617cc156c29f2619054e183929c829b054c156814d25521a843398f131e124ad494c4f099e723c24148843100e222360df887d8aea49ca339c6a100e2065419f86728d43032c06b93e48ce73ce41488645086201f405986990f4a1a343398eef111a3cb493a84350d423912339cf1d1e7210c414880b30d3a1e5439086cb10fa0a6c339487d9e720a4421885fb0be63b242c381bf0aea082c43e83b9060a0c1c24c813f1d094aa60a982ad1e720534218807d00e23b8499d8ec9052a15d495691b91e26065495452ad855a3b840a680d528420a6477752a9a5863c7632283c1078a3c748e38f2c829b054c1568f390bf617cc793814d01aa032c7778e4524f63c4c1358ee10b420cfc2be8f370ada320279ecec91e7217ec2f98f218b0e0f562ba8c8084d70a64135414d855a3c9c0a683d51e253c269db8ec887ab054ca02414d82a60ab479c842d00e2065414b80b30d361e9c35886d50e5a05349ae93db1dc105360a982ad1e7210b40388195052e02cc34d87a70daa3b240a68ee10b420cfc0df824c829b0ab40a98f39085a01c40ca829701660534777807b052e4aac12b8253038a0994757414d80f61a6c3d3866f0d321e9434682ad00e20a64135825104aa391412b81b9006e507c04483d5029a004a350c25b0d410ab60a98f211e7a0ab2353c3c500fa19143534eff9e223c2477f523381661a643d287390d3a1e54390807d0c8a0f14226844909fe0fdc1d9837107e53cf679e829b25193cf633992a92559223632392328d4f)))) (q (q (ReplayFast.packedGroup 6 0x3c0421e83c51daa3bd40a686451e3a0cfc2818c6e99a3088c1d84ad98c8a31946e58dc904860d6c76b43b1a4f60ec254fd29b016524b61469268876305341d88a9f1e2203a456c841f12592b661d88a9f1e2203a40a68ad91e2610dc4964ad987622a7c78880e9029a065c668892d8ba224a62b18ebd0c8a17ec2f985750b0e24a44968dd518d2031c14c8ed7057e090456c4cd187622a7c7888ebd00e210d421c8f0f272a158c1bb857501661a743ca8721076a0f1c78b4a9f87622a7c20f8cd10d42191420f852508624c5a668ccd1085e10c479c4cd1883e1a8254fce3f076233440ca80710d424e54059869d0f2a1c8454f8645262e1492668c14d0c8a17ec2f98437087e4aa476385870aea31a46ec835519a138fe1d8814d0c8a38fc3508f231d923b1c768865b01d231bc49a8939018e0cfc9b44f23832a01c471f86a1272a3c8c05952b782d64efa791d395029a19142fd85f30b0e3c8c2ba892918d2376419f865b27ca3b82791c69b0f4e1b540a680710c8a4ad419f81bf0d8631aa71fc3b11c7e4e540a686450bf617cc2c38f231d923b4432d92df1bb13c8e0ca807101661a743ca86cb018a02fc0a686451e4615d46348dd9067e0d6432d8ee1256e082a791c19500e202cc0a686451e723ccc95a843528363ace19f859f18d538fe0ca83b100e210f421c8f251d8e0ddc14980b30d3a1e54390871d1e460ed238ec5711e610ec62118eb31d7a0ec43228e3f0a52149435084990a560f1438e92809c7f0534038843f0876158c787857506ee506471f93f38e3e4fae3d3872c9d67108c1d88eb30d424e54322852909321a84038819501661a743ca872125014e9e03e83f0a5030f149404eb3832a0ec40a68071087e10ec9ca80b30d321a6c34e87a50f4e1e5439c872d0e424fac7618ed106ee4e9c75953eb878a17cc21f85fb0b0e030c038819501661a743ca87210d361e9c358814d0c8a4fac19f815b18d203ac00780ef0aea0ecc9f68e88a7d701c40ca80b3282e4ad29f2c299278d4f5619f8c34a797038406353c981661a643d2868500ce000c93953c780f609449dbc2c7018d38fe9e083df1dae0fec1358e3e9abb110c9ea43b1829a01c432285fb0be6108c1e28d5d0d424e542c383b11e263af42b181970aea02cc6ec86990d3a1e943ca87390e4211342819280876335743509395084601c40ca83b101654e9e9e083fb272f3ad41358e388e171c2c76843b188460f14350869d0f2a1c84940869b0f4e1ac434c87a50e7206542f985fb0b0e4e5c22186470c9214ec1e28423076250542ba937d1d914e5e22186470c9214ec0a686451e724ad42969396876305340388645001e0ec40ab81a91b8d4a061d983b906e20ddc9f192e51e5535761e28423029a01c432285fb0be635747898ebd032e4a042b193950b0e15d40598dd90d321a743d287950e721c84226850307714a06211814d00e210f478783772502506499bc5711e2d4a0638f87210f4e1e54396869d07be02cc1fd828d1e6f38fc1358ed69abb0f14211844300e206546ae9395088202cc34d87a70d623cdc24c9281018605349db528180e20654059869f0f0a1d8434d87a70d62031405f814d02964cdc9f4928104aa12840dc887d1ce93cde34e87950e421a6c3d386b10d321e9439c8195017e0f14211814d00e219141d98371001e0fcc0ab83f70352111a78ec69b0d3a1e9c3ca86b10e424e9c1d94d5d887a06542118443029a01c432486450c8e14ec79b80b3051e0a4c78e8ec91d6a09ac29684191c720fec6ae4f37887a0f14211814d0d361a743d387950d621c849d383b3282a12649dd8e879d0e15c476484a11ce93a1e79b84a11d0d4eee06193b78276065406280bf00e200b407580f104aa056c0ab833f27954e9e0ca814d00e2003c1bb815b067e3c720a6c0d302990ab692a8562829b4eec1568645029a149432393538a661772986c5fb0be60a0c986529986e20ddc9f18f249e3302cc34c869d0f4a1e543428721274e0eca77fc2a926a50ab6322814d2776149429482ad00e23c649e293c91dfe158c9d592990522062c05993c7276d4f36192836aa78f0ddc24c869d0f2a1c849e383b2a5334d7432292990a493bfe2e88efea7933c64322814d277614949e282ad279249ec78753c9a776053432285290932149429583c508464f229a9c4230b9615ac9e64f19a7760ab40a680710d42158c21893531e322a7c39087950d3a062c0594a9f8862191429484990a4a2a7c1b8837727c64b949dc83b8a7c719149edc07d07e93c661418f18953f10c43228529093214941dd8575153d4d4e15693bb0d42158c9a993bb029a191429484990a4a14ac15686a10ac60f1421893cd8e3a0ee29e4c37707661c7638e87a50e7211329ddc14d087e10dc9ea53b38c9201fc1fd84191896313c2d98c48855b034c15651d580c60a6c0634f1b9e4a3ccc2d08f1a9c87390c1358ede9c933b941358e489e470f1c79843dd8d621b5439683dc9e3717ec2f98f211d8d1b0e2d48246855b4eec322814d055a10ec29286c3067e0a3c323843108463c8c33582a9278a4f442ee466b80fa191421d83f506f20dc401780250a4a0fc422a828f00e23b1c78d81bf007a0f0403386850f4a19ac363801324d203bc18281391d053c8e03e8645029a10ec1fa837907e201c40a5864b0c92) (ReplayFast.packedGroup 6 0x3a5c71b8057058a0282743c00f087e1fc421e841f017e034c14f86451d0e3b0c7238e991e4e0a4c0398f229d0f003c21f87f1083e02fc14f864524ea498c0b2802d04aa3a1c147929985263ad2743c37700ea0f14069866b01661a743ca87211d0e0eca93ac00f087e1fc420f80d31d1a0a4c33592378ae23a7a38ec71d1e63003c77fc7451d2a191403c93208e3b1744069829f001e192c32486451e621c74779ce9b15b301e49338165004203cc77980c68e3b0a7c0698f310b9615ac38e828f00e6003c3228423078a1a8477f87f101662b6434c869d0f4a1e5439c8721281a112474e8f2707ee01e41f84f31801e10fc3f8843d083e02fc38e828f0ba219147988e9b24c6059474180f31ccf050c7334f31801e191456c8e9924c6059474080f31ccb050c7324f23a4c6059474080eb1de30c1c9d6471d8ba21c749ae8ef09de703840c44ef1801e3a3c774d2631cee191403c816501e63b8e0a18e569c874a0c3424dd580f2375238ec6a11c860a7c00780bf087a10fc7718e470fe20a4c38e4e438196035c721471d80ea107c00780b30d3a1e543908ad91d36334438e926325623a0a771c00f0c8a3a346ea8eb49c8f003c3228e991dba3756957816495b3003c0b083d70e591fc60cc819d1d0a498c74e472d80ea0f1433dc0b3246e1a62335c0750cf65062007c0d3001d0f4e75e85630c8a17ec2f985870aea37521d8c2c1018d0536944871e801f0ec49469255001e0ec40a6864515b20f4c723866b0ce70cfc396466b801e0f4c218856287a72b6400786730cd6018c15493d107a610a478743d3883e4f440a68645067e1fc4635887707a6031c22c8c429d4b1914396c36d184119ae3398ea515b2003c20f8645085e19ac95e8f128cd7003c21784290e5a0ec40a6833f1dc619ac9d24ee3847a192c3228f2724ea09f4722825b14f93a96007872d07623bb475282a927a210a47754ea587623b9c7528ad89d674dec9c84ea5801e1cb41d88429085e3bac3358eee95b3003c20f8ad9085e3a942188eb29db30db49c84eb38c8a4af479c4ea5801e1cb42188f329c8f10c47794ad9801e0ec41568ed7085e4b3476c8ee0855b107c956400f87624a3492a8ad90e5a062c038800f07620ab49ae93a101661a6c3d386d50d620aa47528e471e2210e42e5856b275e3c5a723c2a900c60ec40a680710c8a0cfc43b815b001a091c12d93fd08724f442e580c70fe215ac07193071c8d3a96154935d1dbe10e42e5856b275e3b8a71cd2f51da10ab61568ad987624a32156c18b055a2b641d89387001e0534038864501661a6c3d386b10daa3acc75e833f10ee056c0ac800d02ce091c12b825b04b238e496e8ea49d671a743ca86cb0d321e9436e926925660c142b882bb26f63c5a56cc3b1270e1cb40388ec71e2206fc0ca871d24e50ab600782ad08724fc49868ed7032a2b641e38ee2855b003c3968ec71dbe3c44149807b054a095412881950372095c759400f87624a3400783510b620ab2007c3b1251a0ec477381951dd24d74769800f078e3bc2774c3b11dce06540388eb701661a6c3d386b107623b9c0ca872d1dda053403893f11da64d7c007815b02b20f0407580ed02ce3ba472d805b092a048a78ec33f060e2e92759c07101661a743ca86cb029a4984101830526f521ce32d85751bb1003e03883b1270e02cc34e87950e421a6c3d386b1047a0534322935f10e6056c075800f01de0ecc9f68e7895b301c4059869d0f2a1b2c34d87a70d621a643d286dd0d0a053475a8ed700ce0004001815b04060d4c15d472d888619ce9fe83b1876219cc211841f053610a4217872d23a617449d5472d8c8a3cb479293c50a4919ce0c586728d87191419f865b18dd19ce93d8ad907620a6c9ae814d00e219143618f2326da02cc34d869d0f4e1e543968721256a3acc9b486730a4a4f1478e93b906ee4b7c9ad4eb380e20ec49ae829b15b21b0c791936d0166018c0a686451d660cfc63788770cb6031c0748f329e470abc2e585d127be15ac78892991e620a3c1e392c08d872b641d8935d00e21b0c668936d01663c8c78884371e253c8e34d87a70e5a2b6466883b126ba05340388f230ce610dc21d92a925be3c92668c43f08723cb2361cad907620a6c9ae814d00e233449b680b30d361e9c39686c3256b3b5c788856323a64b7c78746c380e202cc34d87a70daa1ac40a686451d660cfc635815b001a1b0a759cad907620a6c9ae814d0c8a4ad476f865b23a637742cc8edc99a3191421e84391e4a3c447598ede95b3062c93d8cd107624d740a680710c8a0f1456c931726da02cc34d87a70e5a4da476b85631e264b7c29293c51e1d4da634e87950e421a6c3d3872d0d620ec49ae814d00e2191433985290a4a12649e283b31e3a003c9ee4673829a01c479c8ee10ce64b7c7935317878a0ec49ae8eff262e3c4a77fc3c50c8a14a429284990a563bfa98bc14d0c8a4f547704ad9878a0ec49ae814d00e22b62473c3fb11cd2b6627e8ad923a1334693d8cd0a5bf0ddc9e0529b8c8a31bc632850318b533466688d5c9e474d74770843b1e3b1a743ca87210d321e9439c937e99a310fc6688e3f832a065c7894cd180e238fc0598cd11e3a0a3c77a4f1d87624d746688ed495b3110c32486470a5a14ec56c4e3f99a20f1421f83b126ba1a643d28739089a)) (q (ReplayFast.packedGroup 6 0x4aca335c305001e3acc8e7822f1df6131c78043f5883e02cc34e87950d9602fc14f83f526563a321fac41f01661a743ca86cb087e17fc2f983f5065649a475e8ec31d9211062638eb287eb107c059869d0f2a1b2c34d87a70d6210fc00783f5067e110411782031c25110600681bf02b63b0c2638ec887eb003c1178e1c87e31a7c3c287610d361e9c358841f1dae3b747478edf1dc2131c296851109324eea007c00f26320d9c007c00f1dfe0fc4353844100c64d7438e872d031e191403e8d5d18b60594069802f01e60fd41f9841f086a10ec1fb866b016601cc73b890f1dc119ae34c87a50e7219ac1e2844898b7003c3228e911ce24a4c75080d5086202cc34e87950e42316c9f1837106f23a5c1e083b3093212842948e9c9abb003c9318e9125263a8406a843101661a743ca872118b64f8c017837106f23a5c1e0940898b7191c21a85da8e5b018c21e82a927fe4ff2220c18f07e21a9c75b8c5b0c8a01f42ff85f30bfa1cb49318165066600bc1fa8441086a10ec7418ec71e663cb425783070cb612845fc472d9d6e316c0078ea11d223a34970843101aa4e7439693e306f23a5c1e093c90cee259e00482048e5b003c750843125c23a3432285f30bf6161c21a843b12ce3a6c396892a98b7003c21e93f727c600bc1bc92571d2e3a447468e8f007a0f0406a80670d0a1e94363923725651a9e3538c5b26ba3574322807902ca03cc9318e389c9739947444c5b87e21a9c9ca93432756003c7508e991d1a063c2ba8075001e3a4406a93af1d3d259e03d800f018a09540dc9273040a1fc433b83c51dc521f6747859f02c11a9e43e83f10c961924322896700f2499c0b2802101e61a9c9fe82a9018e038c0c446a790fa259c931818f07e2034c322807902ca03cc98782a50d4e0ddc21480751d6e191403c816501e6498c059869b0d3a1e9c3ca866f0d963ba462d8e750286395262dc64500f2059407980eb24c606fc00980391c962b66183926892cf21f41f8800f1d223a64144807512ce0aa42e5856b1d3e063c983496787e2003c74886450bfe17cc74689670a52149425585331ce20ccc74d8307078a0db45d94967801e3a3403a82890fe23a749948e9e90fb0fc421c93fc8e3b4e1c9d08ed28cd7399c74143f1801e1914991871d0c92191443e866b26ba0a6c56c8ef31aba110c03e83f107ea4f848ea466b8e3a4e5443e800f0c8a19ac294849912ce01f41fa8031005e0dc492b8ea11d1a4b8421883bb0e4a1d8c367934b001e4acc747496790fa1914335852909321c749ca93432756003c7508e8d1d3235742ba837704ce0eec745872503761d8c36782048cd717cc38e85fb0b0e4e5443e800f0c8a1fc4335807d07ea00bc1b8837924ae3a5c7508e9d25c20f04218865b076a25a439087950d3a034c059466b8be61c742fd8587272a21f400781610bfe17f49d5866b12ce498c56c8333095e0a6462d80731cd216849728f271d02196c7434e698c8a01e40b280eb24c6003c3f88e8927d23b4418380d32539259e2f985fb0b0e003c74d8ea11d1a3a746ae80e90cb615d403d829912ce031a335c71d2756003c3f8939510fa058432285ff0be6035c335807924c6059456c833301e60a6462d8e6900e602cc34e87950e424a0473784a1252919ae06b93ab001e3a847468e990aea19aa56cc64b0c92191456c4d5d801e4f0a43ecd5d10fa0314061871d26ba3bcc9318645017e059401693511e453cc6039929c9de7003c0b08e9b1d42474c989487d9aba21f4771c0c5017e003c0b08645086e4aa421d8e9b1e4a05942d0802d04aa3b7a43ec5f30e3a17ec2c38d5d018a003c2fe887d23a63ccc74d8ec71e5a15d4931865b1d0612bc743c4a11b8121f600787f10e3a4e5406280bf0c8a21f49318165005a03cc12a8e3898b717cc2fd85871dc2391c62d487d883e031405f800f02c23a847468e99262601d413582551c6e06e4065887c9abb1c746ae4e39801e05847718e6f0b421a9a220c0c5017e19140b2802d04aa03cc931800f02c2110421d8e3903323a247408e658b4239da71cd385001e05847328e471c7215d4737ce89028639ba732c0d7083e19ac353ce651d01110693185ff0be60ccc06280bf0c8a05940168255270a03cc01783c501ae110c20f800f0fe211041f983f71cd21a9c9f380730cf539a674281431cd11a9e9c280d70d4e391c03992329c8f3b942ba8eb48d4f17cc2fd8587270a035c62d80730d4d316e7728eb51cee239e32d830718251cb60078ea11d1a15d42f985fb0b0e0a5c06b8443083e1fc42208e9d0cb625a4353c0b30d321a743d287950e721c84353471d9e62174414f800f0c961924322872d1de61cb438e85d1001e239c62d86a091cf1924322807900ee01f471b841911ce3a6262dc2c923a91cb638e85d101a6003c32285f30bfa02fc20f843d087e1fc43968e9b19a23c94931816500ea3a0c25780eb094236ac62d835b1d0d1cb6007843f0fe210f420f80bf0e3a034c14f86450be617f43968e471d323c9c039828f24c6059474084af01d612846d58c5b1d0f0d6494e472d9d0e4d74007843f0fe2107c06180bf01a60a7c322872d24c6059401680f31e4615ac335828f1dc73b8c73b4f238bfe17cc10d822306591cb6743935d001e10fc3f8841f017602fc0698e8f051e1cb41fb83f907f6) (q (ReplayFast.packedGroup 6 0x1bfc2cf834123220b5410142ad848e4a3422082a500f6094412b82471d6e065403886911dd60db406c82ad24c11a4612384410c9601ec152825104aa0714140802304ae3adc0ca8071001e0ab4348843f018e037c3538e168d233adc0ca80710d221a9e06c836d24c11a4600786490c8a191c70b8eef01be131c06384390a763bb42968ccd18ca0d546e546738c9609f40078e150ce6385a220c2470882003c712856301be012c00791db1c49158e76e8eeb0c965042220c4410ac6191421c92bc8ce7003c9d18e028cd71a7c0594563848e158c335804b239519ae325864904fa0614335833f0ce63a9426393a31c8919ce3228e3d1dde05ac26389c28cd719147698e3b1dc205ac1b684c713a9158e00786451c2a385c8e786728883091c9fe426b801e192c3248e2f239e38a43618e1504d6061495b8e0287eb191c324853b001e19148e78e291cce389a1f8c00f07a9091e123800f0d4d091e123823d07e23cdc1338eab008211049968f0f00e24e5403d829904aa06e41bb83f51cfa03bc0c980130cde1e9c34d80cd01650fd60078e1d048e01ec14c86b104a90fc60ca80710882091c03d829904aa008c13586490bfe17ec2f985870e160ccc1f8887308320fd47618e811e564b941838c110b4e2f821fac64904d6106403d82670532094412b8255004601c40ca85630be617ec2c381b9047a0fd43358691045e3aea348c64908320c1c7418e3507f64ecc2ba83591af119ae11e866b0aea4e5c3488ec68cd719143358bfe8d230fec5f185b317c919ae60883d717c10fd60388e891e6639249c480ef0d210fc62ff85f300e206543858333088217ec2c383f11d863a0479592e511ce3c9a1f8c44100e206542f9870b0bfe0ccc1f885f30bf6161c32283f51da23b2476684c70ada2ffa1fac5fd0be612bc32283f517fe2fc42ba93e887eb131c79c857507e9158e9d5800f1c4a158c439866a8e1717cc22093ab048e01ec14c8255005a008c128825704d6099c2ff87f110e6316c385487381d210dc06347f18882091c03d829904aa1ac4335c5f30bf6161c00786451c2638bc8e788731c511106123807b05320954135800f0c9217fc2f985fd0ba21064335843f08823a7474a8e991c1a3a3474d8e370d620fec1998e71095e0c1c2508bda8883091c335843f0c9209ac2e8841900f60a6412a823d001e19142f985fd088238747878f111e6e3c4c35883fb098e39f425784a11aa119ae03d829904aa008c9e3444180e219ac2e8824700f60a64128825704aa09ac133823d1e124b3438586b108823b0c7408f251c823c9c149830701de1284068929c88833c242f985ff066601c413585d100f60a6412a81b904a2095c13387f101de11047968eaf1c8a1a461bb804107f60344046801327ae1a423f8c649083219149ec8e831c6a0fec6218d6506b22f72385c00f0ac63892358c02d004617fc2f98c5a8ac7003c7098e271c1e380c149804107f603441e9d2cf0119091e2fd85f3048e19ac9e181951e1e3af476b85630b42161c1e9857502a23202335c66b1d2a3c243f8466b9e1238fa1f8ceb3098e4f641838ec8848f003c12383d58d623872123c5f307e217ec2c3866b278617fc1238333067e0f547618e811e564b941838baa87ab19ac1f893c30bfe17cc123833307a91a864d3835713750f5619f86a10be617ec2c383d51da216843888c2887ab0c1c7448e4b07a91a862f985fb0b0e2eb45d585a10e1519ae1f885ff0be6091c1998ed71dba3ad473b83071dca17ec2f985871c8e0fd62cc8c1087e30fc443e8e9887e3091c1f885ff0be60ccc1fa92931e1219ac35086b1845e3bd2350cf090d42174419f85fd0be612bc20f86490c8e14ec44693d90d6203bc7618f271c723bc2446c645174a4a6c76483071d091ac620f84c727b23b2466880ef060e036c5d380b30d361e9c35881a902a919ae2ff85f30666003c3228e131c1638748e78f1c87e317fc2f983331dae3b7475a8e77060e39dc32285f30bfa3c242578ee10942131c5f842478cd60fc49e18247111924a678986490c8a191c29d8f110a5a3722446ce5501ca19144468f0f1252131c6348f12911b17cc2fd858701ca018419f888d1d863cac2ba888107612236322888d18d312ac294488d867e22342d08c890cb63cf2446c5f30bf6161c79c84c718d1091e33583f1083e0fd49498e65086e091c7618e39111a3caa123c5f307e217ec949866b1caa39942c3843701760fd41238ebd0ac615d42d083d31902053c9638a38848f0cfc78d833f083e39a420f80bb00c217fc2f98ed1037e036c059869b0f4e1ac436a824704ae49640aa80eb18b7316c09c4e6981b64d941ee4e678a5a3192732ce651e1e3c9c795833f0cb64e4a732ce651e263ce419f85a11e7939962f985fb0b0e131c63483d30b42158a634c645067e1b0c3858c689cab003c2fd85f31c2638747128e2f067e16847904d5d80c201aa62dc22f06550fc62e883f518b63a6c06d83f10d41316e35085d10cd60fd421f83f118b638e46ae80db19a138e606d8f249abb0cfc32386490a76191426381b118c9316e06d8f108e5b003c06d8e268cd7003c70a822f1da90fd61fa828f051a3af21fad2991dad0fc621f841f0ba24a4c00780b307e20fd433586a79c1a08bc749466b883e02cc34e87950d9610fc3358ebd266e) (ReplayFast.packedGroup 6 0x1e40af416380f2058a272c64509c91cd61e881608e5b018c8d44721801e38a238ec00f1c4d1c360078e248e17003c71046ff801e385236fc00f1c251b6e0078e0e8dab003c70546d3801e380a358c00f1c191abe0078e1c8d3b003c71643db85564c2a0c0c3db030244c434e8fcf028e1b0c843418187b60604877911f227e01c40ca833f052606fc12686db0ec61adc35786c320f51abe03880ed02d205520c0c18107b61abc87586b11f591b0e07881388d63065403891190512018409f84ab22a24ca48a946af83020f6c03086af0d623e2c0a38ad720d51ac603086c315ae1ac2361c289037e03b40b482b48d630a2403981bf067e093436a87a70dbe4e0c7ad46af80c23e8c0a38ad720e1108633485dc83030f6c0c090ef223e44fc0388195067e0a4c0df824d0db61d8c35b86af207e04e403880eb01e205540b6907a83030f6c14484210d620db435786c3228105fe0c0865702fd1b0e0308ad7206a41dc01f90eb02d6036403892a704c61ad611691068d630a2403981bf0d5e1ac480e825b0d6a0922358c1bf05121b0c82180cf04b605ac35846cf81d603c415a86cb82d605a480246c3837e1b0c12d82590d8f08b481446c3851201cc19f824d0d6b1b543d386df05711ac6039833f049a1b6c3b18695056a000404442b985120ae209cc06102710ae606c82b88d5f012c06f8d5c8d4f096c12c9028856b01cc0ca833f056a0552210d11921d20db406c833f05124494039822d220606f412c86d304990f6e21083db22621a768ad914922c643d403886a701b21a72353c259045a444234ec1bf050e4bb234dc05f24f10f6e1ed90ef223e44fc85a8071032a0cfc0778293037e0c1c12686d50db61e9c3b187090d6e4e3c0d3815487b70a2434c869b07b642cc81a83070d3a441c11691408d3b033c0dd826323e6080a1edc28900e606fc1ed90a720220cfc12686d50f4e1b7c12d80cf056d0f6e18381bf00e60a241ed901d04b64b621edc307037e01cc144833f07b51a6e144911921d242bc8178073032a0cfc077825b04961b6c3b186b702d6055234cc04b01be476a15cc36d057110862108fcf0ceb05148624563806200bc0fd920102510f6603883d88843158c210467380e601dc126824b037a095c96d91028ac70a4c9938307214e42d47ba90b300e2035419f81bf049a1b543d386df270110867d183dd828a42ba1edc24d0dae1e54365926887b3056c15ac2b504990f56292852708e2138a15ad3450d6909ae3b1870c848f449418390bc82cb1c3c39a4161a4f601aa059c7a50d5d01ae12380b3055a09ac02f80790c961924322926702ca03cc0c480df00d502ce12380b307aa003c71282271d8608b475681bb1e1e3adc9318e81060e080c36387a50dba17fc2f983331dd6052c0b080d906da2e6c15a824104ae19b476e43d587aa089c116814b07b61d1475e8ee71e2e3aac0c680d924ae06ec14380750296058407580f31cc201142b89273040a0f642b143dba4c617fc2f9833300ea052c0b08eb307b63adc21083dc8ac7004c33a86ce8843191403c816501e6066475b9263084203641b6926104ae19b40a08e5104b2395a210c1411cb50f769318e791ce6063c06c836d24c2095c12c866d1ced0f5603a814b02c2498c03c800f0bfe17cc70e8e171c160a240cc80d907aa0db4336933b04ae0ccc93083db1db10f56931800f1c160f540a08e0687ab003c70a8e170c964c74701827d04b6167c4b940b3801e02cc11182251c350ab60078e1a8167003c1ea8247016603948ed826b809a01e432586490c8a4cd2059c14b02c2498c03c800f1c2638947058293031e0c1c0598e2f0b42385414c837504a902ce03a800f053e1744713872d084202cc34e87950d9609ac10581b9037e095470a426b801e15c47164247801e091c1358e0d044e3a4a135c26b048e003c70e82271de909ae135824726ba003c1568e250ac6012c03191c927f90ab6135928d048e09ac156819526ba1c74949806307ba19cc19f91c90c921914026804b252e0144726841b138627241eb89be8ce73b4c96680d925e50f7613593fc855b4d7400786451c2a385c339833f06da30a461093fd07ae306c716841118320efc710426b848e003c3538247001e0ab434c826b048e4d749498225032a4d749b6829b00c6003c7178e15085a168419f888507ba1e9c34d80b310e61cb234cc247001e1a9c123829b04d610fc2e5856b0ba24d749498645032a1ac476e8f251c723ca41478423078602cc34c869d0f4a1e5439c8721089a4e2c1dc46b1832a091c14d826b087e172c2b585d126ba4a4c112800f1c2a1cb47138e2d051e10841bb83c3258109ae123800f04d61a9e1128e1c84d7091c007826b055b0894712426b848e0ab4112826a87eb4bf412642ad848e4d742e88225001e385419f83f4848f0ab474c82471d2a3adc7488e95085201d406c818f25e51a7e03d91be888301448e542d584b24aaa156c2ad048e3c3c9468ef51d7a0b5421f93fd08861102348c2a50b951106322938d0a490b560c5800f1c3a017c0388f1308560b54073844100f60a9412a801b00d511060078e1d1dce0364143822d273d0b560c580711dce03641438f13085602cc34f87850ec21a743ca86cb098e16c432386490c8a3c4429d89290a5a33346328dcb0a22187432f87af0f52))))) (q (q (q (ReplayFast.packedGroup 6 0x410c0dc910e8ce700d487486c71f46034c0a38145224a41c485780f126024dbc8989137085e062c1fa800d037a38fc8818167267a19ca71fc073051e49fa71ec1231c730d2c17d43f580e60a3c19f83f49c6f13c420a4e3582f6174a123c24722c538be1af83a09c5b049c27b81849c5303348214e2781b645ca701c56f1c050ad67e782b51eb538960b48f5a9c4317d43214e1d85b20bea70dc22f2281385e212876c8ce71b2c339816b202119ce0b38e170ce605ac8214e1782d640a22e7c5cf0cb138567ba8e0f1f85384e0b581b904523e52707c29d26052ffe14681bf00e64b1497b8bfe9c1b3e2c705c22f21e1380e2e88fe89b93018406345d38ba619626bcc0c508b92fc61a6827e8d8f1b1c8924ad7853a21ca4b9c123025603d417d490f86e60eca363c22f006b00d436391548e1301741d043db80c20f6a363c035121e4502353c35f07491a56102801107690c7e15591de830325cc49640358302372401a913f1c0640fc88f828d21de05ac06681b9045a44320dcc25f0e1100d66e48181063e00d406c90eb037e0a1c80e825b037100d601a8bf11af10df61678340806b036401a90351f5a05ac116837d0082441a347c40101150df6143822d220e098c347403586fa00d435386c6806b0df401a81bf01b20a1c0a086a71e963d6c12d816b0e12010c1248f951fb24dd417b84950d2a049c047802f07ee0e82363cf4b1eea00fc9808f5a8d4f06fc06c822d0d4d0df60df80d9050e0df47a58ad70d8d0df606c816b04b60df218fc31f223137260c086991b92380e7018fba9c0f0b9c375871306dd380e0a3814520f64c0485a4dc98d3206044878fad1af335e483b9301028a42ca6bcd26d028642ca209c0e302fa104c04f490f863e09744874d5d80620e8a6a8c02d03f5334608981e30065243e06c890e8b831d8c2e04c69895604fa62dcfe90ade3f9a5ffd3ef040525ce93b897297e3035412e890e97bb183c304833c8d4f1a9c4734ad7837e0a1412c81b8934f4bdc39e4973885e3a9a494c2ab06c5243e0df88e7850a06e21eec7510f190c7e0c0831f1f4644940a3907126020f72446c6810bd51e96071841101411c2602081bd06fb022499f8248863f03648928285045a0c7c881435f86fa0dec30343318de61ba2194c285063f09640de81b9a5d609220c0c18103720c7c877913f22b606fc147833f060a0cc218fc35f037201ac0c0832922920c7c8a046b58ed614ba18fd03506da43ac0b587a5220e033c76d82870d6a3eb401b8145028e2234859907704ae018418f831701e2016417b8127091a071c303870903f51ad681a836d21d605ac35a87a5850e033c020826311191c262a488b500651a3e34780888ce703c48f14329837206fc143835f03020c14194901d04b6092436b92f712590ca60df828706520934124833f04b641221afc1b903020c14339869903720d7c87591491f5a01c40ca814720ee051485980f126de45443d2915286bf06e4143869903020c14039835f1f9e43d406a81450316051c49690c5210e49dc75380f126de1b36217918686bf06fc0398287060a24b436486cd24ee4b5435f9379049a092419f82591f16438c06a814706da05140c7906b06be429c75380f10e12059c0db850526de43ea384c0f100aa1d14090813b05ee18c419542b581da0ad2339d15b21de44fc2b1c28f067e06fc198c24d06531b5c97b820284970ca42fc8330837343a48989119223e0cfc14781b9205e096c06792eb049506e68749131032a4464147833f223e060418280770d323e8c0a290af00c20db41ae81470e1241c496a805301e2093412581b9001a06f412b803326ce440c0b38673014a038c2b182f72249158e00e8562911b01bc95343d380de0f4a3d6c0cd25a11ea602691da8f4f01d498347a5850e4ca215ac28f05691e7603993588f2b10949be479389fa243a3c8c28927011e2e03a92de8f1310ac9584787884650523c2c06f283d1e0600791ce82ab01c40aa408d80de0232124c0730491055e038815682b701c40ad408980de02221f0c07507c10566038815887bf01d41ef408b80de022a047c06f011d0936039824c87c701d41f1424b80e6092a3a7c79d0e9d1bde3ce86f68e6f1ea439b46718f2a19c23bbc7950eed1db63d293a88e571e943c047198f4a1caa38bc7190e2d1c1e38c87068de31c6437846bd8e321af23b5c76d0ed51d663b687588ea31db43a847498eda1d2235dc76d0d751dfe3c5877e8ee31e2c3b847298f161ca233cc7ad0cf11c3e38787888ef71c3c3bd47418e1e1d023b1c7630f0d1de63b187788ec31e143b046bf8f0a1afa337c7a70cdd1c6e3d3871a8d8b1e9c36245eb8f2617aa3c6c7910bd519e63c685ea802719e400946718ce2004a337c66f0025221619f8195051e0d7243ec2a304a91c4638893328fe301ec901474580b247d21f6c07d07d9029603b80a4814301dc05045658c16159217fc60f05fd0c06307830087df01f41f743f380fa0fca10dc0630435095603d8254849f01ec127425180f60942129c07b04a5137e32284de89c3191427044e38c8a138a26ec64509b904fe030813e813f01dc04f409d80ee0272051c077014504f6030813c8277018409d45698c1615a22b3c60b0acd125e306849685fb183c17e43038c1e0c0a17dc60f05f5190e304864282bf) (ReplayFast.packedGroup 6 0x3a961fd83f920053a7e29f854318190c4e8f784cc86170c2c2f183129d3b131c1ef4e9784b63a5a74dc059024d3a5e044933f26a93a4e33386589d23064c07781549ccb4ed42244e4780f60a8c0634e4581fe4922343c66f0d0d38d60de825f26a938a62a68e258c5e181a711c4310ada0ed270dc2d906960bf23b4c52f0ece1da437d879b090e12041df85e10c6d25a625883a092c70384050495d8dda1c524a1c359249d24ae27c809b0311245e8d8865c8e8f1d1c3d8490183d60bea457c4ef0cb121fe30993308fbb11c426f412b81e6057a092c12b00320492202c8af120221fc3ee840512c601c4037892b128612d448b810b08c205c49098480925721fc0d487dc915f21fc3ee840512c612dc0d4894290ff257449588af080a258c4b4807100ea06cc4a184b5096e245c480861d0a1238343ac87b30cc20d5443f495d9c4613b4322840512c6254e30489528753026c140439f873e00741d449538cca1962476c0e3014120ce1bc83a0900b17d42b24405880a254a269c50909a51cde37d847e880b10144a18669106639943cc8755080a250c71a895d11da1cdc30588050cb11cde03880750c8a1cdc49583971c4920167328799268e386c4024e2788d6125a46cc35506891cde03880750bfa191424b8e26880b38a440280751cca1e643aa807110661cdc20289011c1a24ac27586fb268e01cc70d81a90fba026c7238e54880b25a4038807500de3914267892b09d2125c1c2839711b223b422284049d170e5c24b4e898c6212ba743c63106593a161668357061d3a0e300856523fa01741bd83a09d030b6417f4e7d872e159a73cc7010dda08fa73ac4fd09bd399e3348658906704144198e67120139ce3b3852e90670414038806f10661f740b886b90f363992419c10512d2184c08e88330c761e64375823f10fd39c62a580329cdf19442ea44cf8a02133a722c07100ea117c2358e449cd317a41a34e6780e201cc7328799268e1bec2408e478bd2391a732d22512d1398608d84969cb7152c2a480329caf110c2974e55890204140c44e5188d61372726c60b0cb1386e03880730692386a725c4550ba9392615f93b69c8f0d1c43f4e4589a224aa721c11d060138fe08881709c6b01c403a84e709de389a714c8ed12bb169c4ae4e2792563896706890092a7254c2d2895c9c470d34402c8050b52257270dc87f1066385616783469c271c04707c79b0c75383623184d09c170a8c1b549678e4a4afc93b89672589380e32b841498b713ac2714bff80ae027a442d3a727b60de48eb46d9910a064c36c4885910a42940cd90f6910b06640ca819d21511b660cb819521911b5e1bb83c70d9f0ed4366ce4300cd19ce250878923da04d21aec03d01aa0f2c033426b85120db4753826b06b9173e27981888b8b034c0668f4a8097012c04f456381f204e2209c51f08e213721ecc0f902bd0d862b685be856b03fc0af4275894e13720c0c607038e00cc2a481fa82fb11c4273851909b900d601a817d2232386c7d68147028a450483b90b301e24dbc8a8930122920a4c06990eb031601c4217876d0d0a09d4033803b030109d61e39152830308a4883417d82fa034c01a8e0d02fa19cc01a8181056a09d47e1817d01921ea213ac0c9045e03340d781a503623d2c0298413045e388c3868e3513ae027429c8274856b06fc15a822f0192476c0258e28830305f401a8e27045e036c7f1417d8ce60a340df8073006a05f40c08147028a43c483590a701e24c049b790f521f6063c1b090f9085e3a9c93b93750ec6093449683590ba243f42ba85c486c343c40a3906b028a429c98090f5031e03c49b790fb051a06fc03984250a5a3a9c335927726ea1d84126892d060a0d6409e84990a2906060be8673051a01cc01a83d90ac60d842e786cd01e24c0409c9175060a06440c046cd851a06fc039818b028a435486b8c5b24e615bc36b45cfa6e60a740c581450b9e2ffa33ac4370a4d0d8601a867302fa158c1ec86cf03160a34039867501e204e418292f90d9a0a340df833f049a1b649bc8885034e0d8233ac18b037e19d41fa81451c051b3e01a867302fa158c1ec9373031606fc33a83f5028a173e21886d68ac749ec1ec818b051a01cc2e780f102720c149b78563230a461c212852d0eda1ce49cc45cf837e19d40c583f5028a173a34dc4c30a51173e21190d287b3382c70a85cf1c1e0a340df81470316384c1fa841f067e382c34d853326de12ac29080eb09860f622e7c1bf051a38547058e0f0316384c1fa8147083e382c03090950b9e109c84d936f053e009c9e586ce9c2b051c84045cf8b9e4252709c147210d382e0a2814720bd380e86a8c5b88661b5e2e890d886c3174414681bf067e06541fa824d0dae1b6497b928f26f2082c0ac83610a1616ec8cf46c78aa2181a34dd087212e065421783f48b9f109484b417d8ce606fc01a869b1f160ad47c5817d03163f9c14681bf00e6173c70192728b9f17442188fe884eb09d432c41b989ee19620becfc31fc60a340be80e10b9d05f614681b9031605f42e7ce131e9505f6711870d051a06fc039842326c63a9c96a92770492095c04e817d02f6173c62d82048373014c02c8f4b03723e5215acf5b1c4a050470a82b48d3700d433980e50f521a6a0dcc16b03711a6e705822b01ca0a34117869b0d96)) (q (ReplayFast.packedGroup 6 0x49fa8e5c3bf1fb542868e586cf21413f867f883bf1fc1428630680c30182018c02f8021002a008c2e885cd0cb20bd4090834d239e18c411a81fb21de172a47fc06300be3e923b4c5b10d9e480c0318581214112e6179805f1f92017c179920300c63e743678025002a0efc2b88fc1092a12e41d2923312c21da447f52958a8e15924a8c58d0b1e2542949c021002a049c091860f11f149fe7ed83bf1fd949b603887aca4d34fac36442f385e647be367806107820f1c418c14510614286936896090634f3c86842f3a4d2480c06180b700c60f041e3927f213a41cc84f909308ba101c20783f7213210a41bb920105e6428414a857523dd0bce8e586cf0ba2173432c910300c6017c4b082350c7a075c179879910624a0637582eca4030ddc21480c30ad6149c2928499098648041dd4585872e13022c0c5850bea160293fc025002a183430583a51cc549a69349279878e421293ac145217549a636784c1092a49a2936d1ff0c7949a61e083c722dd49861e0916ca4b3002c1dd524f82f6027233fc67f23f148de36784be9d1711a427a8e8aa46718b487752158c261972909c09b0839482e0dd90d8a4071b3c02f83c3078a0ef47ef9185279e05047b05201a7e60f7a8fac355248547be2cc83e0a3bf0ddc1ef51d3804249220bbc17702bd473e17a833ca397030c02f86450a4a1c828e4c6eb05cd4706799863c9137226c8dfcf3f02d63d4a44dc16f02d23d0a367c89b0d9e12cc87d8021002a0f148c28141233e049c19d91a980be0f0c7e4519f80be461e1e18f60a2b70ce488846cfa2b643ea001c01100061b3a8adc89b0186149c8ad518580c2017c1e18f7aa2eb0f1402f83bd1eb14556030805f22a945c6098812f24f9458e34292830765456e02f911f878a0f0c7f74e07859a381a86fc3510665226e061806100be437c29384b3223e226c89b9155a1f23d5c030805f227f05047b7513780420054091834b024d43e60a2814720b5226e06190df0a4e12a425985250c8a447c05b9137227e117444d806121f243ea44dd13700c6017c012801511363d847aa857121f60efc7ac83a521de22b40d9894091371944304889aa2a3082c35481349137018c030805f004a005444d90fb0282043c0858f691ef615c41df8f73074a43bc41888f90fb544fe030805f227e45067bb81411eb944de010801505ea049a88fc0c30a4a191429384b3095218249158641223e485c0128015074244dc89fc061028a43d487d513780be3fb489f8fdaa23f191406180b7242e117286fd11f00be437c7f79137092a3f7489fc3bf21f5447e25d86292456017c3908609018602dc01080150c82437c7f59137223e117286fc14500c2437c1e390faa26f018402f8f7902823d7a88fc12311f2049a88cc62724551ad635a87b2a2230304031806106ce092a887c357244244361b7910b8e2e1ed2495c34d1255441e37582e8a207018c0308145028e415e82b90fd8ae2418a87dc8cf0366224a87cc145028e43de1e39062a0c305140a39060a1eb0f1c86e48f98696470244dc8f90366226a878c06300c20b6419750ef80c643ae2a38582a1d3043c91a50e3850e259a86cc28724e519de33b82049d2f13b40c446b7852a0812349c2a72799135e26b924887c30f842df87630e65055619f825b0d260554000800d1d2d1a4e35b928f26ea1a4c3ce80030111435e263815a9d2f0a1474b50d3832603bc09a50c588e642f61c08606a16b0a3410550b389d60f9c2094f239e4616fa857c175025542a621e838107dd429e0a58342a137426c084810f1411426e4ce810b16c1425e030813b004e031a843c6150c6d4206234907b8c62181a77fc5e10bc63bfa83bc4f30a7541c623884aea0cb151c8fe48338aca47f402e8832a0bf0b7408b8300a07f1404265503d869a026c13e4fcba2e20f047e550319f3a0f04891502f80ee01ec0fb827ea0532034813c5a912dd3fa62d689589dcf098c8184911820a12023ddcee70f75242e48589110a02248a7f1c6270c853cf605f807d00f217dc29384e49e2313c4788478d8f1a1d2423f4f3989f21062477c5af11dd3cde0f985649e671e64375823e8ff33ca43fc4f2d821e3cae99782e89e53169c4044f2783de09ea792c2cd02120ba2791c7631d4d3c86826825f22253c7612f825920793c6e3cc86eb161d3c4e813825b22153c4603e807708aa1062775ceeb02d63bac03b807b02d23fea477c5a911dd3c3e23184809ddf01f403c84e91ddd2086787810b02122082787c7bf021e1f3a784c62524293c0612083d7229242cc18391189dff120477dc2e91de71bc43a54e2d80ee009c00b80791c5a05fa778c07700f609f2777c46b09c53bb603b807b04fd3b361a48ecc9dd701dc03d8079202a05bc8324ee99dd221841aa88489dd30d4c1ac88be8daf10a436b4ee78b521f8276cced90fd91fae3f585a9106d3b360f5827e9d933b247664edf8c323b7a772d3470de93b8e90587b09db73b6c1874edf861e18ec76dc6810f453b662d488589daf01f403c8ed588e2138a769c331061d3b4601381389d9b419c0b790189d9305a40b590009d8f140443b4ec380ae02820e8c1d103a6181a75ec073050a3a9a75bc8ed069a027a75ac42906ee0eec9f983e29d6710b41bb857507753abe27587dc9d5b186c32f4eab809e476a3d5c7ab0f2d) (q (ReplayFast.packedGroup 6 0x18c7b48571085e07047b381bb241649cc7b682950ba23df20e0c05f05ee01840318f690ae210bc3c282291eda0bd414390d9093e126c3358a9f05a607042f586bf0d0206dc1b6830e92d3018417b805f12d238168c28f7684e30304030805f004601cc0378f6b04e23d024b4c2f7128301841e290f49007018440183c1078a433249dc60d0c12130248ac4f5092d244e231847e8e6f118c39b48f9a4721972456c533098614823fdc4d902c509c6138824e8fa701c403780730182017c01080230fa63d0c7a2824f069a057a3e9c07100ea02dc02f801502ee3adc2058f8a88970bcc22547b7878246623c2c00f020a4552225c0c3016e0054208845d1d6e19a422586588c8308a42b245fd89d61062298c5310fa505de01081768a7314dc29c45318a5a480a25cc16f019a022a225c025002a13bc29842f78282003a0d8d1fd02f7180424b401388961d04009400f801e0bdc320817b0ff623e4031806100be10bc0d88fa11ee63f7c0cd84a10ae20bd47dc85d10b023f84456894085eb15c414380d912ce0eec005801121b106c62fe842f0f0a030c05b845d07ee018c030805f004200541b983bf1ec23dec250819b1f4a06c42e885cd1f7a4a4c14384930cb20bd425c81211e9e05d403780430f5a3e420d8c06300be16047f082950aea25043db83bb257e06c4962490989ea11a424b48f98c820bdc02f893a8ff70bdc320805f0ffa3f7c1de8fec82f7190417b805f02f624ea29cc5390cb112e64a884b882f70bdc32087fb02f5208e031862d0b051fee01080150a6e13bc27981230ff5200e030805f1ee60ef47bb47fd8786472a0bdc2f70c821e1400785fd12d205ec73347fb80be45d47ae45fd89fa030c030805f004a00842fe85f30c8a1b549f19257095e12843c089088f0b017c01080150c1e18340938e0482f710bc0c8806100be05ec3fd8f7a82f7017c2b883bf1eb20bd448a913711f205ec25b8073051a3d2419e80cd0f091fee25080c100be008c3fd88031ec23d3c89b822912a212c47de824f0ffa096c7d9480380be09dc25c8f608ff7128427e805f1ec23f7c7cc856905ea44dc4a884b10ff6208c0ed89128ff71ff47b784b10ace1fec1c5880292d3190417b806300be3e841df8fa4922b008400a8120811b098c04648318cd214ea3c2c305153d19061e383c105ee01840a290d085ef003c0308025002a20c417b83a1092a19041e38735828a418a320c05f004a00541d084950746030c05b806300c23d447aa919f1ec212847ae857108ba25a425b891521de151c317856503e60cf217bc831001e13f40128021002a1e1424a83a5024e0bdc2b284950bf63dbc39a864109791e1602f800f00c21e1425090f71ea11e167ed800f21420f1c85083f7085e018484e9063080e10440cd909920160ddc3c2910307751e16065807500c641cc06080230e3e4afc97192c50f0a0a3412b824f20f1428602f83f7085e018c0308f5d1ea23d542038f5b06ee3d842b887890e3e4fac1ef84c3098e474c7a94fdb80be0f148c342038376080a7dac24123213dbe03086010bea12ba799c74b0de20bb2418cf3321423f6c02f800f10623d5c02f8025002a0e842038fc307ee0bcc7e4837700be01847b7819b00c63e7421782ad0ae21e2438f93eb07be131c7c290af0ba63ed406c90e290633ccc012801521420e8402f82ad24f220c439a8665098120c629c8830a143017c24a92791ead3cce02f90a11e663f12850c3c523513f6e7ed805f055a124432788311ead3f6e012801509220e8420783c51e670f1c8bc49618186030401293e306ce01aa4a8c021002a0d241a6812092973ccc92347ab851a4aca3b4c7ab24c914c627883a0897302dc00a924e87a701041e942f3804a0054306860b0749003e17984b900be009400a800f0a6214cc29c87211fde0efc3b48fdc8e6b12549494531801e0bcc25c805f12963fbc25c82f3001e252c298853512a20ef402f869d0e6923e6060805f0042005401182f5226e048424a834d049e3eaa39ac05f1c5623e47ef470d8e6a1c3247cc49511f1254617984b9001e252c02f8fec9297017c012801507860efc7ed871d1fd612541d085352525003e1e084b9001e0bca486d32f047d1da624a876891f344dc32c4831804a00543b4d2930741003e0078061004a008400a8769092a0e941d081270246182c47c85390a6a05141e290da8ed301841e28769028a43323b4c533028a433a179c4b905e61b3c3b48941121a0f044a5858d00c220c2486c2f30ed225041d7890d0d9e252c2c684b900c6017c9e78fc91f4a3f7c2ba83bd09823fc47f6849321411da625c82f323de1b3c4a5806300be16049e7893b098212fc24987691fbe0ef48508fec92773f241df8fc08ed316343b448ff8f321bac90c44b985e6030c05b84b9078a0f041e3909d2126427c299845d07ee101c84c92012206250225cc951097212d436744b980be12e47af47698b1e2504919893a8973017c47f805f0ed212e24a8c05f1ebe48dc02f88ff8a6612e68cf8f5c85e7017c295920305e61b3c25c8f5d1ebe1da606180b708ba0fdc02f84c1097e13d47458469092e101c7ad805f00c63d547b092010ae225444b044b98a560bcc90184b9239e22b447f85750ed122b62d880630ada16040d988aca39f1b3c02f93cf098212fc2498fe12142) (ReplayFast.packedGroup 6 0x4d9e08791eea6cb16ac6b05351886a4d429b0c5b30c36197256ec5a915b94d7e2d38b50a6b7169c6af5359821e42ba9a8c455274d4d2e2d58b88a68b16a45775343a64248ca99fc43d0ba94cee2d885d89df73bec24353378ef21c9299ac5030cb94bee2d292faa65f0b343118678a65b2e2c2c58b90a65732ec994c5a9151939c62b48565073639c2993d327265216b46cb53298b524c9e56193238b4a2b1a990d3610bb94c669b885dca62f25fc2d489f0a62725e42d489a0a13b118484e9218a61f297c2d48b96a61b29242d48b32a5fb151c956c62f2559261e4c385a525f9261e4c38a32a60f26242d68a32a603076c905d20b23594bf62d68988a5f716a454952f98b4a261e2d48986a5eb199497652f39df643a2978c4550a75296e52b8a5b0b5a2e221d8c2c907614bb631583390c85295e2d285a914ad4bae52785a916c94b9650685a913054b862d492df8b4e260296ec1db25b70b3417350bd86fe42f296cc5a70b522aea968c6650ba94b3e0eb9294a59b076c17652bd8b52169c5264d6f8446175a575c43d018d2ae695e8aeb0b5a16ac55c4aeb95d616bc6b752c78b5e27fa960caf50b5e35ea95ec5a70b4a16a455a52b794b616bc5ab52b580aa027a94bc2cd252d4ac62d392b0a56710cc95552b18b4a351a957c111215d4ab610a8582a15f3bfc8575213858a484a954d2531bed4a9e2d385a51ae14a6e1c08550a533044477f91eea52f075c1735293a19e0fba93fc43507dd49e65aa85a71711489e9138484a4df0b142ee52538b5635ea927c5a7194d48de91b8b890b562d5a91cc5a50b4e27f291bc5a70b4a2d52919c43d0b95484e0f78278a4234cf42b4520f8b4a3792467c00f119d482e166931ea4070aac2ed5201829e27b28f7d0730c75473e08a8032a39748fc31e51a9835227628cfd3db08a21072730c4f507323982707c6131c1d46660798120a30f003c46f4893801e224a46dc00f11b54616016802f04aa03149ed4e738eaa39ca8bac14b1c2944de017801d024d440e04d834d1cab395431e5087a10e2e4a87bc61321e93a4e3048e92a1eb043c99850ef8b4a374a871c2c50501438630f83570cbd4376082814b030d436e1c093da9cab13e43cc86fb1ca941e622a866920f1073e0e7837ca1b30d54932920d06f9435e9088e0ca1a308fc91f9264a16b10f415290b4a19f0e041bc91fca19b074c0e28564a16b095401893daa163487432f50af8c7642863cc8e8d8dd61bec746509d9de61202840d31f0c7941e616285daa0e74a043cc50639e66121281fc463207e483c23f4daf8a1236ba817c475026e3a22809c5a5196d3f862d28cd89fb716945be4f6d88c23db27dcd251090d3e8670a81cf161d3e662a185b30b453dde1aa8c7c9edf0e2c8fc4f6d8c2e494a47fc8ff2359384e3098e129ecf07bc2b34f5d86aa4bc240cc00f10313d660f785689e9f07bc2b24f4983de0a0279ec00f0f913ca67998486918b003c4624f1d8b4a32ea789c5a51a313ade05c8255005a057a750cd8b0b4a363a74ccb7d0b4a2e02747d3490cbd3a3691384809cff236c2d288d2885b169459743e1885a0f820aac28902a9250e30f894299a307c466843f5832a0fd2704cf1d1e2519ce0cd867286c310c41b04e0581ce1ea2046c04101191ff61e387fc92d3065c86b49418c1a4202347c0d10d1d134e23284d28f3b0a3c3ce479581b61e523c9c12d0f251e4606c87908f1710a43c5480385224bea25cc03f09711fc627c92128fb718a479e47d386ae48822c3c07100ea3a640398e8f26ba3a349fb8ea10bf617cc2c347ad869240ba3c2c5af1e511c6602a81fa8d6f4e9c1f7846b06f2125a341c575000519de03880731c29161e2ba8587080917ae30185828a63181419742b984b20ae2001c0030ced136e0df90b489af188430b861d1bfd127e5a18d07022227b2080c10109ad012e06f804a893711ac26f444b8c0e0d7c205c54f00650bde30986830cb90bd60e587f085e7040426d924884e310ec26c8524838313cc1a68e6682ef070c10d40cd80ae0272011c5750d6d003e01180cd00c20bdc007810503820f041e283c702ee09c420582f305ea4374030805f0daa018c32c85cd202642c4870858102de15d43ed42f580c20bd420790d088170f041e3806100be1b544a0844b21a10bd603090dc84e30f1c1e28061018602dc22e90dc8383008c06682f7001e041406180b700c2017c012801504e23d040b781c108ba200c7bb83a10a6212440c441c1801e0bdc030805f04e23d040b78023019a041417985311eee0bd420781c085eb017c03080631ed2382436a86590b9a3dec2c085710fb50bce27c818884e3017c17b806104e23812169c18f0ed109c602f80610daa112c0e0c1c11ee5008e17b806100be008c1e081c1877e3dea011c0cd00c2017c17b86d5001e030c06080b700c6008c0a38f6904e23dcc0e08f7708ba112c1fb84071e823dd401f842906ee12e4346871907be130c8e98f650f5a0a3412a8f6a83830bdc8c240cd801e051c066417780c20bcc73f40cd92d214cc030805f05ee1b540078e091ef2064429c81770fa603347a04177885e018402f86d5016e00542258eb702ee3dcc1fb840b1eca0dcc7ba80ed02d2131c1ef926f02ad0336030805f05ee25a42998f79032214ac00780cd02de3dec02f82f700c2)))) (q (q (ReplayFast.packedGroup 6 0x11cc1c14445a89248943cc86eb161e308c61085010889135e26b9442a98f520c2ed513d84fe0a0415f825482270d2c0c48185022644f2858c35521622c3a89fc5190fb943e687c913f1ead531623584e302ea125aa61ca952983169c54554bf84b20dbaa5ec39508da125aa5dc5af0b52312aa5cd2250f2e46c43cc86eb296e0d54587924314aa140452954b7950a169c53d54b584b20df2a59c5af0b5232aaa54c7990dd652a289ec0790065441632881889dcf44f47739104a937520c2ec545380fa526a9bece8328a64df494954b18ca2175aa55c645295552be1ab835514c152b61aa8342a95751fc83d54a994ee2c3c52454a786a62c42a23c15d288d529614c8250a0f711c483d54a387aa1382a50d3af293f520c2eb549d80ba47f2347c0430d1d4d3e9a78184a9370de4019456787e615241bc8566a11314b48444fcba7c601aa3c7d3470f1e13141a14c358cb60d547e58c34a933115447653c3a786138aa4bc2ab0b95525630f8e84982f322c1a98c16a9270b6483d549189da11e40ae948f27a2138aa47c4ed28a6137c1f7815d23d1520696d83311d094ebe2ee94810bad3b6e3098edb24492e961209450862718ec3cb91b1291e2e949d78312a91f095c9da4d019a7e169c68054758c5e51fc303545fa8be51d2123cc171c0235fc6ef83d7048d2e761aa8b9ca91b11aca29548b81fa181a8d1d11f234552262b286030a92152c1809487822600caa42c2db05ba00ca82fc34b072a417aa3fc2df28fd1e9602b87a4a90702e405d85caa90310e422e547f85c200caa3ec43708b951ee3348e6728f3175ca3bd25500d546d630991b4a8e7149c21f84370bb123e630988f8a0bf047482f50cda19a51cc2ec547598560d645e254739af20952a38c367065551be0ae84e2a0bf417c18082db006551b664385b3190551ae15290cd04a951a6318847505c2181a9d7c65f0cba0d649d74ba58cbe2e9432e4e6789e6399a5d2d0e106aa2e9c2808ba4a8cf026c79c4c35986a1424619546586aa0d5c5d1546386aa0d02a30cfbf028e41f2a2fc35706aa2ebaa2ec6f70f610c4e5dc831317753a4e2798e92a8b703d407b8606a8b3189c2c1545785c20caaa2ac4f90835514e27684dca8a32c3c1aa81cea89f0b3c1668ba6888b30646108c1b088a30729d7d3af1845513678d9264a8974f544a984ed07d951265968b2316562c9459385010889511e23c84dea88b2cac2848b28a88718546e0544195fa0d64589543f812209f28eed1dd110a0f948f3542d804e50b29cfc62d0afd132e312846507ae1424902939f099550f66488133176550ee00787f6a8732bcc0ed8b90a86f08e47558232825b187409652058a124812a1ac4fd20ed50cea1282faa8630d5c1b7542f88c61184660520588ca481222bc38d08ad50b600b812727750c4e30e850908ca0c4c32e53c9817614a222bc38b1a01113e22b844f018d2d462d58b50a1bf163c591474d8c5a181c205c54d0815128e2a793c8825b1d348d884650a12128c330812d21bd50ae1c88496a853036c33d5427a64a383e70787b0a84b078c0f88032a84711cc2a69382a84316a4672541f95da16a46fb4af58b5a169457a53238b5a4c8aa0ecef309094fa69f486e8a8370cc417454178cd61d8428854158c3a119428483130cc1504e5fd83571b955046166810f05d1503e9a28df8a81b052c0c1540b823a0bf2a04c5e10999501e3e9921d25b5501630e861f16094ebe28093aea8070e2c4895357803600b4093474f88ca13fc3a79356a7ff043c79453fd821e3bea9fdc0bb0a4d46d68da863aa7eb03f409e51a7a73e469a9f9c43b274d4fc621a93a6a7db292c2d48b46a7d31d4c26653e7823207e418053e58c8618a425d4445870e111490fd21f12254f8602b8186a40f119427f9206a7bf13f425753dd89da254a9ecc21f0b054f5e30d8d16a5e7043c97953d589f2254a9e8c43b07dd4f361c391f8a797043c78753c9841e160a9d5d3ab0b5e169c53953ab97c64af62d48a66a3ff47fc31d4d4b9a9616bc2d38ac69a97352c2d48aaca56f4af495b522d803600c41d04ab180a208d239bc7371561389630585471c492ac691685a70b522ac26b3d3ab1acd4f1e0fa856895bb2b746ed53c5859a186418653c38876149a46dc8db001e16a43fb53c18c26186430a8c12a77f04ec1255087a4ca421a9ddc07900ee061a739c3d71ce5467e8cf841aa7730de41f753b78c263caa9dad3b50b4e16a455e53b595ee16bc6be52d9843e190a739c4ff1ce6469a960d2d925814ece31782150a8e15fa916cadb0b5e358222fc45f0bd248b29d7c50319814436886865ea75b142490a53ab8b52169c55953a98a060bda916d22d092d4e960a584d0a7470e048fe475782120bb23a7c7570e9e481a9d0c37907e54e7e3a78756a73b184c30c8c14a397472c17653978b562f8a983c7990dd64c1c9cb85ad27333c9453953979e4a30329cac5b10bad359e6b385af15c94e4e2d68a94a723152c8fe538f8cca17242c0829b0bad4e3602980e101394e2e2d48a5ea71311142975387820a48629c2c54b03ca1592839c63b03ae41ca9c1c62d0c0d4dfe2f19080a6fb10d421e85d8a6f713a4235937980ba016424b523ba47618e29b9d0cf07e54dc62d882af0bb5381e1ab8e06a6db195c20e409389f2024a9b4c10f0901) (q (ReplayFast.packedGroup 6 0xd4ca4c50a785a2429aa62c1b3119d08061008576a987003c87d491f8c62247a860d0c1028a3f1aa5cd347293152a61668f36a9330b3c1a1549182964c5242ec00f10b9523e367885d9192140c471484f909e140c42e548d8222121aa39c06300c2180c2fa832ea8e30b3c33c46878d0e019aa35c2d106a60c32a2cc06300c218bca2ad4d90c060ccaa23c54700c65162a22c2a527cf074412a53cf813651529e0c34b27cd0236067808ca27f139c89f539189da511a9bec0f1027509ae0c7826aa6e70b140f5823aa633016c8fb8122a467042411f490186922402901c111047d47a61a48658a3a7016c1d0510f82161202866c2cf1e6f04247954f01853a480a761d3190ba938962a38f36986b1404910451d80ae016c0bf43018c1614741a591cd03e615942fd86031cce4f3c1804ba580f201dc0c2491d869a026c0f790e28a3b02dc27c891d0cd211542ee85d5055e16c45d28c35072e147261ac893230e003c47188670c260d548864ba58cd2115499085d520ca48cc20a451d816e247425e866908aa177416493211e22031c28e9076923b02dc1cd84f9270a13041cb84130ad247f40eb86010c0617d424b811511b600cc03080c106ce0cb4a6a48db80ee01f420d482380f201f427147ed859208ca39bc137065d0cb6196821f066511161cb91fc87370e6c9e340b78c1602dc1a681ef058a484c2b282810bf60244733946b2199104e2a4839523f90c4e120837c82ab033c0aa424789da104a0c0c5690aca15241d040c386aa2c5205bd385088a030c0b0818120ca0e5405b86690bae17742e385c908b6526424584950a66523c0bf807923a6031a05bc445030241941ca854702c2030c9c2848b016e3bbca48948f0066208ca3940b78302091c2e392930b9216c48328445092a122c30580c3252a075c1ca854702c24e1439b86510c9617749d780b711da02d4019817f01fe052c18947378a8e13dc305818302960d9c035924901fe0c4e3038e250c2218b49608313276a18eca5c94a8848f06048328445092a030c27b81610bae176432888ed0311060606181810cd2175c2d892c1276a46d4a7188a48303030c9c281810ca252820c0c60b088a13dc0618e2d11b6528432381612356091c2b491fd092e180c2fa81150301091e061844509ee058424a94dd031105861ce93c68187030c94a8229043a08ac16490651d8611142a384950b0618bca6b40c3a94a091c061854b03ca083416f81d481870b041238737088a125416082470e6e030c1648ec3088a0e741ca84f702c21fb40138021018e19a4164845323c220c2452d4b329851fb68f492930b9639bc299817f291a49220b0c60b1cce19149b981608e6f15a48fe821d0452533a061c247294a0b041648445072a0e7406194e11c5a1fb408a88db28fe1cdc01940c3873a0e5416080bf018651fc1b3873701860e541ce80bf28fe47a425f8631026e3a1c44cc2230665204630185f506591fb61ce82c909ee4e4239bc54b03ca08340ea4247a94a0b04157844509ee182c1b2873703ae07d40f2822b043a08a415694e51cce51c48fe86010a92125c2588105022a04f48f492930b9653143f69187048e00cc48e88f31266216c265896e8fdb0d949e093b50fda47bc9be9445186a45a23f6c7ed00662064449800f280e212a3f6c899221e1fb44228859174a204244cd4c3113222d442488a51e022192a72c73703ca07d40eb82c10592111427b94d528e247f43008549092e04548f494e5006551c639b8229045607d416494710889539671694e18b9611747375471892a0284a6b53918142062239bc2c1059211142b48565073a152c10d833d23b608da222c60b1d061cdc9c893c720ca15a48fe85fb0c0617d42a49471088a538433485d70bba114c2e59497017a03041088333030204dc25e54e386aa52dea5d94b6a9c31cdc9e3906528e253742b494a10c9e194474d54dd814223b4a4d54db865e0cb41088366888b075c22286690bae1774a4184530b960aa419e9436a8e31cdc8fe85f50c0615a4160821d045251c439b91fd0bf6182c7419391278e41942b481d70a92111473384f305920284114822b058217d4a6b812701e212f4a6d8e6f106214742e554db8a6612baa6bc17f0ac643e29bec65b1daf42e40a28fbe888b53542229491291e20cc8f48526906713b476b4737a3ee532c39b84c10cd217743d291f7106605fa2bdc57b0c0d20ce924853326f91cde26082c91d86535c16091f7299620cc888873702fe01e4a6d4737870a1cda419c4c1059220cc32582c1070a182c11485650c0617d47178017002a536c39b48338cd213cc30586590bf620cc0b054d7a3ee3a0c30594d70ac20794115822910660b8c386860729ba537e31684bca9bb47dc31984ad299643e239bc7372769536e27980c708a6146c4184737a58248943cc87371a95104e20980c6888b4ed49609225088a52e43cc94bb0dd62c3c95b54d78582182c94a85650bf6180c2fa854b1c5e086c02894d6a9b318bc2c154d7867a08daa6ac819230e003c905884aa0bf0e7482f54d388d611bc92441e78a96079c2b254d1a6ba53342bf54cf8c0617d4a3854cd8b92095274dc189030a03cc74d54cb80b6049a76bced7292200caa64c43f0b95305e60b8cf4a893099c12a80b9018a0a9422e85d8816f02dc061845ca887) (ReplayFast.packedGroup 6 0x1ccc398816526ea4a3c351896902b20204006879c829b38247689097017e00ac7e580b500fa01dc00b807b00f20344777814d0a2e3d147d6841707aa13ac22e83a71f263eba20bc07b00fa3eb403b8f450056005c1d28533082e3eaa28bc0d11dde15ac03e80770056005c03c828f067e3d0c7c58517074a14cc7c48417882e1ff48b8451780f201f47c583770852034405f80b500da0f5429384eb093211741dd8f8d0e4e53fa0a6c0d11dde02fc0158fcb016a01f400b80790a2e0f54275845d074e053228bceef0056005c1d28533029b1ff443440d1817e149425a85288107382488c8ed1212e15ac03b802700f601e40418f4d1f1e3ec419f828f01a21c7c96a92891c6a3a447cb816702da478c7af40d180fa3f941bb842900f23e3c03b8f4d0056005c1da83bf1fba0e8c1d283f7092a3d7c01f926c810706642b5807d0056005c03d8079085e12840418f8b1f5a0cfc14780d107760dcc7ec83a51dde12dc259890a81a301f403d8fad00ee3d2c217806d0e3e4afc96a92c51c6a033c7ca82291f75020e2b5807700f21e2438f928901a2020c7a1833f01de25a2068c7890e461d848f584a1085e066403d80791f0203bc26390d3029a0d6428b40838ad61e2495f842f033201b403c828f01064b1406780d11f063e3411185d10b01425e2b5807d00ee01b403d80791e8e3f3c7c38fa9212e3dc40418fd2a12f01f47e780771e8e00ac00b9097096e0e9429987fd1f9a105c8b8c3fd1185425e03e8fcf00ee3d1c05f802b1f9602d400b807907aa14942758eef08ba0e9c7e88f938ffa0fec4614083832603bc1bb84290942131c33987891d6a1c7c94493eb12d2055c1ef8243048a020c04291709c13189c19c953a83bf15ac05f80bd016a01f403d897703be18bc445821529b222ec301835506663f3c7d48f9f212e10a41bb87ab09324aea0efd53f12ee15ac42d88bb06ae077c19e46c5858a09ea0efc07d1f9e0ddc214807b1f5201dc7a3885b05ca3b447b8813307761c7c39286c524ee1eac7cf821f04463e4c7048041037a077aa9fc9772a7e18bca9d553f90b622eca9ec3571f7d54ee10a85830c060caa0a6c07b00f23e047b58fb10f1205344b45539806200bc17154cd842a0b1411a8699050209ec32885dd0bae039ca66801b23b505ee27a839702f639f2a9bc02f08ee057c62d553584fe54ce070809eaa630d240f58278aa5f38ac1e28f2eaa5b182430684bcaa5719342ee51c98ede47242f3855e840f06ec10352a38c324a8c96d55298abe179c17352bba5760eeaa93c287040954962088bfe8f9b169c3e655238c9a10dc8f05521941e043c4d1551f820a194c32a860d0c1e4eec410551d86ae3b8aa8dc2c1042208e267cc5ab19f154663178332aa2f44ac861830722cd13560488280837318341a681b886ff0dfc26a93daaa2b04ac62d4d5d80363572a89c1f72529544619e8232836f14b40db52158a024852a87c65704f923b602a88ecaa1b3f2c1bc806aaa170d641688340a3e7098c06791f2aa1303cc07b84deaa0f13dc24b4e1d866a387271bc4551c6d54162b89120a4e715c493950ed80e601c487655038c5a128ca718032984f33bc613835917811a0e2188682aa03032c03354ff831e036c3515409854a09528d0c50123621d4ca04865ca27344ec89c8575234144ee2b8856d2275406e0b4816f20353af67fe8ff91fea4014496818b01b210a493b8ebca0d305ac83454fda01605ac836483d92b220340ed883ca9f7074412753b9880e4ee2a7cc4c302c553de0c790a4a9e7499c35853b9886a4ee282ac01929e50d0e16883429ea741540a28f52a02b01cc0389014a9eb158454554f3805e0e8aa78d35501ce03942ee54ef806200bc171835ea9db05047ff54eb945206cc4ed49e993ea27ac28089e8a9c303e409d541b809a049a939c967076a002e005801124e54ace14292b2a20f441c67081a913c1441e0d981a7145d2af62d485be95770de49e84ab58866109c2974ab38d3208c253dc0f10279299e0879106816f53845268a6715762a642c78ab5016e260455e8613219a29ea545c05d03f5299e5338aaf096a2acc0d98a8a94cf53aca708a4d29da2ab419c8a67021e1894a0d8abca9db53b425b8ab2a8370b34545813328363a12a76d4eb29da0ce453354ed8266538452682cd15162af41ab94dca9d719943218629155e189c55b83af15315386a708abb0cca538455d94e9156a0cec3218627156e162c54c54e9867607cca7482fb0ca238867108564a9d3180c2b254e78216121aa72c62b29c95386a7394e1156d539e7128ab8a9cb0cdc91554e38a9a160aa70c58d1531523e08e8e1aa903180426f84e307024f429eec64527b91d7e21d83ec8a2314440ab92890ebd4d5602891da8cff19fc91252a98c3e5202771c61f1dc648824bad2a72551246e1bb842900ea064c351936302ca4b5497183df26aa053c04748cf81ba112245bc42906ee0eca24dc4e90935035606a8066910f185c48648399072217631a84be909f0d44a2c48399072246c367885d119d20e6467800f291e20e446794e112e920e641c884f119e06cc45b484f919e1b3c427833922a920e6467885d020a233c36789751072221c11f86e923624c941aa88b6a9c320e4166813329ba0d6444354dd8c3a3b8c99254d79fa653560a290c8a99f))) (q (ReplayFast.packedGroup 6 0x2043e787ca8fb301dc03d8ecc8f9f01dc03d8ecd04851f2e0408733004e005c09086cb90521efc40e883707ae1b2a040c733010218d478887cb0fb21f3c41747d98e6602042c7881a8f9b18d426047cb9e221f343ec81a90f951f660408f110f9a18d42c787e103521f623f0cf110f9f1e1426047cd810223442c6858f128a389449f47338f9e005c01382e50f9a059c09086cb016a01dc03c81090fc23c448ed87330fd20f1c8df47e98fd20f5c461473381021ccc2c788dc8e67005c05a87cf004e0b943e68167024204243f091db096204ec87c8f11002e009c172816702421b2c77580810c6a01f403b807b00f2090c19e8305058a09ec399821f11d60ffc75e47e18f9a005c01382e502ce04843f081a912911f8608488068d9701f403b80790d961ffc0b7901c8f9b1f3c03b807910421e14412817f0f9a1f82412c7cf10421e141728027002e04840ef824290431f3c172807700f220840bf84f703be125446d824290431f642d287e08f9f0204172807700f2005c013812702fe20843e7807905ca01dc00b8027024e05fc4108825215e2412412c2e5002e009c093807700f205fc41088078ffe167c77547ff80fa01dc03c86cb20d51f3e85787ce8fd33bbc466478589ea0e5c46d472380ee01ec5f84687802e00a406743a7869a3bc2121c8ef0f0a02da068ceef003e01dc0158027002e00a4091812709da044a067c2c503f5032e03e8077083102f632280bf00fa01e4a514085858a175a040c0d101024bd419a82d9120240a2040c68701a202f4014821b06c60204445886511020cec44888252a09020606886870102019404288bb019e22c2042c687017a00a410d80d11da2020403283630196033c42d8353048615c4042424381a207cc4228958819f02f41b18029043602fc03e807b00f20cec11b8ee903d61f6c33286430c520e9c29485cb2272033c89984c704861ffa065c0bd01a20d8c343802904360204032896510ae0cec1a98237019607ac403824112bd1a1e068868706764462065c07700f6032a343c56b01a2020403b807b11161a1c42d87e90b022104424880d0e4622ec1a9896f0482032e8198037019601f403d86d72291212603b807b03d62404111827a908317e4301857c8fd30344343807700f63b3442d888b101a22ec2d8896f12ee0904a85934921c11a1e19a82d9120238943f440d18102034445d808101a21a1c1628ef1069a2102422c58b11c121060d387e48d0f0204068868710191fa67f4880c8f8700dc2cb95010ef71dec3454687810203448134313a5de0c4a198c14320f90346198802725ea04e434380bd002e01e41b180d102421f0c3f48825028642923f4c1a70fd11f0e03e807700da01e448d8ff520d6419c0658037051e063c1e3842927a5034605e92f506c60cc401381390d0e01dc00b807902fe04140938eef01a212cc3e1889110c2248c1a9813321490cc601392f502721a1c0328077002e01e4420817f020a0cc40934841902e009c00b807902421f1c0848f52904b0d541ab88448fb715c48734687817a01dc013801700f21a1c716817f0ca2041409392ed06c63bbc06884b306621f0c4308841124622441688353047e18940998ed28f871f0c0138139108a21c443b83570fb51f0e013813906aa1f0c42988510a1253523e1c3550f8620a43ed88248f87187c11f86e9028a1bcc7424331902e212443288bf059e08fc198861f06b20c3c259813311411a1e0a38687078e069c44b4687802e009c09087c3017a009c498813906c61a1a498c07b0672056483a833f20f91a1e48d833f0d0d246e03d814520b11a1e0a2905c848b14e42ee408580fa01dc036807b00f2445c873902d226242b488081bd019600dc07783c706ee1a1a040c08525ea0202121c877048224c2067c56d0489020604082430e66033c05f80bd12de2594406888b0482172c44588bb017a01ec4bb83670b660d548a642458ae2446a121c08525ea0b1481441df869a38b2067c08525fa0202042c081010a033c0ef822b2529077e391929504520f5442d88bb2a7a25da067c723010202140ef822b045e15942fa922b017a0d8c014821b10b622ec445896506a65412042c72300fa01dc036807b00f21b644aa885b12de22ec768888b06a63e1c7d48f471f9e3edc7b8824304820914067842906ee064c077891b0cd649f41eb928f010a055a4aac081017e02f41ea85cb121719942eb43d58cca21a20efc1df12be15c41ea48698a8e189c2c192d925291f6e099850921911cce03b807b1e4d020636c80808e4702f41b145eb8bf217aa36cc0b5002e476a28bcff70ab6400a1d3c07d00f217dc3ed84e709c502061d380810a2e4bd44b24517874e02042b692f512ee222c05f80bd06ce22ec1aa85cb1fad0e9e04083a707a9105e05e80bf0b950f5605e8029043601ec03c8f9b1efe0dac7cf833f10ca21141ab8890874f15c44aa85710b4a257a0efced1017a00a410d80bf00f6172c0ef83a707aa15c442b896b06b222021eacf9b0b423e9a1d3cfa90b423f5a0efc0bd0052086c03e8fcf1eea3e8c89d830710ad02060408159817a0d9a0a6c4990275020e24a83a4810301f403b806d0056005c03d807903be38247689097029a1b640418f651e823dac7bc8f75098e10bc1bb808107be0fdc1fe83a31ee5020614784c7067e) (q (ReplayFast.packedGroup 6 0x108c1e18449134e08221f1c0270042059406380c9015240041058ff901f23fd4141842907c640240c5857980e20fd654f830518d10f8e038819727de2a7a0b2c731200e082c7fc8579194e3fec20f80f91fea01c414183f5201a10fc21e9009200a065c26383770d4605942cf83e287eb06fc20f80f91fea0a0c00c80230aea1b443c18727032e0fd4804837708764012398c579194e3fec20f80bb015240041058ff901f23fd4141802707b610dc80690090aea065c3c14579841603e407e80db0a26401c21b843509ca15e2373c0d31e7d15e67fa80db200e10d480284372012131c806817f0b023fe42ba81a514410fd605d878723b63cfa054c0f91fea03ac01680a90af24a3c1fa843f087a1b9c804472f82b610a4349c4c327b640121fac02f0152144c07c8ff500e20a0c0ca820b1ff2009c01080c70d263a9c9ba802d04aa3fec0df879d0b520fd2373d00512d20cfc2bd46e3a7b60fbc27584de8d271a4c21790088d27108c803869308524012349c45927a115e6054851301f23fd40ca8071050619ac21180a901f23fd40ca80710506144c3358027004210bc80486e3200e21cc37345138042009c06480db018e10e480340a981f23fd40ca80eb0042009c016900d0af2032406d80c7200e10dc21a9009200a196c26380a90e621e2c2bd40a981b6401c21b9009086a401426380a9251e1d840ab81ab0a2515e6806820b1ff215e42b7900a8af303e47fa819504163fe4141802d04aa3fec21887828417241410543278ada402a105ce311c6603f407d802d043615e480680f91fea0a0c1058327005a036c8038435086e4014804900b098e1cbc2bdc2551ff50c9e00683271e7d082e7188e3301fa03ec016821b0af240340108027018e15ec79f820b01ce401a2bdc0270042031c06480fd01f600b410d80f91fea0a0c193ce311c6615e480684310ad601c480583c711c24b0a192d00701ce309a141cccb050640341458a76851f0c9c09a428399960a0c075802d0af610e421f843d200e4024802828f04360c1449f83251fe612849488327a3da22da192c02d19960a0c147821b1c6638c407e8327064a4004a228c16851f15ec2b5843d200a10fc8048ccb050603ac01682551ff60a3c800836b0d260c143398ff28af70a0c0108027005a031c12a8ffb050a0b247fe45798af215ea665cff9051a3fec1418ca7805a0952642c2832605318e0ce88e10636400262cc741123525de0c8897692cb2594613c1451e7d298e14a84a10aea298a60bc28f1ff52fc614f930a85ab01cc16a4b9da4ee136a55ec3bd121d099e1338ffa85770a2c15d4a9789420ee2543c145001a3cfa53bcffd0eef088c7ff46e7a7023ff228bc0d727a50ade80183730a2d082e11286e71ff900361138ffe801306641838009258a4a7497b800d04150026003800922a1037606e8283054e0a8c7fc8ffb0eee3fdc3d591f1056d29d6141829b053a3fe480081bf060e298e10586a921a5293e7f983252001282e14282b6933f03eca45467d8cfa019a4c1c14502723fca468c19b032e23424bbc42523a125ae3958ff692cb017c07280c692bf0f1429990068513063c144876c92b301cc14792c492ab10e4299852692933ffc18e8ff2928b12aca70493f8786402a468c8d11fe524c62b8900a8b27035c03343b58b260ed2491cffd045e3ffa48dc0dd08990ade12c82b6920b0c747ff45178ada400c28b83bf1c46164e99b85928e5f0ddc3c5872f257e388c1df83c72006110479f437f88760dfa3c1c07327351dde3bb80dd052a0f1434147779e7e1cae1168ffe8dcf402c2e1c28b01ba170c15b856d08461b9c3c18abc8dcf0a2c06e85c3056e15b41e187770b5a164a2e1c56d07860a2c06e84230dc21b7437392bf0e561d0471183b90b86233c226837106ee140c1fb900527a240221b0cffd051603741e286831ff20d84475c21f1ffd0d867fe900b078a0a2c21180dd1fee00ec03386850d161cac3a083610b4e233a470c13901f204fc7fa819711bb12ac80448d18ac63fd2466c57506e610c41dd48c39cf2526245fc2c90bba039c11d48bb93fa069c65348b1858a54c2450cf7719cd225e65b835518a921de43088770b5a2202445cc27190a0d4c6094881981e33a41a98c7e90ef16b4438c871177e0d64612487186ae0d545d447bf984e0d5c3df486190c2298c53b8359152d2186a578a7506a62a1a42dc1770475215ea2f8c1690a72ef41ac8c2290a332f44ef8111166921264248983021e25e2424c1090216293a422d2751f8121067529090906f20dc84a83fd200d20de20083f9200920be06c83288287050c73d4829a7a20fcc0af84de904b15c42b68ece90434d04224481d86f20e9240dca0b021e267a40bc3c70f852026087810b1349201e1aa8357174d1ffe29280bd018d1fd61ab8b9c8fd72fbc62c8353197d1fa66318bf906a6332a3f0cb41047e30da3e5c61d27ad1d1e3a389128f7f0d545d547bb878a0ef47ef4733878e3faa1d3c4692705090e2d285ad1011077e08e834b09ee4eea089c017005207ec34383a68103118c887401f83be1f64040801700ee00a400f802b03be044c27c824283bf020439981df0fd5020639980810f7e069c40b4081810203443e581a70f751f3e8d6920d23211eee3ec87ba8f971f1c77588650fb21fd412088b48103) (ReplayFast.packedGroup 6 0x260a0adc0fd02b640340068f3f052a1b9c2188003878e000a0adc01f001a3cfc054829f200e031c06d843d200a506439292770dae00ec7fb821d1ff21eac133415385164b12006c923001a401c073900b003e017c0a9815b201a10e406382a9054a0aac7fc8ffb20021eac97b86e1057225aa0adc00d200e402c3958441056d054e073900b003e017c2b8856d1ff24034154930a801b003407cd00b02a63fcc07c828708460f0c2b8891b0e7a4afc97b869482a70a1c06c900b031a108c1e1927281f30024296936f20110376806843f2012036c20f81c303963fdc7fd828505aa2344011c19b033a293a008d28b2506008c0088e22815303a45f840a7803e402a004c02f01f23fd4004841f085e10a41539008801300240ad900902ca0822005c9310015002615d83f51ff202a47f9828302a6029c0cc900d0aea0024800829d05463ff47fd80dd0f56401c36887271d66233480291c72005029e06282bb07ea3fe40ad900901523fcc07580a701b603648038ffd049a0a7c14c8135201a3fec35585751739066615d83f51ff202a47f9828301d60aac15290011ff606641838f3082a70aec1fa8ff902b6402407c8ff501523fcc14180eb09b2401403a820b064a403415590010332054a192c20b01f23fd40ad900909b2401426182bb07ea3fe40548ff3050615d40048eb5200216841518ffa8417031415d815b201202a47f980eb014e036c06c90071ffa093414f8299026a40347fd86a527d6082a15dc3f51ff2056c80484990412036c06c8165200e3ff40628533049a0a7c14c8521201a3fec2ba84db24d2082a104c0a91fe606341fa8ff904120c1415d900112620fd47fc82830f06382c7fd420987ea08247fc42bb81523fcc1fa8ff9060e082610482bb12620a0c1fa8a9f1ff109ae21d826a8413056c80480f91fea00bc062820900ea0a9e802826b89b24f6a104c3f51ff20a0c96292f704124034152892d1ff5082614185750411082e07c8ff5098613643c5900482cb008401380c901b6031c21b900682b7056c7fc816501b229da0b2c20b04d60c14016815b1ff20a9c10d8e0b1ff601cc2b580a91fe6066c14186a30e4e2a5c0b294ec84d7056c7fc820b054e02a47f9819b09420a0c075826b253a01cc9ae8ffa84d7144c192420b82b63fe40108027041609ac06480db01b2401c7fe8bf105360c968068327086909ae80080eb01523fcc1059291253e056c7fc819b09420a0c94e89591ff60a8415d420b82b63fe40548ff30336128414183050eee3ff47ff80d9044e087c0b28f3f1fee00ec033868b04164f4c393856b24b10596113900b078e3cfa0adc26b1ffa0cfc806857502ca02a47f9815b064a10d20b2c0a91fe603ac14c829d1ff64004183816525210cfe1358ffd01523fcc0cd84a1050603ac14f851305764a74192c30506c50aee01680730af509ae06c815b81523fcc0cd84a1050600b40058575201a056c03994091ff5056e0548ff30506066c25080eb253a0c1415d400b92ce002c1dd40f981f2056c80680a91fe6009c14f851312ca056c80680a91fe6064c0388283083e10f421f84390d46401480490070e4e0ddc250893f076503e60548ff307ea3fe4135830720020c147fe80f906d509ae7fe80f901523fcc0108027064a3ff406c815b201a02a47f9819300e20a0c075929d09321284804843f12aa149c29a85dc81f303640ad900d07ea3fe40548ff303260a0c075802f018a0aac15290011ff60c1c19f80f90e5e09aa0adc3f51ff202a47f98193050615d4218857902b63ff406c8673060e0f8c800415b8af203141fa8ff90aea02a47f9819301d60a6414e8ffb200206fc53a833f060e298c24c88030ce6402436480db2512401c456815a8af30fd47fc857501523fcc2bc8693086a0d8e183836320011a4e21883f51ff215d40548ff3032601c41418ea70d4649dc39386730046004409983ba8ce710c40548ff303260a0c03883f51ff215d454f457988620fd47fc857501523fcc0c9807105060c1454f843581523fcc0758021004e032406d80c7200e10dc21a90090ce640121fac0a9150e3fca135c071067e09aa192c41f08460c9406343e3853a0a8c7fe8ffb01b21e0a006c00d1ff10aee1838929200109360548ff30042009c56b80e9200247541838ff884170a0c3968ffb00e64f4a0b2c6a909b503f63bb8ff881f31acc97b8ad8815302a40b2900d05523fe407c82a51ff606fc1418931040903e60548165201a03e47fa82ab20020a947fd833f053e3ff406c80fd018a01c414180eb005e1b2497b92890e5e4b120b2c20b0d9202a40b28ffd05363fe414c8ffb037e008a105c0f91fea02a40b28ffd053a400414c8ffb067e0a6c7fc81bf01fa031414180eb005e4b54944824d02b61684349416582ca3fe407c8ff501520a9c80080d901fa01c414184311d4e1b941b680d90575059606c8165201210cc07e80f91fea01c414192c5257e3a9c93b857500462a7c00883050776126409f41658862036407e80f91fea01c4141857507e903f607c818b1fe902a61f1900501524034013802102ca031c064820b1ff203e47fa80fd050600bc2ba8431031615e437143e3815240341058ff90aea0f8a054c0270042059406380c9015240041058ff9050600bca4b856b20160f8c80283ef07ee11641b59007060a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a5a49ac61d26691eee1e187ba874f18341d348cf87d254da213c427119d06560ef8e2c82ab06540aa49318852477a494c42315790a7e316829e924713d4a1541c9839253d248dc0372a01245e31694e289af18d426b490589d23942475c06f20292386071952491bb0d2ca4441c5838a5122468c64b269d233630e9204915f183ca4948ad8c8a41ea26bc61309ad21ce6888d250a06347a42dc85b0471215602c9222881b015c1bc840d074514c62fb8530906b046c08a840a903706a40d989dc8e631cc45c081b31665200e1a9878a8fdb0e5c20991fd0c02152ca838e61239d1eae31a83008e5f04cc39747a7838a50223cec627252a087c875472f86b20b44a6e4411869a254a10bc1ef0ad2029c0f382c50cca021439794830dca1044a3e41d5842e07523c5c2d11e111e1e30e8355269a442c3304783820a5032398cb1f16661e0c3988b95171e2d1c25a83af16e11cc63988b570c6a1e1c180934a8f071e0c2b58b9706aa1cc45ab8b470f162e5425a84b716e22d9430e93cd0e8646c495b8661069a14249ee8b788f172e5c1aa88350c2649348da863b08661e8c38b934d035e068c1458f228e631cc43b0478796661e0e0d389a08eef042c7b642b98c1a0ae23b0c66909e24bc2398c5330cd217543988b9509fa16c447c8b968e6f0e5c8324731896a13f43348b710a6612dc5b28b470e6217545cb85b10e6e1d0c7b791f917120e1483247378c3a245a398c5330cd21cbe968843f1d851cae2d293928aef150c2d9857685a706441694727997e04444f046e78a9e0952372d40904f51a460f792950d22484a370c4950b251b5e03992fe8107016c04146d182660c42359c05b092a47dc09346a9859e0baa34ad0ab028a3e72349c5a5154d112621184488d1729ac97a8ad28d133b8c3d786eb028208fa342cf1b24491a0ea69817e8cfb042408789d08ce72c3c17686118212043c4e045e385061544904801b0241021633280848b871ebc9a3875524950a3e21d828e8b27016c89b83a48af701fc12d8ee68af3006c01681228a6b00b4018922d1ce20e92290cb43071b2ce41c68b3a8a2b016c35345139036042c0848b6289b7015c3534435986e06cc60c43f586a60d6464f43e387820eda1ddc42b1d39056e0ad842322c50ede36688b686d716ac2d38df886c704ac76a416381e6058a1b0c053013d0d7619b9230867f0cfc277835d035237ba1aec33f09ea13bc2d381a91ad50cfe27a8a030b4e2902193c47908ee4712192d46517710c4e1c083f285ab13d44a942bb8cd246f215cc669115d0ade2d585a51ac10a9e0f690e285434b6c90e90e0853b0e6448a41e583ca184c1508b7b053a374c30a8dd90c323004692858f26fe075c0ed94cd15bd0a86309861918020a8466b82d9066a38e4152c1a714490a863098611126a185c6d58619180218546ec893905b20a7c10a83350e6e509214fc54d0af90a763098619180218549d98dd883cb185c30a86190c26178c30889351b5630046ec8939053a2dec6ee829f252a41940eb805d042a029c0f294e315be00cca3f813705ce0cb43748351062631ba14fc61321dd0a7630c861318020cd430986151bb2171c2e48619180224e430b8dab126a184416c8215065e538c09b8dc9284a1fb214cc34903d63872147c37927b50a0e017801d0241099e085810f133509361058a0502122d72105c10b021e2662104c07d00c60aa457542079b52140c6e341cb851a1e0a0e1c11102cb491424341538c8a13ac0a6c60f23d103f61a58e4281f3169463a40dd86b20b440998eda81ab0904a8540b181c60272053c1ef2529008e09290f8802303640a9400d8c9e4412005c0db1c2d002625384ad0399000e00180f8800b14b428a4003801203f4001800901d2401c002849909564024211819100160a4c7ff8c85200100267fe80091ff2001424c88dd050e10bc0c8800b8006032400540098012241409c4005801204ea001c009000602c4002400380463fe4498800d1e7e004414380d90006402a002c0f9029a03e403080a7085210bc80280052011029e00880231ff20a1c06c800a800b029c8038437001a3cfc95080050782257c06e40058022008c7fc8287001a3cfc06c8683201a402c15285711ff61eac368928b0e4e1a141db800501a903e67f9800d184d0376801840708b9029e008802301f23fe2011c011055e003479f8023055240340538361200d029e01182a11ff60aa4806801101b2003479f900b11d63fdc1948a0b0b421b84802868927720d74801402380c6008c80392a1200a008c803806301ba402421b80a7018d0376011900700c6402c008800d1e7e007c0638439201a15b414587a702ca3ffa011c0630022003479f900b003e0f3406381c30b86403406e843f087a086c8049005060a008c4a484a1051e22dc00087270d16056a0e1d00b0ad6003479f83cd0022170c806843f087a4024802941903334afc39e879482cb318c0cd8ff2802300447fe415b878a164a008d00b01fa15c40068f3f02b601840318ff301a63fe41e381650332215418390011ffe08a47fb803b00ce1a140088929201906660ad800d1e7e0f1c0318ff901a60c140cc8ff704523ffa0b2c00d1e7e056c1e380631ff2018406985eb02ca0c14317832f04523fdc0ccc207007619f20b2c15b24ba003479f800928b2) (ReplayFast.packedGroup 6 0x18ec3d187170f324d1c37582cf06aa08fc2fe8a4f269a0d048da824d02a206bc285828b037a1e3c2ce86d687a726644d18995131a26443098a4f0c7613f43cc86fb12260e1c3b0899286b7069c040420b8102069c1a68349134a0d2425a834d0962012c508835b1446270c0f2820b12190d6e1ad827713950d6e0cf93591051067e9228f0e810312c425a804b069a0d24040819f13a2277c9ac898e833f12c459b819f255e32fa0cfc4b519e902061a4834d12b2095c0408b2b164e2cd4085887e810325644b48cd5197a20a4615814f08c602043a1874b033e06943a992ef0d7a1bc426884cd293238fc354842b06b60ffc1e9496992b2184c084890d215e30724acc9d513a2277c87b898e90535484085810916cd1fae1ab835515f51adea538b2084970d4c1a1421786aa0d4c4dc4095994a0e1c64a404b8496147c28c84fd069a085c318804b08e2195c41189a10d6e1304367833929b62a5c04a41c38716070a35bc7eb04960d3428c821710524bd435b47eb8496146402587cc812b44441a688cf28fe025404c81ed04f51b162d28d7c8bfb384c4d3426996fa26740d68b2e8497085c238834d0cae1f741ec8e88842f012c1a6834904d2085c2fe824b06a60d544dc87eb17ae070c1c2838b1eb221c2125c349069a012c1b286571342092c25a833d024a08c2125c34d220e17f410b8349069a012c134865703660b3c362824b09fa1f740a594cf12ab1c0437686f705d21c9e0a094948d8b069c4d845fd842e0d241a6804b04d20d943628b1113160d542fe81ad161117f64c58b03096a04942fe46c5842e0d241a6804b04d21c9c3628951834e2692393c21706920d34025826906a60d940928727096a268c2fe8b668e4f0d241a682170e4e21460d3899a8e4f06cc10bc349069a085c4c78727166a12d440dc1a916591c9e1a4821715fa2cdc1a6804b04d21b1630f83590cae493431d84fd0f321f749a394908bfb0cf4085907c842f0d241a6804b04d211c432b85fd069a085c5e289a9096a18460d48bbc842f0d241a6804b04d2085c36284b519ea517c30846c58cae085c3ee814b06920d34025812504d22684362910706b2187c98a87070f6a197c2d88084842f0d241a6804b04d2146410b46c586ca0cf467a945f0461085e16284fd0ca213042ee821708861a2429787652362252467485a519e51a267f08cdc8c23012c1a6834910a22f1416786570fba052c90d83428bfb17f44d492af176d17f630c863b121a1e643cb8727268e46c41ac931513064882134c657134209a46168b9b0c3e2c4c4dd82cd1e6e30ac25a81a9184509a6134831e8bc706b458c431f83660c260d389c484d30d9425a833d04d22bec5d08baf04ef1844857426984d2069c4c64269824a0b34308905b20fa0c241ab89591915092e1a982d10d121f4a025c4b3009502568dc935d0495012e32b834d04d2268404a804b119e11c441186550c9609dc26e84e312aa0ad4016802128d2154410a9519250e0c7c2c0427784ee09a423882c5122a194420385dc84ef0d3402584b1020a02541a4864b04ee16944b488810bfa0bb417481d7059653342f189408bfb1bc43d19225220d09de1a6810500960d2451287310bfa1bc43d18277103637b22fec23f13920d8e0d38c2884ef18f4912858f1a8102561a4833d04d211c41a68657012a5454271891507b243e434c84410bf90256134834d0cae26842388651012a245414e840721f24ef48ed4231a0fa050485c409584d2012c1a68657119e020c53a84b1012a1f74a84815e812b254485984710cae208c2548a97012a107422c8651047208242eb409592a20d341a486550c96025404c8277018e04841188213005a4a6ca2d4269896620a4238834d0692195c2588269092e041435b9107244a1e643758363047e2c940d98b5286c726fc60d81ad188909a60258657069a0d8c206837907464dec02886c504d229de9ae823486c711c41b1895520aa125a35bca01195a06b46b4404b9eb20e5c32b834d09660e5423886550c9612c44d08495153e147c254804b0c0e0ad49e88ed480970e5c1ce834d0cae180c2a385610d6e52044aa802114ee012c1a486570ca243e419e8a9706660844543404b869a195c02591db152e3adc13d4a9f8cae0d344d08f4f0bea41c254bc2bd05861ffa53ac6571c0a1a6420e48299052169c53a4a878b96175a53bc34d250e49ec7238bff04f529d61a684b114d7206c66e81a7145525ae0eb8f5c905325ac7ac83f708e20d3432b91f712aa0de44144a63870a070a175cef305d5293e1aa924c92d7169c1a487310b5625ac1a4834d14c6426c25a85a7149e42bc6cb4a4f946a366463e8a4f1a69298e2d385ab1449293e1c381c2944b3394505c1b31bc5268625583d90fb922065058b7c90e321c4440496b869a0d2432b896a9307052c73a496b8962441c25984b10b5625a4309898312d613f43ee814b1342282e0d98b2e934316ac9128799268e26844d381a9138d269e1aa9498934316ac8d4498398e2289c8668b7c92d716ac92692250f421dac4b5938906aa325a4b5c5ab18724e24638496999ce259e0d98de492cb17e42f885ff0c0a4f9a07dc0fb0279257e30185f90bfe18140e894d092b33cac590495582be138a4a4c359244124fe30c861317f115de30d8576867f13dc19f4939885e)) (q (ReplayFast.packedGroup 6 0x511c73f45ed859a187c1ab90e10f5e1ec437586f70bda0c3a031c00f11c6018c2c085b1001e224c2f091b5109e212a53ac2cd25e5247e2d7943a915f0d4ca5f9190910f0d3413c43a9869a0ea2060c6690299017e060889300be0e14443891f115e298e0d38f3c923f13044629155020a461c0078061097a126448f8799268e1bec78788cb227e1464238814b10ce3a24125884a923f003c8d692251096247c8784887a2aa041406091871032221c85788c4910f20640609187001e43ec8aa8105001e12c4464888710cd22be08e834b2a0e14c630282fc80bf0304531915528e60184031853112c2008402f8495299622bc25e405f80c2017c4224a6380c2017c8aa8a63118a12544224a63a2aa04140609187001e212c30c8fb8818344440604839896e12cc41c40c181820da44498063001e212c47183570cca298c32186272a0a235a367d3df0d9d298e03180612a2d1eee02d93e08f6f1eec3db8fec947b34cc2d48aa2945716ac6214a1d988a16bc53f4a0f85a20b3c58441b1872e13d40d849fb805e00841848cd11c3927ae27c841c93af378c1208c7093a34d7413c49cd80f2031a290c52116c20e1c5aa415582d605524e1c25920490baea46811105d527060378075203926fe5218a230a12286a4dcc14f28290ee621883b8927f185c49f499ba356125a38dd0cb06da42da1c7c71f0e360e3a214c42f085243524c6c4651965260e322860708ef11e423b8032851b116c2ed4249837e0a341244969831606348514331831a062ca7b406786623efa01cc067123600e40014959887a0fba13bccfd1a920e2c6b6420b84ee082c4e647298a0213fc68e45e1a35a46cc870459da336453c2d09194890b05fc74b926a863f19a42788455019b177420c80e101990c2619a8e1a84cf10ec92b802f27c5033620c80cd0829070e57a941e80ff0e5c7ac404b80960d34009807f0e520256328859c80ff069c03f40819bb6169c6b1404b80fe06cc0258081069a12cc03f8267012a28746c28c651a3e070c4ac8dc4812b12cc18481a70bc101fe13380130102012c1a68657063e308c66689d719be053c2598cb52406044423186e90dde1d4c35d87491c1a38fc24283d100fe0e1420d8094863f012c1a6826700260c7c66a89d5184212cc6598969199e070c6494969863e012c1a6801319aa12cc6598c2113aa099c4acca631eb11676162859d0bad1a8667385a519e10c7e350834d002606a418f89de8d430d3413393cb0e961bc4087823f0d41252e7798f0e910308f41a247d58faa21440d4898e90a306cc3eac851165916761a6865103de16747ac47c7835a2e0a3b2c1b314391ca651a85a5147d1786503859f821e067a18fc4b313a1004e1a6801304ce0c7c3e3859f0bc21ca405389d90b1e4702394c94b13b51786025859f0f8e099c18f80130bc247042c6858f0eca1f540a787288fab029c6674765869a19442fe8ce28e53194405382c519d217742eb8501088616c429791a10ec917862cf87c7063e099c00980810bc216342c78cdb014e33622f0d0d119c1167e025801304ce0c7c3ea81ad047e1ba49778753010224342f081e5029e3854268859f0e511f561338013063e08fc37887a30f8e0d34912863d248e163c51e834d014e28da3e3c7c703661f52404cf1d196d1f561a687c70352273a3e3c081192a099c18f82cf0026012c3e38809029e1f52404c081069a27aa3eac1e51e551f1e1338013063e08fc37492ef134e02046974729934e37ba2f1c08d254a4b2a18fc0810bc6308c1a6831e8bc70d342f186a1835226ea2f1c34d01020c7a1e7c7f5187d099e133808106920f3c0d38b2c879f06a4133c349069a02044cd81b3131d004e1e7804b069a0d2400985e30499004e1a4834d0102004c1e7826703662c9a2f1c01306920d3404083cf04ce1a84085898f021a2692133c26716bd0f3e325865706920d340258081020a178c00983cf0e62169444046cb933a16ac4c9442b82de05a481043cf903211a424b94bd1d160e741e786cb08550f3e584898b035a2bf2009c5e3020a012c1a686570c96004c1e7872908d2125ca5e839d0f8e224c215810913511f1e08487c6885751fc4a08e5b24be10aa394c34d002619f21e7c013069a0f3c08489d8879f0d3400985a5021227721d6c0d90dad04362808a4e802706cc040834d021e041432b8109140e11a424b8013144e0e5c4fd85a71455004e1a68081020a1a8408485e31362043c50389eb035e051c32b8469092e0e143ea8107021a0b3c2c7863d21021e7c0eb81d90e520f3c00994cd29d5004e21185ab075a004a350c081069a0d2440486a112b204244e24959869a0d240d988088d430d2404081b31631178e1a4834d0d42202404085e3036627122f1c349069a1a8440480810212178a404c9bb02122c4a3c7c0a7196d1a861a680810d420d6488346a986a61a86168867382823b7a2fec1ef058a15a42eb859d83ce177447086e48a173c041b344cd901228440848b688857180c3008103826e040a1ffcc970b4a326a1e9cc930b1e333a1adc5a50e610d060a793e9047d09de10586a0842f07840f680328417085c4f08359135105464fa858f146d0206025834d0692095c25a84b10102082c1ad83d302a2288c4148a0f033e272a0a8c6130c761e64375867302a209dc4e041518c26) (q (ReplayFast.packedGroup 6 0x3cac173810503ae53342608bcf853a2ae25cdc5c902a208545e78b9b06ce12aca8c4bcf842a054448b85c715564d645c484690c1a17242e38215122e18bc00f902f14c60cfc06383b100d22ac411a8bcd90aa125a0afc4690b8e085448b801f093624141f7902f14c639840af4ab180ba2ac25cdc2150bd505460a889bd17362f1e86f8b2e973705444de8b8f975e2ee42d891b506aa2c7e58a858f163526f610a862f163d05460a88b8110ba08544de8bc7244a1e5c8d88b9b0c5e46d49d6835107a6273c27384df29c251524dec21509fa23e42d8858082a32e3c0a889bd178f16c45dc49bda36a0d540d389c70b1e26f25e2c635097905460d38150971f21743348b8f0b8e114c2ea4b8f90ba19a400f8bb90b6217245c788f909fa41dc22d80c6971f2e3c5e2858f16d12f168d787990dd637e463f8b0f03ae53349a24bb9842a160258fc2d9066a2c7a5a0cb410b1e2df25d9cb3b0b1e2d825d7cb4b0b1e2e325cec5a516d92e6e661858f19212e5e66c858f19292e5666185a5198d2e3e6dd858f1a392e26687858f1b352e0664f858f19d12cce39588d4963f0cac943927b286d2aae98d8fca93eb43d49988b87020a0c224f4c1170065273e30094d892bb2c3c4ae934c9287052ca5c400f822a003a46ad42115252076078832e903308340f182368fc336545c392af14611aa687093712861170e22a83a928ce1fc402e881c8a2311cc3a64435870a0414a8343f586b230d4280814f0b850d0e231941d047d04be59380dd886a0f3c09785110d520374912924d10321e643cb934716660d0c4f4814f192606b468f40dd8a220f3c91287990f2e4d1c3f08b33068603741fa4819983226f40d68c36825f10d426085110c320f3c35492250f321e5c9a386f30fc20b4498a830f025e052c4e7943d029e44fc649412f834e04bc4f247e19832069c4de46a993ea069c64f4511879e2f5c5e789ab1766493427e81ad0b562f343b08bc6886b0f3c5b385110d5210d440c87e1192a48944a187970a022ccc64948c590e614042848d128fc30b4427b91ad1dbe1e640a081b30dd64d1c3f094ad06960474a06481996ce10d41e785110d52206406ec94309fa03743b084b119f1206606e8b1e886b0f3c5b385110d5230e421a924d09fa1d8446246a9993e1aa40d98d2e8d5330fc1688edf026612c468e451196ce18641e78aab10321aa42888c95128618eca1384fd0a021e646488c93268e13b485387dc8a2314440d98d048a23059c097c2d10c3246b44a185e11dbe1e642198191028206cc06e812f268e4cc428894ac8d5320641e78b6715561aa44a184fd0ec21f22354cd07192e23542958d330c3203744a185e10d52064421985b9035e4cc4a0b4aab987e34dc8d68799268e16b42d583431556340c0a58b79869a2dc604d84f903092da62d28d4096cf2f3c5b2c5a517a52d5e09982d106b22d5c7844b3386b246c49778b3324412d7609994dc96af1bd47719347166713f45998342968f04cc2848ee29667052c24d486786b20b4430985e1235a1e643cb87a3128606449a386f30e2e10cca85830d269a03640e547f589f2219a1fad2011a410f3e1e78bb3079e0fd460c43cf879e0d4c3fa8bd6964f1b3c69a4b1f896234521fec4690e990fe61fe8b1f07f60fe48204b1fa2d6100482143fda08a45cc1fe916c96234864581c10512552beea7783a28fef0d343fb4af5846e08cc575c0e523b52b6608e830895af1a642e7449f893e2d0a569c1d713370b141d4400f801e266a4e6c00f1399260e007898288ef003c23b4855801e215210bc00f042d20d600788348fdb003c3f643b1801e0ec2193c00f064d14d600785348817003c205474d801e1d3255ec00f254102a600780a8953f003ca3a4a97801e396a3ffc00f0ffd2a1e007952294c7003ca814833801e20ca123c00f048d237600788dc933f003ca294961801e52aa48fc00f29092446007905e889f003c227490d801e51fa471c00f2849112e007844a91bf003c72348d7801e3922469c00f23c1031e00780c68067003c01948cb801e46aa3c6cf3321d1188623086210a7e1e323e4c5ab0f9123261b7823d055e40f2462c5ab185d230697a8bce912716a469f4867869a026c9e7818707a24e92427ca3d109716b43494839a6b22d0a24fc49f215d206661c85a518750d76488835c8fef026c13f445f88be33ec3e4c5a519fd1b3e2d28d3e88bf16ac2d38d3288af2f5c9808aaa87cf343422b8d348767003ca1942c7801e0464a4342bf801e026c1d482bf058e13e40c389cd08a2519c1f3913d005a492207ec99f0275018e087890c80c3047407e86052a0d017e098819d1dbd00962748e26802b03bc00a402188460eca00ac4c302ad003e4498a63001e0d2c449860f12c2399ca62400f80c6003c46b88190042017c030810502121f24306800f11be185431d87970f321baca618867161e0b3c0eb801502f6230448f89610381005627b860d0c2a003c4b08025002a234c29f81db0cf21fdc22f834d05760e8a030c00f00c6235c01088df0c2a18ec3cc86eb103208fc433405f80c6003c46b802111be20649ac88c48043017c40c800f00c2008400a863f22b620e442588c5024e0b34a08810f0dd21bbc37987491e1e232c4278133119212d423886ce909f188c03090fd0621018e0078063230e) (ReplayFast.packedGroup 6 0x182c00f864508e2260ca7782e30e1203fc62d45b986ae17842dc924c96cb19a49d8406380c62f123e7cce91bf22bbc63f824184821f3a2dcc5b916c9018e031867300262e260f58a77858a22c4140869914ed2d968d687a30e2e1784219943116830644973406380c62e245d78b6500d22d046074b6580d2163c5eb8b418c320b3479640638ce62d940318b41244a1e6437587970de62d843938b969683018c1628c63165e17842d885d70cd206cc5a0406380d2184c5858be900c62ea25b2c6730b1e48943cc87970dd61bcc5b28bc71766323c393c72724312f1e5b28635058a2f1c2f085b10bae19a42604bc7978e318e0878c6296cb163c0348b64992b0ea49274c938b4a16fa642c63500d20372339c673190a503a339cc850ad619ca109c0b9042650da339c06918de19cc5498867150119ce2d48ce510ce31ea22bc673175e503c034858f08ad32162c7884a8ce732144258673168532162c78a5b0ce701a43098c6f059a3cac46a83570ce531be53785a91819318e16693b6987f171c2c04c31844208b41974c2f869a3932616c095242530ae22885dc97e341cc2b44b8188ee13724fac1f31c3907d69c281f5006521fe07b94ca865b15242a584da82fb0d2c733406982fa19a4196926f00d227d40be84ef09ae0cb431a830108aa116c04f82c5012a3d22196c9f500d205f4334832d0baa21fc4bfc4ef087e20c243fc66925fa3b0a26bc019073a2b6443f432d80d205f431a830113ea11541968bf103ae4bf425884d700d20cb405b858d170247bc084897e97e315942fd8bcd869e0ae205bc0b7177335d42d78af09703292c2d78b38954b34e42d48aa495b3104c305801f23fa18042fd85f5179927d631a8069060205f433485fd178a2e04034817d0cd227d499085d50c6a0c0497e8c2703ea0cb400f85cb087e40bc54b8ad923f927d6034817d0c6a0c0497e8c27170207d43348bb90bae2f14229845b0c16007c31889f5026e476c0638a972526546c8fe9477179f0c5c7174bb988a6007c1d840b78b4e16a405b4b8182fa01a431a830125fa309c2b4832d15b30e149da922515b21e624fac4551d0614cc74448e191c227d256cc70d13f52b0e58c8355165928f691e89fb8df6121c6a549f597fe0384a4d447fa4a211fa10cc62f0b9208642bf49db997e278494c8b3686a3027499e949a82fb01a431a830102fa441a196d385003e0cd416c81f3239a159417f854909b6474a0bec63500d20c040be832d270a007c1a889db0f9a104c0b08033177248943cb91b10c6a12fc81784fd26c227c40d68d2a93b732342d38c9a86a318d4034830102fa4e1400f858d0982104c0b088cb121a00cc4ed86350c2612fc318813713ea0d441aa8e870666088c81784fd11f216c42ec844323fe31ca4edc58d13b606a466d49e3834e53aa4bfc97f0b5e278a4f7c9ef1a124abc5a249f5a49a13f47444709a3fa1c242b2496191c2176243fc01f0ad215941ce8a969073007c2c2470d909216a499c458580662a5c1c9c39323f90cb631a80690602007c26084bf072e06c4318856923fa01643a28a97026e40bc27e832d06a24934883445188b21144063417d8c6a12fc31a806920ca4a5402e85470c5e182c00f857d02fa1304209846912c20fb454f86472a1a4a1c9d791db0e1905f62c2906480d32f3c0be860d185e01a432ec669058a07041a686450bba4d44a3d406980d22f3c0be8c2b185e2b645c0865d185a20e42c68b43154630e4342d2250f461c5c3cc934706aa1a14a5a934c90732fc45744777958616bc6a3465d9c1e19720becc2b02fa16346838839053228f20bec17d00d230ac5e78df51a6236546da8777235e1e643cb86fb23624f3432e8d6c8eef36543bb8a3082fb30ac5e7801f0c6230bc4fa858d1a6e341c41c860f066a0b64184834b13f604141d9887f02fa348241cc58d107127d6617863100d230ac5e7801f1bea36543098c310c1e0cd416c834b13f638e447189f51b9a05f632290c502f930c69ac8b868cbb184c334815108aa16c4a1a865c985f01a46158c2d185e16340d389ec985f01a46158c2d034e28c2616cce30b1a325a615c58f00d21624614c5a51a71309e334815108aa4d0c18f4c238b522ba260ec5a71ad9305e57485a91be12fe69049468979f2f3c5fc858d182e349a60cc525261210dc2ea4c1783662fe42c68bcf192d0ca691287a30e2e1e649a383550d0a4d341be91b5036a166c1944bf9979e01a467181b31bc12fc62d78d6c979f01a42c4858f19322ee60d98d289737139c32c4b8f88d212ba5c0cd370b1a37d22bec5c70af927a6306864508d6181a4e6c36b1ae5136e08f89e887a742fc0a28fc482bf105426d841882a319a4725406980d226f45c78bc680d308542c0806902be05445c08613042a245c4e683d321ea12c45cbcc8f0b1e32da4e6c5c90b8e19a489f817d07de4ec416489cc82bf2e0410a8581172e05449128797236218d42d888f9242a13f41e9815f098101a60348bb88e9b0abc2eb406980d205442d8874d236a0d549ac84b1112e163c61849cf88b617723a6c4b126b22e22034c2150b02054410a89170c5e18d400f85b10b8e17245cd91b506a23f2c5f89519026e031c1d889cf098218343a68069046a215410b8bce97e3054491287990dd6184c10a89170c6a007c30282cb121a)))) (q (q (ReplayFast.packedGroup 6 0x18f2136d3991311083e31a84bf04ae18342a28635067a004c16286690bba175c78291590a7214cc107826d22f6451406c819100e60a149824a31821227be50c89dd100627224edc05b12e524460ef8910937b007404c805b233d26367ea83c123051fd652081a719e515162a283491711151671289bd0a891f3e302846f08da238c17f478b86ca004c43b91668a8b15143348ab902a23c449d885c7076115162b58b3300c615142d287098b5a1b260d98ae48a8b1c243e7428f80d60a3c25742db85b6136c14e891e88cf0d643c54311931a32c2102c3850fe907e608386f302663c2418881bb05260814364866f0a8a119c33c41e98ca209e2030c11d00c2541c0fc81e88bc316cc2f0496384e6258a4e8c091018d26d658792db175126aea88872d04f1219e2d28866812f0d3404b82a69117274411a47bf8f7e222a4bdcd97255e28ca24fc615093d25e600f81f311b9081e10385011b5d1f3e3e78c0e86a301541a8462d82560bf2163ccaf06a6313a07cc2c703e2078c07c42c7869638e41818119123d03e61a582c7123e0bf203fc0f918e1018e0318a6f0b4a29ca031c5a90b5a3032009c06900fe1b9400980630c5a01fc14f801300c618b4613806300fe004c31685b98b7216a455081b3151116e669581b3193501fe00980630c5a007c03f85b90fc307cc339c8dd0aca180c9e045b98026018c2dc862d80d215f61a488b103d60b143968445888a0a0224fc6170c322fd203fc0130b1a01a4339807f00c616e427a8397036215a408b8ad888af16bc2d38af0816f35d44bd8be080ff004c03f858d016d01fe3e68013184d018e2be8063002601fc5a285891686115c7ac8397093e238222bc57d27da01fe2be80690c6a0374031801308ae01fc2be8c8488af15f414f84570c5a18543f0462d8afa004c552457d80c6004c31a858f0b1a18b45c383010b1e16345c3807f0b1a15f2316c58d0b1e004c31a89790c5a0c046f8858d0b1e01a431a83011816186431d87990dd630742c6858f00d22c4460546738ce62ee42d3897b956e32a41208c4892f3018c316801312f201fe03f88e1858a02547ac81ef11c20a024bcc58d0b1e01a4605847f1461231e3348455072e4ec490891d68c5b16e4009858d0c5a186405b87e180c60e5c0d8810517e118b62c6862c8b7316342c78013182d0fd61a689aa80c7018c3f083f4893f18d45a2858906022d0a1fac3f500c6095c034849f1792342c4638d0f0b72323a24fc3f500c6004c034863513de1624162849f012a25e2031c3f50b1a163c0098063069a276c4bd89b5170d276e1a6858d0b1e36544dac2c503de26ae1d48281012e06024bdc63506020d342c6858f002601a46058df10c3218ec3cc86eb215e4b6c2d3810503ae0afc6b6406387ea004c034863500c60254162897983de484c396951084ef0e1c13b462d80d219ca1fac3f527da0fd431687e180d21b9631a80dd8602037233fcbd30b522992316c3f50c5a23fc98b811112f518b60348bc9255e26aa1fac01307ea1eac3164673982216a4538462d8b1a163c60b43f58b1a004c1fa857d8e6216a452c43f58026163403483f50a2623fa1facbeb255e26d2031c58d0b1e1f82009c063014e004c64241e983d2232a031c6730026018c39b829f853e2a642d38aa6853f16a42d78cfe80270a7c05380630c1a0a7c00984ef0cd2163c034863506ca21c416285d70bba16c422d82330afa3aac19e91b5055a303c5d781c108fe0fd22bec06309de19a40348365058a175c1198635041d08ce0a688b127ee01aa107c213067a1b94107823280270a7c053829f002607ac2be43fd8c1a0ff22bec29f00260d2453b44458d3208d21d3c3c3078e3f12109c33d0d3208ea009c635002612fa071c0e32569004e2c7829f058a18d40348063002611a4316836510e2183419e88671dea084c30c93e70c7609f43cb86990de608e40fe93c5061a0b4458f429f80c619fc94a829f03e6104c0348635060219a494a8a9b0b8e0d941a78fcb05710a7e33f929503e618d433f830100c612fc03483650a8e111494a81d7082618b42be8fcb074e0b2c14f9106927f11a427484e3056a27a246ac547088a25e233fc58f0cfe01a463786190c761e8c38b88d5281e19a42f094310b621d3233fc58f0ad601a443386190f9e18ec3cc93470cfe1c260d9870890cf2efc0d98c028e1333644338c708cff2a4c67280d5184911fe30c94a887eb28dc4e38359236903fe9c881f480c7018c05380fe85d71ba437991fa81ff018c94a81f300c64a5407f81d700d24bac9058bb7174229a43428bee81ff018c71280fe853f489498f92b681ff018c9c28a450cd218d4180929503ae41941c2806907ea276c2d880ff127e0bac905873108fe19fc2d48a5081ff4a54832805d0a8e18b414f939f01fe1c2410e84070bb1276e175920b0e622ecc4ed8b210482297a522c63500c60c04034929503ae41941c28a45127e2a6c2d882eb176611fe23f920b08c22dca5d9c5e124164c325cbc5a90e612a6e2eb821d0b01291631a8301069e0d9494a81d720ca0e142a3860b0c5a15f4a868e4d29de1c2415d84eb07e925ee68585a9153525e690592b687eb0bac1fa920b0e610fd62d4920b14be29545298a4707ea25e2175c97b175a1cc417589b692f716a45308a4512f60bae16782ea81ff) (q (ReplayFast.packedGroup 6 0x169c0d38980860f0904030805f03e615a41c285450afa186418380130c6e1e642d486fb151a539c4be43078a8a15f40f9832d0b525302030c24100c2004c31a833d00be0c1c94a81d711aa11ea183c24100c20c1c31a833d008a004c23d84b113c61784883430780c2004c30c86370f321bac02f8307252a075c96d88fe860f18d419e801300be090403086190c6e1e7c3b88799008a11ec37584b1220e12040eb8306890305842b48af5072e07f42bb891088f704945289084860f4b6c40d406180be011431a81ef014e0182120c7ab00bd06960f780a705720186025843480bf017c03085450b4a2ccc2d48ae90bc22bba0a4cac31709018600986190c6e1e64375805f0482504452b405f8abe169402f91ad0f321bac120847b00c2426c90c849e80c309040098635067a11ec7818f050382130202fc2410c32011424c80130b4a22a431b87990f3e1e5c3d086fb0ee246c435685b50a8a338c030867313b2042c24384810bd233a49b085b30aee017c7568307085e05240d283c11e3119ce0f582c5192916d600986190c6e1e643759411165d10d616289aa848310d41208545202616946ca85e11b35090621a85b50abe090402245b59666157e2a2857c8a87169c6234435886a4c9c21a8045166609062d284b113de09040d98ae0886b004c30c86370f321bac21a85a516c24864082909b12564ac224fc1a7133910d60098045086a169402586350426075c95181b309622df221ac0130c3218dc3cc86eb086a0114025863504270b141098280886b075c2d289b5165d01160228bc4885b4d6458542b98f5a19ca107c10b021e2642100c29b043505f69e088dc81bb183c0be40b7834e261a030c5430b6a0802022c0b70c6a037405b80450c6a0ae403083010b4a0ebc5f94061857218d40228061016e083c398830110b2127c00986370f321bac3b78a5f1d3e30342d58be3012e0b141d481d703c20bb42af88cb08690ae602280b7041e1eac15c4061816e18d4030895f00c50ae660585a51821011631a80b701ba011405b820f093e004c31b87970dca0ae43c5842d075e16a4547478b80c2169467183af19851b9605b863506021b943c580450b4a0ebc40cc5a915991e2e3728045016e083c24f86350f160c0400986370f2e20642d28405138e2e1a3c5c0610b4a308a372c045016e083c24f80130c6e18d43c583010f2e1bcc6db880318f501860f98060808b011437280b6808b02dc1078635008a0ae44af830114620ebc2d28cc29463127c00986370f2e10b62028b31138e331215cccc7075e33aa022c0b7069a083c24f80130c6e18d4216895f067a0b14180804505720ebc5ce42b98f321bac96d81d7057212fa463cb6d0b562d3a022c6350602127c20286370f2e1bcc40c8803008a2c7240cc5a51b6901163cc86eb0f2e4b6c0229218885b02dc1a6820f093e004c31b87990dd618d4162895f067a1cc496d81d704f20a043968ab284db0e5c2b440b7885a02dc31a80632756206425f40b7885a02dc107849f002618dc3cc86eb146209b4463847f11ff16a452448c7834e28c2136c73104da28dc90588ff03ae04140bd85af118d28c631a84bf085a28e498b49c7a416011447f40b7885a271c0f9832d016e4eaa3c2c5a7257902de31a84bf0f0a271c0f9832d085a28c40d380b70b4e323205bc1f3065a083c2d380b7075e328a518c9c703e60cb42168a39053d1e164e381f3065a10b4518829e865b39f43c2832c947310b44e38a3110324b82518c20f093e004c31b87970de628e451883af198d28c610781a7146129bea5d8a84865b0cb40bd4a399b7a33ac4018c80946328e41d78a18938f10b4031842d138e4bec0d392f893df16a454049c7885a083c599849f002618dc0d387970de627ba216c20f0c6a0b14216809503de0a042be8212930f261c4d4442d94de083c24f8635025e10b44e38a3114e2127c8668bab075e2e8a538cb0d075e2c12518c5a51365271e39889b7219a2eb2216ca6f041e127c00986370f2e1bcc51889c708fe069c21642b985020ae434c82ac938f169450a89d91006271a518c0130c6e1e5c3798731146223fa537c63512bf12fc119c1eb058a0d24140866909de0ae41b2806b04664b4a488c9e30b4e32a2463c47f13fd0b6e30282da90331fb446345f1866a206215fc34d057d0a36334828c8a6b17c44af41df805214d2002c425000906de06d81b680c324440ef806090ff123c43f4a5988aa475a4e0c0bb14b1234632488d0872715241c9492380e2270207dc32101f511b6236892294d30a1c8f94691812a1a420adc3c502b50f8e01e83e28af70abc2bd4535803614d2144c0d90511002e0c8800a800b064400241b7832206da532d3e328951fb63c287ec94b302fc543478b802618f43cb86f30b5a296454a420f841e18342a28635067a004c78284bf03820c043c54a5f981a16b453941f9a59e482a022c045059a07e252cca7315a2200c5424a518b522122107c20f1789289e53585a50d13289c0d391a90d11289e4ec81b3144d261e0d989b09037206c4c7420f8c6a12fc2a2820f0c6a0cf400984ef130e3c143348a45869e39324c3c20f148a018c47f8109130d29162a2820f14ae15141078635067a004c398863d146e1e6439b929502c21bac0eb80a504da4b6c82389b7010e2f8a51bc013260e) (ReplayFast.packedGroup 6 0x2943288445069238940f142fd8f9e125a17dc389071632840d389f681f303e41ac8357183503e65cf835517690296052847b0c1e03e417d82bb0be617fc91582fd023a12f217dc2fb03e607ac55c40f9814a11ec3078045096a215c1b2866909aa0aec788845502b201ac35780f907ca1a6444244d588f612d417d81f3025e011442b84b106ca0e7c119916085f7029423d860f05f617fc733447b88f6240445885350af911ee052847b0602078a243d193078e3f5a23dd22b106e17e4a054421a8da322a204c5a51bb50fae63c8ce106a63022192c3250fd10e0e00e803100fa260c9d34325864a0d64a328c1e840f081c3fa431fa23e1cca181c58d0b1e3652178c7770b5616b455642d59faa0f148c64279aa6a09e2119c23305aa3662100c23b040208da16ec8ef0ff10b561c3838b1ae108ce1c4838b1a99078e02281c28217137c2728409267e1b8a068c1a9034e337a052c0a501a21f8407280e708410346052810b002e009c0f18123096e042c3ec810b03c6005c0138123092a47340858017004e078c091849501a1042e08582fd05ba04e487c410b821602943338445096a29eca74836503e3219c1b2881a82b319145cd410b821605640f9897308f64f1a0acc10b010604bc085836502b2011442b8ed682b30d94052860f090e17fc178804510ae1c2429b87288217029411980a509de0564181853103e6042c55c4159892a029425b84ef06ca19a4022885701a21abc72640d1814a183c09785b51571029605280b502b21f840f180d11da202fc2928ed721823ba443c8ec71121078e76890f8814b216441b88c503c607cc0f884d5014a11b455c40a5918a078c0f884d5005e125416a92c9014a027422c8139093e21ca16ac493092a231417881e303e2135446581f30c1e22d470286d30ba623544398511097e0b5491586270bea216c18f8383018a0fac9d34511805e0d94288881b90363b5a46ac02f02711b4e1b286af29e61b4c0b5820a916b124c24a88c503e622d240dc81b0ff923161818495092615a446287e10d32039c45a48c585f60c0c24a85690bfe124c3078729116a4e3411d48b5883a2ae2439c36510cf0f3c76b485983d64dcc3f0869910830394140483789761304314922a90371efc2c5887087d74f0c26f424787d6091a3fecfc9028a430a103c2071bb213fc6e047f5840e37aa3f0ceab23b6013418147b7a41e37b2033c067217119ce324864500d6543433947ad892a4c623c5c4c71fcd1cd60a387348e131e2c1e087088f1745fc1e28fcc8f0b20dc420908e8eaf00bc1d247298ba608ea388c1411ef516d615d84550b691c261de8fd087d70fac06346e59ab235fc2848d628d934c4457c44d5923e1352298c531092d1ab627a841a8d5315c42b6912c8813102493f4673883a4e9a316c02f003a048a2cec5a107821672308c8c510e61ca469745e18ffa1eda2d0cfe71f6616847f845b58e3a0ef438544db9b7237442848dfa874f0e9c26d449f893e49847e2410b892a0e44085455f837629a4a9344db9f920f148bc44d589b60bf224fc3c5077a3f02243c2fb05fa01648ec4481a25a15c48be408380b6020c017812288f7276c18144458c4e0cec3214435952e24344a0442d9c6e479c3b04329858a08542224169934e05a411f42059e1e244c0828204863f0ad431643118e46235c26a80c6860f029c4704181812e060216dd2b1255e48e2109d42f0621056e26c92b882170b6c17e40c18c8a139c06040b7827a43e202fc11b022a2a5a022c05f016e2f0c0ad810b00be02dc42c87e100be02dc0858635008a084c5d6938504a629cc009863d0f321bac19e8731228a09845874213809607bc053857d0869042e02f80b7181a018c02f80b71786042c0adc1a7136d042e162805f016e042c0f583a9272d042e022804b00be02dc5e186350e62042c603821309624e740eb936717d9042e60a8329175902de08580b702b6090402f8784848319a422a8f11063e2d940a89321059210f4063415b8abe18d4022804b0216017c009863d0f321bac0ad8212834b07cc19684c0816f017c0858987016e18420adc1d703de16944d987571615042e02f810b02b606940f985650c063b640be41a580be018c0adc55f021718d4180810b00be018a085c05f008a18d40d2810b096216942168be8821718d40d2886680c30dcc0ad405f8026186402f86370f461c5c3cb86f323621e64030824102160c1c240847b093e47341c2848713f629bc168835302820c3a24fc0130c3218dc3d187170f2e46c455c84878cd2115435487f489030114258847b80be29ac183c6350602017c030824102160c1c1a5860f00262ae415d83650e223c5a183c7091415042e12080610026186402f86370f321bec54a830713ba11ec65d810b090e0e142d691cd19c911ee030805f152a090459981f30ad20e5ca5943078482017c03088b50fc22cca120c0610026186402f86370f461c5c3cc93470dd6011439882cd05ce0904183847b115e504462b447ba8222b1a183c4b10d9222bc0d98c7484831cc490c8105152a504496e8cbb19ca3a2ca5940618abe011402580130c32017c31b87990dd618d439892db03ae084a02fc6190482018402f81f30ad20e142a2857d060e11ec31a85a90b4e120461384c08903352c51e810b130111ee0f9832d0b52))) (q (ReplayFast.packedGroup 6 0x53c74a473586ca01aa399c72109421b52224c3bd08911abe1b2832d0d5d1ca600c87568e231c6c1b681451f791c2605c8d7885070a0c090890d10390a36136828c82f705ec14646e389de14ea369c42f22511b1e97a84be8d5b01a48db46aba3721a8693d827c88e711cca2184af08761492081c2e1020519b631586670c8518ce33392ec8b0b4e141cd85848c5b16cc398431f863e468a2f9ca3f022236821e8c7f128ce0e141e8903e8be30d349ee4485a6fa12122e0c0fd241204ea2dac28308d915f627b811b0f76541a2bcc38b169915760ed8ae289071d24241454583a209e20f5c4f503d61ab229bc2d91c7a3a0210bc05903f5040e23a810283c31bac9a38534801f07840f6800f042d14d611f8783293113962ba9134891f01646a8812088ff00241f384e505b62d5423f82db07ce139403489fd091e311a23fc2db07ce13944fe8b5508fe2f7a16dc00907ce13942d3804518f60b6c03492791b6e28cc167861702124902298c7990dd64d1c0b442db801214c416d84e507ce169c51984b1035a378a16dc4e507ce0b6c93c453180120f9c2728b2f13b2042423f8bbf00d24704612451180960d3a184c3092279142e10a855089cb002427285ab0d8913962d5804500d249943cc86eb268e16943988cab13fe05a462544e182220bb42ae9226891f04248e04457810e0f5c82844458b5a16ac5264435821e1e3215cc55309c9091e015824683ab153c0ea41f783ee0ae2216c0092a21107633694fa81b7036c4bb424d82ce093216dc2db12f5106ea9c90bc882b01e403e84e087cf4a5414643dd933e2e0219ac2c5111506060dc8180851b1eac146430980a60c22146c307051a0a7c1f383dd06690f9e22b85a70b5e0ebc56843dd8b522abc1d78ab6866b35d41d78d56851b0c1c19a84b1051a22921d9c169140d0d862329470866b0c1c00480131a964adc1a483350b524b1a02fc60100be541a1afc39d072a10d20eac2df03a90d46a2b93be8697002495b434982223bfc8508636866b4b7c4c4432d864a0f3c1d787be861309e41b080b904a90566334815885bb170435542bb86be07ca14cc64f29010a360d98d66849331341eb8c6c848324b496b8248841b32b467883d719a907ce0e386c683e318940f8405580aa258a0f8c3dd240d05f6074845c823f2234401402980ae44f2004c00925ea05f2004c02900120d2c0be829913ea070a004c11f02fa0cd414c8009048220da08fc17d001207c414c811e83e307cc196415fa9e208d208fc02903850376110815f23b5002608f800925ea047c004829901b9069611983e6824722846fd411f866a05f208cd01b20d2000a08bd0612281037601492c0810735741af8550805300a414c804480531514014808303e6011419a832d05b238e461388368163467c02980b1013a105405d90da810700a48e6802903e6011419a8e8100b60b6471c8083024603c440294da810700a40f98045066a3a0402d81170aca0b7454b40298a8a011403482d9034a2ae41a4808301ba00a401580bf0aa22aac4a040dda91e13d431882d90c1e037408f81170232381405881f10722106c34e90c483e317c4019411981ba045c08f84f5291e18c416c811900620e440f8841d06a238720afd2870655046631882d900660ecc10686510a160caa06ec46d0889020e0228349157201a40d2848f01060c2406e8119051a476c34e40839e2213c422a82d90c1e057c041862d0af20aec216448f834a20da0afc63105b2183c91884450c9643140af44458c1e48c4740864b17f2238a1a4cab9178a217402281a5291e309a19dcdf5075e36ea0f8c60f023e045c0f8428d85920a3217ec21d0bad0aee4678551115907c632b864b03e215440198607091e236a0f8c391217a1ab40588e0283d702c420a41a5866a01120bec17d03d638942be417d80120cec0f581f3008a215c2b28603270a38941b2825302fa069461392c082fb07cc0be93c112f201dc0f8880c834b002419d80452582002419d81a503d707ac004833b05f907ae222836500120cec30780450a2207ac1a482c505021a6435782bb12e91116004833b008a1edc0d984448a23002419d81e2888b002419d844487d70fac403885288f7504c66640d181a211ec0d98a2c851b520c14644e5a54e494a26ad2a71bed11ee06889de888b011435042ff9faa051486542fb8e6a1c447b042f185f62632052d4a529610026052800905fe0bc41b283490ca253c443b946085ff07cc2b2860305fd0bf6022885685e3473400480a50692195c32882f1245618a42fb85f9092e0bfc9f2887706060bf21f2d33d16c90bf61b282fc86073aac11589ce85fb04fc03342fb877e0f1c7e642f1814a0d2c1a483e505fa20dc09782f108aa475c96485e085e304bc43b836505e2458413bc2330606163413b42f190ee0d948c1812f05f60bc41c388ba85fb002405283650696195c17e804500f201dc42b8ec90fc907c6790914a8013002402d80a505f20f941a5865103e2020e24a808283e34e1445f91db04010026052834b001215e417c83e50ca222fc3d482008013029417c83e50c961944307811f001212dc2588633117e2bd48ed8201091a0732004c045014a194417c88bf023e045c2b483e506ca192c3078af523b6080400484b3027a07c2004c36510ae12fc0048ed687cb) (q (ReplayFast.packedGroup 6 0x1cec95f93eb25c60ee4892837707f622dc1dd83df09424394261926b21550ee60749127032a02343d390fe832b0fdc200895906f2448a010c0e9224e10943a380c900421cf42018446804301943a380e9224e02d475c8ebb257e1a540a3871120de03c49be84990c62129c494802122460dc402d849510aa0652002d12d0ed244740728f9d0e8e03a489387710f2a1cf439c83b90eba16f40028695028e126438c43b98e8e4afc1dc8939093242ac0a387188ee301bc07491270e8e036a3b4c06f01d2449c3a3828b01b51d7e07080df047111363a380e9224e03242264757a0de1c8c892474781d2449c1e1912a8e47059c0b590e501e61fea074c0e701d208e238dc695028e12ac38cd37d20dd1c467ce8695028e1b0c837469f9cda39ac32c40a58d3e0292378c187047a45d235ac34d24ca0d543cc87a3268e1c5c5b8836f055e052c440903c8cc72c0c8e0447788ee51bc01945db83de0f9a2c4c3a90f4e40f22bbc62729bd0fb610789e502122cea1bec91d0bf9099627c834d12a60c020a6c14d1905053e4958105047e1ba437592ef0e2623241be414d9bfe0fb46768589029a2c3ca2886eb0e26053c2bb8de8829b0b94378814d28720c046f9414d99da0d54132837d268e1c4c0a7814d1bd109960eb82648b1333b41aa836f12ba1c4c0eb934706fa099611e826115e616243fb86f0829f33b49a681ad1476176ca288265029d176e676934d04ba053e579834d029e16222bbc25d029a2bca13bc3550136053c38986eb268e08fc86e9498829f4d341578b710752052c4b5414d829a33b464183551bfd0536334814f1b3a05341628c830bb611540048d7717224a3438c8a3b09e630bc2bb414da4aa05320a7c14d24aa1834162928d03821bc20a6c6690d6a09dc51d871b1b3a13bc641814f172203040a687111bad053e6418a3b0b62053c3749232829f46c497794990296053c6eb849b09fa198c6ff471b84ee28ec0048b9119061c6608892030dd21bbc97787492932052c0a78dd7227e48d46df4711a4ce1d5a13bc3011a76197430682c51e2a170c1cf82771e151bc667681a714751ad616286690bb611542c4c5891aed16be3a38c348b13169c6fe45778b5637ca1f6c0091721033e21e90a907da47f4018801d019d11c628186b5126910c6004873082db13643af40ed82da00fc076807108620a2c3359363251e4b8c0ab808b09860fdc1f640c7886e031a185c4952995077e2bb82230012077c59a8b49265a0c044d1830b16ca1f1a185c00916b20c1c2d78a5c83bf088c10f833903be07f40048665061615942b485dd0a9612dc1cb870904350c2e33284b308e22d2c5918b4515fe03541ab813306161a043da858888e312cc238858b075e2db22c4d3951d5911c62598b0d17262cc45b7835702660c2c34087b5264a12dc5bf41df867218241118227043e07f400486f10e2216245868b9316622e1c5b183570716242c2d882a921c2086c3d787b103be1bec37b870b12260c2c31f8b77026607342388b6e8b131c44332858b0bae00245c68b0b165e187c0fe85b121c21ec437b85888e2307f40048b4b16462bfc30f890b0b6243843d886f728d62c52378c21f0ad2199419c821f03be086c1548d6e8aff2cc40d98b7e874b122c1d24577801215dc31a8013166e088c113833d06320c743884577801218d42bf86130012089c0fe86390f3e1dc40228319063a1bc42bb87308de300243788b308e231c4438d81451fa91bc60048b1d06aa0bfa2c4d46b163515fe034833c8a47130c291454f815210fc29d454da96a48ea270d3b30089073e0e7823e87e7187c186945d24410fbe1ac8b5c84e31bec37584e081ab09c46488d1d186603543e582cf06aa0fbc858865f03ae1ebc3da93470e2e05a4a31934d13ce08f41578259110e2a721f7c0d51a2e16cc68c429986aa162486c85ad236e1da491d80d903224aca138c0091679035606a8f131a29035697e85471e9e2f2c1388d1d0c3e34642d88a9d186603541ac8e8e84e3002459e82711a36004c14c8f131a2a4ecc9518bca853334640eb9295053109c668c82710533169468a42719a3a32443138009167a151c05393b30afe2a745e581fd059a47ec37a86eb25b6075c0ed92951a2905a6378870702d104ae31c92650c2a34f207fd0cf07e6433c12180ff12b21762061c0c3164503fe1f782990a9a09c4867807d01fe0fbc14c812b07b208ac11490f887df433c12185650ad20f9c2a590a907de4b4473780bb06022ffc89e92c088f317d4301889910210a6614c84790ac90a66867860127a20a64085447988f2433c4ac4479a19e090c03e85d507de193c21d84df08f207d22a6c24300fa19a42ee85d50a6f10f41d8440b9396286c521878713bd090e93f93b9274508d63328ec2832b14dca65411383120614079941a805301740144097832a011410a94d90012154c04b81130e462ae204bc60109ee20d424b854d0aa60e8c2a980971571065602284f7255a18040ca88db03f720d4a8341958c6a154c02292ad0f0607ec0ca834d048507ee3008e610a9e180c10a8009081607ec04d87190f7608d20fdc2150f6e07ea3ddc2150f6f30fc1d841fb9cc208540048b65046a12fc0fd8137069a1aaca8c47838c02398427b84410d32476c06582c9106a00342ee47779f863f1c2638f848eaf) (ReplayFast.packedGroup 6 0x5bc68040cf8ace4e84067416fa13242541e68f5a810f0c0404340a3833e092204fc19f190d021e0b1809d02ee02741218163001205ac0518087096204944148f5a810f12f40b5809d0486002c0518fe5010e116c0b184ef09ae027c7a5818b077e3f643d68f5b02de26fa0c5c9f3034e3272051c00902c6021c0a383c71a462d246a180a3096234340cf8c3c81472d244f980d50a1211941a08c3c810f0274121818b02d63f9c180800b233a116c0b18009060e028c8288087028e42642588124831702740b1830102ef05dc0d3820c82ef28fc51183d71401058e04e83e703de0c040b580130d3a00240b18bcd0249058e00483010cd202741f3816b00261a74522860b0cd2195c27782450452058c842416da93a15920b5c00b013a19a418185650ad2152402884410dc60e82043c9bf0d92021c372416380121c32005c09d27e619a429985d50bba10fc162800b07620c0476192fd00ee058a005c6690a66002a0b1c04502d9038639885b3173102763b084550cd20274005d2d100164c8421f879d0b9502761808163252a1154334817701c205ac1cd809c82ef058c33484550ec24a54278841908763b0a0b1c76109fa115478884f10c1619a40bb864b07ca106452c91dd06f20dfc135843b0ac201740b18b6511a63b0c157837d250e2a7c1a7804510ae0be4764840a82ef1d8422a860b0cd205648ee933d0bb905b600f880d0fca25bc4798457126505ae334837c82c7139c28c853a81f753844a2827481c30384a6340f58d32044a076c2d507860f1c7e840e9923a176a06dc14b11b1032602980f302e6048205ac6010ac2125a059c463040902a69ac8d9a811f13e41a6809b0de21fda044c0a90cca023c56080891b1a029c7504089811e2b0416285dd0152023c56080850872023c56080a9010a1a440448d8a81533644022808d98a6023465a8d8f1b2201a46c990d90b36024e1aa86ac811f16a46c7408d80122d7a045c8031dca3ed2044cd9300122d7c65a808b25ea02140448be6811700245af8cb50c3623ec6c8829918a502262d890e10f5e16ac37593471a8a314c58883b280c30d5c886404782ee0aa417e404389e213cc23f4041800215d4240403f8ec616fa01ec79105121b7201bc4c3238d00860048120802b0b34175921880174b44332843f1fc63b0a002c0f10615000600090ab0282002c8374001a2560084a7084990ac601e40028f9d000201a400a8945006e448c3699127077e243c3928eab286e1de487f80a90ab61aa42ca4037a9c212640008015128a448c89483bf033224a2010c0051f3a000400580210032476a010d06f000200547558699001205fc89590ff26de448c2ad813b008e12643698373077e243c107838e802b014457a822b286d002e0028f9d00021ea2002c06501b61b4c0a3906f0d2a03c4069813b093200241859123206200f4366890e800302d400085f9001640ac06f8f9d000a059c0a3871120de0b640298282800b002c81580e1223a001489480e9224e14b42128747002a31643604015801640ac00a80e1223a037c002912901d2449c00081b706da448419087108017001489480e9224e14b42128747019201bc01084470e761ce439f92e30d7e05b40db808b008200dc00590ff1f3a08ac88e82b1011d005606f8694800b0184021800101be40ac0b5803f224603a489380df2056010c000800502c61a3c34680b3011203ec15a93c921560054872408981ca44740218001000a180c2fc8eb91d7644841b689d301fa0d4485581331351010e01f91230e8e03a4893816700c2039406f911d2056100434780930d2e1d04213912d24aa44841b68c8c807f000400281630e8e03a489380c901ea3e7407280df223a40ac037842302da03b4046906f02fe00fc02180890d1a0a143b691210516495489640ed81ea3e7406f902b02da039400280010e8e062c07d80ec8317447475f912082db00040b3816b82d60ad48724163831e063489080fb215503d60328061800a000430185f91d723aec07e8694808700042fc860501723ae412b825b02c5001603080f52246037c815804301d2449c200849912521c7c9f592e30009018624c80f5224603a48938f9d007a01820b1c41d222903b685580ed000103d600084ab215603b60a0906f011b002407a830a804303a42019126800b037c81584b920de032404583b902ce05ac261816321c9000600280e9224e03241bb902b0002448c200804308921cf439d92bf27d64b8c49483b90932130c9e440018042039488e8377205603a48938005019202ec028800107ee0fec892837902da0e848728495031641bc07681952259000601080e5223a0ddc81580e9224e108c3a380c9000243fc410808c800300841bb902b000a1d1c75c8ebb065e03a489384230e8e03249fd93c90a56130c223873b25124fac97183b9126212e4000912520de1364391937d21ca25a40ab432f80a212a425584a5065e181c2b086a7096604ba010c377205603a489384231f3a00841fb800506ee40ac074912707f644942008abb22450ee606484b9011624c43ab4377800a037c06d428586da225414440db8e363e72002c0e9224e44a4296800480431d1c07491270192399448d4005a2521d7c815806f01d2449c3a380db000a03a489384250e8e00847ce80e5223a0a1488a844d0e7a))))) (q (q (q (ReplayFast.packedGroup 6 0x30a12dcc9d036634b2061c63d247e0ba45a580c32499014e029804b054d0936170924884971a6442091da8493397472f8658848b08fc90c8a60848716946de421380122dba107c00b08bd083611f807e840b002403041ff88d6009420684e283e3162c09180ec813b1d3c04e84c903e107e6332926e83eb0e2c9ff41e780120cf20dfd227020a0afc0eb9528836f01a431c419980d218f20cac4b30d8d064e1628b64831f1694097418d8c2e18dc3d0876b2752140c16985bd0b7650a4297418b9296486206ec37b0749013e02780dc830324742e1417b882a0f720bbc34d062105be21c897e8293002c097412b829204bc97a8301012a05bc832856903ae04ac0bb8aa88257004c09587990dd62c3c61d85a914f105de97a889282df4bd4180809500160a7c1cb92f5098102569c281ef1eb230b404a82c5227a50244b04149825e19fc7a785fb029201145ea41638cca07bc1be8162825f04bc61c416b80d24992097c16b025e230464b8d3706b2187c167816f0cbe1f4c21981770dd21bac37992ef0e260c3c1869191295a4d340c981bf050e09742cd83ac82ef04bc0b78d370fa6504468384b301aa14245ab8d2082df34dc18281770f5e1ed437593470e2e26d48c8934d03ae22bc0b7417793da069c64b412f9a6e34d4097806921a205dc08489ec82ef325c69b8d350c2604bc03486390f461c5c3cc9347289a075c1aa90d9269a15340b7c23d055e221c551416b80122d0a0a4c6650bfa07bc1be81808207079c0429409185902ce37d8755016501863988fdb00c22dfc053810280c30524030806925ea2e0a030cb85165a01fc0b58b09141e43843d886f70f5e4d1c125814b23220d5c311810304ae3c24030946b16d603640ff885100962dc447385a716a505ae03f8a0f165a2c245c283570c460524081882b0b7616f42b783f304ae51ac37b81910e2a4b9c9a6414982d62e0c022856b02d62e0c84387a30e2e1e5c8d88b85165a040c12b882b02921ab4921836f0b7616f45a0416b8cca040c04282c50bba10e43488e98813f039c04f41458c4e43aa081cb9714a901fe03f8145020602240048b19021e3ca41c28f5902dd05160b581d7028a05be53f85a918e9051603f8103028905ae0b781030112271408881d702d631dc3328103011201fc2b483851df64bb4a27416b82060224004801306922c62081c16b18ee01fc61b80091632040c5d3861902ee31cc2c686370f321bac94b938702f505de00481f91631040e03f81030e6e01fc0538a1c820705ac25f807f18e605ac63b80690c2a18dc3cc86eb051a075c0048b1905da04140d88c4505ce17a443c841303ea4e140b08755020631d40a591bb0212319441989c482d701fc259816a82df002458c416b98ba30dc3328869075e31ca0b1c307028b0b141fa413d87823c7a067c67d131d028e009814c813b469c903408787ee0b6a01cc46b09be00949bd91988017002c273809d010e00e426e851b104619a41d89352813f110475585688073433c01c408788d63a0a01cc00b09ce02749e8927f1061002e043816f096e021c3198669010e00e42b2809f013a011c06793a102da028c1d08371027a12d431a816b0016154c00486b302c605142c88773250605dc1e38f5b1ebe1e247a84177876a2f440998428828b15c482b81451ea9058e06a83c71eb63d542b88176808f4bb402340cf810e027c005816b096a02749d091f70146058c06781050c92192c92b8781030600241268a12814747dc051416382d6002c39980cf810e027c01c816d020a02741d0816b0c16033c87c413d807205b404e809f010e05ac305869d02c612dc17d91f7096a04f4336862b179d05be334886882c7027c04e80090d65033e00486330c7e53ba01cc09d013e021c25a84b723ee00e4319813c807300e404f8087096e027430585fb0c0617d471780570cd215248e98547096a152c31a816b00160bec067800302de3d7c7a884a102ee15c42b68f5502c63d8a0bbcdbd1b520f5c6aa416f8aa6205a067c1470cd202740b580870a96151c04f84b70a92474c17d80cf0ae215b40a08f7d1ed2058e15492ed0435033e04385f50012027c25b809d0c1617ec3018e2f23ee151c28992490a3900e604385f5013e12dc04e860b0bf6180c717805723ee15248e993a10c6a05ac2a980a300720bea051c4b5027500e62e280a3078e00e43bd859681473d6c0a08f74813f021c3198f590cd2021c2b4906523fa17d432184b5013e08a42eb8453292e028c04e83130c6a05ac2a988ed065a46247e782f10f864122051cf590cd2021c2b4906523fa17d432184b50012027c11485d708a612dc29e81d702d6027497685b1292e028c06781630b4e2fdc21a8bec82c74b6c16686e90dde1d240b182130cf24cbc9b4861f1b3d058e15093b4819f1cc41eb8b7b16562cfc0678b068147028c5808b5b164a2ce4067c35705e1028e0518bd9086a2f6a051d2db059a1ba4377874901460a8430f82130cf1028e6ad90e91a9d027e04384b50cd247f400484b7013a0c4c2b481d702d6002c2ee90770bc2015409283ed01aa1e1459c878d19ed021e04e81630cd2002c0439077019e002429d84ef1052027c2d38b591ac6028c6a6409f90521cc46ed809f1b41033e04e80090cd2021c2ea85dd019e002c83b81630a7613bc414812502d6) (ReplayFast.packedGroup 6 0x26c03c887d04aa01ac06293a680f3161c931807500e639dc76e879304ce3b82033c0090cce12dc25a806700f2207a033c06700160d6c4164067821e014c3f7800b00cd01e644e88f710da19dc38086f710064bb44264067821e16b4029887a80b3461492b4055a4ce161a01ec03d0016255a029ce790ced013e3dc85a90fbd01262d4896c807b16944b6403587560f82019c1ad0f7900c610680608043003c0104029806200a427b804b030e026c259800f008a00d44ba4031801e0d9424a84b1009613dc01484690afa00bc259800f03ce011442b91611f7e0f0412d402fa3b6037c0c24029858a00bc0b9804b05020454014827d001e00c433281e70c8e075c705811b022a01e4019811d02961834022823d2a72502442b942301c245a2018d257037100be0078563005e003c02284b310ae00d44958030806b12cc1804031801e0d9425981e708d2541c1d1805100cd00be259804508d2541c236839512e900a69b58280804301144ba400f80620084014817b00b218c4234860d005e08a400782bb0c8e23442069478801f00bc01484b302f600840188229001e191c0158069029a175c2c48052801f00c427b863100b205ec014802f00960024716800f045a183485e93cf009200c430684f70c620164259817b0052008402580091c5a003c85e93cf00aa00c430684f70c6201640bd8029005e012c0048e2d001e42f49e781b90b9a11a4a83821f045208b4182849904ae013c20f8437171e0c6c048826f019203bc22f90ed01060bc42ce803d006a0f8c8af4091805218c402c80310c1a13dc02580091c5a003c85e93cf096209aa041c0d301b23ef2027c60d006213dc31880590052012c0048e2d001e42f49e784b108ba024413540498bc2117a017c031005205ec23484f70c1a18c402c802f038e008415d894125364f3c5fc84b300961264027804900ab01a40a6805389aa162c680404f8d3230c40c280fb249101267e49177030645ba017c04f055900ae782822d0d39008601481ed004200ac0178031896205ec513402f822a24aa015c02b0096008427a80590c1a0ff406585d31de1008623480590c1a00ac7148631005205ec02583a3005e125c0188855174a0082018c17b09620454513402f89ee193c014802f00aa038a017c04b005211a402c860d005638a410a8631038e00bc1148ef12a1e00c4019402f80b20854318804b0d560caa015c02908d219249bc8049005600bc02982ad043e00a448b804880a70884531404988d2014c04184b10091020e32285fb0c6202ec75582ad0b060c6418e828e80a719242fd863108d212c424b804901761ea49ec82ac809319142fd86311f961494a008b8e805300a40258328806318c409b887d066500a6018846900520a740f840298096016401884b102f612cc31884690c1a00a4a8384970c92014c4a080c30092007438493e704f1014e029812e805305ec0258d5d00520482029d507037501260bd80590c6218344a0808300b22504018817b0c62012c234860d2a0e1784125801d018500c6029817b00b218c4234860d009225040188099039a142a0ddc47f0d9d03be7d98fa50b42090204cc0990c6201641998049128200c4025817b08d21834249865901de07440dd40ef86521542018c0590092026402586310c1a00c4249865901de0ccc43e81bba4f607a2077c60d0092124c077418381a60f8a077c04b0cb24d7416281e880930264025824b092a0c1424c86db0e161b54024818300620dc489e931d0b0e1ac486980ef0d4a19bc0dd81bd0dbe4d7437f41838c8a060c8f3931b00d5060e3188b8e8133012c12680990c8a1924090801b137a0c2204cc24d026e18c402584690c1a026427a89a10306008204cc0990611060e27a89bc82f705ec0f7804b1dda060c09b835f0ad1060e02c817b1282152c0c1887d1859060e025805902f625040f78f59073a092c23c888a82f717ec7a740c38aa207cc04cc01b0a89016630180991ece12cc0c18105013212c417082df05b20b2c318804b00b238b427b811b006609d40eb8273048e02e410891db04720c5c141907109fa05ec38480c2850749245bc828300d225d2141c975239648da123c05909ee060c08d82df05c20b640258e2d006609d41398965287e016427b818302360b7c17082d9009638b4019827504e6026425886030c62476c123828304720c8c239428380b20264258818302360b640258e2d05be0b8401982470c0618c418b847284e7012c13982bd058606141238e4484eb060c02c824d823607c60258121858a092c445405983060b6417082df02421d1402c847f12e9060e04c84b105be012c23495071212125c327818303da09aca9980e381c617720c1d13d0d320cd20bdc09905c20b7c16c860309ea236c02c890900660484a218b7907d2093204cc2e104ea01dc2ff835f05b21b8417085ff04ea01dc1af84b101320b7c01986990722267c3018631030613a449f81ff02f6024407d947d255a43e418a81f081c305342108fa101c107c697a82fb00d2096c0f8814c8307012c126828309ee060a141c4b105c209d403b85ff06be289a13ac4b105be026416c804b092a44f413a8e8b08da24343438ef084eb012c16f913d04d70b140e2409985be012c0144059809611a404c829d00b244f20e2c1c504f9030e2f0825b00d2)) (q (ReplayFast.packedGroup 6 0x36d40f78135826a2b3a09bc5a71b7904d62d48dbc824315b4272411da656047478e81ef196d04760908089197e04742818cb10a0232cc32284fd026a32f478e8045196e18c41f38eaf04ca0f64838411d826a0b1465e811d197232fc30d8121011223e48ff85b108861762025c665058a07e402593f9275d04d678e8cb71976058c99441218016202208eccbb265216943c7411b844e0512080c08900c201fc087816481f74a1c3394007800e0632008c007002103be003941681c7001c28b40e1800e19ea06fc0070d45032e003866a8193001c96240c3800e3a9a060c0070ce102ce00392aa816300241ad820f0162076c5b4869320f216942d88c3b0126326a058c00901621e640cc40b18dd60d6c2d28b0f187502be25f800f098102b61c683890af102ae54881b315a902660d481a7199902460d38a128107118424140799abe169c6e7407580122d42039c0130c721e643758b0f18d601c62d38c4280db349466b82a500e201b41808dd280db01c46ef858f00da00245bd85ad15be16943318c8880e301cc6d580711b1200245bd92f514ea3002038ccd7096e01c2039c4b519ae01c60d98dca80df043c746406d8b563592035c4a727e9019e773857b04be442202ac4ad027d014e20391d2809f0414047403d81660f443b38e5680730e5c2b491fd0fda0e4c01c80b0800f001c2d2803d0f32013a01ec009268e014a003c007007a011402a807100e625c40b58799268e019a02ac007002601543be879b0c790156037840500aa01ac00380450a8e4a5410c8007002601d4039928501fe454a02ac007008a01bc202863500da01c403a807300f214f42ef85e50bce06dc3cc86eb268e1d54041860b06024a5402a81d702da0e4c2688a9f068e0b9c0488327102502460048826810700f4039895b28c621ea03cc007008a01bc202807500e6168c2d8807912b6020c3cc816a810700f40388073268e236443d407989c2001a037c03d00ea01cc7cc895b0b52169c005880f11ea253c48e81ad0fcd01ae2d388e880a71cc433b8882807b013c01e8798809f001c024c0130c7900f69a3800900d5001e0248009102a001c01e804f0d721bb479292f5108d013e0248009102a01bc003810900e205c2024c1a7000d00ce37e934c800f001c0278033000e1f9c0d388bc806701240198053034e229a035c8150cee218a019c053007a00cc0358083001601e2041c07100ea24bc70684d3120612c448c407980e201d42d289271c1a12dc47e406b807a001c038806f0eb61af4383800b00d616940b884b70012426a035c07100e622cc033c8d911050126019800700e201d40d487e70fa2133c3ad8707009100ce019888f000e00cc3f38033007a01e403384b7129d019e019807100de241c03587050d7638fc033406b806601aa03cc033035a22f2035c67700cf002441f403380a600cc0d388b2806700f403880730066019c332807910c620541a2950b29ca01aa03cc07100e6236440985a702a621aa033c0330cee019c2d2887a80cf00cc33b886300a6002c0d6807e8067014c01e807500e61c0c382877f0d7616947cc840500f200cc03383d510f501e6a8988a9035a030449e4033800e2054019882d00160182033c03d00e201bc71f8067115223f40d684b71279019e0388073252a075c7d04053800e01c403a80730f821f7c02487030efe16947cc87d7080a4a54a8981d71f421ef2024c00700e201cc3e088d90f8900f600387e3117200f40d6894c800f001c4448007001220ec024880b00a6041449588f10b4e25b2024c049000f019c0034059821e0222003c00700b220040d987f280b301642d481b3116501ae4238355108501662d48946800f01e402c806b00de01d40399035000e412494388de800f01d4035806f00b2020c82980c30be2248c93590110122413c00380af015602b404c865b093222f444788f506a604d42d382dc810717c402c806b124649ac04880830c5212bc23a924881070164037807500d6248c92a90490be249ac80880910106413a061c07500d601bc02c8e41069a4f5203cc5f100b201ac491807500de01cc81a80c51ba901ae04885f100b201ac061806f00e64954819807300de23ac935900f206e01e4041c4a10105030e02c834d0d4201bc02c80732072024481b88eb0be240cc03c809880d717c485a91b900d602442f8805900e201d4037901f2046406404c865b096622f44478937120e0d4c706885f0eb61c1c80b8677066e20fa04cc65b0106253c27f8936812317c402c809127e64794304807500de39044918e450202181c292806f00ea01cc81a80c5087e1b9c82984050ada4142048c525087610dc79c4083913e24841aa886e80b30d349ee80590b0e19940dc809b00e201d4041888f126e23d44838e0d0eb616ac383895b0cee07dc41f4083869a4f7402c85870cca06e404d809101061d0c04c88e50b4e24ba04cc07100ea133c280875b0eb21c1c3d981b310c6227433b894908c620541ae8846812301c403a8073114e249403f808921ae236202cc66500b1020e038807325de020c451893711b221d2041d2ef0ea601c403a8073099e1344734888e80f349ac31482f3095d01660bc834d0c12016432c406780ce0d3402c8e9280d74614924405980ea01bc03986450b0e01ac71d80591c8101ae2c383750c8a) (q (ReplayFast.packedGroup 6 0x69c66a409780e6025c0d380990016333a04bc1e500e6025c084858f25d2069c610409780e600240d38b2a80e7025c0488a230012266402292fd143e16b44c2809903ca533416281d716ca01ca04bc09714260ebc5104097812e12c404c40978122288c0048999012e42bc5024091813212d404884b7017a069c50280b114ea4bd44d740bd813212d404884b70162047453a92f5177502460488cc08163002459581a71331026604c8765034e0262051c0d90165026604c89d4812f04240878a04810f00e46d3406586d61b146b9403b860a0112016c0091719009e38780de802f03640c880b28007019401d802d004e005c32986550c9a1824306860f045a1a6407a8829012e089c0af80170caa0a04329860b0c9a182434f8e4f1cb2398c001855b04c62bb201dc013010e00ec27e85b105ee009c32986550c1a183c07a84cc810f00b401380170ca61954306860f0d3208b407a8087012e39640018e4f044e394c14385e2812f18343078124807724ec01680270ca61954326853b01ce08b407f876108fd00b649d860b0c1218340168455000e3c0c1cf8ef7002608ca013c60d0c16009c304802d012e0e7a013c0270075025e22a84c0804f009c0034065802e19342eb403b805a182c304860d127611541cf8e1f034a004c715402d802e54aa013c065027a0efc1e38e1e802f54b43058609002e0b140f14017805a194c32a864d0c1a183c10a8c3f0762005c013801f2a3e50b4094869e805b00ec0168609045e3c0c0008571014500ee01686090162025c0a680bd03ae08dc5ee80c91d9638ac01d8e2b0bde0ec420f89c11e6a3a242ba831b1e763c542e88293033a54bc0718f2e819300b430480b1012e053405e80c91c2200ec24c8825078e174476280d7076e14dc76040c98c1202c42b8814c817b02f406482290ae23a8a064c571000102c60588013017b3ac41148f02816300b430481d7046e2f740348ecb1c560c1430680b10ba23cec14a820325ee13042998f350866064406980c8816354bc0034097858a182c304860f003e1a1c41e8eb0805b088c112829b0ca61954326860d0c1e386404b821b003600b409382490272050a04bc223044a182470c821d1d5200ec78182c9093201a40a6856d078e3c1c2e882091dfa3be406b83b6807b140401e400781aa001c04b83fe800f038400380b100722d9a058c0bd01620d5c053812f0b4a040c004873108be053c61d41038b4a069c4f840b1812e04bc6148007007204bc05880ed8b4a10c2058c0d501c202f40038039010a04bc2d885a517a602c464d40e19a82025c0c740d5a5ea001a05ec0070072213a058c3571d5a1ebc3d886eb0dee1c9a04bc039000f02f4003814901620112003c097000e0354182800901c216a40958a4a81c304ac39840d5808a02f204bc007025e02bc0a24007817a011400481990f321e5c3d091b10ed61f241fb884b0b4a34ac6a08731000e27c41388d0b001e0354a138503126a06842978ab5052e06ac0704007808a002439883f703321e6437d86eb0ede004c04d834d000e342c85780ed1ca9001e6a080450026003c04b80d5000e34e207fc6990f52173a050d0af014203b623e81be81d70d5429a40bd964e002c1808d2d13e606b464e40b78b4a4d6439840a180d2440a03ed359264d019e31a80ae80bf113c83b40479dce019c4e1903a8073002401c86650016011c09b93fb0cea234a023c05f0c8a130c97a83d5270a00e408186650c6a002c30585530a3e011c11a8c6907260e6c90b84eb08b2476c2888365017a1ffc0b384770762161426c84070bae03ac19882a902da0bc455282ff0fb6165c0ab92890ee9017e01c866500163062023c2350cca002c22e817d293d00e601c81030cca002c00482c125ea011c259862900be4f9411486410ad218042fd8549070a12bc002856302160da4050817f0a22254c27d840f00f90286005803905821994023862909664f943208601045212bc97a8369020600242b48005070a017c3d2807d80fa0c7c1e78fd3028e422a03ec16d020214b47e881472111017e332822b045e3882023c04725ea4ddc01c404782064e1401c8047045215a411782c125ea0f5410d82c90c6a002c2a984bb02c20e5c05080ff120a0cb402f404780fa011a02fc0b701da17442438121040e017a05bc61102a5027e18580b680fb00e433286430bea159411591fd25ea125409f90f880bf3f4c1e3918e808f002c25d40398cca177404f86650bba017c867927f00be01f433285dd0016101c01c8047097500e69c280090206058446584f50072245202fc66510d2058c9e391fd0bae040c00580470976105ca41805f03d64eba023c6650bae177497a8869008e47f43008103001618fc257816b08b23b441ed816d05e216e20b6c3eb10c206cc2d4933282d71994434800b294105960d9808882c719942eb947702c5011e3328239008e08ea0b1c6650bba175c21c800b02c61c242e54163801619942ee83970976103c4a981030f4a4bd400481630d86158c0bf851082c7002c1cb84bb0c520e6c9c28009095e11d443f883905f5054e8258fd30f86463a0a2cc2d058a07bc9ae842c826f02fc29340c7818e234a09ac135026e355209ac213048636d409a891d142e05146c08153255e19940a64153848636d41be8134828b090c6da826d0486) (ReplayFast.packedGroup 6 0x10e0128010804307ec036400f801e1694655800f0d8a011400992650f461c5c3cb91b1001e010c2a98635024e008412b85a51aae312c8fa934d0126143c28680d90245010e0228009016e010c0eb800f0b5606643cc86eb169a2c3c620404383321e6437d800f0c6a001c027801128060474021808d0b56353c0868c40808706643cc86fb000e013c0089403023a0024093800f08fe0d349a386eb008616ac5a68d4f01d63102027c127001e11fc1a680cb00cd003e00380ed008a06643cc93470dd601a409380c90b4a003c0278c6100522b4c62b838b2391003e08485a5019203b4172804503321e6437581271392286411f800f267104262d280ed008a06643cc87a3024e042400782710286368a084c0ed0b4a032402281990f321bac9198c608193169408480ed008a06643cc86eb024e0324940823f02890326084804503321e6437d80071ede04f407686eb00d2049c08280c9161e054a064c1050192042409381d7057e2902064c109008a06643cc86fb000e3dbc09e80ed268e1bac034812704ae052408285a502a6013c58781d9019227720a9cc57028a00941c291c88293042402281990f3203b43758127250208fc2d2814595a627220a1cc5702d20472084c0ed0b4a01140cc87990dd6042411f836282130424076413d81da01140cc87990dd61e5c008813d161e050c2aa8128828701140cc87990dd603b409e9347024e013c37d80070022500c0a1804503321e64076813d0dd648ca0a1c1270b4a28340078a18827b049c0228199027a003c008800707ee16946308035191104f602281990f321bec00380112806169462b413983321e8c38b934d26e2024a097c4dd002104ae24d80108253185c1b041278aa6049c3758045033216b4004872b0b4a296c57b80971509049e3cc804882470a2c05940358f2e46c43cc8755275a142401a8297248500d61d780352349048618280f9058d042e1c3800681ff339c07f810b1bf631f409182cf024236e426d861d0f0e198415787af0f6a1bac9a38169161e518c51a81d7047a09644438aec8243259c63e810b002212c42cf8d988217042c0d38a348217070c67386450122259a083c111118500ce01989a6820713b40ff817e81ff00245c54079800e0e9c03c84be81fb0d3474d40e38bc2001a070c9f90b56285206fcb950072037c664404f961e08fc0eb804e81bf2e543d589d3008a00240348b290212470460f40038006106a06bc00315f5035600185c08197000c0ac40c180060e0a055c0030cb9028600180fc8123000c0e0408f80061452043c00329dd020600191c280f3000c29c40738006112a038c00303a101b6001860680971894368401180e200e40088ccf0096001c008811d071602045dd8c2105a200249fe8b2a80970044667806d00f200240088b2b00e2001c03984b3096a04740fa85ad03ae2a444cd804a80f302040088bbb1982002459582cd00e212dc0408011177633341f78c2080eb127c003401180ea0044038800900722dd203ac009002201d40408b0680eb000c038807300f2021c33291c3002201d2043c079060a01c4039873503f20214162858927e101e600885ad0012294a008c0110b5a01e4295806d00e2023c166835701ae2d742598086811f02040474079812201e403884b7019601c2048c079010201c40558039012202846c340ab810201b406b8bfa814301c40878079096a4274043408f812201c203cc5ad002301b4038807300f20284008802901ae06cc97a8bfa802306cc03c808f00da37146d2808117f611ec16681331e124aa477186f50d021bdc00381d903ba143428786eb0f6a1c5490c90e106de041c00883ab01810286055807980e201e405084b5159502860368079010229b41ab82cd00e23c2425b86f514ce2afa03cc08f00e613cc03682e500f202842d280d481430adc03cc06d014201e206bc1b306ae022453a9411021e1ba4375801523621c4c87087d306de0a540c8843301a7036407740cb80723712050c073069a13cc13b8c66811f00e40384081a5ea01c60368081008a02842d480a100e6032c069808f18ce2474038408f81a601cc065808103321e6437580d7161e08fc0eb8105057e0f9c04740d781a6002406580a100e62dd448e935e81a7169405040cb94fa2a4404081990f461c5c9a680d90f2e46c48fa819101260a2c05085b701650286050808103321e8c38b879723621e649a386eb00e6059c6698c6b15b64d3404991f503220ac415984330012032c3988259161d025e58782cf012d02860698dcf00e6028427b93650012334c06ac073069a31ac13b87308143035406980d718ce002404081990f321bec375876f00d201cc58b80a118a1035e06a80d31456319a06ac08103321e8c38b879723621e649a386eb00e6059c669934d012647d406c8191055e0a2c21980cb047a221c0eb8b0f00120352065c35528c60d1416b8157251e032a06ac0d3010201a40398b7516561ad45a840d3810203a403940c9a4ca1e8c38b879723621e649a389a721b247d49a68093032e0a4406c84330dad023e04080730026373c93290d1289a1e6408281d7268e023c9ad40bd84c2542a058d44d296d020604080730812374448e8adc81330e2c00340978f461c5c3cc9347269a20bca31407380e6001a048c03917f901ce0398091012e)))) (q (q (ReplayFast.packedGroup 6 0xe5c015802c805319942598039017e02dc00484410052030403680df036636b2060c1351bea37845c38ce30a060b34099951c805300a409a83050d5e030467781b31bd503060608cdb00c2069c0998a29255206e42ae40c1860a1efc2bf82cd16b902fe97a80b7017e030401c80cb03662efa065c029017d030601c8029180502fe05b92f5180a06cc5e040b7896e002c03dc07b0052003a057c0af22f102d625e8667016712f42bb8642800f0ef400340b18786001a057c3c5000d02a61e6800681430f1c00340958792001a03ec3bf000d01e61e5800680db0ebc003406989864e9a032c4c32491004626f801080bf138c008405d89da0042029c4e90021013e322801080930de40294045817e153a012c38101810076332803901ce110400e822f0c8617dc3d4891515710076220866501ce1ea425b91db0d32009400e80450912467c9d74045853a4eba01dc00b002500d6312811e8027004c2d2800e80570c0404a4013806a004c04a83010027013c034803500be00ec022835500260284032401380ba004401d805f008a0d5400989b9009212c4015405d80be01740d3806480bb004c322807d0069013e2d5800e805702bc027401380ba004c180805d0056004a02ec05f00ba013c03681ad00c901b6054801100be00ec276834d060201b402282770861017605480110c8a024402284310076017c1aa80650152004402e807902d2041c3a5814b227e48d402440af835a017a054c43100ba167c02240a1829e10c2007c00f01fd024e00780d080f7003c0a64079801e17ca039c00f057101c6007868a80db003c4ba4069801e35ea032c00f147d017e0078cf080bb003c6d0404f801e37b2024c00f1b8501160078c868077003c7004035801e070c180802a805b003c960402b801e28fc00581a91bd900a62c580068027070c007c02d005200ac23f826d0052003c3448029005611fc01684f5002619a422a80cd005a00a4015847f001216d40a8816f00264f8c5e6402b806a01140348009002600a4016802b179900d60228035002600a4004848f0076002401a801315160b7c0e4805d01ba21743188048807700d4016803b1212217201dc013157100d60eb8013005a01140348035009e017c8fe80b5067e02c401d405f808a06643cc86eb00d2075c01686350ac2017c17382cb0056250425f405f806a00ea027c035008a06643cc86eb03ae0414176803b80260d2a01ac04503321e64375802d03ae00a400481b1020a0bb43ea4013805200d423f81ef03ae00240094035808a18d40c980ae805300d40168635009e00a41a6809b00be40f413f822b045200ec03c405f806a013c02f803b1335017e05b802d0152017c12a848b00e1017e0168045006a02a41cc839100f62434027809b069a00a405b821105461214199404f816e00d401680a907220e640228065121a013c12982f504a249c40e980c52a1a0ccc4a080a0809f1eac065802d0962013c01a80a907220314555804504220e64032890d016e017c03980d506660aac0a8405f805a00d406584b1009e03142948760809f00b4022803501520e641c88065121a036c06580b70f5606643cc86eb001e11540748b0f047e075c082805f119602cc03680931526013c57740b381960114034864b15ae1a72049c02d0196036c02281990962003c3d5803501520e641c88065121a02dc3cb853d0aa201cc04980b30021017e33481d502a2532402f40e9806a11543d580450012003c597804f1719019603280ca81b71eac0078066812700b43d580a9006a0e6405b80cb008a0e444868073002208540cc8797096204b404940738c8a11ac4f48073106a057408140cb8f56003c51285a90f56003c016885d005248a2064d391002102de05b80350cd211542ea8035001e1eac022862f0c62001c2d8876109fa23e419d40b7808a18c442e40b3825236ea054c02d008a00d40548909020a00a43d5800f00d202dc8e080668153217401a800708aa296434c85e0812f11ac00840659e2200d601a802d0c8a18d4032807d8052024425f40658f562ae201ac635060200440168045033200240078ab924f200a44e680350b4e339404b8c7a806b01140cc8007001e00d46a9404980da00ee0228069005500b601680b300f900b6054802d26b21f3403e802d001e00ec1a684f318aa225c02481e10f3100ee007800900762fa40328198815300b400780a8816703a404a407d80fa4d64016407d80fa18d4180811d016602240d692e48167002c03e40978f321bac04b407d80fa00b2049c00f19861a1462f402d816600240078093005a2cbc0229279019211540278b1a8193003c0048268812702cc04a80b30012002c0498060805b0024398938b0166003c04a802c8167002400780b3001602dc162818124f102de059800b0012296a059c009001e02cc58d800901d21cc42d48a468167002400780b3005a03a498740b38012003c0598b2f01d24c32059c613001201840078355284e18ec527810d236a1e643d184fd0a0e141400881b5268e1c5c276934d05161eac5b680b30fba097406d4065801e366c08e8b6100ca2822049c7310b524c4c0d68a48811b02ec07d40358f2e46c43cc8755006a14248d28599275901962988c548027004c007927900ca51342a18c7a80cf27bc63d404f8cd204e2007c5ab001d) (q (ReplayFast.packedGroup 6 0x3402a86d900be01d42c185eb006a17ec01081a9041500962b5800900ba00a41b2800d004a015434c804900be01d401d8041006b1b6434c805126aa02e40468c2b01ad00c6014836500d200c41968025806a14b4012918e806b46340508fd08067045c05882fa8063003402a85dc805300c401483ea806301a4004803101be00a46d9809b00c100c6018802900fe0d940348009006a01840198077020a010c291808f230201f48c74077918608fc0a586e9236201da019c0690922003c33a918f011e128401790ca806300a410280290062513c03f8365006a187404f80330146023c8c780b12315028e157803500fe04ac0a594990e0e1ed499d865e813f2ef45a38f090256250c37a403189fa0b941b280350c3a19843d786eb0062050463490cb0162431a04dc09b010a16c42f6801300d2001c5f9409b8052026c0098069103200a42d2809b80d206cc6d8406381822832023c10b27f9005e2d88085002602fc03180090c5a15d400b401d80d2026408e4017813616ec2de801d0136005c16685b1013e047404c82e5010a011c77d409f80d201b406f409b8b5a005e2d980170026339200bc01306ae0b342d8801723f61bdc38a836f001a1d3200bc2cd12aa186c2de85bb002e15cc04d85b3017a31ea04dc2cd05ce4aa4a038e070dd2064415992ef0cf212740d980ef098a118c98a8c5500d2317a00bc5b1002e004c0428a92802f0d5c16685bb0b7a186c00b857523f5005e34086f70f6a1c54330801706dd007616683570c360c341f981910dee1c54051836e80030074000407580ea0002017c02f0001024e0ef800080bf089c000405d819e000202ac22f000101261168000803717fc00d8734808f043c524404180fa02c48bf403ba26a4134889855f22b9009605880a11fd5006e0128fca800f0004065855300c6000406585a50b562f8c5e181930366301a000c0bf0002015406e400180260002002c05d01b5000600d8001097601040028441000e42ec03e90c2800f01040028e05028200ea002c0050162001c861916f0282125401d4041801243e4370884500fa1ff2011c1b30069006e06280dc8023026c07e899a8003006c00080090052004401140018052002400880410a26011c00081410ae2430a023c69900121cb41108225008e09ec4244041801200a4008812500750046008804100be14cc0668029001243e404f87fd009203cc06480a10eed010600d80cd00221abc01480d10012024c2fa809123fa43e49ab821704010046020801108824d54002925b0162459a020c0cd065a006e01480cd0169004601480cd01a20d9400880b30036001419680ea8037033401480d1016603943d4822506ca174402087bf046100461b2869909e600a400480111c0a039c08991db1d560d3400d80e90461004634c84f300520334068800901c21ea4a0d9137017603cc07b907702261a6c9b6801081c31a644f580e081d7001c8b040e18d320382074c86104a6011a070c365019a034483b817f0462056c1fc80e08097012c35b8b3680b3016403f806106860222070c12101f22f92047c4ff0a1200d200ec59305de023a005c01d00150376915800a81b710440054085810a002a06aca6500150346333800a819f18fc00540c58c52002a053c6270015024e321800a8117156404940758236002a026c0c11411012e3f59440805f002c19c856318d2012a00fc0c113290036332800a800b00240068fc5028e0f4c841800500e900360058009001a007c841804d0f521a6457580b9208a455c04584b728364d5c09280f309e643cc017834d06ce093c8b281552285022e006801f2106022c25d849522da01f48bc408b80160024006801f210601a425a812527ca193c32880f4801b002c004808b2106029c0348629096a016434c81a90366033c0068642814f002c97a813e811703c4a0d806926f901ee05d80c5086e029a01cc953001500d60058ce10cca00e46f392ed001237bc60480610a820b3406880691b66069c517807f011600d4573846500f5034604480990112018402c8efa819b12d400540cb8672002a060c1a7023902fe97a800a816f046403e842b29f902be16782cd176102b604c8efa815302b4290405980b20182053cabd00a502560348a7b27ea125a00cc0190d3901e603c80a9012a3f7203ccfeb00f2465a049c5571e51021e0fc800a802700e4005c00b002501ee02781b880ef187433084fd0a1204aa019c787006613f4284814b0255014e04b805280e7042c8fc405f80be02840588fc480bf02bc7e4401180be4f44008406980d212cc00940698966002e00583010125019603b89d080b710f40344057a132427c263906c809701ac008403ba10a01f483f80a101623d5c2209082805b0264310402b9fde1e2c7c84029896e00ea00fc141217d0066058871c801f003c01c800f096e065400780190052189c00f800900560e8c9c784508033003c33292ed001e00a425b83990916016c25986752772014c004805700a20064221807b03fa00b4032851c805b53e4039802d1326265c4d2898b09961cc2016c0e1005a012a039c0a11135012e4d889ad1ce626da016c2cd00961bd437c86eb0ea23c9490388cd145d003e0438073001e00a4053802c80a7014c0974087872e004a03dc5810ba22ac2015d3b90e6a021a014c02900f6) (ReplayFast.packedGroup 5 0x960d3801880174274005401f8006289c22a80cd16ca015409280e30e52009a00ec5a500c5006600c801f001e000c08e80bf0cfa16945e182cd14ea007406f401f803e2ccc008c00309f2004200ec003023a007477d4021a59a091200fc019003e1694655401f8b560066674800d11560064599801f09e22d940a8804511ad007e0018cd900322ccc08e8689007a001200cd24f19c9005e0078025059a005c00c802d000614fc166801f0b5a00845648005015602740444019804a003c0148003023a00646c180cd02c900a600b8025001e008e08782cd0159007e00180190239005e00180250026003c00b811d0032366a00bc01300da005c6dd8ce9019a008a00bc00f00de004c00b80bf003d009600180bf0026001c607800f17d2005c037801f8f5e21c47564019802e17b2007c025001e06cc030400f801e004c00c8025034e1b2a00cc003001e049406680bf08aa2d9409f80550065003e009800f08aa2d9402e800180aa0002007c0030026003c1cf8019017e012c1b29183003e024c8978571088a2e1a00fc4f300060094009800f017e0d941cf804b034606bc2b58f0d2306006401c80a5228e01042999181014210bc7e681cb00be44ba00cc0ab004a25440c980cd0026231c00180bf019a50140c9801f0026003c04285b123f21d0c8d8804b0cbd000600180cd01c600643948001004f04ec0194025a61a000c08e802700c2004c5978025010a2cdc2d8847101be00740d4898f000a140490f4027800602fc57e811d166e03340c980df164a01cc3a186f308ce2c4a012c443010d001602780048043000c0608a10802b0d5c90c86e90dd646c4379871321c21f4ca4a836f002e10cc145819b01b2009c649400f800602a2005d2190dd61c4c37486f32362525400a87d321c20d5c0988433052a034c1b74003817e00a403480030366037a001c0250006381434c8029036606a401a84f703120d3400540038062009400184950922003c17d802f0ac600dc02b81470055000e0348025006201740148365036606a406f8021006a13dc001809509fe535a01ac9bb13c21cbc4d44021841600a401081b3006900860188069064a00a402e8025000613fc39084f7012a002419684a30042123417d80a100fa3f72010c4f7092e008408a82e2806b3ba443240038012013c03d812b00a6010c0ba800301a900960128031805214ac03493fb245e04dc00680c6804b01a40148365004a122c246806b08de025c018832509fe00ec34c803529f202dc105403b80f20bea01ac025091a1a6434140318082432c0a0908c804b01a401280e3092a04fc019402580620094004805d0052))) (q (ReplayFast.packedGroup 4 0x2e0018007003a003c04c800b010a171c2e4817703ae4ffa005c0190016001c04c800f001a06cc01c400d817e0264066800d03b6043c00a90630b4a11845fb400d817e02640878021002a1bbc04180708017001c0078099017e02bc9fe400780060074003801f0b4a0092003c019000e002c0d980368017029c05f8365006602140c980910b8e006a003c019017e003c01485ed0b62021401a40038006005c013802b0032003c05f802f0bda16c404285ad0059000e05f800f0032005c01180031816043c0d9818b0015000e0038023001e006400b8003280e381c15085a5032210cc14580d9007e030a001c00f059a005c0ed800d0006011c55b4003801a00c400c802306ae026400e83651e1a001404885af0005003600781db03ae00640118357003a0d9401d800d07e20ea201dc017001e2a0c08781b3033e002a011c00f002e37d40118c128007000c02c40398006040201bc003011100d60019326801b0034040403380064c8a018c003073d00be0018bea805b000c562402b80063652014c00317d1009e0018d9e804b000c6d1401f8006366a00ec003004a007c1cf800f024a007406081110132022c849401d804a007c00c80bf003a003c08785ab135a0054501401d80060072012c003003e003c026802513fa011c16680bf1365) (q (ReplayFast.packedGroup 1 0x19c1aa81cf0366275c91440018006029c006845500022d92006cab9000b00741a68005000602fc04282c50022171c2e4805b0e6a02440bb80650389) (ReplayFast.packedGroup 0 0x90026003c00c800700160014000810f281e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36809 : (runProg 6 (evenMask 217) (s36809,get4 s36809 0) p36809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h35 h46 h54 h64 h76 h79 h84 h93 h96 h99 h100 h108 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s36809 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4227,Z6892,(R u1 Z5 1)⟩,⟨Z935,Z5010,Z935,Z935⟩,⟨Z1937,(R Z5487 u127 127),Z1937,Z1937⟩,⟨(R u121 Z2961 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z261,(R Z4404 u93 93),(R Z7131 u28 28),Z261⟩,⟨(R Z1128 u118 118),(R Z5229 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5577 u93 93) u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3339,Z6212,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z431 65),Z4571,Z7492,(R u65 Z431 65)⟩,⟨Z1339,Z5316,Z1339,Z1339⟩,⟨Z2404,(R Z5661 u100 100),Z2404,Z2404⟩,⟨Z3593,(R Z6560 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z700 u80 80),Z4926,Z7773,(R Z700 u80 80)⟩,⟨(R u65 Z1704 65),(R Z5399 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2662 u99 99) u116 116),Z5756,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3818,Z6767,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4276,(R Z6930 u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z999 84),Z5031,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1981 7),(R (R Z5513 u93 93) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),Z6000,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z296,(R Z4436 u96 96),(R Z7172 u116 116),Z296⟩,⟨(R u71 Z1167 71),(R Z5251 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u35 Z2207 35),(R Z5598 u96 96),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3388,Z6292,Z3388,Z3388⟩⟩,⟨⟨(R Z487 u76 76),(R Z4619 u127 127),(R Z7588 u28 28),(R Z487 u76 76)⟩,⟨Z1379,(R (R Z5339 u93 93) u127 127),Z1379,Z1379⟩,⟨(R Z2449 u79 79),(R Z5681 u100 100),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3645,(R Z6624 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u16 Z762 16),(R Z4948 u117 117),(R Z7842 u116 116),(R u16 Z762 16)⟩,⟨(R Z1760 u100 100),(R Z5421 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2735,(R Z5784 u117 117),Z2735,Z2735⟩,⟨Z3863,Z6810,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4312 u127 127),(R Z6993 u28 28),(R u1 Z41 1)⟩,⟨Z1032,(R (R Z5053 u117 117) u127 127),Z1032,Z1032⟩,⟨(R Z2024 u99 99),(R Z5532 u93 93),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u108 Z3116 108),Z6080,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4470 u100 100),(R Z7254 u28 28),(R u71 Z328 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5270,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5617 u96 96),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3475,Z6426,Z3475,Z3475⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z4654,(R Z7646 u28 28),(R u16 (R u12 Z547 12) 16)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5356 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3696,Z6714,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z827 1),(R Z4969 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u35 Z1822 35),(R Z5438 u96 96),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R Z2849 u56 56),(R Z5810 u127 127),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨(R Z4067 u93 93),(R Z6840 u28 28),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4368 u127 127),Z7048,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u54 Z1083 54),(R Z5208 u93 93),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u57 Z2086 57),(R (R Z5555 u93 93) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6136,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4508 u100 100),(R Z7292 u116 116),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z5292,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2345,(R (R Z5637 u96 96) u127 127),Z2345,Z2345⟩,⟨Z3547,Z6484,Z3547,Z3547⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4702,(R Z7733 u28 28),(R (R Z649 u79 79) u93 93)⟩,⟨Z1579,Z5376,Z1579,Z1579⟩,⟨Z2596,(R Z5728 u117 117),Z2596,Z2596⟩,⟨Z3754,(R Z6746 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z4990 u96 96) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1894,Z5459,Z1894,Z1894⟩,⟨(R u57 Z2940 57),Z5838,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4108 u117 117),Z6862,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4240 u117 117),Z6898,(R u1 Z13 1)⟩,⟨(R (R Z942 u3 3) u20 20),Z5015,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1952,(R Z5493 u127 127),Z1952,Z1952⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5962,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z268,(R Z4415 u93 93),Z7140,Z268⟩,⟨(R u7 Z1137 7),(R (R Z5235 u96 96) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2163 108),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3353,Z6232,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z452 12),Z4590,(R Z7512 u28 28),(R u12 Z452 12)⟩,⟨Z1360,Z5320,Z1360,Z1360⟩,⟨Z2413,(R Z5667 u100 100),Z2413,Z2413⟩,⟨Z3608,(R Z6568 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R Z704 u80 80),(R Z4933 u117 117),(R Z7785 u116 116),(R Z704 u80 80)⟩,⟨Z1724,(R Z5404 u117 117),Z1724,Z1724⟩,⟨Z2668,(R Z5767 u127 127),Z2668,Z2668⟩,⟨Z3825,Z6771,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4284,Z6953,(R u65 Z29 65)⟩,⟨(R u84 Z1007 84),Z5037,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u35 (R u7 Z1990 7) 35),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R u121 Z3047 121),Z6020,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4447 u96 96),Z7185,(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R Z5256 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2221 108),(R Z5603 u96 96),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3427,(R Z6362 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z491,Z4630,(R Z7594 u28 28),Z491⟩,⟨Z1388,(R Z5343 u96 96),Z1388,Z1388⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5688 u100 100),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3656,(R Z6668 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R Z4953 u96 96),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨(R Z1764 u100 100),(R Z5425 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z5791,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3875,Z6820,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4320 u96 96),Z7003,(R u1 Z45 1)⟩,⟨Z1046,(R Z5195 u96 96),Z1046,Z1046⟩,⟨(R Z2053 u56 56),(R Z5537 u93 93),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3198 126),Z6100,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z334,(R Z4478 u100 100),Z7262,Z334⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5276 u127 127),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2313,(R Z5623 u96 96),Z2313,Z2313⟩,⟨Z3500,Z6440,Z3500,Z3500⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z4660 u117 117),Z7654,(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R u126 Z1544 126),(R Z5361 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2541 121),Z5712,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3713,Z6723,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4975 u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,(R Z5444 u100 100),Z1830,Z1830⟩,⟨(R u120 Z2858 120),(R Z5819 u117 117),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z4074 u100 100),(R (R Z6846 u28 28) u116 116),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4376 u93 93) u100 100),Z7060,(R u84 Z179 84)⟩,⟨Z1104,Z5212,Z1104,Z1104⟩,⟨(R u121 Z2112 121),(R Z5561 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6160,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4531,Z7326,(R u71 Z370 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5298,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2380 126),(R (R Z5642 u96 96) u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3563,Z6504,Z3563,Z3563⟩⟩,⟨⟨(R u16 Z653 16),(R Z4707 u127 127),(R Z7740 u28 28),(R u16 Z653 16)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z5381 u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R (R Z2612 u116 116) u118 118),Z5736,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3760,Z6751,Z3760,Z3760⟩⟩,⟨⟨Z899,(R Z4994 u100 100),Z899,Z899⟩,⟨Z1902,Z5467,Z1902,Z1902⟩,⟨(R u57 Z2947 57),Z5845,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4120 u127 127),Z6873,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4256,Z6911,(R u1 Z17 1)⟩,⟨(R u84 Z948 84),(R Z5020 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1963,(R Z5499 u117 117),Z1963,Z1963⟩,⟨Z3018,Z5978,Z3018,Z3018⟩⟩,⟨⟨Z287,(R (R Z4420 u93 93) u127 127),Z7147,Z287⟩,⟨(R u7 Z1145 7),(R Z5239 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2173 108),(R (R Z5589 u96 96) u100 100),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3375,Z6252,Z3375,Z3375⟩⟩,⟨⟨Z459,Z4596,Z7533,Z459⟩,⟨(R Z1365 u28 28),(R Z5326 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2423,(R Z5672 u100 100),Z2423,Z2423⟩,⟨Z3614,Z6584,Z3614,Z3614⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4940 u100 100),Z7795,(R u16 (R u7 Z714 7) 16)⟩,⟨Z1743,Z5410,Z1743,Z1743⟩,⟨(R (R Z2688 u20 20) u56 56),Z5772,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,⟨Z3840,(R Z6777 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4294,(R Z6972 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z1017 84),Z5042,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u35 (R u7 Z1996 7) 35),(R (R Z5522 u93 93) u100 100),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u121 Z3060 121),Z6030,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4452 u96 96),(R Z7225 u116 116),(R u7 Z315 7)⟩,⟨Z1184,Z5260,Z1184,Z1184⟩,⟨(R u108 Z2269 108),(R Z5608 u96 96),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3443,(R Z6394 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u12 Z499 12),(R Z4636 u117 117),Z7599,(R u12 Z499 12)⟩,⟨Z1392,(R Z5347 u96 96),Z1392,Z1392⟩,⟨(R u108 Z2481 108),(R Z5693 u100 100),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3666,(R Z6684 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),Z4959,(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨(R u35 Z1779 35),(R (R Z5430 u93 93) u127 127),(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨Z2825,(R Z5798 u117 117),Z2825,Z2825⟩,⟨Z3883,Z6826,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4336,(R Z7025 u116 116),(R u65 Z65 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5199,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u120 Z2059 120),(R Z5543 u93 93),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u126 Z3203 126),Z6116,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4488 u100 100),(R Z7270 u116 116),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R Z5281 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5627 u96 96),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3506,Z6448,Z3506,Z3506⟩⟩,⟨⟨Z615,Z4674,Z7675,Z615⟩,⟨Z1553,Z5365,Z1553,Z1553⟩,⟨(R Z2556 u117 117),Z5717,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3722,Z6731,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z854 65),(R Z4981 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z5449 u100 100),Z1871,Z1871⟩,⟨(R u120 Z2914 120),Z5826,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z4091,Z6851,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4388 u93 93),Z7101,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1110,Z5217,Z1110,Z1110⟩,⟨(R u121 Z2121 121),(R Z5566 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3321,Z6172,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),Z4547,(R Z7356 u28 28),(R u65 Z415 65)⟩,⟨Z1322,(R Z5303 u117 117),Z1322,Z1322⟩,⟨(R u126 Z2388 126),(R (R Z5648 u96 96) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3570,(R Z6528 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4719 u117 117) u127 127),(R Z7747 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,(R Z5386 u117 117),Z1659,Z1659⟩,⟨(R u35 Z2623 35),Z5741,(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3789,Z6755,Z3789,Z3789⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z4998 u100 100) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1921 u117 117),Z5473,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2953 121),(R Z5853 u117 117),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4200 u93 93),(R Z6883 u116 116),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4266 u100 100),Z6923,(R u65 Z21 65)⟩,⟨Z961,(R Z5025 u117 117),Z961,Z961⟩,⟨(R Z1974 u118 118),(R (R (R Z5509 u93 93) u96 96) u100 100),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3022 57),(R Z5990 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z292,(R Z4428 u96 96),(R Z7161 u116 116),Z292⟩,⟨(R u71 Z1158 71),(R Z5247 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,(R (R Z5593 u96 96) u100 100),Z2189,Z2189⟩,⟨Z3382,Z6272,Z3382,Z3382⟩⟩,⟨⟨Z483,(R Z4607 u117 117),Z7572,Z483⟩,⟨Z1372,(R Z5333 u93 93),Z1372,Z1372⟩,⟨Z2428,(R (R Z5676 u100 100) u117 117),Z2428,Z2428⟩,⟨Z3620,Z6600,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z722 7),Z4944,(R Z7810 u116 116),(R u7 Z722 7)⟩,⟨Z1756,(R Z5417 u127 127),Z1756,Z1756⟩,⟨(R u54 Z2722 54),Z5777,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3859,(R Z6804 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4306,Z6981,(R u1 Z37 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5047 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2013 71),(R (R Z5526 u93 93) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6052,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4463 u96 96),(R Z7248 u28 28),(R u71 Z321 71)⟩,⟨(R Z1206 u56 56),(R Z5264 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5612 u96 96),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3454,(R Z6410 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4648 u127 127),(R Z7621 u116 116),(R (R Z540 u76 76) u79 79)⟩,⟨(R u84 Z1429 84),(R Z5352 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2497 108),(R (R Z5698 u100 100) u117 117),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3689,Z6708,Z3689,Z3689⟩⟩,⟨⟨Z811,(R Z4965 u127 127),Z811,Z811⟩,⟨(R u35 (R Z1790 u3 3) 35),(R Z5434 u96 96),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨Z2840,Z5805,Z2840,Z2840⟩,⟨Z4055,Z6831,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4356 u117 117),Z7041,(R u65 Z69 65)⟩,⟨Z1077,Z5203,Z1077,Z1077⟩,⟨(R u120 Z2072 120),(R (R Z5550 u93 93) u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6126,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4495 u100 100),Z7282,(R u16 (R u7 Z342 7) 16)⟩,⟨(R u121 Z1265 121),Z5287,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2336,(R Z5632 u96 96),Z2336,Z2336⟩,⟨Z3522,Z6464,Z3522,Z3522⟩⟩,⟨⟨Z623,Z4688,(R (R Z7695 u28 28) u116 116),Z623⟩,⟨Z1566,Z5371,Z1566,Z1566⟩,⟨(R u54 Z2573 54),Z5723,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3739,Z6740,Z3739,Z3739⟩⟩,⟨⟨Z873,(R Z4985 u96 96),Z873,Z873⟩,⟨Z1883,Z5454,Z1883,Z1883⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z5831 u127 127),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,⟨Z4100,Z6857,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4396 u93 93),(R Z7116 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u118 118),(R (R Z5223 u93 93) u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2128 121),(R (R Z5571 u93 93) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3327,Z6192,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z424 65),Z4562,Z7383,(R u65 Z424 65)⟩,⟨Z1331,(R Z5312 u127 127),Z1331,Z1331⟩,⟨(R u126 Z2394 126),(R Z5654 u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3578,(R Z6546 u28 28),Z3578,Z3578⟩⟩,⟨⟨Z687,Z4921,(R (R Z7761 u28 28) u116 116),Z687⟩,⟨(R u65 Z1692 65),(R Z5393 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,(R Z5746 u127 127),Z2652,Z2652⟩,⟨Z3799,Z6761,Z3799,Z3799⟩⟩,⟨⟨Z910,Z5003,Z910,Z910⟩,⟨Z1925,(R Z5480 u127 127),Z1925,Z1925⟩,⟨(R u121 Z2957 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4212,Z6888,Z4212,Z4212⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4230,Z6893,(R u1 Z6 1)⟩,⟨(R (R Z938 u3 3) u20 20),(R Z5011 u127 127),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u54 Z1940 54),Z5488,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2962 121),Z5956,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z262,(R (R Z4407 u93 93) u117 117),(R Z7132 u28 28),Z262⟩,⟨Z1129,(R Z5230 u93 93),Z1129,Z1129⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5579 u93 93),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3341,Z6216,Z3341,Z3341⟩⟩,⟨⟨Z436,(R Z4575 u117 117),Z7495,Z436⟩,⟨Z1340,Z5317,Z1340,Z1340⟩,⟨Z2407,(R (R Z5662 u100 100) u127 127),Z2407,Z2407⟩,⟨Z3594,(R (R Z6562 u28 28) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R Z701 u80 80),Z4927,(R Z7774 u116 116),(R Z701 u80 80)⟩,⟨(R Z1706 u99 99),Z5401,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z5760 u127 127),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3821,Z6768,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4278,Z6931,(R u65 Z26 65)⟩,⟨(R u84 Z1001 84),Z5034,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u35 (R u7 Z1984 7) 35),(R (R Z5514 u93 93) u96 96),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R u57 Z3033 57),Z6006,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z297,(R Z4439 u96 96),Z7175,Z297⟩,⟨(R u71 Z1169 71),(R Z5252 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2212 u44 44),(R Z5599 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3390,Z6350,Z3390,Z3390⟩⟩,⟨⟨(R Z488 u76 76),(R Z4620 u127 127),(R Z7589 u28 28),(R Z488 u76 76)⟩,⟨Z1381,(R (R Z5340 u96 96) u100 100),Z1381,Z1381⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5685 u100 100),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3647,Z6628,Z3647,Z3647⟩⟩,⟨⟨(R u16 (R u12 Z764 12) 16),Z4950,(R Z7846 u116 116),(R u16 (R u12 Z764 12) 16)⟩,⟨(R Z1761 u100 100),(R Z5422 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2745 u61 61),(R (R Z5785 u117 117) u127 127),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3864,Z6812,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4315 u93 93),(R Z6995 u28 28),(R u1 Z42 1)⟩,⟨Z1038,(R Z5056 u127 127),Z1038,Z1038⟩,⟨Z2030,(R Z5534 u93 93),Z2030,Z2030⟩,⟨(R Z3119 u116 116),Z6084,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4472 u100 100),(R (R Z7255 u28 28) u116 116),(R u71 Z329 71)⟩,⟨(R u84 Z1220 84),Z5271,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2295,(R Z5619 u96 96),Z2295,Z2295⟩,⟨Z3488,Z6428,Z3488,Z3488⟩⟩,⟨⟨(R u12 Z548 12),Z4655,(R Z7647 u28 28),(R u12 Z548 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5357 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R (R Z5707 u100 100) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,Z6715,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z840 65),(R Z4971 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u35 Z1824 35),(R (R Z5439 u96 96) u117 117),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R Z2850 u56 56),(R Z5812 u117 117),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z4068 u93 93),(R Z6842 u28 28),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4371 u93 93) u96 96),(R Z7051 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R Z5209 u96 96),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R (R Z5558 u93 93) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6138,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4510 u100 100) u127 127),Z7314,(R u71 Z364 71)⟩,⟨(R Z1282 u93 93),Z5293,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2346,(R Z5638 u96 96),Z2346,Z2346⟩,⟨Z3548,(R Z6488 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R Z650 u93 93),Z4703,(R Z7735 u28 28),(R Z650 u93 93)⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),Z5377,(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,⟨(R (R Z2607 u116 116) u118 118),Z5730,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3756,Z6747,Z3756,Z3756⟩⟩,⟨⟨(R u84 Z892 84),(R Z4991 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1897,(R Z5460 u117 117),Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R Z5839 u117 117),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4115,Z6869,Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4247,(R Z6899 u116 116),(R u1 Z14 1)⟩,⟨(R Z943 u3 3),Z5016,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1954,Z5494,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5964,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z269,(R Z4416 u93 93),Z7142,Z269⟩,⟨(R u7 Z1139 7),(R Z5236 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2164 108),(R (R Z5586 u93 93) u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3359,Z6240,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z453 12),Z4592,Z7513,(R u12 Z453 12)⟩,⟨(R Z1362 u28 28),Z5321,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2415,(R (R Z5668 u100 100) u117 117),Z2415,Z2415⟩,⟨Z3610,Z6570,Z3610,Z3610⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4937,Z7788,(R u16 (R u7 Z707 7) 16)⟩,⟨Z1726,Z5406,Z1726,Z1726⟩,⟨Z2669,Z5768,Z2669,Z2669⟩,⟨Z3830,Z6773,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4287,(R Z6961 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z1008 84),(R Z5038 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1992 7),(R (R Z5519 u93 93) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),(R Z6022 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4448 u96 96),(R Z7217 u28 28),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R (R Z5257 u100 100) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2222 108),(R (R Z5604 u96 96) u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3428,Z6368,Z3428,Z3428⟩⟩,⟨⟨(R Z492 u76 76),Z4631,(R (R Z7595 u28 28) u116 116),(R Z492 u76 76)⟩,⟨Z1389,(R Z5344 u96 96),Z1389,Z1389⟩,⟨Z2454,(R (R Z5689 u100 100) u117 117),Z2454,Z2454⟩,⟨Z3661,Z6672,Z3661,Z3661⟩⟩,⟨⟨(R u16 Z773 16),(R Z4954 u100 100),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u35 Z1767 35),(R Z5426 u93 93),(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z5795 u127 127),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3880,Z6821,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4322 u100 100),Z7006,(R u65 Z62 65)⟩,⟨Z1047,(R Z5196 u100 100),Z1047,Z1047⟩,⟨(R Z2054 u56 56),(R (R Z5538 u93 93) u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3199 126),Z6104,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4482 u100 100),(R Z7263 u116 116),(R u7 Z335 7)⟩,⟨Z1235,Z5277,Z1235,Z1235⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5624 u96 96) u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3501,(R Z6442 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z599,Z4666,(R Z7658 u116 116),Z599⟩,⟨(R u126 Z1545 126),(R (R Z5362 u100 100) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2542 121),(R Z5713 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3715,Z6725,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z849 65),(R Z4977 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,(R Z5445 u100 100),Z1834,Z1834⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5822 u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4076 u100 100),(R Z6847 u28 28),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4379 u93 93),Z7062,(R (R Z189 u76 76) u100 100)⟩,⟨Z1105,Z5213,Z1105,Z1105⟩,⟨(R u121 Z2115 121),(R (R Z5562 u93 93) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3317,(R Z6162 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z387,Z4532,Z7337,Z387⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5299 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2382 126),(R (R Z5643 u96 96) u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3564,Z6512,Z3564,Z3564⟩⟩,⟨⟨(R u16 Z654 16),(R Z4708 u127 127),(R Z7742 u28 28),(R u16 Z654 16)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5383,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2613,(R Z5737 u127 127),Z2613,Z2613⟩,⟨Z3762,Z6752,Z3762,Z3762⟩⟩,⟨⟨(R u84 Z901 84),(R Z4995 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1908,Z5468,Z1908,Z1908⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5846 u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4192,Z6875,Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4259 u93 93),(R Z6915 u116 116),(R (R u1 Z18 1) u3 3)⟩,⟨(R u84 Z950 84),Z5021,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1965,(R Z5502 u127 127),Z1965,Z1965⟩,⟨(R u57 Z3019 57),Z5980,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z288,(R (R Z4422 u96 96) u100 100),(R Z7150 u116 116),Z288⟩,⟨(R u7 Z1146 7),(R Z5241 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2175 108),(R (R Z5590 u96 96) u100 100),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3376,(R Z6256 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z472,Z4598,(R Z7537 u116 116),Z472⟩,⟨(R Z1366 u28 28),(R (R Z5327 u93 93) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2425,(R Z5673 u100 100),Z2425,Z2425⟩,⟨Z3615,Z6592,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z716 7),Z4941,(R Z7796 u116 116),(R u7 Z716 7)⟩,⟨Z1744,(R Z5411 u127 127),Z1744,Z1744⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z5773 u127 127),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3841,Z6797,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4295,Z6973,(R u65 Z34 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5043 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1997 7),(R (R Z5523 u93 93) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3069 u127 127),Z6032,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4455 u96 96) u117 117),Z7232,(R u7 (R Z317 u3 3) 7)⟩,⟨Z1196,Z5261,Z1196,Z1196⟩,⟨(R u108 Z2271 108),(R Z5609 u96 96),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3445,Z6400,Z3445,Z3445⟩⟩,⟨⟨(R u12 Z503 12),Z4644,Z7602,(R u12 Z503 12)⟩,⟨Z1393,(R (R Z5348 u96 96) u117 117),Z1393,Z1393⟩,⟨(R u108 Z2485 108),(R (R Z5694 u100 100) u117 117),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3668,Z6688,Z3668,Z3668⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),Z4960,(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨(R u35 (R Z1787 u3 3) 35),(R (R Z5431 u96 96) u100 100),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨Z2836,(R Z5801 u127 127),Z2836,Z2836⟩,⟨Z3885,(R Z6827 u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4340,Z7026,(R u65 Z66 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5200,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u120 Z2064 120),(R Z5544 u93 93),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 Z3205 126),Z6118,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4490 u100 100),Z7278,(R u16 (R u7 Z339 7) 16)⟩,⟨(R u57 Z1250 57),Z5283,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2321 u61 61),(R (R Z5628 u96 96) u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3517,Z6452,Z3517,Z3517⟩⟩,⟨⟨Z618,Z4675,(R Z7676 u116 116),Z618⟩,⟨Z1554,Z5366,Z1554,Z1554⟩,⟨Z2560,Z5719,Z2560,Z2560⟩,⟨Z3733,Z6732,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z856 65),(R Z4982 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1874,(R (R Z5450 u100 100) u117 117),Z1874,Z1874⟩,⟨(R u120 Z2924 120),(R Z5827 u127 127),(R u120 Z2924 120),(R u120 Z2924 120)⟩,⟨Z4094,Z6853,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4390 u93 93),(R Z7105 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z5218 u117 117),Z1114,Z1114⟩,⟨(R u121 Z2123 121),(R Z5567 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3322,Z6180,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),Z4548,(R Z7357 u28 28),(R u65 Z418 65)⟩,⟨Z1325,Z5305,Z1325,Z1325⟩,⟨(R u126 Z2390 126),(R (R (R Z5649 u96 96) u117 117) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3572,Z6532,Z3572,Z3572⟩⟩,⟨⟨Z683,(R (R Z4720 u117 117) u127 127),(R Z7754 u28 28),Z683⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5389 u127 127),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2626,(R Z5742 u127 127),Z2626,Z2626⟩,⟨Z3793,Z6756,Z3793,Z3793⟩⟩,⟨⟨(R u84 Z905 84),(R Z5000 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1922 u117 117),Z5475,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2954 121),Z5855,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4203 u96 96),Z6884,(R Z4203 u96 96),(R Z4203 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4268 u100 100),Z6924,(R u65 Z22 65)⟩,⟨Z969,Z5027,Z969,Z969⟩,⟨(R Z1975 u118 118),(R (R Z5510 u93 93) u96 96),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3029 57),(R Z5992 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z293,(R Z4430 u96 96),Z7162,Z293⟩,⟨(R u71 Z1161 71),(R Z5248 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u35 Z2200 35),(R (R (R Z5594 u96 96) u100 100) u117 117),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3384,Z6276,Z3384,Z3384⟩⟩,⟨⟨Z484,Z4614,Z7577,Z484⟩,⟨Z1373,(R Z5334 u93 93),Z1373,Z1373⟩,⟨Z2429,(R Z5678 u100 100),Z2429,Z2429⟩,⟨Z3633,Z6612,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z723 7),Z4945,(R Z7817 u116 116),(R u7 Z723 7)⟩,⟨Z1757,(R (R Z5418 u93 93) u96 96),Z1757,Z1757⟩,⟨(R u54 Z2723 54),(R Z5778 u127 127),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3860,Z6806,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4307,(R Z6982 u28 28),(R u1 Z38 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5049,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2018 71),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6056,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4464 u96 96),(R Z7249 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5266,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z5613 u96 96) u117 117),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3456,(R Z6412 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4650,Z7622,(R (R Z541 u76 76) u79 79)⟩,⟨(R u84 Z1435 84),(R Z5353 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2504 u80 80),(R Z5700 u100 100),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3690,(R Z6710 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4966 u93 93) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u35 (R Z1791 u3 3) 35),(R Z5435 u96 96),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨Z2842,(R Z5806 u127 127),Z2842,Z2842⟩,⟨Z4056,Z6833,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4364,(R Z7043 u28 28),(R u65 Z70 65)⟩,⟨Z1079,(R Z5204 u117 117),Z1079,Z1079⟩,⟨(R u120 Z2076 120),(R Z5551 u93 93),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3231,Z6128,Z3231,Z3231⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4498 u100 100) u117 117),Z7284,(R u16 (R u7 Z343 7) 16)⟩,⟨(R u121 Z1270 121),(R Z5288 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2339,(R Z5633 u96 96),Z2339,Z2339⟩,⟨Z3524,Z6470,Z3524,Z3524⟩⟩,⟨⟨Z625,(R Z4691 u127 127),Z7699,Z625⟩,⟨Z1568,(R Z5372 u127 127),Z1568,Z1568⟩,⟨Z2576,(R Z5724 u127 127),Z2576,Z2576⟩,⟨Z3741,Z6742,Z3741,Z3741⟩⟩,⟨⟨Z882,(R Z4986 u96 96),Z882,Z882⟩,⟨Z1885,Z5455,Z1885,Z1885⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z5833 u117 117),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,⟨Z4102,Z6858,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4399 u93 93),Z7122,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5224 u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2136,(R (R Z5573 u93 93) u117 117),Z2136,Z2136⟩,⟨Z3328,(R Z6194 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z427 65),Z4563,Z7385,(R u65 Z427 65)⟩,⟨Z1336,(R Z5313 u93 93),Z1336,Z1336⟩,⟨Z2396,(R Z5657 u100 100),Z2396,Z2396⟩,⟨Z3579,(R Z6548 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z695,Z4922,(R (R Z7766 u28 28) u116 116),Z695⟩,⟨(R u65 Z1694 65),(R Z5396 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,(R Z5748 u117 117),Z2657,Z2657⟩,⟨Z3800,(R Z6762 u116 116),Z3800,Z3800⟩⟩,⟨⟨Z915,Z5005,Z915,Z915⟩,⟨Z1928,Z5481,Z1928,Z1928⟩,⟨(R u121 Z2958 121),(R Z5862 u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4214,Z6889,Z4214,Z4214⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4235,Z6895,(R u1 Z7 1)⟩,⟨(R (R Z940 u3 3) u20 20),Z5013,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R Z1946 u46 46),Z5489,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2963 121),Z5958,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z265,(R (R Z4408 u93 93) u117 117),(R (R Z7135 u28 28) u116 116),Z265⟩,⟨(R u7 Z1132 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5580 u93 93) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3351,Z6224,Z3351,Z3351⟩⟩,⟨⟨Z440,(R Z4576 u117 117),(R Z7502 u28 28),Z440⟩,⟨Z1341,Z5318,Z1341,Z1341⟩,⟨Z2409,(R Z5665 u100 100),Z2409,Z2409⟩,⟨Z3595,(R (R Z6564 u28 28) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R Z702 u80 80),Z4929,Z7782,(R Z702 u80 80)⟩,⟨Z1712,(R Z5402 u127 127),Z1712,Z1712⟩,⟨(R (R Z2664 u99 99) u116 116),Z5761,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3823,(R Z6769 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4280,(R Z6949 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z1002 84),(R Z5035 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1986 7),(R (R Z5515 u93 93) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z6008,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z298,(R Z4440 u96 96),Z7179,Z298⟩,⟨(R u71 Z1171 71),(R Z5253 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2216 108),(R Z5601 u96 96),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3424,Z6352,Z3424,Z3424⟩⟩,⟨⟨(R Z489 u76 76),Z4623,(R Z7591 u28 28),(R Z489 u76 76)⟩,⟨Z1384,(R Z5341 u96 96),Z1384,Z1384⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z5686 u100 100) u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3649,Z6656,Z3649,Z3649⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),(R Z4951 u127 127),(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨(R Z1762 u100 100),(R Z5423 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z5789,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3866,(R Z6816 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4316 u93 93),(R Z6996 u28 28),(R u1 Z43 1)⟩,⟨Z1041,Z5193,Z1041,Z1041⟩,⟨Z2041,(R Z5535 u93 93),Z2041,Z2041⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6092,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4474 u100 100),Z7259,(R u71 Z332 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5272,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2308,(R Z5620 u96 96),Z2308,Z2308⟩,⟨Z3489,Z6430,Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z4656,(R (R Z7650 u28 28) u116 116),(R u16 (R u12 Z551 12) 16)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5358 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2524 57),Z5710,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3708,Z6719,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z843 65),(R Z4972 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u35 Z1825 35),(R Z5441 u96 96),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2851,Z5817,Z2851,Z2851⟩,⟨(R Z4071 u96 96),(R Z6843 u28 28),(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4372 u93 93) u96 96),Z7056,Z141⟩,⟨(R u54 Z1089 54),(R Z5210 u100 100),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u57 Z2095 57),(R Z5559 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6148,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4523,(R Z7322 u28 28),(R u71 Z366 71)⟩,⟨Z1288,(R Z5294 u117 117),Z1288,Z1288⟩,⟨Z2347,(R (R Z5639 u96 96) u117 117),Z2347,Z2347⟩,⟨Z3550,Z6492,Z3550,Z3550⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4704,(R Z7736 u28 28),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R Z5378 u117 117),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z5731 u127 127),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3758,Z6748,Z3758,Z3758⟩⟩,⟨⟨(R u84 Z894 84),(R Z4992 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1898,(R Z5463 u127 127),Z1898,Z1898⟩,⟨(R u57 Z2945 57),Z5841,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4116,Z6871,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4248,Z6900,(R u1 Z15 1)⟩,⟨(R u84 Z945 84),(R Z5017 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1957,(R Z5495 u117 117),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5968,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z270,(R (R Z4418 u93 93) u127 127),(R Z7143 u116 116),Z270⟩,⟨(R u7 Z1141 7),(R Z5237 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2166 108),(R (R Z5587 u96 96) u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3372,Z6244,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z454 12),Z4594,Z7516,(R u12 Z454 12)⟩,⟨(R Z1363 u28 28),Z5322,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2418,(R Z5670 u100 100),Z2418,Z2418⟩,⟨Z3611,Z6572,Z3611,Z3611⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4938 u93 93),(R Z7789 u116 116),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1729,(R Z5407 u127 127),Z1729,Z1729⟩,⟨Z2674,Z5769,Z2674,Z2674⟩,⟨Z3833,Z6774,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4291,Z6962,(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),Z5040,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1993 7),(R (R (R Z5520 u93 93) u96 96) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3058 121),(R Z6024 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4450 u96 96),Z7218,(R u7 Z309 7)⟩,⟨Z1177,Z5258,Z1177,Z1177⟩,⟨(R u108 Z2225 108),(R Z5606 u96 96),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3437,Z6380,Z3437,Z3437⟩⟩,⟨⟨Z493,Z4632,(R Z7596 u28 28),Z493⟩,⟨Z1390,(R Z5345 u96 96),Z1390,Z1390⟩,⟨(R u16 Z2463 16),(R Z5691 u100 100),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3663,Z6680,Z3663,Z3663⟩⟩,⟨⟨(R u16 Z774 16),Z4955,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u35 Z1768 35),(R (R Z5427 u93 93) u117 117),(R u35 Z1768 35),(R u35 Z1768 35)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z5796,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3881,Z6823,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4331,(R Z7007 u116 116),(R u65 Z63 65)⟩,⟨Z1049,Z5197,Z1049,Z1049⟩,⟨(R Z2055 u56 56),(R Z5540 u93 93),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3200 126),Z6108,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4484 u100 100),Z7267,(R u16 (R u7 Z336 7) 16)⟩,⟨(R u57 Z1239 57),Z5279,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5625 u96 96),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3503,(R Z6444 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z606,Z4667,Z7659,Z606⟩,⟨(R u126 Z1546 126),Z5363,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2547 121),Z5715,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3716,Z6728,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4978 u93 93) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,(R Z5447 u100 100),Z1837,Z1837⟩,⟨(R u120 Z2912 120),Z5823,(R u120 Z2912 120),(R u120 Z2912 120)⟩,⟨Z4080,Z6848,Z4080,Z4080⟩⟩⟩,⟨⟨⟨Z194,(R Z4383 u93 93),(R Z7066 u116 116),Z194⟩,⟨Z1107,Z5214,Z1107,Z1107⟩,⟨(R u121 Z2117 121),(R Z5564 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,(R Z6164 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z392 1),Z4535,(R Z7341 u116 116),(R u1 Z392 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5301,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2384 126),(R Z5645 u96 96),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3566,Z6516,Z3566,Z3566⟩⟩,⟨⟨Z657,(R Z4715 u117 117),(R Z7743 u28 28),Z657⟩,⟨(R u16 Z1614 16),Z5384,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u35 Z2619 35),Z5738,(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3763,Z6753,Z3763,Z3763⟩⟩,⟨⟨(R u84 Z902 84),(R Z4996 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1919,(R Z5469 u117 117),Z1919,Z1919⟩,⟨(R u121 Z2950 121),(R Z5848 u117 117),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4196,(R Z6876 u116 116),Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4263 u96 96),Z6920,(R u65 Z19 65)⟩,⟨(R u84 Z952 84),Z5023,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1971 u118 118),(R (R Z5505 u117 117) u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3020 57),Z5984,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z289,(R (R Z4423 u96 96) u100 100),Z7158,Z289⟩,⟨(R u7 Z1148 7),(R (R Z5243 u96 96) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2177 108),(R (R Z5591 u96 96) u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3378,Z6260,Z3378,Z3378⟩⟩,⟨⟨Z473,Z4602,(R Z7568 u28 28),Z473⟩,⟨Z1368,(R (R Z5328 u93 93) u100 100),Z1368,Z1368⟩,⟨Z2426,(R Z5674 u100 100),Z2426,Z2426⟩,⟨Z3616,(R Z6594 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z719 7),Z4942,(R Z7806 u116 116),(R u7 Z719 7)⟩,⟨Z1746,(R Z5413 u117 117),Z1746,Z1746⟩,⟨(R Z2690 u20 20),Z5774,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3854,Z6800,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z35,(R Z4299 u117 117),Z6976,Z35⟩,⟨(R (R u84 Z1019 84) u116 116),Z5045,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2007 71),(R (R Z5524 u93 93) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,Z6036,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4456 u96 96) u117 117),Z7242,(R u71 Z318 71)⟩,⟨(R Z1203 u20 20),Z5262,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2274 108),(R Z5610 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3446,Z6404,Z3446,Z3446⟩⟩,⟨⟨(R Z519 u3 3),(R Z4646 u127 127),(R Z7603 u116 116),(R Z519 u3 3)⟩,⟨(R u84 Z1422 84),(R Z5350 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2486 108),(R Z5696 u100 100),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3670,(R Z6702 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u16 Z778 16),Z4961,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u35 (R Z1788 u3 3) 35),(R Z5432 u96 96),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨Z2838,Z5802,Z2838,Z2838⟩,⟨Z3886,(R Z6829 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4350,Z7037,(R u65 Z67 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5201,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u120 Z2070 120),(R Z5545 u93 93),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 Z3206 126),Z6120,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4491 u100 100),Z7280,(R u7 Z340 7)⟩,⟨(R u57 Z1253 57),Z5285,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2332,(R Z5630 u96 96),Z2332,Z2332⟩,⟨Z3519,(R Z6456 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z620,Z4676,(R Z7691 u28 28),Z620⟩,⟨Z1557,Z5367,Z1557,Z1557⟩,⟨(R u54 Z2567 54),Z5720,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3735,Z6735,Z3735,Z3735⟩⟩,⟨⟨Z859,(R Z4983 u96 96),Z859,Z859⟩,⟨Z1876,(R Z5452 u100 100),Z1876,Z1876⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z5828 u117 117),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,⟨Z4095,(R Z6854 u116 116),Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4391 u93 93),(R Z7108 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1116,(R Z5221 u127 127),Z1116,Z1116⟩,⟨(R u121 Z2125 121),(R (R Z5568 u93 93) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3325,Z6184,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z421 65),(R Z4551 u127 127),Z7364,(R u65 Z421 65)⟩,⟨Z1326,(R Z5308 u117 117),Z1326,Z1326⟩,⟨(R u126 Z2391 126),(R (R Z5652 u96 96) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3574,(R Z6536 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z684,(R Z4730 u127 127),(R Z7756 u28 28),Z684⟩,⟨(R u1 Z1666 1),Z5391,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u35 Z2632 35),(R Z5743 u117 117),(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3794,Z6758,Z3794,Z3794⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5001 u100 100) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1923 u117 117),Z5476,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2955 121),(R Z5856 u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4204 u96 96),Z6885,(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4272,Z6926,(R u65 Z23 65)⟩,⟨(R u84 Z997 84),Z5029,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1976 u118 118),(R (R Z5511 u93 93) u96 96),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3030 57),Z5996,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z294,(R Z4431 u96 96),(R Z7165 u116 116),Z294⟩,⟨(R u71 Z1163 71),(R Z5249 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2202,(R (R Z5596 u96 96) u100 100),Z2202,Z2202⟩,⟨Z3385,Z6284,Z3385,Z3385⟩⟩,⟨⟨Z485,Z4616,(R Z7578 u28 28),Z485⟩,⟨Z1375,(R Z5335 u93 93),Z1375,Z1375⟩,⟨Z2432,(R (R Z5679 u100 100) u127 127),Z2432,Z2432⟩,⟨Z3642,Z6620,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z725 7),Z4946,(R Z7840 u116 116),(R u7 Z725 7)⟩,⟨Z1758,(R (R Z5419 u93 93) u100 100),Z1758,Z1758⟩,⟨(R u54 Z2726 54),Z5781,(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3861,(R Z6808 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4308,Z6983,(R u1 Z39 1)⟩,⟨Z1023,(R Z5050 u127 127),Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R (R Z5530 u93 93) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6060,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4467 u96 96) u127 127),(R Z7251 u28 28),(R u71 Z325 71)⟩,⟨(R u84 Z1209 84),(R Z5267 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z5615 u96 96),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3458,Z6416,Z3458,Z3458⟩⟩,⟨⟨(R Z543 u76 76),Z4651,(R Z7633 u28 28),(R Z543 u76 76)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5354 u100 100),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2507,(R (R Z5701 u100 100) u127 127),Z2507,Z2507⟩,⟨Z3691,(R Z6712 u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4967 u93 93) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u35 Z1819 35),(R Z5436 u96 96),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2843,(R Z5807 u117 117),Z2843,Z2843⟩,⟨Z4059,(R Z6837 u116 116),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4366 u127 127),Z7044,(R u65 Z71 65)⟩,⟨(R u54 Z1080 54),Z5206,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z2078 u100 100),(R Z5552 u93 93),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6130 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4500 u100 100) u117 117),(R Z7285 u116 116),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),Z5290,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2342,(R (R Z5634 u96 96) u117 117),Z2342,Z2342⟩,⟨Z3545,Z6472,Z3545,Z3545⟩⟩,⟨⟨Z632,(R Z4695 u117 117),(R Z7703 u116 116),Z632⟩,⟨Z1574,Z5374,Z1574,Z1574⟩,⟨(R u54 Z2579 54),Z5725,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3750,Z6743,Z3750,Z3750⟩⟩,⟨⟨Z884,(R (R Z4987 u96 96) u117 117),Z884,Z884⟩,⟨Z1888,Z5456,Z1888,Z1888⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R (R Z5834 u117 117) u127 127),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,⟨Z4103,Z6860,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4402 u93 93),(R Z7128 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5227 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2145,(R Z5575 u93 93),Z2145,Z2145⟩,⟨Z3333,Z6200,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z428 65),Z4567,Z7387,(R u65 Z428 65)⟩,⟨Z1337,(R Z5314 u96 96),Z1337,Z1337⟩,⟨Z2401,(R Z5658 u100 100),Z2401,Z2401⟩,⟨Z3589,(R Z6550 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z696,(R Z4924 u96 96),(R (R Z7768 u28 28) u116 116),Z696⟩,⟨(R u65 Z1695 65),Z5397,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z5749 u117 117) u127 127),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3805,Z6763,Z3805,Z3805⟩⟩,⟨⟨Z917,Z5006,Z917,Z917⟩,⟨Z1931,Z5482,Z1931,Z1931⟩,⟨(R u121 Z2959 121),(R Z5864 u117 117),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4218,Z6890,Z4218,Z4218⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4236,Z6896,(R u1 Z12 1)⟩,⟨(R (R Z941 u3 3) u20 20),Z5014,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1951,(R Z5490 u117 117),Z1951,Z1951⟩,⟨(R u121 Z2964 121),Z5960,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z267,(R Z4414 u93 93),Z7139,Z267⟩,⟨(R u7 Z1135 7),(R (R Z5234 u93 93) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5582 u93 93) u117 117),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3352,(R Z6228 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z443 12),(R Z4587 u127 127),Z7506,(R u12 Z443 12)⟩,⟨Z1358,Z5319,Z1358,Z1358⟩,⟨Z2411,(R Z5666 u100 100),Z2411,Z2411⟩,⟨Z3596,(R Z6566 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z703,Z4931,Z7784,Z703⟩,⟨Z1723,Z5403,Z1723,Z1723⟩,⟨(R Z2665 u99 99),Z5762,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3824,Z6770,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4283,Z6950,(R u65 Z28 65)⟩,⟨(R u84 Z1004 84),Z5036,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1987 7),(R (R Z5516 u93 93) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),Z6012,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4443 u96 96),Z7182,(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R (R Z5254 u100 100) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2219 108),(R Z5602 u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3425,Z6360,Z3425,Z3425⟩⟩,⟨⟨(R Z490 u76 76),Z4627,(R Z7592 u28 28),(R Z490 u76 76)⟩,⟨Z1387,(R Z5342 u96 96),Z1387,Z1387⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5687 u100 100),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3651,Z6664,Z3651,Z3651⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z4952 u93 93),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1763,(R Z5424 u93 93),Z1763,Z1763⟩,⟨(R u62 (R u54 Z2780 54) 62),Z5790,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z3868,Z6817,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4319 u96 96),(R (R Z6999 u28 28) u116 116),(R u1 Z44 1)⟩,⟨Z1044,(R Z5194 u93 93),Z1044,Z1044⟩,⟨Z2052,(R Z5536 u93 93),Z2052,Z2052⟩,⟨(R u126 Z3195 126),(R Z6096 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4475 u100 100),Z7260,(R (R u71 Z333 71) u79 79)⟩,⟨(R u120 Z1224 120),(R Z5273 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2310,(R (R Z5621 u96 96) u117 117),Z2310,Z2310⟩,⟨Z3498,Z6432,Z3498,Z3498⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R Z4659 u117 117),Z7652,(R u16 (R u12 Z557 12) 16)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5359 u100 100) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z5711,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3710,Z6722,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z845 65),(R Z4973 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u35 Z1828 35),(R Z5443 u100 100),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u120 Z2857 120),Z5818,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z4072 u96 96),(R Z6845 u28 28),(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z4374 u93 93) u100 100),Z7059,(R (R Z164 u3 3) u20 20)⟩,⟨Z1103,Z5211,Z1103,Z1103⟩,⟨(R u57 Z2097 57),(R Z5560 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3302 126),Z6152,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4524,Z7323,(R u71 Z367 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5297 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2377 126),(R Z5641 u96 96),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3551,Z6500,Z3551,Z3551⟩⟩,⟨⟨Z652,(R Z4706 u127 127),(R (R Z7739 u28 28) u116 116),Z652⟩,⟨(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),Z5380,(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127)⟩,⟨(R Z2611 u118 118),(R Z5734 u117 117),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3759,Z6750,Z3759,Z3759⟩⟩,⟨⟨Z897,(R Z4993 u100 100),Z897,Z897⟩,⟨Z1899,Z5466,Z1899,Z1899⟩,⟨(R u57 Z2946 57),(R Z5842 u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4119 u127 127),(R Z6872 u116 116),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4251 u127 127),Z6905,(R u1 Z16 1)⟩,⟨(R u84 Z947 84),Z5019,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1961,(R Z5498 u127 127),Z1961,Z1961⟩,⟨(R u126 (R u121 Z2998 121) 126),Z5976,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z271,(R (R Z4419 u93 93) u127 127),Z7146,Z271⟩,⟨(R u7 Z1143 7),(R Z5238 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,(R (R Z5588 u96 96) u100 100),Z2171,Z2171⟩,⟨Z3373,Z6248,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z456 12),Z4595,(R Z7525 u28 28),(R u12 Z456 12)⟩,⟨(R Z1364 u28 28),(R Z5323 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2420,(R (R Z5671 u100 100) u127 127),Z2420,Z2420⟩,⟨Z3613,Z6580,Z3613,Z3613⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4939 u96 96),(R Z7794 u116 116),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1736,(R Z5408 u117 117),Z1736,Z1736⟩,⟨Z2680,(R Z5770 u117 117),Z2680,Z2680⟩,⟨Z3835,Z6776,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4292,Z6965,(R u65 Z32 65)⟩,⟨(R u84 Z1013 84),(R Z5041 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u35 (R u7 Z1995 7) 35),(R (R Z5521 u93 93) u100 100),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u121 Z3059 121),Z6028,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4451 u96 96),Z7221,(R u7 Z310 7)⟩,⟨Z1182,Z5259,Z1182,Z1182⟩,⟨(R Z2241 u99 99),(R (R Z5607 u96 96) u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3441,Z6392,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z496 12),(R Z4635 u117 117),Z7597,(R u12 Z496 12)⟩,⟨Z1391,(R Z5346 u96 96),Z1391,Z1391⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5692 u100 100) u127 127),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3665,(R Z6682 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),Z4958,(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨(R u35 Z1773 35),(R Z5429 u93 93),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z5797,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z3882,Z6824,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4334,Z7024,(R u65 Z64 65)⟩,⟨(R Z1072 u117 117),Z5198,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2058,(R (R Z5541 u93 93) u127 127),Z2058,Z2058⟩,⟨(R u126 Z3202 126),Z6114,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4486 u100 100),Z7269,(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),Z5280,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5626 u96 96),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3505,Z6446,Z3505,Z3505⟩⟩,⟨⟨Z609,(R Z4671 u127 127),(R Z7665 u116 116),Z609⟩,⟨(R (R Z1547 u93 93) u96 96),Z5364,(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R u121 Z2548 121),(R Z5716 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3719,(R Z6729 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4979 u96 96) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1844 u44 44),(R Z5448 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u120 Z2913 120),(R Z5824 u117 117),(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z4084,Z6850,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4387 u93 93),(R Z7097 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z5216,Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R (R Z5565 u93 93) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,Z6168,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),(R Z4540 u117 117),Z7347,(R u1 Z398 1)⟩,⟨Z1317,(R Z5302 u127 127),Z1317,Z1317⟩,⟨(R u126 Z2386 126),(R (R Z5646 u96 96) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3569,Z6524,Z3569,Z3569⟩⟩,⟨⟨(R u16 Z663 16),(R Z4716 u117 117),(R (R Z7746 u28 28) u116 116),(R u16 Z663 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5385,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2620,(R Z5739 u117 117),Z2620,Z2620⟩,⟨Z3776,(R Z6754 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u84 Z903 84),(R Z4997 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1920 u117 117),(R Z5472 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2952 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4199 u93 93),(R Z6881 u116 116),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4264 u96 96),(R Z6922 u28 28),(R u65 Z20 65)⟩,⟨Z958,Z5024,Z958,Z958⟩,⟨(R Z1973 u118 118),(R Z5508 u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3021 57),Z5988,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z290,(R (R Z4424 u96 96) u100 100),Z7160,Z290⟩,⟨(R u7 Z1149 7),(R (R Z5246 u96 96) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2187,(R (R Z5592 u96 96) u100 100),Z2187,Z2187⟩,⟨Z3380,Z6264,Z3380,Z3380⟩⟩,⟨⟨Z476,Z4603,Z7569,Z476⟩,⟨Z1370,(R Z5332 u93 93),Z1370,Z1370⟩,⟨Z2427,(R Z5675 u100 100),Z2427,Z2427⟩,⟨Z3619,(R Z6596 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z720 7),Z4943,Z7809,(R u7 Z720 7)⟩,⟨Z1755,(R (R Z5414 u117 117) u127 127),Z1755,Z1755⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z5775 u117 117),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3858,Z6803,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4300 u117 117),Z6979,(R u1 Z36 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5046 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2012 71),(R (R Z5525 u93 93) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6040,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4462 u96 96),(R Z7246 u116 116),(R u71 Z319 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5263,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 Z2280 108),(R Z5611 u96 96),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3447,Z6408,Z3447,Z3447⟩⟩,⟨⟨Z535,(R Z4647 u127 127),Z7620,Z535⟩,⟨Z1424,(R (R Z5351 u96 96) u127 127),Z1424,Z1424⟩,⟨(R u108 Z2491 108),(R (R Z5697 u100 100) u127 127),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3672,(R Z6704 u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u16 Z782 16),(R Z4962 u117 117),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u35 (R Z1789 u3 3) 35),(R Z5433 u96 96),(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨Z2839,(R Z5803 u117 117),Z2839,Z2839⟩,⟨Z3955,Z6830,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4352,Z7040,(R u65 Z68 65)⟩,⟨Z1076,Z5202,Z1076,Z1076⟩,⟨Z2071,(R (R Z5547 u93 93) u117 117),Z2071,Z2071⟩,⟨(R u126 Z3209 126),Z6124,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4494 u100 100),(R Z7281 u116 116),(R u7 Z341 7)⟩,⟨(R u57 Z1254 57),Z5286,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2334,(R (R Z5631 u96 96) u127 127),Z2334,Z2334⟩,⟨Z3521,Z6460,Z3521,Z3521⟩⟩,⟨⟨Z621,Z4687,(R Z7692 u28 28),Z621⟩,⟨Z1560,(R Z5369 u117 117),Z1560,Z1560⟩,⟨(R u54 Z2572 54),(R Z5721 u117 117),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3737,(R Z6738 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z864,(R Z4984 u96 96),Z864,Z864⟩,⟨Z1879,(R (R Z5453 u100 100) u127 127),Z1879,Z1879⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z5830,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨Z4099,Z6855,Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4392 u93 93),Z7112,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,(R (R Z5222 u93 93) u96 96),Z1119,Z1119⟩,⟨(R u121 Z2126 121),(R Z5570 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,Z6188,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),Z4555,Z7367,(R u65 Z422 65)⟩,⟨Z1328,(R (R Z5309 u117 117) u127 127),Z1328,Z1328⟩,⟨(R u126 Z2393 126),(R Z5653 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3575,(R Z6538 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z686,(R Z4732 u127 127),(R (R Z7757 u28 28) u116 116),Z686⟩,⟨(R u35 (R u1 Z1672 1) 35),Z5392,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2635,Z5745,Z2635,Z2635⟩,⟨Z3795,Z6759,Z3795,Z3795⟩⟩,⟨⟨Z908,Z5002,Z908,Z908⟩,⟨Z1924,(R Z5477 u117 117),Z1924,Z1924⟩,⟨(R u121 Z2956 121),(R Z5858 u117 117),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4206 u100 100),Z6887,(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4275,Z6929,(R u65 Z24 65)⟩,⟨(R u84 Z998 84),Z5030,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1977,(R (R Z5512 u93 93) u96 96),Z1977,Z1977⟩,⟨(R u57 Z3031 57),Z5998,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z295,(R Z4435 u96 96),(R Z7170 u116 116),Z295⟩,⟨(R u71 Z1165 71),(R Z5250 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u35 Z2206 35),(R (R (R Z5597 u96 96) u100 100) u127 127),(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z3386,(R Z6288 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z486,(R Z4618 u127 127),Z7582,Z486⟩,⟨Z1377,(R (R Z5336 u93 93) u117 117),Z1377,Z1377⟩,⟨Z2438,(R Z5680 u100 100),Z2438,Z2438⟩,⟨Z3644,(R Z6622 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u16 (R u12 Z759 12) 16),Z4947,Z7841,(R u16 (R u12 Z759 12) 16)⟩,⟨(R Z1759 u100 100),(R Z5420 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u54 Z2729 54),(R Z5782 u127 127),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3862,Z6809,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4311 u127 127),Z6986,(R u1 Z40 1)⟩,⟨Z1025,(R Z5052 u117 117),Z1025,Z1025⟩,⟨(R u71 Z2023 71),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u108 Z3107 108),Z6068,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4468 u96 96) u127 127),(R Z7252 u28 28),(R u71 Z326 71)⟩,⟨(R u120 Z1212 120),Z5269,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z5616 u96 96) u127 127),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3472,Z6420,Z3472,Z3472⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4652,Z7637,(R (R Z544 u76 76) u79 79)⟩,⟨Z1461,(R Z5355 u100 100),Z1461,Z1461⟩,⟨(R u57 Z2509 57),(R (R Z5703 u100 100) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3692,Z6713,Z3692,Z3692⟩⟩,⟨⟨(R u1 Z823 1),(R Z4968 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u35 Z1821 35),(R Z5437 u96 96),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R Z2848 u56 56),Z5809,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z4060,(R Z6839 u28 28),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4367 u127 127),Z7047,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R Z5207 u127 127),Z1082,Z1082⟩,⟨Z2083,(R Z5553 u93 93),Z2083,Z2083⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6132 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4506 u100 100),(R Z7290 u116 116),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R Z5291 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2344,(R Z5636 u96 96),Z2344,Z2344⟩,⟨Z3546,Z6476,Z3546,Z3546⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4696 u117 117),(R Z7710 u116 116),(R (R Z646 u79 79) u93 93)⟩,⟨Z1578,Z5375,Z1578,Z1578⟩,⟨(R Z2584 u58 58),Z5726,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3752,Z6745,Z3752,Z3752⟩⟩,⟨⟨(R Z885 u20 20),(R Z4989 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1893,Z5458,Z1893,Z1893⟩,⟨(R u57 Z2939 57),(R Z5837 u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4107 u117 117),(R Z6861 u116 116),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨Z247,(R Z4403 u93 93),(R Z7129 u28 28),Z247⟩,⟨(R Z1127 u118 118),(R Z5228 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5576 u93 93) u127 127),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3337,Z6202,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z430 65),Z4570,(R Z7491 u28 28),(R u65 Z430 65)⟩,⟨Z1338,(R Z5315 u100 100),Z1338,Z1338⟩,⟨Z2402,(R (R Z5659 u100 100) u117 117),Z2402,Z2402⟩,⟨Z3591,(R Z6552 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R Z699 u80 80),(R Z4925 u100 100),Z7771,(R Z699 u80 80)⟩,⟨(R u65 Z1703 65),Z5398,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u116 116),(R Z5752 u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3806,Z6766,Z3806,Z3806⟩⟩,⟨⟨Z932,(R Z5008 u117 117),Z932,Z932⟩,⟨(R u54 Z1934 54),Z5483,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2960 121),(R Z5868 u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4224,(R Z6891 u28 28),Z4224,Z4224⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36809 ok36809)
