import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s20640 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136350717116456) (lf 286725) (lf 286725)) (node (lf 130303739076749) (lf 1117010363385938006) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610110882003) (lf 972874282441506864) (lf 122610110882003) (lf 122610110882003)) (lf 3244331)) (node (node (lf 7527046286980775231620) (lf 7822239241346715402292) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691307031) (lf 7231799291609604079624) (lf 3691307031) (lf 3691307031)) (lf 1585320401054597152) (lf 3457393)) (node (node (lf 85772310036618) (lf 9150449851752004452406) (lf 85772310036618) (lf 85772310036618)) (node (lf 5033730115) (lf 1071931485487497224) (lf 5033730115) (lf 5033730115)) (lf 136355549880550) (lf 116557293060180)) (node (node (lf 88858040197222780681601030) (lf 1116998268758032448) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 927853687049044106) (lf 7969903251635556663322) (lf 927853687049044106) (lf 927853687049044106)) (lf 1007715) (lf 8855211866882985787432))) (node (node (node (lf 1597603) (lf 8633895976193365557292) (lf 1597603) (lf 1597603)) (node (lf 12819226795) (lf 1117021358502264922) (lf 12819226795) (lf 12819226795)) (node (lf 5973401685) (lf 1044943972181082182) (lf 5973401685) (lf 5973401685)) (lf 3277119)) (node (node (lf 3288473609) (lf 7822338320538517733428) (lf 3288473609) (lf 3288473609)) (node (lf 8120705079) (lf 720650712538939400) (lf 8120705079) (lf 8120705079)) (lf 55531981545509) (lf 3391869)) (node (node (lf 4228112411) (lf 8855401025763917086774) (lf 4228112411) (lf 4228112411)) (node (lf 6778691653) (lf 7453376395475658784780) (lf 6778691653) (lf 6778691653)) (lf 1071986469458690250) (lf 1117024658043895920)) (node (node (lf 26940786663433) (lf 117661435084876) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097415308) (lf 8191264183819008819232) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2040053) (lf 7896071247040891846696))) (node (node (node (lf 319495) (lf 112161729380396) (lf 319495) (lf 319495)) (node (lf 106114751766697) (lf 1117021358502264932) (lf 106114751766697) (lf 106114751766697)) (lf 123709622509781) (lf 3490133)) (node (node (lf 14161207443) (lf 963869282344288308) (lf 14161207443) (lf 14161207443)) (node (lf 12819259547) (lf 7453250292487068925960) (lf 12819259547) (lf 12819259547)) (lf 131407277777063) (lf 92368037249064)) (node (node (lf 123158188531868) (lf 136351656640566) (lf 123158188531868) (lf 123158188531868)) (node (lf 1035941177349128326) (lf 7969741119849947774998) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507192090831) (lf 8855211860285916020764)) (node (node (lf 128104447385737) (lf 963886874530332756) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192783) (lf 7969876236634862157862) (lf 62128917192783) (lf 62128917192783)) (lf 1007677) (lf 7896161319033439420456))) (node (node (node (lf 1155211) (lf 1080958476085837868) (lf 1155211) (lf 1155211)) (node (lf 1482931) (lf 720652914447876108) (lf 1482931) (lf 1482931)) (lf 15101304989) (lf 3514795)) (node (node (lf 118209782145171) (lf 12080414772) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575599) (lf 8560172030501967134728) (lf 12953575599) (lf 12953575599)) (lf 7584161895) (lf 963870384875814966)) (node (node (lf 55528357404707) (lf 963875879414054976) (lf 55528357404707) (lf 55528357404707)) (node (lf 5436383241) (lf 8560181045397803286550) (lf 5436383241) (lf 5436383241)) (lf 1657386792662138960) (lf 8855301932278463594524)) (node (node (lf 8633859947400709554314) (lf 1117009263874310228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 963886882651390098) (lf 891806190077001770) (lf 963886882651390098) (lf 963886882651390098)) (lf 3244303) (lf 1008898682219397160)))) (node (node (node (node (lf 1138821) (lf 7822230229749414133804) (lf 1138821) (lf 1138821)) (node (lf 1062946280693858444) (lf 128657222615126) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110881943) (lf 7969903271426765963326) (lf 122610110881943) (lf 122610110881943)) (lf 3457325)) (node (node (lf 1433745) (lf 9150404814656219037748) (lf 1433745) (lf 1433745)) (node (lf 105015642742935) (lf 7969669054559328321544) (lf 105015642742935) (lf 105015642742935)) (lf 123709958095008) (lf 3424627)) (node (node (lf 1279055281669775372) (lf 918834386253217846) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 14161584323) (lf 8781650052977196253192) (lf 14161584323) (lf 14161584323)) (lf 136355549880488) (lf 1035945571099918422)) (node (node (lf 127005875314855) (lf 126456722931776) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053955576127045770) (lf 7453277327278972731424) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 679987) (lf 810740297943646248))) (node (node (node (lf 4630618117) (lf 864785692495446060) (lf 4630618117) (lf 4630618117)) (node (lf 16040583343) (lf 1117015860944076896) (lf 16040583343) (lf 16040583343)) (node (lf 729175) (lf 1071975465952673872) (lf 729175) (lf 729175)) (lf 3547567)) (node (node (lf 10805715085) (lf 8633995059783214399540) (lf 10805715085) (lf 10805715085)) (node (lf 4362510377) (lf 8560027915313891016712) (lf 4362510377) (lf 4362510377)) (lf 13134604253569890156580) (lf 3506557)) (node (node (lf 1318945) (lf 1080963973643976758) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 7453178242589612261398) (lf 117111747289221) (lf 117111747289221)) (lf 16175177963) (lf 6641584557038233780252)) (node (node (lf 2751766537) (lf 1117004865827717196) (lf 2751766537) (lf 2751766537)) (node (lf 6375989323) (lf 7453232293481722200100) (lf 6375989323) (lf 6375989323)) (lf 8121147479) (lf 8486367057400671240232))) (node (node (node (lf 1368199) (lf 954857685714108460) (lf 1368199) (lf 1368199)) (node (lf 132504104607917) (lf 16643981412) (lf 132504104607917) (lf 132504104607917)) (lf 123159866687700) (lf 3424599)) (node (node (lf 12147990661) (lf 117659824472116) (lf 12147990661) (lf 12147990661)) (node (lf 12752076954) (lf 7305703361494888349704) (lf 12752076954) (lf 12752076954)) (lf 127008828350631) (lf 11274616839)) (node (node (lf 2885984291) (lf 918839883811356736) (lf 2885984291) (lf 2885984291)) (node (lf 5436399685) (lf 8781442895090918227990) (lf 5436399685) (lf 5436399685)) (lf 131407411994831) (lf 7527082315773431414812)) (node (node (lf 1044928033423917192) (lf 9150548947436481200212) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7584096337) (lf 909818389563260966) (lf 7584096337) (lf 7584096337)) (lf 1941725) (lf 8634031081983163662376))) (node (node (node (lf 1155085) (lf 123156845821996) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 1044923082735419424) (lf 12282388643) (lf 12282388643)) (lf 1008927826794610844) (lf 3457381)) (node (node (lf 117659959222406) (lf 128654940913716) (lf 117659959222406) (lf 117659959222406)) (node (lf 1581121) (lf 7969885227341442498568) (lf 1581121) (lf 1581121)) (lf 7584161893) (lf 1080963975187660854)) (node (node (lf 95119098552483) (lf 117660629778496) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047159889) (lf 999881586957221910) (lf 7047159889) (lf 7047159889)) (lf 132507192107185) (lf 954848889621086236)) (node (node (lf 26941055131661) (lf 9150639019429028773972) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531287650886656068) (lf 8191264189316566958122) (lf 1531287650886656068) (lf 1531287650886656068)) (lf 3293467) (lf 123156577386536)))) (node (node (node (node (lf 1204359) (lf 810742497637990444) (lf 1204359) (lf 1204359)) (node (lf 3154468903) (lf 1117015860944044122) (lf 3154468903) (lf 3154468903)) (node (lf 999917878962176198) (lf 8560181070686570725444) (lf 999917878962176198) (lf 999917878962176198)) (lf 3309873)) (node (node (lf 1433735) (lf 7896071253637961613364) (lf 1433735) (lf 1433735)) (node (lf 104465886920854) (lf 5903651732698609958920) (lf 104465886920854) (lf 104465886920854)) (lf 7181475939) (lf 3408249)) (node (node (lf 14832345243) (lf 7896161326730020814902) (lf 14832345243) (lf 14832345243)) (node (lf 15235342531) (lf 675616915288408076) (lf 15235342531) (lf 15235342531)) (lf 13355992209000575549482) (lf 136348502523994)) (node (node (lf 8486285992611741450374) (lf 9150666030031676768320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388872717) (lf 7453340377673756033056) (lf 44535388872717) (lf 44535388872717)) (lf 1859795) (lf 7084369471799921393704))) (node (node (node (lf 1155205) (lf 8633941012189639344172) (lf 1155205) (lf 1155205)) (node (lf 62126769446957) (lf 128657893703776) (lf 62126769446957) (lf 62126769446957)) (lf 6510288981) (lf 3490121)) (node (node (lf 11879587985) (lf 7896161325630509187124) (lf 11879587985) (lf 11879587985)) (node (lf 8120606761) (lf 7231871349203642138632) (lf 8120606761) (lf 8120606761)) (lf 57731273252903) (lf 819740903148535836)) (node (node (lf 6510092321) (lf 1035927976699265078) (lf 6510092321) (lf 6510092321)) (node (lf 116561454579844) (lf 7453205264187376533526) (lf 116561454579844) (lf 116561454579844)) (lf 16175177901) (lf 756690506016423964)) (node (node (lf 7046766601) (lf 1117004865827799116) (lf 7046766601) (lf 7046766601)) (node (lf 14966972619) (lf 7453250308979743342630) (lf 14966972619) (lf 14966972619)) (lf 2039929) (lf 105564391079976))) (node (node (node (lf 756683911430455428) (lf 116559775957036) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 132504104607889) (lf 9150666053121420951658) (lf 132504104607889) (lf 132504104607889)) (lf 136354476007636) (lf 3440987)) (node (node (lf 98966516678788) (lf 1080962874132348980) (lf 98966516678788) (lf 98966516678788)) (node (lf 4362575901) (lf 8191147077034557440008) (lf 4362575901) (lf 4362575901)) (lf 1044962122311188646) (lf 819754097288069172)) (node (node (lf 12013838499) (lf 954868680159297600) (lf 12013838499) (lf 12013838499)) (node (lf 5973352519) (lf 7305793441184017317910) (lf 5973352519) (lf 5973352519)) (lf 1080995317913600174) (lf 98966515908636)) (node (node (lf 90068884478223274941366282) (lf 1053958868151517268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 8560262118987189125158) (lf 5839167571) (lf 5839167571)) (lf 3416479) (lf 8265105207707556298792))) (node (node (node (lf 112710479126669) (lf 9150620983040286703660) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 7231754255613330292744) (lf 1482805) (lf 1482805)) (lf 123710025162959) (lf 3391851)) (node (node (lf 270345) (lf 7527136373262611120182) (lf 270345) (lf 270345)) (node (lf 4362575921) (lf 909801896888844296) (lf 4362575921) (lf 4362575921)) (lf 7047258153) (lf 954875280248963148)) (node (node (lf 95119098552453) (lf 1116998268757950528) (lf 95119098552453) (lf 95119098552453)) (node (lf 12101532535098593296452) (lf 8560262110191096102934) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 1085498367919587504) (lf 128653330300956)) (node (node (lf 26941055082509) (lf 136353669906516) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564368581) (lf 882802289357127728) (lf 14564368581) (lf 14564368581)) (lf 3162407) (lf 1116985074618499112)))) (node (node (node (node (lf 1335435) (lf 98967589650476) (lf 1335435) (lf 1335435)) (node (lf 11879702695) (lf 136347495727194) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 8191327254005001420868) (lf 1777753) (lf 1777753)) (lf 3178809)) (node (node (lf 1187857) (lf 8633941016587685855284) (lf 1187857) (lf 1187857)) (node (lf 450613) (lf 7010483398720960593928) (lf 450613) (lf 450613)) (lf 15504007331) (lf 3506553)) (node (node (lf 990879889489084556) (lf 8855392018564662329398) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 7453232280287582666764) (lf 1613893) (lf 1613893)) (lf 130307900137643) (lf 15033491552)) (node (node (lf 1384489) (lf 8855392030659290234956) (lf 1384489) (lf 1384489)) (node (lf 990904631520952460) (lf 882793493264105504) (lf 990904631520952460) (lf 990904631520952460)) (lf 991349) (lf 8855256902879259574312))) (node (node (node (lf 13221798021) (lf 918828888023990316) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783085) (lf 1080990361923141732) (lf 106114751783085) (lf 106114751783085)) (lf 8120967257) (lf 3375445)) (node (node (lf 1466515) (lf 8634031088580233429044) (lf 1466515) (lf 1466515)) (node (lf 991297) (lf 7969741112153366380552) (lf 991297) (lf 991297)) (lf 131407277777123) (lf 954855489039663144)) (node (node (lf 123708011454621) (lf 8855491097756464660534) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007486173379) (lf 8560009908611962896406) (lf 127007486173379) (lf 127007486173379)) (lf 62129856929895) (lf 7895981168451274506268)) (node (node (lf 128104447402149) (lf 128656551526476) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040845519) (lf 7305766428382346068006) (lf 16040845519) (lf 16040845519)) (lf 16712106200) (lf 918826689671823400))) (node (node (node (lf 106507) (lf 117659287601196) (lf 106507) (lf 106507)) (node (lf 8855301943827363070096) (lf 675614719150833672) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 12765696389844702937114) (lf 3318163)) (node (node (lf 116560313417860) (lf 9150593965840568942644) (lf 116560313417860) (lf 116560313417860)) (node (lf 1564735) (lf 7453367386077380771848) (lf 1564735) (lf 1564735)) (lf 62129454243941) (lf 12080701492)) (node (node (lf 15235080355) (lf 8634031095177303195712) (lf 15235080355) (lf 15235080355)) (node (lf 5973270537) (lf 8560172038198548529174) (lf 5973270537) (lf 5973270537)) (lf 62129856913489) (lf 7822284264148849655836)) (node (node (lf 15772000427) (lf 8855446078252865290324) (lf 15772000427) (lf 15772000427)) (node (lf 14295916739) (lf 7453367404769078444074) (lf 14295916739) (lf 14295916739)) (lf 3195149) (lf 92365688356904))) (node (node (node (lf 112711552966797) (lf 131952938975276) (lf 112711552966797) (lf 112711552966797)) (node (lf 134152566751396) (lf 5682272789415183171592) (lf 134152566751396) (lf 134152566751396)) (lf 14967029966) (lf 3309935)) (node (node (lf 1269787) (lf 864791190724673590) (lf 1269787) (lf 1269787)) (node (lf 106115624206496) (lf 8781559980984648679432) (lf 106115624206496) (lf 106115624206496)) (lf 136905372803303) (lf 112159514984524)) (node (node (lf 810740302977712260) (lf 9150593972437638709312) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 58829979623499) (lf 7453277323980437848090) (lf 58829979623499) (lf 58829979623499)) (lf 974965) (lf 7822194198753371848744)) (node (node (lf 97318390292645) (lf 1117010363385856086) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 909823887121399856) (lf 48934106488855) (lf 48934106488855)) (lf 3309863) (lf 9150638995239772962856))))) (node (node (node (node (node (lf 286739) (lf 6715425585324827770924) (lf 286739) (lf 286739)) (node (lf 1062946280693907620) (lf 14362116182) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311441748167) (lf 8560262124484747264048) (lf 119311441748167) (lf 119311441748167)) (lf 3260715)) (node (node (lf 81605370723245044590002182) (lf 819754094268170292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 7305586267904576503816) (lf 34638307581975) (lf 34638307581975)) (lf 123710025179297) (lf 3482023)) (node (node (lf 1286173) (lf 105565330604086) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 8191327221019652587528) (lf 5033746499) (lf 5033746499)) (lf 131957033582760) (lf 1035944471588290644)) (node (node (lf 88859811084653856798556166) (lf 12885721152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634004080183119200394) (lf 8191264180520473935898) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1007699) (lf 94569274638376))) (node (node (node (lf 7158066364012550996100) (lf 100067101294636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 15704342618) (lf 16040452267) (lf 16040452267)) (node (lf 6510288983) (lf 8560262136579375169606) (lf 6510288983) (lf 6510288983)) (lf 3309887)) (node (node (lf 3288604689) (lf 7896125296833490157620) (lf 3288604689) (lf 3288604689)) (node (lf 450601) (lf 7969714090555602108424) (lf 450601) (lf 450601)) (lf 13134604255219359170628) (lf 3416479)) (node (node (lf 6375596059) (lf 117659958689846) (lf 6375596059) (lf 6375596059)) (node (lf 6778560517) (lf 909804095912099852) (lf 6778560517) (lf 6778560517)) (lf 1071986469458690218) (lf 16644104312)) (node (node (lf 2751782921) (lf 112156897656908) (lf 2751782921) (lf 2751782921)) (node (lf 5436465227) (lf 1071944679627030560) (lf 5436465227) (lf 5436465227)) (lf 2007253) (lf 864783493472190504))) (node (node (node (lf 581639) (lf 7896161321232462676012) (lf 581639) (lf 581639)) (node (lf 97318390276241) (lf 15704342628) (lf 97318390276241) (lf 97318390276241)) (lf 136903762043093) (lf 3539285)) (node (node (lf 14161240211) (lf 963869283015376948) (lf 14161240211) (lf 14161240211)) (node (lf 12819194011) (lf 765686708812726280) (lf 12819194011) (lf 12819194011)) (lf 128108608413863) (lf 92368305684520)) (node (node (lf 123158188531856) (lf 7896125303430559924288) (lf 123158188531856) (lf 123158188531856)) (node (lf 1035945575395639430) (lf 6494019608349008805910) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507192090799) (lf 9150359765465805717532)) (node (node (lf 128104984289417) (lf 8265105231896812109908) (lf 128104984289417) (lf 128104984289417)) (node (lf 6510223437) (lf 7453376409769309945894) (lf 6510223437) (lf 6510223437)) (lf 958525) (lf 954855486019764264))) (node (node (node (lf 1269899) (lf 1116987273641672748) (lf 1269899) (lf 1269899)) (node (lf 12148170915) (lf 1103492969715548186) (lf 12148170915) (lf 12148170915)) (lf 14832804045) (lf 3375461)) (node (node (lf 100065692762246) (lf 9150620987438333214772) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115691372719) (lf 8781532959386884407304) (lf 106115691372719) (lf 106115691372719)) (lf 8121032807) (lf 1008906381149601846)) (node (node (lf 55528357437477) (lf 8265105220901695832128) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047159877) (lf 8781541974282720559126) (lf 7047159877) (lf 7047159877)) (lf 1657386792662138928) (lf 9150449837458353291292)) (node (node (lf 1417261) (lf 14227898452) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486623812) (lf 8781541985277836836906) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3293455) (lf 8486511172588747358248)))) (node (node (node (node (lf 1204357) (lf 7896017206044386557996) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 9150666042126304673878) (lf 3288719403) (lf 3288719403)) (node (lf 119311441649815) (lf 8191264200311683235902) (lf 119311441649815) (lf 119311441649815)) (lf 3522861)) (node (node (lf 1695889) (lf 100067638165556) (lf 1695889) (lf 1695889)) (node (lf 104465887019174) (lf 8191029983444245594120) (lf 104465887019174) (lf 104465887019174)) (lf 123709823844512) (lf 3506547)) (node (node (lf 10805813403) (lf 8633995060882726027318) (lf 10805813403) (lf 10805813403)) (node (lf 15235326147) (lf 8781695088973470040072) (lf 15235326147) (lf 15235326147)) (lf 1925227) (lf 1080981567373705302)) (node (node (lf 127005875298467) (lf 8855491103254022799424) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 792721500716531744) (lf 44535388921925) (lf 44535388921925)) (lf 111830139851395718072385586) (lf 8855247895680004816936))) (node (node (node (lf 9463472261) (lf 8265006130714777223212) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 15033204832) (lf 1450033) (lf 1450033)) (node (lf 8120901719) (lf 8560289168072744091736) (lf 8120901719) (lf 8120901719)) (lf 3211591)) (node (node (lf 11879456909) (lf 8855355988668131672116) (lf 11879456909) (lf 11879456909)) (node (lf 532533) (lf 6272640657369000624136) (lf 532533) (lf 532533)) (lf 13134604255219358924836) (lf 3539325)) (node (node (lf 4362346525) (lf 1116992771199811638) (lf 4362346525) (lf 4362346525)) (node (lf 116561924366530) (lf 7010483406417541988374) (lf 116561924366530) (lf 116561924366530)) (lf 15906726093) (lf 6715371533333206204444)) (node (node (lf 7046766629) (lf 13690945612) (lf 7046766629) (lf 7046766629)) (node (lf 7449731147) (lf 8560036937906308562980) (lf 7449731147) (lf 7449731147)) (lf 8121147447) (lf 8633941009990616088616))) (node (node (node (lf 1630343) (lf 8486457131592242069548) (lf 1630343) (lf 1630343)) (node (lf 106114751733905) (lf 128658296356966) (lf 106114751733905) (lf 106114751733905)) (lf 1117015867454570708) (lf 3490135)) (node (node (lf 14295474309) (lf 1008905279020679220) (lf 14295474309) (lf 14295474309)) (node (lf 11946770586) (lf 7453277314084833198088) (lf 11946770586) (lf 11946770586)) (lf 131407143297191) (lf 11275395112)) (node (node (lf 2886000675) (lf 9150503900445091135552) (lf 2886000675) (lf 2886000675)) (node (lf 5973270597) (lf 7305766419586253045782) (lf 5973270597) (lf 5973270597)) (lf 131407411994799) (lf 7822230220953321111580)) (node (node (lf 1044931881915957384) (lf 117661971955796) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6510223377) (lf 7969903258232626429990) (lf 6510223377) (lf 6510223377)) (lf 16376496348) (lf 8855392010868080934952))) (node (node (node (lf 42334217805837) (lf 1053936877919043628) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 1071944680097038368) (lf 12282388627) (lf 12282388627)) (lf 1826911) (lf 3506533)) (node (node (lf 270359) (lf 9150666023434607001652) (lf 270359) (lf 270359)) (node (lf 4362592305) (lf 8191246156226359771144) (lf 4362592305) (lf 4362592305)) (lf 62129454227497) (lf 1116992772206690358)) (node (node (lf 99517145063587) (lf 1008911876090445888) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973352457) (lf 1044917583902015510) (lf 5973352457) (lf 5973352457)) (lf 132507192074417) (lf 10469720092)) (node (node (lf 33538124898341) (lf 128657088397396) (lf 33538124898341) (lf 33538124898341)) (node (lf 14564368595) (lf 8560199070791429079082) (lf 14564368595) (lf 14564368595)) (lf 3490077) (lf 1035920280117870632)))) (node (node (node (node (lf 1335431) (lf 8633886968994110799916) (lf 1335431) (lf 1335431)) (node (lf 4228243499) (lf 15033172058) (lf 4228243499) (lf 4228243499)) (node (lf 999917878962176150) (lf 8560199085085080240196) (lf 999917878962176150) (lf 999917878962176150)) (lf 3424565)) (node (node (lf 1695879) (lf 864790090541957172) (lf 1695879) (lf 1695879)) (node (lf 855784546461073558) (lf 6493947543058389352456) (lf 855784546461073558) (lf 855784546461073558)) (lf 7181492323) (lf 3424633)) (node (node (lf 10805813389) (lf 954863182601158710) (lf 10805813389) (lf 10805813389)) (node (lf 14161633475) (lf 7453178237092054122508) (lf 14161633475) (lf 14161633475)) (lf 13355992207350703931434) (lf 1106010)) (node (node (lf 8486322021408760414342) (lf 131954281152576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1495239061920104516) (lf 7969849211738563002400) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1859763) (lf 7527091329569755938856))) (node (node (node (lf 11074117765) (lf 8855301941074556616748) (lf 11074117765) (lf 11074117765)) (node (lf 91880723694654925561987088) (lf 9150666047623862812768) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8120901717) (lf 3195211)) (node (node (lf 1812127763) (lf 954862083089530932) (lf 1812127763) (lf 1812127763)) (node (lf 991285) (lf 7305658325498614562824) (lf 991285) (lf 991285)) (lf 61029808136231) (lf 810740300963545128)) (node (node (lf 87046201075363972919820304) (lf 1116992771199893558) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 116561924366468) (lf 720658409120333846) (lf 116561924366468) (lf 116561924366468)) (lf 15906480301) (lf 6715389547731715719196)) (node (node (lf 89464347790445215167578120) (lf 13691027532) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 16040714443) (lf 7453277330577507614758) (lf 16040714443) (lf 16040714443)) (lf 13872496543863466164312) (lf 7822338313941447966760))) (node (node (node (lf 79174032212100) (lf 963864884297777196) (lf 79174032212100) (lf 79174032212100)) (node (lf 8855301943827497320616) (lf 131957099724906) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 52232909840411) (lf 3473755)) (node (node (lf 116558702723204) (lf 1116991671688183860) (lf 116558702723204) (lf 116558702723204)) (node (lf 4094074925) (lf 8560081958509419560968) (lf 4094074925) (lf 4094074925)) (lf 1071984270166769830) (lf 864790093561856052)) (node (node (lf 15235063971) (lf 8265096213702441074752) (lf 15235063971) (lf 15235063971)) (node (lf 7047094343) (lf 7453367393773962166294) (lf 7047094343) (lf 7047094343)) (lf 1080995317645164718) (lf 7084369465202851627036)) (node (node (lf 10994736874783114616842) (lf 1117009263874228308) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6107603027) (lf 7453277332776530870314) (lf 6107603027) (lf 6107603027)) (lf 3482023) (lf 8855401018067335692328))) (node (node (node (lf 112711552868493) (lf 9150638997438796218412) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094074917) (lf 7305541231908302716936) (lf 4094074917) (lf 4094074917)) (lf 15034212566) (lf 3441003)) (node (node (lf 729121) (lf 7822284278442500816950) (lf 729121) (lf 729121)) (node (lf 4362477601) (lf 7969903241739952013320) (lf 4362477601) (lf 4362477601)) (lf 8121098345) (lf 954875280517398604)) (node (node (lf 99517145063557) (lf 12885639232) (lf 99517145063557) (lf 99517145063557)) (node (lf 12101532535097922191368) (lf 7453205266386399789082) (lf 12101532535097922191368) (lf 12101532535097922191368)) (lf 132507124990128) (lf 6641602578033813061672)) (node (node (lf 11068316686594672508964) (lf 117654455795798) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14832804037) (lf 7969876242132420296752) (lf 14832804037) (lf 14832804037)) (lf 3211559) (lf 11275108392)))) (node (node (node (node (lf 1597579) (lf 7084369473998944649260) (lf 1597579) (lf 1597579)) (node (lf 12819243183) (lf 819290) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348821) (lf 8560262135479863541828) (lf 53332287348821) (lf 53332287348821)) (lf 3211577)) (node (node (lf 1140957193) (lf 8855301945472603127860) (lf 1140957193) (lf 1140957193)) (node (lf 8120623157) (lf 7231844327605877866504) (lf 8120623157) (lf 8120623157)) (lf 15772442819) (lf 3187075)) (node (node (lf 2214846491) (lf 9150539923744552026166) (lf 2214846491) (lf 2214846491)) (node (lf 6778560579) (lf 7453250294686092181516) (lf 6778560579) (lf 6778560579)) (lf 131407411962027) (lf 126452897726564)) (node (node (lf 26940786663461) (lf 9150539935839179931724) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062962225558880396) (lf 7453376406470775062560) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 958565) (lf 9150404808059149271080))) (node (node (node (lf 1105927) (lf 8265060173910305767468) (lf 1105927) (lf 1105927)) (node (lf 106114751783081) (lf 1117019159478976612) (lf 106114751783081) (lf 106114751783081)) (lf 794713) (lf 3391829)) (node (node (lf 1728659) (lf 8855392017465150701620) (lf 1728659) (lf 1728659)) (node (lf 991273) (lf 8560036922513145774088) (lf 991273) (lf 991273)) (lf 128108608643271) (lf 954855489308098600)) (node (node (lf 123708011454609) (lf 9150639002936354357302) (lf 123708011454609) (lf 123708011454609)) (node (lf 127008023044291) (lf 7231871356900223533078) (lf 127008023044291) (lf 127008023044291)) (lf 62129856929839) (lf 774704904525938716)) (node (node (lf 128104984289447) (lf 9150666036628746534988) (lf 128104984289447) (lf 128104984289447)) (node (lf 1071978770998051014) (lf 7453340380972290916390) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 136905574121688) (lf 8633995053186144632872))) (node (node (node (lf 221195) (lf 1008900880974168108) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 720650715424620552) (lf 1466419) (lf 1466419)) (lf 12765696388194831515674) (lf 3408225)) (node (node (lf 5838659603) (lf 123157382692916) (lf 5838659603) (lf 5838659603)) (node (lf 11732417495893667069982) (lf 882780299124572168) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 66527500755045) (lf 12080734260)) (node (node (lf 12013887651) (lf 8855392024062220468288) (lf 12013887651) (lf 12013887651)) (node (lf 7047012361) (lf 891795194960723990) (lf 7047012361) (lf 7047012361)) (lf 62129856913457) (lf 864776897073512476)) (node (node (lf 11745452195) (lf 9150593983432754987092) (lf 11745452195) (lf 11745452195)) (node (lf 14295916691) (lf 882798990822244394) (lf 14295916691) (lf 14295916691)) (lf 3293453) (lf 1053934678895706152))) (node (node (node (lf 6346382602072256233604) (lf 136350985551916) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499191) (lf 5903633718300100444168) (lf 1499191) (lf 1499191)) (lf 53332689952801) (lf 3375473)) (node (node (lf 10404098780955983101962) (lf 8486367065097252634678) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953567408) (lf 972852292208951304) (lf 12953567408) (lf 12953567408)) (lf 132506789404841) (lf 1053954472319729740)) (node (node (lf 810742502000967812) (lf 123158187999296) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99740291179273090748661770) (lf 7453340374375221149722) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1007735) (lf 774711500924616744)) (node (node (lf 130303739125925) (lf 14362034262) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232641372183) (lf 7969903263730184568880) (lf 52232641372183) (lf 52232641372183)) (lf 3424553) (lf 128654135607336))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7084360466799689891884) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693907596) (lf 9150621006130030886998) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311441748119) (lf 8781623053369664536624) (lf 119311441748119) (lf 119311441748119)) (lf 3309867)) (node (node (lf 1187979) (lf 819754094939258932) (lf 1187979) (lf 1187979)) (node (lf 105015642841255) (lf 7453160220494521352200) (lf 105015642841255) (lf 105015642841255)) (lf 123709890961569) (lf 3506545)) (node (node (lf 18143888236557) (lf 7822338321638029361206) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 8560262102494514708488) (lf 13356277955) (lf 13356277955)) (lf 136355080093864) (lf 1080980467862077524)) (node (node (lf 88859811120685952419553286) (lf 8634112159970596012096) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1053955576194228362) (lf 7453232291282698944544) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 811091) (lf 7084360464600666636328))) (node (node (node (lf 872488965) (lf 7527136367765052981292) (lf 872488965) (lf 872488965)) (node (lf 12819226791) (lf 16107044954) (lf 12819226791) (lf 12819226791)) (node (lf 6510288983) (lf 999917870841004112) (lf 6510288983) (lf 6510288983)) (lf 3408193)) (node (node (lf 5436088337) (lf 918833286070501428) (lf 5436088337) (lf 5436088337)) (node (lf 8120623145) (lf 8560009900915381501960) (lf 8120623145) (lf 8120623145)) (lf 13134604255219359170596) (lf 3441021)) (node (node (lf 6375596055) (lf 1008906378532306998) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 7969903243938975268876) (lf 55531042086981) (lf 55531042086981)) (lf 1062978719843958954) (lf 16644137080)) (node (node (lf 7046766631) (lf 1053954470105006156) (lf 7046766631) (lf 7046766631)) (node (lf 6376005711) (lf 8191327234213792120864) (lf 6376005711) (lf 6376005711)) (lf 2007221) (lf 8265006128515753967656))) (node (node (node (lf 1122439) (lf 954857685043019820) (lf 1122439) (lf 1122439)) (node (lf 132503030833321) (lf 1117024657037197412) (lf 132503030833321) (lf 132503030833321)) (lf 136904298930391) (lf 3359063)) (node (node (lf 12147990675) (lf 8634040095779488186420) (lf 12147990675) (lf 12147990675)) (node (lf 12752142506) (lf 8560054936911655288840) (lf 12752142506) (lf 12752142506)) (lf 131407143526599) (lf 1053934681110429736)) (node (node (lf 1335331) (lf 918839883140268096) (lf 1335331) (lf 1335331)) (node (lf 1035945575865442438) (lf 7453250300183650320406) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 132507192058063) (lf 94568469331996)) (node (node (lf 792726454291169416) (lf 8486466160781729382484) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7583965261) (lf 891803991053746214) (lf 7583965261) (lf 7583965261)) (lf 208915397509180) (lf 8265096200508301541416))) (node (node (node (lf 1400971) (lf 11543461932) (lf 1400971) (lf 1400971)) (node (lf 12148170899) (lf 87968782614560) (lf 12148170899) (lf 12148170899)) (lf 14832803997) (lf 3391845)) (node (node (lf 117657878806662) (lf 126455917625396) (lf 117657878806662) (lf 117657878806662)) (node (lf 12819292335) (lf 7453376393276635529224) (lf 12819292335) (lf 12819292335)) (lf 7047274537) (lf 100064618643510)) (node (node (lf 55528894308389) (lf 963875880085143616) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973254153) (lf 909809593470238742) (lf 5973254153) (lf 5973254153)) (lf 1657386792259289136) (lf 105563585773596)) (node (node (lf 26941055131685) (lf 9150621005030519259220) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531287650886656082) (lf 909820588586516522) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 3490073) (lf 8855446054063609479208)))) (node (node (node (node (lf 1335429) (lf 810742496966901804) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 131955757547606) (lf 3288719399) (lf 3288719399)) (node (lf 118211661586583) (lf 891820483728162884) (lf 118211661586583) (lf 118211661586583)) (lf 3178801)) (node (node (lf 1433739) (lf 7527136372163099492404) (lf 1433739) (lf 1433739)) (node (lf 104465887019158) (lf 8559964864919107715080) (lf 104465887019158) (lf 104465887019158)) (lf 1859683) (lf 3252619)) (node (node (lf 88521223397517) (lf 9150503894947532996662) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 7231799293808627335180) (lf 13624729795) (lf 13624729795)) (lf 61030076604459) (lf 1117010364392734806)) (node (node (lf 127005875364007) (lf 9150639008433912496192) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 7969786161343779700768) (lf 44535388921869) (lf 44535388921869)) (lf 2007267) (lf 9150395800859894513704))) (node (node (node (lf 1122437) (lf 864785693166534700) (lf 1122437) (lf 1122437)) (node (lf 35737416605737) (lf 126458870415456) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288981) (lf 8781695132953935151192) (lf 6510288981) (lf 6510288981)) (lf 3293511)) (node (node (lf 10805715081) (lf 9150503893848021368884) (lf 10805715081) (lf 10805715081)) (node (lf 8120705077) (lf 6494001586253917896712) (lf 8120705077) (lf 8120705077)) (lf 1892455) (lf 3383707)) (node (node (lf 6509830173) (lf 12214550582) (lf 6509830173) (lf 6509830173)) (node (lf 954875284410613892) (lf 7231844335302459260950) (lf 954875284410613892) (lf 954875284410613892)) (lf 15906726061) (lf 7084306414808068325404)) (node (node (lf 3288670217) (lf 9150593979034708475980) (lf 3288670217) (lf 3288670217)) (node (lf 6375989319) (lf 7453250307880231714852) (lf 6375989319) (lf 6375989319)) (lf 7986798679) (lf 8855301938875533361192))) (node (node (node (lf 139273) (lf 8634031084182186917932) (lf 139273) (lf 139273)) (node (lf 132504104607913) (lf 9150666050922397696102) (lf 132504104607913) (lf 132504104607913)) (lf 136354006221012) (lf 3359067)) (node (node (lf 14295670941) (lf 98962758123572) (lf 14295670941) (lf 14295670941)) (node (lf 4362575925) (lf 792708306576998408) (lf 4362575925) (lf 4362575925)) (lf 1071984270166999238) (lf 11274616843)) (node (node (lf 11208532131) (lf 112163071557696) (lf 11208532131) (lf 11208532131)) (node (lf 7047012421) (lf 7453340372176197894166) (lf 7047012421) (lf 7047012421)) (lf 1080995317913796814) (lf 7896017197248293535772)) (node (node (lf 1044931881915941000) (lf 116554944168020) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7583965201) (lf 8560199068592405823526) (lf 7583965201) (lf 7583965201)) (lf 3195139) (lf 116559507521576))) (node (node (node (lf 80999653353768227677749252) (lf 1116987273641754668) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466531) (lf 1103492970789290026) (lf 1466531) (lf 1466531)) (lf 53332690034775) (lf 3359079)) (node (node (lf 188425) (lf 131953475846196) (lf 188425) (lf 188425)) (node (lf 4362592289) (lf 8560181037701221892104) (lf 4362592289) (lf 4362592289)) (lf 8121032805) (lf 12214919222)) (node (node (lf 99517413499043) (lf 105559827890240) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047094281) (lf 1071939182068891670) (lf 7047094281) (lf 7047094281)) (lf 132507057856689) (lf 9150593952646429409308)) (node (node (lf 24741897609229) (lf 9150666041026793046100) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916741) (lf 7453340386469849055280) (lf 14295916741) (lf 14295916741)) (lf 3522845) (lf 1053934678895788072)))) (node (node (node (node (lf 1597575) (lf 8855247897879028072492) (lf 1597575) (lf 1597575)) (node (lf 4228243495) (lf 128649974808666) (lf 4228243495) (lf 4228243495)) (node (lf 972895731106496662) (lf 972885277557784644) (lf 972895731106496662) (lf 972895731106496662)) (lf 3473717)) (node (node (lf 1695919) (lf 8265006135112823734324) (lf 1695919) (lf 1695919)) (node (lf 4362526773) (lf 7453178234893030866952) (lf 4362526773) (lf 4362526773)) (lf 15772475619) (lf 3449251)) (node (node (lf 14832378013) (lf 954863183272247350) (lf 14832378013) (lf 14832378013)) (node (lf 15235375299) (lf 7453205258689818394636) (lf 15235375299) (lf 15235375299)) (lf 131407546245347) (lf 123154362826848)) (node (node (lf 8486322024707362447494) (lf 136352327729216) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1495237412451287052) (lf 7305793446681575456800) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1728691) (lf 819747497869492264))) (node (node (node (lf 1351813) (lf 9150449846254446313516) (lf 1351813) (lf 1351813)) (node (lf 91882494582086001678942224) (lf 131956428636256) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 729173) (lf 3457357)) (node (node (lf 1237139) (lf 8265096207105371308084) (lf 1237139) (lf 1237139)) (node (lf 532521) (lf 7453232278088559411208) (lf 532521) (lf 532521)) (lf 108203214782563847118798918) (lf 819747500218302504)) (node (node (lf 106113677893777) (lf 12214632502) (lf 106113677893777) (lf 106113677893777)) (node (lf 6912925767) (lf 7969714098252183502870) (lf 6912925767) (lf 6912925767)) (lf 1080994218401956012) (lf 7527046286976412385308)) (node (node (lf 97318121824421) (lf 9150621000632472748108) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972615) (lf 7969786164642314584102) (lf 14966972615) (lf 14966972615)) (lf 136905574121688) (lf 918826689000734760))) (node (node (node (lf 756683911430455428) (lf 8265105209906579554348) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8855234388183685070992) (lf 136355146301546) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12765696389844703002698) (lf 3490139)) (node (node (lf 116560313417874) (lf 12080332852) (lf 116560313417874) (lf 116560313417874)) (node (lf 4094074909) (lf 7453340364479616499720) (lf 4094074909) (lf 4094074909)) (lf 1071983720075411622) (lf 963869285364187188)) (node (node (lf 11476983971) (lf 954868680830386240) (lf 11476983971) (lf 11476983971)) (node (lf 5436399625) (lf 882787995705966614) (lf 5436399625) (lf 5436399625)) (lf 1076488969238724782) (lf 100066027552796)) (node (node (lf 10994736874783047434250) (lf 14227816532) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6107619411) (lf 7453340383171314171946) (lf 6107619411) (lf 6107619411)) (lf 3514795) (lf 9150548923247225389096))) (node (node (node (lf 95118293049477) (lf 128654404042796) (lf 95118293049477) (lf 95118293049477)) (node (lf 11363716799950764785700) (lf 7453115184498247565320) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 15034212558) (lf 3457387)) (node (node (lf 729097) (lf 7896071254737473241142) (lf 729097) (lf 729097)) (node (lf 11806208975238779502624) (lf 8191264170624869285896) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 7584161833) (lf 1008918476045942860)) (node (node (lf 99517413499013) (lf 1008911876358930496) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532535098593280008) (lf 7453232287984164061210) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 132507124957360) (lf 7084324435803647606824)) (node (node (lf 11068316684945203691532) (lf 1053959967663145046) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 9003002018649834406084) (lf 7453376415266868084784) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3227943) (lf 9150620980841263448104)))) (node (node (node (node (lf 1335443) (lf 7822239236948668891180) (lf 1335443) (lf 1335443)) (node (lf 16040468655) (lf 1117019159478976602) (lf 16040468655) (lf 16040468655)) (node (lf 5973401685) (lf 8781695121958818873412) (lf 5973401685) (lf 5973401685)) (lf 3211583)) (node (node (lf 3288473613) (lf 9150449850652492824628) (lf 3288473613) (lf 3288473613)) (node (lf 4362526761) (lf 7305631303900850290696) (lf 4362526761) (lf 4362526761)) (lf 15772442787) (lf 3219847)) (node (node (lf 2214846487) (lf 116560447045686) (lf 2214846487) (lf 2214846487)) (node (lf 5704884293) (lf 7453277316283856453644) (lf 5704884293) (lf 5704884293)) (lf 131407411765419) (lf 131950455947364)) (node (node (lf 2751782949) (lf 116561923440716) (lf 2751782949) (lf 2751782949)) (node (lf 1062970472097464460) (lf 891800692518862880) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 958549) (lf 100066832859176))) (node (node (node (lf 73735) (lf 918828888695078956) (lf 73735) (lf 73735)) (node (lf 132503030849705) (lf 15435874404) (lf 132503030849705) (lf 132503030849705)) (lf 8120967257) (lf 3424597)) (node (node (lf 10403111059) (lf 9150539922645040398388) (lf 10403111059) (lf 10403111059)) (node (lf 11511308769138041061416) (lf 8781397851398063046664) (lf 11511308769138041061416) (lf 11511308769138041061416)) (lf 128108608643239) (lf 963862688294420520)) (node (node (lf 105563922071696) (lf 128655075131446) (lf 105563922071696) (lf 105563922071696)) (node (lf 127008023109831) (lf 7305658333195195957270) (lf 127008023109831) (lf 127008023109831)) (lf 13503521126143666798638) (lf 8486276978811053899804)) (node (node (lf 97318121808009) (lf 131955086458956) (lf 97318121808009) (lf 97318121808009)) (node (lf 62127843434573) (lf 7305793449980110340134) (lf 62127843434573) (lf 62127843434573)) (lf 1007723) (lf 8855355982071061905448))) (node (node (node (lf 352267) (lf 94564711612460) (lf 352267) (lf 352267)) (node (lf 3691421747) (lf 1103492968507588616) (lf 3691421747) (lf 3691421747)) (lf 15101305045) (lf 3440993)) (node (node (lf 5838725143) (lf 1035926877187637300) (lf 5838725143) (lf 5838725143)) (node (lf 1432179319744348190) (lf 7969876220142187741192) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 7047274597) (lf 918834388602028086)) (node (node (lf 15235113123) (lf 9150539929242110165056) (lf 15235113123) (lf 15235113123)) (node (lf 5973352517) (lf 7969885235038023893014) (lf 5973352517) (lf 5973352517)) (lf 62129856716849) (lf 8486367050803601473564)) (node (node (lf 15772016811) (lf 123159530176596) (lf 15772016811) (lf 15772016811)) (node (lf 14430134467) (lf 8560172049193664806954) (lf 14430134467) (lf 14430134467)) (lf 3162383) (lf 1116985074618417192))) (node (node (node (lf 7526974222789667537028) (lf 7084369478396991160372) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228309031) (lf 6124994647185017716744) (lf 4228309031) (lf 4228309031)) (lf 1585320401457315920) (lf 3408241)) (node (node (lf 10404368998033136959498) (lf 8633941017687197483062) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953567392) (lf 999873890375827464) (lf 12953567392) (lf 12953567392)) (lf 136904835915945) (lf 1080976070084001868)) (node (node (lf 1368103) (lf 1053947873035321408) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 7453376403172240179226) (lf 113813212455107) (lf 113813212455107)) (lf 974947) (lf 774711501595705384)) (node (node (lf 97318390243469) (lf 9150593984532266614870) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151126) (lf 8191264192615101841456) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162411) (lf 9150666016837537234984))))) (node (node (node (node (node (lf 1106053) (lf 7527082324569524437036) (lf 1106053) (lf 1106053)) (node (lf 1062944631225090188) (lf 126458199326806) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110881991) (lf 909831583702794302) (lf 122610110881991) (lf 122610110881991)) (lf 3375405)) (node (node (lf 1187975) (lf 8633895980591412068404) (lf 1187975) (lf 1187975)) (node (lf 105015642841239) (lf 675614716265152520) (lf 105015642841239) (lf 105015642841239)) (lf 123709958095064) (lf 3359091)) (node (node (lf 1279055281669775386) (lf 918834385582129206) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 13624713411) (lf 8781623031379431981064) (lf 13624713411) (lf 13624713411)) (lf 1117024664621465768) (lf 1008923973335646294)) (node (node (lf 127005338443943) (lf 9150620994035402981440) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053954476615417994) (lf 7453250305681208459296) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 811059) (lf 7822230227550390878248))) (node (node (node (lf 2483134469) (lf 7822284272944942678060) (lf 2483134469) (lf 2483134469)) (node (lf 16040452263) (lf 16643981402) (lf 16040452263) (lf 16040452263)) (node (lf 8120901719) (lf 1044953867785797712) (lf 8120901719) (lf 8120901719)) (lf 3522881)) (node (node (lf 9731940489) (lf 918833286741590068) (lf 9731940489) (lf 9731940489)) (node (lf 991287) (lf 6125057697579801018376) (lf 991287) (lf 991287)) (lf 107598678058756990325784612) (lf 3473789)) (node (node (lf 6375858207) (lf 1053942375477100598) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 8191264172823892541452) (lf 117111747289283) (lf 117111747289283)) (lf 1071985919098699946) (lf 6346436651858344083484)) (node (node (lf 3288670245) (lf 1080976068271882316) (lf 3288670245) (lf 3288670245)) (node (lf 7449747535) (lf 8560262115688654241824) (lf 7449747535) (lf 7449747535)) (lf 8121147495) (lf 864783494143279144))) (node (node (node (lf 1237127) (lf 8265096202707324796972) (lf 1237127) (lf 1237127)) (node (lf 106114751766673) (lf 16107044964) (lf 106114751766673) (lf 106114751766673)) (lf 136904298930389) (lf 3408215)) (node (node (lf 14295670931) (lf 8855401024664405458996) (lf 14295670931) (lf 14295670931)) (node (lf 12752142490) (lf 7231916385199915925512) (lf 12752142490) (lf 12752142490)) (lf 131407143526567) (lf 1116985075625295912)) (node (node (lf 2617548835) (lf 8265060184905422045248) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 7453277321781414592534) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507192058031) (lf 7084360458003596869660)) (node (node (lf 1044931881915957412) (lf 8634040113371674230868) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 62128917192781) (lf 7969885243834116915238) (lf 62128917192781) (lf 62128917192781)) (lf 2007277) (lf 954855486690852904))) (node (node (node (lf 1663115) (lf 8855446056262632734764) (lf 1663115) (lf 1663115)) (node (lf 1499315) (lf 1044923082332766240) (lf 1499315) (lf 1499315)) (lf 14832738461) (lf 3424613)) (node (node (lf 963870385950048390) (lf 9150639001836842729524) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105565935550638) (lf 891787498379329544) (lf 105565935550638) (lf 105565935550638)) (lf 66528037642341) (lf 1053942377423388726)) (node (node (lf 55528894341157) (lf 9150548936441364922432) (lf 55528894341157) (lf 55528894341157)) (node (lf 7046995977) (lf 972859988790345750) (lf 7046995977) (lf 7046995977)) (lf 132507192107241) (lf 112160655638556)) (node (node (lf 33538393350187) (lf 126458065109076) (lf 33538393350187) (lf 33538393350187)) (node (lf 1531287650685304900) (lf 7969903260431649685546) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3195163) (lf 9150593959243499175976)))) (node (node (node (node (lf 1597573) (lf 8264952087519248678956) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 136353804124246) (lf 4228259887) (lf 4228259887)) (node (lf 122609976533143) (lf 7969885260326791331908) (lf 122609976533143) (lf 122609976533143)) (lf 3211569)) (node (node (lf 1695883) (lf 7822284277342989189172) (lf 1695883) (lf 1695883)) (node (lf 100617260679318) (lf 8781325793804024987656) (lf 100617260679318) (lf 100617260679318)) (lf 6913040483) (lf 3375481)) (node (node (lf 10537361549) (lf 112162400469046) (lf 10537361549) (lf 10537361549)) (node (lf 14161600707) (lf 7453160222693544607756) (lf 14161600707) (lf 14161600707)) (lf 13355992209000575549514) (lf 14362402902)) (node (node (lf 6715398561535624495238) (lf 128655746220096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 42336231399437) (lf 8781442900588476366880) (lf 42336231399437) (lf 42336231399437)) (lf 2007219) (lf 98967321215016))) (node (node (node (lf 11074084997) (lf 8486367059599694495788) (lf 11074084997) (lf 11074084997)) (node (lf 62125695672361) (lf 9150639026026098540640) (lf 62125695672361) (lf 62125695672361)) (lf 66526963769429) (lf 3408201)) (node (node (lf 11879456905) (lf 112162266251316) (lf 11879456905) (lf 11879456905)) (node (lf 434217) (lf 7010510420318724866056) (lf 434217) (lf 434217)) (lf 61029942616103) (lf 100064618266635)) (node (node (lf 53330676293661) (lf 123157516910646) (lf 53330676293661) (lf 53330676293661)) (node (lf 112163408068740) (lf 7305631311597431685142) (lf 112163408068740) (lf 112163408068740)) (lf 16175177933) (lf 8264898035527627112476)) (node (node (lf 7046832169) (lf 1080976068271964236) (lf 7046832169) (lf 7046832169)) (node (lf 13893198023) (lf 7453277329477995986980) (lf 13893198023) (lf 13893198023)) (lf 7986667575) (lf 9150449844055423057960))) (node (node (node (lf 335881) (lf 9150539918246993887276) (lf 335881) (lf 335881)) (node (lf 132503030800529) (lf 136354877866086) (lf 132503030800529) (lf 132503030800529)) (lf 136354476007638) (lf 3391835)) (node (node (lf 14295670917) (lf 1053941275965472820) (lf 14295670917) (lf 14295670917)) (node (lf 4362575917) (lf 7969786148149640167432) (lf 4362575917) (lf 4362575917)) (lf 1071984270166999206) (lf 819749699241558060)) (node (node (lf 11476967587) (lf 7896161332227578953792) (lf 11476967587) (lf 11476967587)) (node (lf 4765294601) (lf 7969849206241004863510) (lf 4765294601) (lf 4765294601)) (lf 1080995317913796782) (lf 8855247889082935050268)) (node (node (lf 1400875) (lf 1035944469373599828) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 972868784883367974) (lf 1728595) (lf 1728595)) (lf 3318163) (lf 963862685274521640))) (node (node (node (lf 81000834017446539126980612) (lf 11543543852) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466515) (lf 1103492971191943216) (lf 1466515) (lf 1466515)) (lf 53332690001951) (lf 3359083)) (node (node (lf 729111) (lf 136351522422836) (lf 729111) (lf 729111)) (node (lf 35738356162593) (lf 8781541966586139164680) (lf 35738356162593) (lf 35738356162593)) (lf 66527500738601) (lf 12886007872)) (node (node (lf 99517413531813) (lf 1053947873035239488) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047159817) (lf 8191327228716233981974) (lf 7047159817) (lf 7047159817)) (lf 132507124990184) (lf 123155772080156)) (node (node (lf 33538393350181) (lf 131955623329876) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832836821) (lf 7969849220534656024624) (lf 14832836821) (lf 14832836821)) (lf 3277089) (lf 1080956277062664232)))) (node (node (node (node (lf 1204363) (lf 9150395803058917769260) (lf 1204363) (lf 1204363)) (node (lf 7449468967) (lf 131948912345178) (lf 7449468967) (lf 7449468967)) (node (lf 999917328870719638) (lf 1044942872669454404) (lf 999917328870719638) (lf 999917328870719638)) (lf 3522869)) (node (node (lf 927837190414745734) (lf 864790091213045812) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3691421737) (lf 8781343808202534502408) (lf 3691421737) (lf 3691421737)) (lf 15504007363) (lf 3473785)) (node (node (lf 14832345229) (lf 8634031089679745056822) (lf 14832345229) (lf 14832345229)) (node (lf 8338874188302428700867) (lf 7453223273088327909388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 130307900334283) (lf 1035951068658057312)) (node (node (lf 8486322024707295297670) (lf 7896161338824648720460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097464516) (lf 7453367399271520305184) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 134155586912434) (lf 8633895973994342301736))) (node (node (node (lf 1613957) (lf 105564659515436) (lf 1613957) (lf 1613957)) (node (lf 91882494649641645491159056) (lf 136354475212896) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 8120901717) (lf 3490125)) (node (node (lf 1269907) (lf 954862083760619572) (lf 1269907) (lf 1269907)) (node (lf 8120705065) (lf 747672310303211528) (lf 8120705065) (lf 8120705065)) (lf 108203214755541699262988326) (lf 918826692289069096)) (node (node (lf 123705863938193) (lf 126456051843126) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821735768159698950) (lf 8191075027137100775446) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1957999) (lf 7822194192156302082076)) (node (node (lf 92919941079177) (lf 9150639015030982262860) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714439) (lf 8560081975002093977638) (lf 16040714439) (lf 16040714439)) (lf 16712106216) (lf 8265060171711282511912))) (node (node (node (lf 92368171745412) (lf 9150548925446248644652) (lf 92368171745412) (lf 92368171745412)) (node (lf 8855301943827497320592) (lf 136355548954736) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12765696389844703002650) (lf 3539291)) (node (node (lf 116560313335940) (lf 8855446060660679245876) (lf 116560313335940) (lf 116560313335940)) (node (lf 4094009373) (lf 7305793433487435923464) (lf 4094009373) (lf 4094009373)) (lf 1908841) (lf 1116991672695062580)) (node (node (lf 12013854883) (lf 8486457142587358347328) (lf 12013854883) (lf 12013854883)) (node (lf 7047159879) (lf 7969876227838769135638) (lf 7047159879) (lf 7047159879)) (lf 1974385) (lf 7527136358968959959068)) (node (node (lf 11745468587) (lf 1008922871475208276) (lf 11745468587) (lf 11745468587)) (node (lf 14430150867) (lf 7305793452179133595690) (lf 14430150867) (lf 14430150867)) (lf 3178765) (lf 117659019165736))) (node (node (node (lf 112710479093893) (lf 9150666019036560490540) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170917) (lf 630578719991365640) (lf 12148170917) (lf 12148170917)) (lf 123160269340878) (lf 3285391)) (node (node (lf 1261056276323024904) (lf 864791190053584950) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 106115691323553) (lf 8560199052099731406856) (lf 106115691323553) (lf 106115691323553)) (lf 8121032745) (lf 112159246549068)) (node (node (lf 774711505958748292) (lf 8855446067257749012544) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1663051) (lf 7453250302382673575962) (lf 1663051) (lf 1663051)) (lf 132506990739632) (lf 7527046293573482151976)) (node (node (lf 11068316686594672459788) (lf 1080981565830021206) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1761367) (lf 891809488611885104) (lf 1761367) (lf 1761367)) (lf 3260711) (lf 126455112319016)))) (node (node (node (node (lf 1597587) (lf 819749696892747820) (lf 1597587) (lf 1597587)) (node (lf 11745452199) (lf 15435874394) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882133) (lf 972886377069412422) (lf 66526426882133) (lf 66526426882133)) (lf 3244351)) (node (node (lf 5435957261) (lf 105565196386356) (lf 5435957261) (lf 5435957261)) (node (lf 532535) (lf 7453205256490795139080) (lf 532535) (lf 532535)) (lf 1053968771877191842) (lf 3375485)) (node (node (lf 2080595991) (lf 963870381855916086) (lf 2080595991) (lf 2080595991)) (node (lf 6778626117) (lf 7453340366678639755276) (lf 6778626117) (lf 6778626117)) (lf 129207851638955) (lf 1138788)) (node (node (lf 3288670247) (lf 963882476483821644) (lf 3288670247) (lf 3288670247)) (node (lf 8707854107422429315212) (lf 7969903254934091546656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 958517) (lf 7822284270745919422504))) (node (node (node (lf 188423) (lf 9150503889449974857772) (lf 188423) (lf 188423)) (node (lf 132504104607919) (lf 1080992560946430052) (lf 132504104607919) (lf 132504104607919)) (lf 991321) (lf 3473749)) (node (node (lf 12013723795) (lf 116560312827956) (lf 12013723795) (lf 12013723795)) (node (lf 12819259563) (lf 7231889363602151653384) (lf 12819259563) (lf 12819259563)) (lf 131407277777095) (lf 1008898684568207400)) (node (node (lf 123156108116112) (lf 131953610063926) (lf 123156108116112) (lf 123156108116112)) (node (lf 963883583311200390) (lf 7453232285785140805654) (lf 963883583311200390) (lf 963883583311200390)) (lf 132507192090855) (lf 8633850931400998748188)) (node (node (lf 128104984289445) (lf 136353133035596) (lf 128104984289445) (lf 128104984289445)) (node (lf 7583965263) (lf 882796791798988838) (lf 7583965263) (lf 7583965263)) (lf 1007707) (lf 112161460944936))) (node (node (node (lf 614411) (lf 1053936877918961708) (lf 614411) (lf 614411)) (node (lf 12282405043) (lf 720652914045222924) (lf 12282405043) (lf 12282405043)) (lf 15101305037) (lf 3490145)) (node (node (lf 5838921751) (lf 1080962874132430900) (lf 5838921751) (lf 5838921751)) (node (lf 12953575607) (lf 8191237149027105013768) (lf 12953575607) (lf 12953575607)) (lf 66528037642343) (lf 954863185621057590)) (node (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (node (lf 7047094341) (lf 8191246163922941165590) (lf 7047094341) (lf 7047094341)) (lf 62129454063665) (lf 8633941003393546321948)) (node (node (lf 15771984035) (lf 1080980466318475348) (lf 15771984035) (lf 15771984035)) (node (lf 14430134419) (lf 7453376411968333201450) (lf 14430134419) (lf 14430134419)) (lf 3211535) (lf 11275026472))) (node (node (node (lf 7527046280383705464964) (lf 7527091336166825705524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228309015) (lf 7010438362724686807048) (lf 4228309015) (lf 4228309015)) (lf 1585320401457315872) (lf 3441009)) (node (node (lf 10537361555) (lf 8855301946572114755638) (lf 10537361555) (lf 10537361555)) (node (lf 12953452704) (lf 1044909887320621064) (lf 12953452704) (lf 12953452704)) (lf 136905372803241) (lf 1008922873824018516)) (node (node (lf 56628540153895) (lf 1080969471202197568) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206375243971) (lf 909811792493494298) (lf 129206375243971) (lf 129206375243971)) (lf 974931) (lf 8486276985408123666472)) (node (node (lf 130304007577765) (lf 123159664394326) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215052822) (lf 8560199074089963962416) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3195179) (lf 131952670539816))))))
set_option maxRecDepth 524288 in
private def p20640 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c22f5c6610bd519d634186748c6b1a0c31a46698d0619a233bc6ad0d0d19be356866e8cdb1ab433646598cb219e22f7c6770bdd171635585c48d4f1aa42e2468b8d4e17122c5c68b0b151a1e343858a9787048410982da96fb01046604b1f814e00ac028469d809232fa34dc5bf19b91a360328c948c3f01946474609806a32021c0c06707010206030808080ff018403f418f8092063a1c1c06707050e1e0338386832f01240cb41938092064a0c8c04903210656024819483c301940f0434180960d02074c04701d101f6030807c80f7018403d40e7808e039a072c04701c90fd62d183f48b6f16842db40c380c6030a080c06302010d0e0258342868b012c1a2433f80960cfa302c5a518e117fe1868c668bfb012461c4235822608d21dec5fd03a108565e9805b042a052c1de45f981e22e1a2fac49b004517c629585ca8bd3102c5ef835517c9178e3418608877b0754300868d0779103e0788b72877b17d4020827d19e632da16ec1271706103c2048b7d06b22e02141c40b17860d545e442358152018403e807b188a04fa071c04701c501be658806e833707a40f28b1680df187c0378bbb17da2dec5ea8b4d033603ac5c8419b8296016c106804103362c7c0f481d10c021a342fa828119ed066e0a5820d00820a040cf8cb70bea1a343008ce903a101be0378b7917662f4c5a3805b024208540a5828303aa03ee2ff869d0c3a0b72037c20f19b203ec2f48b77168a2c6c02d8121050601bc5d6808301d62e1a041c02f18b501be04e8041028e066c0f88027030217e42f886590d36178c2ed860d010601bc11a83bd17c917a6107805d029633e207dc20f17622dd459f8b1900ba048405981e903a6181432c85e901f604146638b8499f30754300868d0bea01041078cf119ef067c65b4ccd80ba01840ea81d30292078c6668ba899df120c09f434780960d1a30fccef19ee33c430f8ab501da2cfa30fccf30c3e2b2c0768b468c3f0bac30f8b4501da2b0230fc2150082048416d861f196d33ce0cf8cf299ef2b540768b4c99eb0bac5e9461f8bea1a3430f4cf383462b2a678c27d04fe2cfa677ca9501da2ca2676c80d10c60ab44144ceb829a05da674c1e31969175e2eb806e99cf02bc029c04500a533960158c5a99c7120c20a46118c22020a660c211196d18ce34e8632870b019c1c2438980ce0e2265cc02500dd060e65c81828c430bbc11b46118c2206122e6c6770c410016002808319821732670c6590c09337e023840901c9188e090805b05b603ec31186590bd1175e2eb80828bbf177c0414cdd87aa11b422b46a380921a8a66dc6050cb2176a0fec061015607f46664cbf8432063a658c047197d17562ea86408d470864658464f8d46193a349c6950d2531ee2f180828c771a8c31d45fd8bfa31ec1194cd98056029c62c4cd785fe32d60548cb480af00bc02b4cd5877211d2669c02d00ad32160178c8499a31a342fa460f8bfe183c11a45d98d3a1762626c58b0b8a31343434cbd8b1632f43314ccf98d61292352c6a50b893336019807a99971a742ff46118c2217d22eec13905fd175e2ee869b0bad014e01680528bc31784041462d8bf219643164cc986060fec19b4cc7805a316a662c06d04661764307c69d0c1d184634685e08b9f173c3084cb580c2044c65a4cc38d3617c2028c04500a1015601a80548bcf1a742f34cc18d3a177a65fc0b501c532f6356868698cb019c6324cbb8b9e17e2338c6a30ce132e62fc80830b9e178a65bc14b030132d6018807a996701241128cb1829a063a02bc04500ad32be0248225029a0642340c5630ba7174c34045b9876a121a0acc5a3088616e20abc15702b2165a2eac5d50d31207e153881e995b168c2e54cab8b4e138c2d94ca98b6616642e886908d3f1a7c2e24ca78d4211f2652c131194711fc350c65b0ba3174435085c48b6b16842da4ca1826211fa64fcc69004532762d085b88d131a242c5463d8d2a18f22f2c5d50bc9326e2d084f90b6d326631c864d8d5a19322dac4f90b69191609c848a8c271ab432242518d2a184a11fc251047e025a64bc01d003e127a64ac15d04460782649c5af084a037c1fe4c918b1a3142647c21f03c1197634986950cb932362ce841d07a20f8a645c00b003e0cb20a8c151029e0b2a644c2c7059601940a7822103c1321e22e813e990b01140e080569907117c09f4c8184ee02e40684c7f80ce0ebc186838884f3169413c4c7d98fa2bec1a98ae898fb31dc57f835715cd31ee34d860c98f3022c09f4c7786d20d445764c75868231ce25d859698e3098413c4c6f811e024c0114c6d8b3612ac635c5c50cce1a543524c6982a2054c2cb4c6780960ebc19f4c6587620e22631c0ad027931862b78577043a0ee404b4c5f88be0e7262ec5910825316e0568c59808a014a62bc0b501a5315622f83a098a714cc2e545bb8b4216ea0dec5b90a11015602280af037a0152628c4670b9511562df837908aa313e2e2864d189b1ab434f4c4b8d2219963518664989316fc623c1f30b8a182434186a6988b14cc621c45f0b9531062df837908b5030e0618100987f0b4416b88328ec31d841678740987b0f641ed8022987708c42b24c3982aa087c0cb4c378b7e11b41ea8454986b108c1e18c2e986708c40f945b38b3216ca618c3c5079226b2617c33506e1) (ReplayFast.packedGroup 6 0xef62318cac865b086c17b80a085b704cc09082db152a0cb454f43ad88ca172a196c11b0422052c020805d15e203cc0758af3150a02d466f8af5074a1d842ef41d5842207520f4c21b04ad048600081330422052c6638a95065a04840a3c21b01410486108814b15aa07a4090827d056a051a196c2f715aa040e30e810286170c441878596826704cc16dcce7000107560a581d483d3052c56a81d584fa2eea0e9c3b70681074612f827883070fcc2e54181843a15ac12a414785b60752082c1ff0b95040e1748bc304f632c467840a388c6172a050c2e7013b099c165409b81a6036405c8278804f125429240038a82025a000c00117662de45e98a6f0082084402d8003159633cc07880f501da2e245fd8b47046a32c405a8b1d04f6337c072809b16fa2ff42058cbb0246040c5fa4003976602740138cd90005009e5d98bd30296016c1088cd9163a331c5c4811b01e603ac0828bfb168e009c05a8cdf175e03945fe8c8508162ffc5fa84b1075a060a04ec199033a015c5d74003963a027c5fc400180060004020820d013a29b45bb805b033e028c56080a101ea03b45f38b45196202d413d828701ca337c2058be917be048c1d68c7b197606040a3834f175a2f6401a83f1033703ec19840a3833e2ddc02d820d0082331c5c380a3023603cc0758be7168a02d407280e319be102c13d8be917be0eb463d8611197612c40c08beb028e32145d6417b850e165a04ec001041a01740a5817b03d202740e8860119a2067c1de829f16f905ee000819b1626067c0e9817b01e2336454a41d394c608d20cdc05d00020834020819b0146046c185819f01e603ac5928b0f016a038c0728cdf04f6102c5938b7d03a62c82185c19b00023364078811b014601741068041033e03cc0758af3150a02d407180e519be09ec2058af516fa074c572402783da009a000cb7500022ec2177c305065905ee0bd8b72850731a40bb42158b42172a105c2290aa5069e062816b0045066e000819f02f7066c0bd80010142052c1058215050607a40e881a719c2176c1e286888507010402e80f501da2c945878cb1016a09ec66f8b7d164e0096668802484271034310419b82f60284000820b0336083e02e804101ea03b45cf8b31016a038c0728cdf04f6102c5d08b7d1736048c0e9ccbb0205066e0bd80a10002052c02e80a903a505ee000814b04160174109817b162a07a404e820e82f705ec04e8cc714e905ee0a5820b00ba05ec0cd8a7482f702b4017817a842b052c105805d1646066e0f4820e82f7052c105817b03360852109c21319b22a7a10ac1d1053e0854300421399ca297411a420f83a20ef43008cd1053e06020f8c6270b8905ee02e817b077a07a458b41d3996a044c0f183bd05d204f20d3c20b0c1e07420a2c22905cd040e1d68c7a800300040a281028343192c2c54145835e069c5e68c85175100060a28b85000203c455a4149860a0cc2000c145170a028c66c8b19020a0bcc0f4820b00ba1ab400083bc80db14b41024027804e05240368cdb03a105ee02e81e502920ef20a2ccc702672ad407a80ed17962cfc05a828301c9040e0d68ab481f70c2c184859680df08042e5402582460e942f0400380de09ec0e9800317da2de45e982130242052c07d81d4800706840e9806f04f600942e68bd516362e1c5bb8105013a048402d8103020a0bbc10680030c45040e0cf82ef041a01040c085f71976330c2f78c7b0c1a04cc1e0820e804b074c0cf806f03a617345bb81a1163602745ea812100b60834020827b03e233d40128cbb198631ec3068237077e2f92012cbd516362b0467a8025013a083413d8181028a051c5d681030d5a078c01a828b04ee05ea081c1030c0508ce31b86a683e302b40f88bad005f00bc62c41f1813a0834013814703e206042f98cc30bb21834036823302060ba463145cd83a601bc13d814b041a07543008cd1033e060210accd116f906860e98cd903422fb410a8b78834333640d08ac10bf229b411ac031046906860e98cd900de17340d08ad501e22e420d0c14b041a09ec5e481a1153e2a541778bc30c3b0754665861c9793052c106827b17772df42f9876199960752301c6090515173613d8cf3029608345be85f3199633a40e843c187822f920e9c06f04f62dd45dd8bb11766084c3b08b1903d2074c30185cd05d62f0a3b0cbbb176201bc13d8cd9156a1d840788b848ec32dd409081130152084c09e8ccd05d20b6e30185cd05b50ef610583bc8d5b016466245d780b2175a0c1c0410305184602086108c43012c63a420f841e18821d4c3a919911aae26b8c7c8d53119c641469588ca321a344c05919711a1e1b58c768a2716f428945118b7a1442287c5bd0a1d11662df8458894f166c25344a98b3612a20c0c0410301074602e81d081fb016c07e406d80b201b21bdc05f06f50cde0218336830b01040c24683878e0e4a13ac59f04e90fa62ce83e887cf16741f343e58b3a0f920eac05d03a9116e2df845a88af16fc22b43e38b3a0f8a0e9c05d03a519e661f87608ccf0b3c61944ab8b3612aa251c59b094512962cd84a48cc31a5434446498d2a19222fdc6950bf518a634a86668c4f18a431346178c52185a305c6290c1517b631485ec8cbf198432f46558cc21952325c6610c95190633086408c6f198431b46318cc2)) (q (ReplayFast.packedGroup 6 0x55c10c819097c710842128b9b8856276a5ccc2cd04ba313259dc04716760d3c1aa8b5495fb0d2457e4b9587a60f8a5b4c65b090117ce34883d30be51a86350848096a32d441b0836718412d46606836d1821084610b821117c52a8654d8aa106922a7259dc047008a2a0454ac349150d1c1e1a9870695170d5c1b18ad68e3b1c74607836f18211c761b2836718451c6e1a7835b06b2306a38bc35906aa0d6c613471595da0d2c57047018a62172a1c7caf1071e29da378ca950de20c7c380470b972a0d545cc47098e120dac1b68c228e13307c1b78c208d1f19dc3474707869a2b6a382c59108291bfe2d28c508dc7059c25546c18e121b8a35fc5af07a22e6c1f146bd891e128a0bfc011000e05fc5f580d7193a2da4049844308ee1c6c022835506920fc456f417f993a2da4025804702fe1af41aa836101da0fc45a846bd993a05fc5b4804b0092011435e8ab307e22fea35ecc9d02fe110c2db8b690d7e0f0c1e486bd0d821ba436e84ff0a5e118c2f48bec8d83037c36046bd8e1613fc27c86bc8d8332742218093008e011423b8a8a8d7f012c02380450dc61c1c06f82a315061afc19a84fd0e2d05fe2db8047008a00540038b3b17fe0cc40bf86e30dfe301c38a417f802a001c5b4833102fe011c02283c90e0a13fc35a86b9180e1b02382c047008a1c14374871d180f0c841408a8082ff16840bf84f905461c261e486e882ff066400a80070662140c384817f0546021c023804507860c8436e8a810a5e03ac628813f15351c2638486b897ff2da41b08015000e0cc4076804b008e2ff61aa8b5096772da4024804717fa0d840768b5f16752ff6024804500962acc5af8bfb86922ac25afc015000e0cc238dc04b008e011457580ed16bd05fe372817f0e352fe6025804707ae1052384c70302fe1b7a35ec6bd0dc205fc38443f98096011c0228b0315160fe45754bf581de29ea5b4cb69012611d25b4c045008e2da40768afc97db2fb414c82a30d652fb635a82af0da12fae024804704be0a3a5f4c6df06421b92599c047008a2ccc54380eb15412cce07880ed16652f9e637834097cb130c19b445382ae063a07ec45301f9049601f812518f52f7e1ee8bd9862a165a5eac0b9001a098c0684bd3856a0aac3c64bcd8b4a314a5e5c5a70b652f261eb859697870c845ddc49109452ede230848897670c7c27684a2976310b42748baf864217d2341c5c9023200c403f423384661a0a5d6c5390926143a5d4c0f101ea1202013c06700ca009a5d0c5030b6d2e7e314867e973718e430983fc972311b459b4b8982c612aa588c59d16392c365c48b1107162c325c4c38d071e2d5259bc0df166e03c45454b8784aa0bfa5c2c5f9083511162228c9c97070c942514b81864a162e2c58b7f8c820f8a5bdc379186d2de629285270a52154a30ac6690c292d16030806504922d125b9c06100c62dca32cc65918f52dde033806107392dd624884a496e7118409c811896c710c45b0c3d307c92d5e1e8842107c92d3625c8596968b14c410246818d021a2a59fc68b0cd2128a598c6750a212ca602a82fe964f19041f24b23802e038a590c5d507c92c762e686a4963717e41f14b198b3216cc3488b178cca17442c084a4962b087c0aa819095eb06d467547b3843205340da819082bb1f1c18f87b282b7056c0ae85968757165c0ae82ca866f05340dc819086070eac18184b3066d2b961db834495ab007c5368c3d01a52b4e56a8ad303462eda56ac1af033e06b455d4ac187ba0c442cb4a9f892212a254ac31d06421bda257cb6116c612bc59e4a8586d60d845ab4a6f8072008a536c4970b2d298e05e80e694bb101c306c3b5068909661d7860c84a7096404482528ec30bf408a85ca8d5b0b7c13382c48d13123c252441b87a2106c1f246738cda198a325c45d0b95036622e83f481ab036400580d48c4702dc080461d8c9e196c650461184420b9a307c5290b95183618683408c0f18a4339433382be09e2195c32b001e0cca301c23107921806274868b0ba615922fcc6410d4d17de13082ca8beb18ec33284a30b0a0f8a2f9c63b07c517be34586750a2517b633786068bd316942e545e183b20b2a2efc13905f9176e32d847c8bb319442e6c63d07c9146612682fe898b17b42e244b182de0742207c5190b950f060988480826f04dc04b432d885616ca16ec24905fd0b6e0ec8522841f0764162420b84c20b120eac2490ae5052e0a781e0828f144c2d986930ce504ce12082fa824f124428941218a5a172a081c3d308b5029603080a9012d01761c28389060e3152026c533073d00960458089041612542a84001800200946738ac101ea03b45f38b45016a17a40724025804a013409080250002339c54f80a515e1009616d8025081e009416d805d026502c624e85f480bb08440d180f1041d01062628596804b0b6c0998001004a2dfc0818041028e2dea020c10301620844020805d0286068c07a827d16fa2e0465d848317060e940938c7a82070844020805d05ee2dec0d180f501da09f45c08b2916fa02d465d8cdf01ca2e0c16e83a518f50096000813305b60cb405881030422010402e81430296301c0d180f501da30245a68483004a32c20a5c1a303a9040e108814b008201740818c07034603d40768c09169a02d46588cdf004b09ec605802516f9) (q (ReplayFast.packedGroup 6 0x4646ecc03101ad375e464888b1b52324a6eac22708a5374e6df888c9a6b16f469a4dd185b2073c1054dcf9afa30da6e6c94d056a1efa6e5c3dd0b2d1a0611886809b93098464486049b8f263c16788749b8b25cc167886492c32584167885287270e4c45f4dc38b3a25421c9c42d07253706328863d1729247e48f82970f9d1f0e48982970f851a1632f86849b130f542368c9292a30f0c35046119b1225421cac2cb0c220b1a0f6c1ed072919ee336867a87270f4c1c9837911d136fe1e98379085a0e4e18e83c307c60e4c31a863e9b7b0f4c22b4a11935a276c5088c41145d36ee1e98c409b0f16f46c34db9808e01241474db789e632a26b6cd6d113a0b3c40b4db5919e204c69f4db1887a27724edca1107a6276a6cec3d116352f8e6ce82c497372e6c216843d17c627225cdcb9b086636c25cdcb9b138536ce0318019044136c620e89fc9b5f16ac2d389368bb71a6c23685da9b5b0a9c4414dab900e0b3c4464da991aa11b44644da7913e0b3c40c481390260b3c44c4da58f0a0b3c3b94da3902a0b3c44d42c9858e0b240328d9c9b43018c03282c89b3f03fc1104d9d84da09bc0114d9b85320abc3c84d998b5616a447a4d97828604626cac2ab05660a644804d918b7e16f45104d73859a35ca324c6491b21364e14c89408c9316fc34f864d0d4a19242368c3707aa1a6c1bc80f91a16324c4874d918b7e1a7c326846d186e328c1bc81311299363e16682d3106d1a8621d86a09b1b0f5c22183f49b170edc19f4d89852a244a6c3c5bf1445361627e85ba9b07290c19289b89b03059c1698c6c9a7f16fc69f4d1f84ce347a6bfc2df05f935f63248650947f13cc2768a3e9af703e46854d798b5624f26aacd5512dd07860f086ac9aef0b3416988309aeb14bc10a4d7385a620aa6afc2d302ce357a6b8c2510b0f161c13a4d6f85a621ea68fcd1f058935b616682d3106935ae24c85969ad300c403dc0ab00f533a61598ce89ac316446b04d67816e0b2a194c4630651225640782cf11290ca603b83290741088616582c70442078238ec71d113d359662585b28ef7059c3bd4d6384ce31da6b0c18b09a90d5e1b4836306ae30326afc6a51abb094413a4d5b8b3e278c69988509ab3168413385969903320445f4d5787aa210a0eac53103a9355614a89269aa70f446a8c3211a9f2f0c5bfcb7f0cd527e61e983d113f1353626684d509f6063a6a5c29b126935261908b1a9a8f0c9458d4d45885a0c841f14d438572227a6a0c0f9039e0b2a69fc3d3163517d619285f498cf0b7c0c48c669a7b0b4c0b38ca199421a9269dc29b104534ce1698d329a730b4c0b384ed1a0134de1698d309a6b0b3c3534cb7996e23a2699c1671a0134c62de8636824f073c0934d099a1219aa3c1c1650f0534be14d881a93af10e44eb4d2d85be34ae12682fa8d4304c43504b1b8b3a2c6a693c59d1a4e1a9a694c6ad05be347a2f6c491153e129418c84d7074215bc2bb80690a6e08ac28785ed03ed162613a8589193a16dc20c84d707ca33842524d278c822d5a692c24d0ae5348e11f82fe9a43093c11e80969a3f187c6334d1d8b3a346e35286291a3313b45e14959922e0a544ac4d178542225a640c29b123902063148c55094900ce01980808c6f0c942ce86a70d4a320431b8629072a07b46194bd986262f6268ac4ff0b6d344e62a8d009a230a844014d0f85ae2062686c6291865342e13382df058d246e45e891b12b9185630a82749a1319041f44d07862a127a682c94b052a2432681c29b11e121fe44682a110fd17e62fc83e8825f04bc4eb491b852a246a4f9c3d307a227ca680c5bd0922333a3f5c4f709c61faa67fc2a7111524e615389388cbb19742d9464f879212022edc64f0bb523de14d88f699fb0aac4ca4cfb853224aa67cc241041133de1ee802299eb19bc33d4cf38542220a678c01f001e035a674c2b9112d339614d892699c3190433544df89be2f2a66ec4f30b65336e14d88fe97bf0ecc2a844c597be0e22084c4c50211336632083e699a3123c26c8b3e999b04fc17f4ccb864212aa355c3df0b2d1a1e355868699330f4c0818c9907c533261d9857283e30b340f882f4998b0cd425a4cc18642323265fc33f09a932ee20c8c9c98fb0ab463e4cb9931a0a5449d4cb7931e0ab452a4cb58ea20b4444f45ef8b7a17ba656c12f0d41181e30384a4994318a41908a9e992b0b541668764991f1a442d94c8789d22f0a642c24905f5320e14d8916990316f424885ee98fb0a6c47e4c7b8b56222a38ec2a111151c6e2de88e8834f05cc0d342198a5a0862383c35b0e0d048e38d871c81fb048c07e4bd385722f4a63bc5a317910ea602183a898eb136434441bb897a06ea5f0c44317f11a3628d868c97b72f845ed834f158531c609c8bb698cf099c1454c63888e327262dc4fd0b6d315626b85b6989b0c7c2514c45829a064a61fc595051d30e613082c68d4706d43514c33864a2a7a605c5ad0b52293a604c4e909c213cc51d4c0786aa2d42355c7090d551c5e16581f919111a1e3848aff0d0e2c12384c7170e112ffe27a84f30fe1175e39a873b064a1cda0a7c14f02ed027e04f83a70bad2fee24c8022826f04dc23880e48c3f055430f4bed8a56126c1bf85208b1b1184380454f829a065a2a6c54d012a153a10cc1d9040506ee2c685910376) (ReplayFast.packedGroup 6 0x106e2368da905a621621c9c473013a34a41308dc904f203e4531815f019a042c17f8055072628245c8893c87270e4c236869b0ca218f420d8b3712390e4e4e5839316c5115622a864e9023119c6ba46e3919e0b4c42f464f90ca0b4c46a460186ee0e6222ac261019a09e40af89fb14462754218cb57072718fc3348c5516e909d647482d310e908b647682d310f107ce40c88e509b214e40f38cf50a2102766c38275013a07cc4c1822d136623842cf8950845b07cc4c1822d019a193a116cd87134608b4466859f07862852116c0cd1b8627320f9ce1112da07cc1678811107a21ac0668dbf109107ce44b80cd12fa255204ec4550b36361c13a809d086207cc11688390d1619a4300839311d221d4529831f1a2a1b8c27887fa872709d404e843108aa07cc2cd822d1072361c34586690c020e4c4528dbf10a10e4e22a8275013a10c40f9859b045a20e46c3868b0cd2180445289450725180645789b91082059c54f88a506422672116c275013a10c422a81f3131e227c6c788a51ba6257a0f9c85d0c02166c6c388390d3e19340f9887516f621620f9c59b1b0e1a2c334869f0c9a1714305896f11d2294c50481670d360a5407c893d04ce345416587fb039e08b40f9496f86f230dc464894582ce189a41cc2cd1b4d1806300885c8f6b315469946018b36361c3004455886202742cd82751b0e11543da8839101a0b344a848399b0e09d404e843108aa20e43da48a58b3611942218d8d0b760c644a248398b36361c6f847b5934a20e445289a70b3634cc2788d150f6911562cd8454928b135c6354627863e2a7a22ac893128a25bc41482d30d1619a46fe4431813a09d46c3843108aa189c06682611be6329231bc3790c6d189e4de8d151b9918064d0884108da1802312c669066630ca22ac431013a115230ec1b90b6d1806167861c88ab289415a8d150fbd10c613a8430846700d4675409d84ea361c3128d370c4e02742cd8d8708aa210443a881906f2363c1198319064a374442844558b36361c11882cf08aa18044dc44558b360b3c627859b1b0e22bc1bc82331a620c646e888be813b166c04e884110ea216422a8818813b166c11882cf0b8a1a7c305864d1c12382c4748a0902ce1a6c624829501f2073c04e893c9c17166c167869f0c9a0de461b82ab1191382645789a102ce1a6c333829501f2073c04e890e8c030f1c30046278c4a189c4324d3790ba166c6c3894d106e25cc4c7889f06f2363c1198d370632257c6e8c4651b1921762cd894d12d225cc4c7889f08ab0f542368d8f08a9189613a8431019a09842cd8d8710ba18944208ca590ea0bd4428485d8c4a2192218c261019a25344b9898f12be0bd6218812684eb119c6ba8275148e09d417a865793060aac47042f584ea361c066898305ea193e4f18a430b3a21bc69a86038c822d8a17ac85d139a0b3c098859d05e909d62338d7504ea180c2cd8d87144a21e44c98a53059e34d434586410cd2193c4768167153e0c646c6832113dd193e0668b6313dd181e16785db8b3607be2ed868a83cf12442b181e703de181c28841f786ee08c4167859b0b8a182c0fb80690d1619a454f83190731189e65288d48c07189c2cd8d870c9e180c40c8d8f1c15180e313859b1b0e0b3c301464f8c4e361c32b80cd10a22ec40668851086204c432d864e8caf166c312c2cf0ba21714312860b1ba1194e15588d485eb17442e286250c160bd2313c973131e20dc2cd8627189e227a313c0cd12be2d8c31f85db8cd2321a13ac27501f2119c6ba8d870bb6260c523886f1406286c167869b0ca6195c32a85e30c4e1a9c2cf8dd111c132962cd8a23189f13a4699461d8262109465145db84ea166c07c8d870c3a176c6528d8f0556313a30ec85910ca20dc212869b08da18722edc59b08ce35d42ed8c4f0d16174434f85e30c4a19347078dd182620bd611882f51ba23822707ca250d362832704cdef0ccd313e4b98969189e1a6a2edc2cf12e625a44c984250792176a13ac2751c2a099c1308e0884eb3854130826704b6361c13a8ca59192109465242759b1e166c2e2861704ea059c4118295106d32962cd8da91b4e329444f4e099c1e38226cdc2ab1b353856110801d0596187c70983948a2312442884e1381ca0a3a708c2cd05a620b2707c2ab13053826704889687570eac1104c6b8b7a31ac5dd4e0d86422e52705c3c90d41285650a85bd0d41382614f88849c0f0c8469f4e0586422ec402783c91bed36f61908dbc9c0713c46a74d7d864213a41e98d4e96631a2c2488b309103223c14f888087fb35f41fe496d92da0b3c42e4e0187ce33845dd4dff85a6059c6e0c0810d4936f66e08dbc9bfb0c7c54f8167105137e61e88d4e9ba737e46e98dbf104a10b46fdc32105a634fa4bec9491b7e25f2686cd0d0d4937e644c8431064235dc69f4df78c5e0dd26fac66b0c620dd21e0c3c3078137ce2cd8df1859e25426f7c15f0c0932660b18de2824f0de41928b95193218fc07c8675024e0b2a6f6c955056a1f1a6f5c0fb065d37a61e9842d1aa1184630888b29b3b0c946ce4dab859a36aa0adc221059600740ad4de78c9a198a0adc02107c2056a6f2c59b1a01378e1928b9519c212aa4b0c5bd0b3a0c94619866b0cd2190434583e307a225826f0c2b512d9377e20c83e49bbb003400e80d69bb7)))) (q (q (ReplayFast.packedGroup 6 0xbd412d8055066621ea492c2f504c2015447743338b7a166c6af42f585ea0ccc02a8a3691b3165c434c49717f50bd615982f48b9b35ac01142f5866621a42e682f5066610cc4ee45cd8b9a0ccc434c0cd11b5173646c85bf05ea0ccc2cd89dd10d20f4c2e686a5059e25ec69482a7125d23661998a1285eb0ccc02a82f511b123de01c832f11af00840bb42f5819a0bd2199c8d711ee34a419948cb85761e3a199c33311160a9c46548f791960ccc6a148d78566232e1998055119634a44a088cd853223ba465c055066622d667e88ee8667033419948a5854e249a22cca9f06f2198c32684588527187c149489592e20b3c431486b82d605cc0114867854e245a42cc10b19110cce17a8859066634a443385990c0613b46998cfe90cf24f414d88e88c0734ec40c442f8f1e0a6c3ce43338666216417a8d29085e0a9c49e442f9a5210bc42e860502be2dd4301866a885f34a42d2842f09ce13bc42e812710ce09e4644810b0a320a9c49f48678f7e16243ff485d854e24b2199c85905ea0ccc45f829b1a522472199c9eb1a52247421e85ab10ba0ccc2cf485d89ce13bc4f787cd04f23224085851890b30bd42cc80551b0e215442c88111a3632da42dc2ad11a9216642a88591b0e1664352863d05722d8c4b948599b8e21546e283d3085e18140af84ed0d1d215615c895e9023363c6d342f580aa292402a887b10220bd402a859b1b2223bc69e8a54908f23bc4ca8295128120f619e84d485eb09842d2881100aa0bd451789db0c0a057c64480f9107a28cc2c489ad1422379c619483d80aa10c4517483b8a5e0e8217ac81100aa0bd241cc3251a1230ca17aca55144e0f4c13085a505ea26fc2c4843114ad20ae1ee8a6c902301544f8480f859e34723bdc2cf1c0d1afe34f82ad19e51a7e47b88928d37059c19084a88d1f2dd4593866a8cef0f4c2e6466f864a0fa20f5cbb10d21079e6f7859e83cb166c0f385d10d3e340433e866f0ac6079428841e783ce19f4332867116ea07ac28845ed872e0ddc2f646618b5e2e62324c5af0b15191e0b382d31a0631f431bc59b0b7a34322e1c68f0b65167e2d98c4b16e916262978c50845b16bc11643fd857223ca116c0df04590e4e0b3869a845b0ff422b410399c22a7a040cb7f1865015602a8a2b01020154518408180aa020443484910b7a166c6ff88da81030e4c081805504c20334116808110b620ec2c48846810309842cd808104f2057c68941a18b7a18da040c261034202022c4c435024d0686167843503410e4e081805508ce35d432383931a52056433b859f0c9216242e18167092216f42cd8dc08b3f235c4ec82d30b3d19264658299124916262c482d30b87170c45a43938c8e01541c9880f055620aa1c9c64700aa119c6ba839312ee0aac46b43938c8e040c02a8159072616f42cd868b0cd219240b38c871169110e22185ba8b3f059c2cf464788ce35d40818055019a08b432386608cef216c43385c3108d19862338d75146a37bc324c59b09d23402323c0810c8e216c2e188668c8f0b3c4b589770b870f4c218459f8b3616f4650443189d209461908e00820701540818d29086216f424882508b13232c169885a84a3166c509886911b6094416986a488630154130827902be03344ff843113b9040e02a81030835131600e8d9e883725ec15588da872735cc44a4251925e27fc1c988da8207033408182610b360154128841b059e09e40af8d0109ae115220dc85b1076106c423425184a2254a081c0cd00aa040c4344455889216ea081c05508ce35d44bd8dc901f2119c13085bd0b3634d432a8a3504f2057c0fb89dd0206284a20dc8550842049a128c963084206820f9c6770cc62dd20d0c96b024e251a04ec0df0d7d020642382cf12a50156040809d00aa08b469488e1053224d2040cd87013a015411681a11a5207cc0408299127902060ac84910b361a94128841b0102059c2e1441b892221944ea81670b1107ce474845511a901560d0809d1a5207cc02a8d871406286c470893507aa11b42cf85d1083511f60b2877a83e707cc2cd81a1013a34a46c3847d1022174435286470cc220e42cd84c5084a192223ecd8708f920e65048d89127911f62cd85d10d4a191c32d8661098a0f542368425192611f41e4893e898b216426289228cc3219449684c582ce09746ae439387aa09742d7866083e7166c0d0809d1a5207cc38d88c911aa0f542e886471bad07ce2cd81a1019a361c1c989fb170a27520d0c09d034208b426281f28f0713c40278df51711193e318866a898b02740d08d29107213122e1c5b702b2135c6f48850898b08b413a864f08ab05642db88bf09ae37a2116c5a104c203346e482790b6e043c064810b02220bfc17e85cb043606fc2b681770a6a0954010808b066213141cc41a1834201540f9c86f05a6238202ac09d1a5209846e4822d04f2042c23982ff00aa286c5018b911269068604e8d2908aa0e4c0f981a08837191c649422d94c6039c00e826f0441068613a84910836170c2e0822d05a6216441183d504ba16bc0d08c92845b232445783d506f2373c6eb41f388aa0e4c13a84550726027420d84671aea08b469481f30f0620e6169829910451e0e464888b07aa324c323866509d22dd20f9c78304e620640f58c5b03e51e0e34d82d302c61e3a34dc7831031) (ReplayFast.packedGroup 6 0x288204ec081144e0f4c19081f70206059c43b408191ce23ac6be88d280ef0154222807700aa118410a853504ce09841378081027214646ed80f902b6361c0f98c7107a611ac0f2408180ee015423082150a6a020413385b709fe366a040c07700aa118410a853504ce098412d871b010204e428c815b03e623a41e9849103c1020613080770e36020445488c51172204c6ce408180ee098438d826704b6124404e808107a607862cd88af1192222c1928648813b01dc133826103c2020203bc055088a0154137822d00ee099c130825d0526361c04e8d5485270984149409d87a60272149c71b118a0f4404e425d92b222e203bc05504de01dc116c13904ba0b0417e40778b1e1624133826104b601dc14982a9052a0bd411642958b361ed2149c293052a219217ac2cd1c0d0aa61e9832103ee368c69f429586421852149c4910b7a166c46088d111060f442d78cbd190d01de2c7858904ce098403b41e1892216f42cd81e10b361ed445f407780ee209c4048295103907b629c8cc480ef184444082ab00ed078617a8661101101de2de894f12b623cc1ea84e903c101c603882a900ee07b419b887314420f4c1dc83330526169447343b99b22258a19bc1ed00e20aa403b8337024e20fc190810302be059c13c88ac866f01c4154807700aa07b43888337027236cc2308c71077211c42f48d230a6911660b38636866f364419b8127107e1dec4a543378b3622544d486a50c7a19ba0f6c071055201dc02a84c5109e266c4f489d306f211840f6813918e2122c2388cdf070a0cac18f8b9701d62d4a0f6c9d306f212442de859b12ba0b3c18f868b0bde19a431a81ed153d0aa6038807705510a4e02a8139098a1184638848b19be0a4c4a342a9866e0aa44f883b980aa04e4262846118e2122c2358cdf1bb60a4c07c8dbd19f6234a149c6ad05be0a4a199c33314410cde15489f10b4a289c199c3d300aa04e42308c71091611ac20083ab01f225ba154c9f1055221cc4c6877b14410aa64f882a90a5e1bfc5138d6d1c0d040e0818b94855327c415488631afa21da154cd9105520b3c4a88a26855325c46be8990845b20a46be8832813b0c846da8d77163501de222805480e301c403b809d14aa289c09389be813b01c44f8807780aa118410a853500ee04e469485191b0e02740ad81f30552049c4208dfb115d07ce0f987c911720a5c48b41f383e61f044588297122107ce1ea8851117e24743e684f103c316bc0f9415b82b607843ed8927052e233a0f0c1e1123e23020f0c32107a20f8c6a7863f0cd22a7c23e84f10f11056e3e188b2813b01dc694805508c2085429a81e114c603e409c82ff04f215a42b686a302be31c464d846b0c1a02740ad83d303cb176422b415b93d6056c4cb831f08b1056e1ea822d123902760f2832102b627d404e892683cb270448989cf01be0cd425741e180aa04e423082151b66088434180130116348a03bc07703c207944f582a99b0621d413a88e9172a059c31f86430cd2185c2c384a883cb361c4d289f513a21b8c6ce41e180ee015423082150a6a131407281e5131e0a7c49e407780aa118410a85350666020403b81e1024e250c6d58e0683c3253c4588d1505521f0203bc3d500ee03e40f081271a2a1efc1908e02810302044e08853133e23040b38960810326ac43289d511aa0c941e8816701010cce02a8461042a14d426280e503ca056c19989cb024e2682199c07701f20f540f08127129a0a7c48741e59a3e0b942db8279051e13e419b41e190a226741998c410ca218a4313415b935627ec4ea832507a20f8c312863e80ef322411082791bb901c66d9805508c2056c0f281390c0e14bc2448479012602541d883b9076a0e5c1ce80550a5e15cc126846102721224648807700e231841988505004207846a6460794aa283c4f88a5707a207da0f2c1e514a917b60b3852f0b362c6c34583190cd217b20f2ca0f13e20f4443d89950b362c9c69a415b80aa13140f2815b1a52097407c860713d6282449e83d3045a11ac638460780aa07940ad84611aea181a12ec055027211846e48dda83e712442cd816704ba07ca303c60707a61f7a303c05513de13a46ad8607117d056e0f2815b13d6263c3bd887482b701542308d7503ca056c32a868e8fbf0c8462a8d4e8d1f264c3bd88788cab35f40ad41f7864213a46a7415b80aa11846ba89ef00aa1684230815b01f216fc2cd885112be272c69a83d50caa116c0fb833382be059c13c88be83cb01542308d750666361c02a81e513ea274430386e31a4d181e09c827905fa0bfc2db82e1037e09546388251811611e20f2c1e5108a214c43083d1086107964ea81e513ee0f442db84d704a107960f289fb143e0f4462d87df02c613ac347433380aa11846ba89d51b0e25cc30389f510be0f44199460790ca0b3c30389f707a235224b7c4570ca218f4706496b8cd231d24b1c9e9131a26dc1678d468cc320744138661108525461e98d4886670c841678b1a85eb0f4c6ab41e589b214e40f24055866634a417a8055054e24d24a2cd4b11c10cce02a82f50572260a02ac2f500aa292217ac9450566251419982f504ce01544a3c2991275251619982f504c223a2492cc83117118560b382d30c2a2a7a199c92506660bd4133826119fd249615983328da70ae43694333924a)) (q (ReplayFast.packedGroup 6 0x2c12324c0e10e09191e07084150bda104a322c0e1051d029e26286aa80ff029c03f42f382721462175c2eb17de0bcc5c94643908e365438e4637826a0bfa2f7c03701ad0b2601180ff059107be60581ee83c307845e985ee8c6b0aec313c2a70f21189612f8a6c8c3f0d0430bc475082d185629f85228c23018c03282ca8c0f02146cb460385460abc444441188ea1042300c2b3119517ce11281908bdf0acc15d87848bdb0ed41a0445984be165a1cec4590739176e5668bf1069e2fda2ecc34d15d1074e0e985748b8713142cb45af860a15a22c5c28f018303042cb4587818a008a2b4c26304ca008a262c26909891556202859689df02240458554898b09ac01144af8aaa15d223ec3c3090104de38c871308da1c3a086c10d026d116e1ef826b0b2d0ee61dc84331b6111664a6831d12bd109e2ca828a87ab109c1ea88b4884f2654159889e87ab0ab46a143b993e210b451b43ab9b5e16ca1cec9951312257c4b985f319550df61e28c2e85d70bac1768b8c85b30aac3c7427584ea0a7c15a879a84eb240415187ae84df0ae448141af95a606c40d781a51559096e230821483e702e405d859683e309ac145404d88ce013208cc0b7023107961e181e483df169c50341e5863a10b460a41db85c2025a0adc85904f104de137895c821b10dc12d405d80aa118403884190c8a01c420c805508c2056c1338db3098a0794297848b090e017408682cb0442187c0ed8013026e0a3a0f2c071087e0154038841903ca168c0ad826708c209d4038837d0852283a0f2c07103de079442684370832327443941e580e210fc038841903de079464e8a5083cb0154038841902b6361c0f781f303ca0e74133859b08c208c41be88e702ce1a2c2f18667039e0b1416c81f10252122a1cec419193a26320f7c07103de10dc42a41ef82b601c420c8d870b3607cc1ce83ab197635b40f7887687573274427439d873a01c40ad81f30922361c2cd8cbb1ada1a2c33483ab0d3623aa1d5cd870bb50e760388419193a27c21beccbb00e10cde21a833683e7106402a826708c209e40f98c88866710d419942c193da1084505426f8842259a02ec39d00ba0df4632415b82b610fc038426d8866109c421425b884e253a0adc2c1108e0154230807108320eac222815b04b601520adc59504da09bc06583f5064e31bc0ad425b845a096a1d5c055088a01c421a842913950b06038841905810cde21489c6866710a44e442c180aa118424582610459056e23c84868103213c210885680e301540ad81391afe01c40408297856633fa038c15b00e20b0414b42f596aa2ff454042c180aa04e46bf80550582111c6c9429782b60b0402a807101020a5a160c055055311843224297888e23ba071c0e308290a4e2d5893e82b70a4c0ad80811a850a56159871c85270acc0adc08102b622d213ac3d703e60eaa12ec4610b95096e230848a845b042c1ca415b82b632720f9c10b091507966bb881283c333f45e9889c83430224173415b80aa01c422380811169049e1828342805f072c01781c681030334038407789ba2932038c0771a52049c0408071124a07cc19082751a7d049e03b81270102015409c80710b4a34a428c858902b60684153882112161e5c2778c988343249c15287da82b734a402a81390a32245c15287c8824f01dc694808100e235e443388a507a60f9432086990b66139c49c408180e2020412d858f04c2099c093815b0c0616240f281e105a60a6c0d0890e83c30f4c24885bd0b36222c0f088ae83cb36b41698167053618dc483415b84c2099c64041278102099c13080711902180c2cd81271a72056a040c07700e202046948c81052a049a0adc3d303ee23b2093c92d05362352040c07700e234a4040815b0b4a162442e8127054e243a081c3d10f9d020603b805508c217a4038853502b634a402a8461054e24b41e981f70102194413c815f1912040c07c810f0632180422d415b9a520a9c48e407780e201dc130826703ca08b424885bd00ee099c130858f04b601c40ad858904ba0ab42de849104ba166c43f83250526203440183d30b56162a149c2cf03421afa12ec25d0c8e34ba12ec59b112621f444683d303c316ac5c0415b845a01dc133826100e20784156815b1a210786116807704ce098412d807103c2166c34f83d304ba34cc2738cda84bb12442de859b113621f427385ab0b8501de03880770572263a03bc07700e208b4149825d052e204470342978b6233b2149c293045a1dec149807100ee08b412e885a852701c4116829310520a561e9832109da353a149c07100ee08b412e8973024e0a4c159888c85270f4c02a84610b7a20442f6889e84bb0ae42d2858912e6049c4a6422d92be0ae403841e583ca0a84156888683e7339446741e598fa22620f0cd2f1009056e2de880e80ef01c403b8854813b21ac13c4077857201da040c677125101de4c9898f1afa25ca038c05500e2096c2c7826104ce01dc0408589013a04e40ad88ef03c224ec14b85190ff1078609c81e10642040c0b3887a83c324ac14b85190fb9056e42789e9133622f418f8614813b163c2c4826704c235b448d809d197207840ad887a83c3218c22c89a8813b35b404e415b82ce040c1928d04810301c403b8080813b22b447388170342234a040c26113e2020404e88731bf6) (q (ReplayFast.packedGroup 6 0xa744c042a5854a0a843d34313862618921d9cb0d10c62c3c1c88b6485b7178438b411d8a4a0ecc16d411b82362a4408e8a7880db0764036450f8716143a460cc1d17ba143460948bd8726058e3c7816302ca206245cc28910f922d643a89ae8dff0acc40c455b9852156c600441d864a34245c14371883a323437f8370898b13742478c4c893b1314011849d18ed18a627686288d57002435541b1879206c20b8c4ed0f4d05a60b48171004522ce1eb80d8885b0c7421685f8915322a45c5855b174522a62af8559171d20765338a6b0ab229923c5c78b0f5a0abc44d478b856a0aac3c540a38b46028a31bc1a50c6d02f613580bc86030d4c40e420387160c020f7c2490405044e2d881ee8063044c01848438216188a3e4c3d70f910e6600d83988b1709ac2c54185842e06120adc26102b50e4e138839288b3169422c4333887e0cca3f5c2691ad51ed627687ea8a3b00d464f4223844614740a543598f6a210c1ac835106962b6a3dac7b511520d941ae8ae6915330341b58ad68f6b1ed460746298b321a9465486290afa2eca452c6650b322ecc2c085d0913b193c61a4637901e015226dc24b0c6d03762d384db1951036e44a8cc0800b037406d800491330b44352489599c2128a446c2d70d4912d624784dd09691ed63da8c1e8bfb21f42fe82c49113293c52b853914a9221e21d84350852270a441c46307e921ce1f888729103105405a80e28377099c16f81bb1a15055e146828f044a055a43fc1c510fb08940cb4879888e16ea0d2c52b18a106760d2819c90eb0c8418f89988847108c2368ca68b5f012c2d745f98b3a17e21c6cadb071a2b62431cb0d16a50576431815d0f7121ce01b8cf106610076185833e801b003400e80d282bb0c740ae4867819203144344865806e066a431c32102b9213635285810945173605d8cf6835314b410a407d84be18942e64031815200c403e41a5834a06a203bcc0900ee13b42718a3880ef302403b8a44833b06a40d1819d155101de604807688df21342768d64884b0074005817687ff109406e846f07fd081e29681d9040d218618a838690bf14bc62140bd85be342c05e828c8a8714c412485768007150c001485d806a074242dc25f04f20a340ba80e1004521662bf857b1639215e12f81d105f60a2c01a8af490ab11742454853803e003c068485188da28323dac84306c22ba20ddc5a10b6e3274145828d05f606ec2aa83468213297c5308108832301240c840f58f6a03d2426c4ed09551a0e16786828a4b14b40ec8524817309e405c8031022e01f423180d2908f08a404b44c798fe0c0a1d8c54d0aa60ecc2924191829a03ea0abc15703210e8e264859686f7131c2cb430187460c041bd40c1801e316205fc0bf018102be02280af012d03ee07d8a6e83db0ec40f6484599c6105a421c84315ba0d5460a484386920d3c57d484184f220ce01a80d2905320a415982ab129520a644682b91159100e2018596832b20a40ca40f581ea2a8c0768b3481eb03d45fa48298a9e0732265c4cb15c9208623383968e2703c40768b2c83630b4465641ab8a7e1c4a0d4c1a9175606c455341a9835206ac55d451b8b26146c165472f8e5e04c4096872c8e5f1e94095872e903b0d541a48ae08e3f0d7c60f43c7878e120220fc3d1083e0f9207ec71f09da03f240bc0e50519204e2968026901f14cc628480d8b261332315c18903950d6e26b835b16a1184613386108bcf023c046806700ca2de21d4caab0a1a2af207ecc550e4902ce05983a90c56179c07e45f780ca018c2fb480581d62a72401cd6517751f3e27687ce8433076410c82070ffb02ac03e47f997622da23efc4d50a091f762478b3e886710cc4eb47db83b2077c0bb424388c61c72104c2430411114e1158510875b168c1d6428589aa114c142859688a7089422941ed86260e2208fc5a3051e162c63b80e4814f0d845f94043814e008a01fc4e103d900f601e803f00862a0a08dc11f023629ea03fc461020100ae015807e8f9f34642198d648f93117422087c3806e0fd203cc49500f11086502842113c9071e0c481c68f831f043f884e90ff91f0627a84f114891ed607580f101e62a223d7c5a30c951aae00d832e875f02bc17f421f85021aaa0c7c52d04b505560aa821f031d0d1e05e80e4828702b40a1430d875e0c341a3476f8ede25ec09687648edf04c4095876e840714c4101479789ce1dee2cd8b190afa15ec667426d8b2a104a040c26d010118962d286248e3b14ac10a471b83120a42389c495099d1c4612082188a23124433486750a2212920eec59b1661075e0ee81d700a91bfe31d862e814714bc05146e3892a0b6a369c2990dc104de09b817e87f304dc1fc447787922cca1fcc3f902fe113a1fcc13702fe1b4c09b809308ee1c6402383f9084a03b45b746d38daa0acc38646bf85661b4a355c27f17711a7e1a78c168d370bdc0e5468f8092011c2c9828e8c5b2c842d945118a22057c0e782028ae314c4124857085b714b416d4615992a32d203cc5290c29013603c804c873702d4072439980422b52181c39b0b920e620c2c4b3060618b40c246838b36174233bc59b162d091e1238239012d19be01b8c8b01a50cb62d4832c8cc305bc13c4655857223f2328c16f0c09181e03180610c0d0e7e0308067073d17660918add0bb2) (ReplayFast.packedGroup 6 0x1276002849c88fb001428e4169800a05a223bc0051a41114e002885a882b00142e643f9800a21a21fbc00511b10fb6002886680fb001403e4003800a000a07dc00501f50f360028846877f00142e14399800a2f8a123c005048d0b2600282c883b700140ed438d800a15a21c4c00510d50c8e0028398814b001405241a7800a069a11fc005047d025e002809680470014011427d800a30f211ac4610b1a183c038422b868e0a3210fcc53034a01720bfc449193905e62d2860e81af139c19280d7017d04de299821481ef169412f801c81af15f42bf8b7f094502fe2fa8c8e8163169442f409d9bbe3272049c5d308a6158a048c16f0482073466382fe810f045417f404b8b2e012600280b0808f001404e404589021a1461d4015800a03242c34013953603ac1cd8a80802302fc0724007871a29c2002c0050c0a035a002c00501ee001c222870e800f035c10f827d000a012c023871902fe11ac11584d7010e2d7c09b8417079e182402280070de2004c1f280eb0021004e00286df0e060a8c62d86b8802309f40af863f0c7619a432d84ab08fa1bda003c6bf01ae00440438007000a08ac5af80d30b42024c00a801308ce203c38e8177071206fc181823505fd011600880d7010e001c00280d30b4218dc06b808716be05e430486f1095a024c048804b009201142a980ed15c62ac42598ad682f3004406b8087000e1afc00280d3002634540bb88fd02f108ae2db800481af03dc10f822b000a2f8406b422b8da61b5210fc68f000903de0028c9d01ee0014223822b010f0334043813f043d08ae07b800507f208aa07bc0f707ee04da07bcb5f01ee1afc00880070272034a06bc0070022035a18dc34f177d04de09b8004807f124c01f427d99760012115cc9d0009058654680f1167100161f686bf02c21c8c0028049008e0acc153821f05ee0a4406686d0843f011c02280f507e203da0b0c04b008a244c00287230d7e04e4008800701ae2fac5af88cb054e2fa207bc8cb00960114599860906920d84402400587da1afc359824d008e01140088007000a03dc390816101a603d422084770e3103de35986bf01ee00145f583ed049a011c0228011000e034c0b080f508820a9c3604161800a004400380d307ae021c0258047108a04fa07bc00700220342002c007002203445f58004807703b40758aa4800b087c2d48011000e034c35986bf07da0904126822b008e011415386b10d9e1b84374842b007603d41f7800505ae011c02280f701e229646db40058d661afc02282a70dc210ac1f682410d9e0b5c2cc804b01da03ac54e8a5b07f6328c38c80050bd100ee10f82a70dc210ac1f686bf0d66093437485a90022001c0698087045604a409f845d0bd203dc002c2a70dc210ac1f686bf0d66093437482410d9e1abc2d4822b007613cc66e86910d2e19942e985650ac60f141e683bf0dba1b2c37388d30dca105429d831b0646058400240f799ba09f434c85e501ed09f6025804709e6337434b85d30aca0d5430483f116b9087e008800701a61afc1f6804b0092011c38686eb01be10a435a82f70d8e087c13e8b4111ce2cf210fc6c7008e087c4738b4e8d8f0124023804511a229f235ac0df008e011407a83f10c111ace36b86c70d660a9c5f586b48c5b15ec2c1862c8d671b5c35986c68d9714ac237c45f0bd10fb636b86cb122e1b641f6844117f10fb61f686bf0db217740038011122e0344386846f07e2182406f8beb0dd518260258047008a2cec17a88eb16b511be3868917008a11bc025804717d61bac06f8b5d15120d545b3446f883210a45fc870c87db10fc48b86d908ba1afc02480450022001c48d815f07da31c424380d10c1211042f481cb09ae36e420ac2a70b521b94237859f063e1b9c29586dc87db1b6448d815f122e1afc0258047008a004400385dd01a20bfc241835906320fb45f584150b520a9c23786e49237012402281c48d670acc35946d98e46245c48d82b30db1246e35f808712351b063608b329237033466649178d7e004400389170bba034a48bc04b008a244e5af890788a20d62468c27d11a11b5e15d8907055e2fac36b49078546241a0bcc007002605e43fa8176921714bc2f44179800e004c0bc490785761baa480c34f173923f608a82dc91cf0d3c1f888e691d70d8454148e78096011c02282f481b70c8424780da8ddb16fc35246bf8d7e2fac37646ef81da2d7235fc8e70dde1afc36b46ef85561bba473c68f0dd9087e0258049008e087a376c6ed053e1bba1fcc44717c20fe2469c6e517761b9a10fc21f169523460248047008a2abc1408a7e8d1f01240238c3f0d1e3562467ca7b069e2cba465c047008a23163898a81102b03ac54d47f58a6217a2253c48f1a12129a2b0c5390ac11d0624784d909451a7e3a082d5102916a62d485ab0dc1139634f84e509e228ea34fc7f109ba1fd2180c30115fe1a7c610480d8b2616542688dd51019218e26b85430e090c06603830115d9143e29c850f0ac1157e00f8011034e07422acc5590abe30123e0ca3f148213a4528471f815a0bfa382c7c109da2ffc27b87ee869b0d3438f41b79836308c1a48c2680bf06dc02b405980b2017c5894625882a1c142ca8042856f166c2ce89e08087372c02142a596862d242868b46853b0a744998795056e23e214ec2a50fe2))))) (q (q (q (ReplayFast.packedGroup 6 0xe462158ca887170e2c1c88b24852b1a4434986650af1099631182ca812710fc15c82a701260aec3c8424588a2038a0f3c45104c9059616a81650e59024e1538655054e024c2b085bd052a02fc0f34093854e091414a80bf015a0ae447c88fb11fe12442d384df0a72200c3488697012619c42e985330a1e23c20f3c2b911f2079c06e88fa848b0a9c14a82b9017e02b447d88f9048a2f2a2b0c2a7052a0ae406688f3017e23ec2d387cf11f114461e48560848b02b434b82450a62144429b857289cb169412e421f88ce087a02dc7b509c9016602d8058856f166415b45798b362132211c5bf084510ae2bc885880fb169403e442184be21020eec5bd03b908662968218873310ac21042a19b420e6201fc5ad007d09be01b809a8413194405f85b10bee18241048055019a1a3a104c6510a7502fe137865100aa194405f82090e060a82137c43f0ca202fc2d285f704c21c0c137860502e6322407f85e4883f2124167895487fb1bc40e8426f8412194413780bf0bee098427180ad0c0a057c061859f0afe16ac6a883fc85430a8415381e78ea60b5c40d40bf887e08243878651015a02fc2eb81e700ba107c167881e8baf03340f3c651041202b413780c30e1e0a846cc81e6817f1c3c32880ad0dee02fc03885d7083f36642d986910c76107a2ebc65104121c3c37b80bf059e01c440f40bf84121c3c056826f01861b7c2eb8d99017e209c16b87588baf0b3c16887390bae37e439b470f84c2062436846f7819a194410486df01860824328826f015a1bdc6cc870d863e200a37bc2090ca20a8616782d105421cca36fc6df0eae0b5c41246df859e0b4439a42c5858a1d9416b883684df09bc41882d70ebd09be16782d10e7d0826328826e80e714cc039820889e70c8418f890501be265a018c03105fd0a4e2d280cf1bd509be37b829309e609ba36ec3211209138e2d283d70f92031c1fb42938526097c0c4828f07361c0c149c4e305261b7c05686dc8e0f17dc13080c70535138e37b84e28e07097c0c4828f0b4a038441585f7008d1bde12f8189051e17dc302839b0de3097c0c4828f0b4a0384415838889c710fc271826104f2322406680c702011b7621f8ca889c7098405682a709c61b72375c5f70c111ba663b8499892e126435746e784c61aba370c41909162e6a36ecca90afe16ac13c815f0f2e2c4448a43db8b2a0f6c1ec80468ab7369416982cd0ee915662ac855a823304e423081188daf194402a441f92ca107c4aa469f854e0aec3cc420b825a12020ebc20b03ae025a2c7c58f101906560ca81ca81871b5c061875a853b0a7439682cf0e4d189e313873d059e1d72313c2d105ae20ba2a7c54f05aa0b4c393454f8e520b5c3b9453b8c0a098429d4225849a07340e5854f044a0bea0d3c1a70ad109962ca826501c515a613c80c9071909be153826e858b0b44167874482970b9c130860502960b122a2c279084a20ca271c5bd127902b627184ed015a05c4153893089ef214c35944f384c2146413c83b390863222128c251091102b605684f28537168c1d940ad853602b21adc35b0e0e2b5c1af8ae686f7286c2368a0285e70ae431340ad815a13b437540c385ae20b2056c0ad01860bcc37340c380aa02b637480fd09ae02b4373824d0a3204ec0c380970a8a15d2056c0fd09ae1b9c12685191a5631e42b483cd015a07340e5826101860dea156c69f0dc20b5c3a7429d85ae0b443ba429b89da1b740b885b1055a0a7414d42ad82e213dc47c82ad0ca2221214ec65105390a6e14d8d1689ef05c427b87948dd705c415386ea830f02240c3802e8dd70ae447c46e982e213b44a246e785760a9c0b884ed0f29095e0458256843b08740e546e583e6034a370c27105a61a7a36fc5bd14a504f609e84888dbb135c2a146d98f660bea36bc2cf05a21cea215c4370856271222dc25f1082325c22d410785ae041a36ac0550936010a34ccce1095118ae15d8698868f0084158c00f02ed0a461a3829082e305c427682b089a30acc47242b189c628f20b8c4d709e605c431585430daa0ac407e84d70b4a097c0e8885d084a08cc1fc828f099e134434280408dab18ac279817109ae150c158825f03a208cc36842b189da0ac2061cc8900aa030a2e3c5a304fa0efa158c7f3056223821bdc57506f6171c2bb4323801e0c8a369c01105191b461cd828e8d5f033c35746cf88ba164424b87c3065e0362363c267045708ac16341718c560ae40b846c18b9215ba35fc5910992105a359c7c90d6505c627b81708d670cbc45946858b221034268462b89e618ac34286b28d7311e45db462b89ae09340e3862b0d6b020c28c46b389da33a2279c4ed09e51ac6420800d01c20012279c4f3148d1abe06380228d330ae43d3468f889a0aa2342c60502e6169413380fd09ae062414780b5008e0fe418584d08c4b16f4521460984c209e40b581730ca2169420a85f507ee0fb424a80c70b1917d620a85968bcb0e242e6c3dd07ed170e09d85a984960bfa2c6c2610b0f09e40b98c890afb02dc0694569849a15d2243c45d090d152e22088b2890f1104243454988be2f32084c5490a96025a035c06b021114ee3118c888a3b092c11d809687670f5c1fb413d811604f21c7c3b301da001e003838f07160e4453a44b3960a03b45b84005800a1892021c0050085) (ReplayFast.packedGroup 6 0x113a018c17502da00a42d280f700622d1429882dd190a09f42a1864b0a620e1c63c80a5040a15cc15f8b4c806300c4100865102ea14cc197830504de3274284868684df00c41f88028840300a43288183193a14240ba816d0166134c19740b387e60c9c5bb86ae806303dc0ba816d005219442d2803103f614cc10082ff04de031c13b80b3193a0364367850907b209f400e8c6f011a154426640b38052111c28487050b4a031c1f58277073602cc2f281af06021ce4020836d8e3223041b080ed16d502ce059830084df05d40b685a5027e021424c827d02ab09dc2cb403181ee05d40b6802903060554030827d110600c20aac651193a142413b80c702ea05b42d2820500ca1abc24c827d077e0c5c0aa8041035e200421f85590d3d060e2bc802881ef00a432885a5049207fc07b864b04de07fc2d2818284df16dc2278705042b0ebc0f1c43f07b503de014824903fe19442848c9d005b0fbc10a40298b4a00a401680f7005316941b681e30a320ea401485290c0a05cc3ae87230aee13ec2b98ae506b1078e1d4836d03c609bc0e8800d039a132c280426f86da05cc391826e830b2ba45448b0716062bcc1fd8281030909be1b681e302e60eec1378358877716f41a1426f8b4a09bc1a182e184c20c2a137c5a507520bfc1b6817305f61d740148449090617dc2e182e10b4a09bc28b86e484df169404b83bb0a2a1b920f1c3a906da316c22681e304de07340e284c306b1078e1b68173005212540f143a987521812291c5ff1b16149a1d4c36d049a06fc291844d066615bc03b83a88adf0db42fb81bf036a092c01484950212133a291c36d037e16da265cc5b0e4d12161aa86ee87630ec455b8365177d0ec61b5835d1561079661889bb13da0794519436d8c0a00a4130803501a602dc3ed82ca86b70ec4291433795be2bf4575409f8dba2422014c0290c09015e60d8c1506da2b72014c029013e1ad402b409f813e16e40148337049a072c2ba84cb0d0d0cde04f8337090a16e42b785c90a8a098c0bb800f06b61a1a2b7c09f090a16e4014856f0a8a098c0bb800f1b161a1a2dcc5b70899121604f854300510d6e19f85b918f1027e1ad8029013e13ec0b984850a5e0cac069801f0abb0d0c1ac448580523494572873d01a5027e08d80290b4a05bc0ba84850a0a027c0ea4485805205d41ad84f901a6007c1a1873a86b70cdc014844d089213fc24287f50235029e0538c00866f00a428c827705ba151218dc27904c61c9a0d6c1ad15710ac601a8282835b2f041b08bce82c305840cf81a3159d058655c81ad1769014655c8bc706aa2f3a014c0290d2e0cdc0b08051056216dc22687c10aba0d6a0b0c6970e7e01460288696807700ec0b0403d863600f234bc6050d2e05bc2c6869780520cdc34b875f0b761f041d4475f8a12327434bc6050d2e1d6613085448d2f05d4224826101a602dc34b82ca8e730e3c3dd471391ae0cc22f2c6a319660bea016c2790b2600b4372455d8382020e041850d974e03ac5b844d3860a1a1a237c01f001e034a1d7cb0518360d8461343a9856212ca1c3c089027d08461408b708053181401480f781062ca2014c02905620ccc22680f70966084438242b181d2097c2eb42a5892e134c5ef831681ef181407b821182de16320f9c25f0da101460168cc7075e014207bc0290a1100761858c6f003902ce12f85a501ee0c2c63740298e72334c2db80290c0900f601e8ab680531ce42d2875f023605d4014809f89721b92014c7390ebe00a464e844905fe120c242841902ea034c00f8331016e0bec04f839b095a135c2d285e903e6152403781fb0976218405985e50eb6001c45a850c81670e3c10882a505620e1c5478a9716122bbc0598af8870f0d8407682f485632c040768b6c854b1574390875b0f7d084615280ed15262b4456580b3159100a639c875f0052046c25c817503c716943724029993a112401482fd090a17a40ff811b84ee1512014c21b013e00a412a85450116164c13182b1197d00a60fc817503fe078c04f82f703fa169413b80d30bae007c05b8331005212ec0f94029993a1124237838700521d6c0ae8712813f169465984bd03e6108201ecab106922aca014c03d0eb2046c28683a90e42001c1a480290422027c577475f8e72140a3aec449090a172a3adc1a306370c6c1b0835517790c6e18d8bc48eb329c453b834914e51d5e1a2835887530ea455a474f839621f417d473f83820d6e016809a81df2bec0778a8686030d6c180473d803e1cee19883588a1b2afc571850d15b11ce6328858c8e6b03b41a782f48e67205417a434f86c20d3c5ad472790fe0bea391c5bd06611c865808af10a1a2b0a38ccaf7158a1434585471582461c52381c4290fa901ee29a807b06051bde0678c5887b710ec21489fc808f0f6c4418327018e1b9c02345598ab230b4601855d184d1b7e04a808b18f22e1a34ec6a30d3a2f5413c45798b4a17dc13084990af118263048a348d2f1c5c0fd82ff090a17a2347c3211a122f0a32ac3c3137518264288a248bcb1f2c3f78d530fa5175e13c803518ad174e264828e8b7b007c069459f8ca214222bfc5b704be21740e8817703721b422bcc3eb0b2d15862ce868b0cd20c84251858516350dc61e283708a1f136426fc48f08390dc618e833506e10efe53683f9077d)) (q (ReplayFast.packedGroup 6 0x102c076802c81c7031c1eb80e307e20cc2106c33b035b14242c74051818e033c02c80290b4a09e40d6886302da14240ea829b0d5e31140d7815500a2309c1f8830b066107560428ccc835b09e406380cf005217dc14d8125029b0d1c1a0412591ee0cc202cc059005234540ac812504921d62092c059193600a468a82ff070e31e4052815904c20bec2d282790a8a00d407b853103aa081437282c30a35029e12f80a70a8903be12f85a508a21ac2053c5a507ae0ac204cc3f909a9016602c809908d217a4195856d06d9026602c8029049209342d283d700f30ac43024037806e16ba02cc2ff00b211442d282610c0a0fbc3fa860f0765016617d82ff027e021463c83870052169402c81d110ba097c0028c5701c20a241eb811f08fa0c442084005851e0534002841517ca0c2c1d181d280b318142d283af0ca205ac02c860f00f101662e4805907e60caa02cc2ff18f215cc09f80850052181401a83af02d61054375822509ae06e4328819904c202641c380a50aae169402c80d3003e18841ac40598c0a32c413082e9018e040423a82cb0446016405381ad0762083411b85cf01de0d941b580ed16a903be077835d15022b7c1d28124835b06a40d68281030a0eac3488755104624d448782d71149029e05383bb06ca0dac5f843bb959a0d7456340a7814e2b3a1d7c3a90a6214a429d43a98c0a00d401485a50aee15cc28284b90e0e1b921b7c0cd06db114402b43698a120ce21b3c3f10cdd095604a808b04a901fe03f848a86c712ec201435f81a6105437280b50976105a17acc7311010bbe34382ef00af0bd402b836f06c60da456d41238bb2048c5458714805b00b4546434f892a17d219cc32b00ad0cc62828300860f125463b42f580ae0bd41b2835d15fd0bd6570836b182d07b6294857682ab05541e183c90f7905563f283c50f6d036630784ae80a310fc21d87e68053014401480c9198e334c2d48c5880a300a4028815501b20334224860504ee1774233871d03da043c38b41ed805201440aa80d9019a112406486050bba119c38e8277027216942a484890b6e06fc0cd82b103da0c0a06cc029019203140aa805105ea17742308b7301b2169430282770b9607fc29a80490b6e177422381bf0bba11842e5859703fe0d1c1f042f580520144110c0cd089105560aa8051993a01420d4cb67150a2a22028c1a9006e00a40668051029f134c198405181b2142401481a90552078c0a785010e1e03a401b85f7008e05240d38309060e18140dc8050829f00a40a781a883e72c140788ba6835300a4066833300ae036401485090a0217dc0d38605037e0bfc17d813506b20ce40ed405780ae06a41af8361160906a657d8367184d053e066832a81b300a406c80cd029e242c195414f8052053c0d48155193603343068c71089106a60a780d90052033422485dd0bd215b4180415580520334226414f81b200a415485a50c1e1fd402a40d98052119423084490052036408a851881b3036401484650b4a0314064811505ba0d1c0bb83e118d103660e8802901d2045407a407984c200c63118220805b2dac1b08b58805300a401686f719a6092c38f402d8c0a00a4018802d02e605ac2fb803984fa1abc24d85a502a900b6302803100521694016860f07e600b401480310a521ebc2d2860f007206a406c853f00f2033c2b8814e83530fbc2dd4039805a00a401881a9019e00e4282814f00f100e62d280390c1d06a62d28029006200b43078c9b00720d1c1a183590b4a0fbc307403984920b7434a80a900d900b6018802903e600b41a785f7035200e41f888f70e0a10941a3814f0d96012429181e305e90d3e01481f3005a06a401c834f00610bd63848b0483530fc42dd402d83e600a40d480e900620db4382802d0bee10941a380cf029e012417a402d8b4a14b4325802d03c612ca1b6c1f30b6d0bd6291830083e7142401485030af232720d4c031005221740d4850905ea07cc1a7c02907e21694296816d0c961c1405981e3065e2c14182870885eb00a401881a90a120bd40f940d9889e036217ac25f10ba00c401485a50a5a05b4325802d01b2125440983230b8d06a62d28c9d07de0fac63481a90afd0afe2b387de830b0c0c0c242a5850201f617a834f00f907ce11981f284df01dc01d4239995e1b6210ac1fd19ad067e1c78792830b0e3c48641839542060c399407b80f6335a0c1c0eb00fb2a5454140518332169413b8b4d00a211cc0c2848501da2d9a018c0310a7501be01e819f0eb62b242ed8349158d00c630280290ca200c403e806f0a86318c282406f805201f422e80310ca21694281887900b6192c2a4806f03f607fc17d8caf035e08540c18229873612ca0c1c02907e2140c0c185ff0601085621f8702830700a41cd8503035e21e402d873906022b941b6407d806201f407bc2490a620b7409f84ef0ae501f601886510a0601f42db844e81b316ec02d821480fb16ec02d8215024e1a1a018c0290062019c2ff80f700fa092429882dd190a332409d83cd0ae501f60ba816d00ce1abc00f85a5060e09f406c8447093219442cf864b00fa07fc17d85e5099e08a415240f7806200a40c1824901ed060e014816d02ea019c357830704fa060c4418385040331e417f40f7847207fc03384990bfe19442d28bdf005a06f4266402d805a) (q (ReplayFast.packedGroup 6 0x14a40018d2480db009401b8029049a09242fb823f08e2121c3ac40478e6a060a01bc0250052111430280370a9205bc2f285090e0a011c0d78cb100da0cac039406d888201b43434047804a181401b81750b4a07e40ff864b04ee359c0694037804a00dc2fb8605005209dc01a80470b4a05dc2a281531791011e01a82ff196200a4222816b082a011c0714037806e181413b85f7004a00a422285090a8a138c07e807c806f00942fb860500f60bdc01b81bf04ee00a422285d70dd609ba03dc23b004a170c01a8029012e11c424380d3016e30e2039c15d16b203b4570406d8882152c18286b280b317dc13c859505fe0c6c6588047829a211201bc029005b110442a4025805a009401b890b1936011c12482dd0d5202a403680f6808f00a40ac8d150eb100de01680370b6e00942818047026e05bc2998cf900e602e2023c02d0b6e00dc28185f7005216dc0ac85a504c218142c685d7001a05cc0df84150dca0bfc24d8c790c3d00de014802d0b6e056464e80250b4a011c299826104f221940068175014617d4013835f092e319404282ff006e33ba023cc5b02b21d62016c02d03a2011c0b68025096200a412f885d0b4a01640cd80a3082a01ec2eb815681470184092407b816a03ba013c027069d016601681d1008e12c40b680250a6600a412f85a507ae118c06380b3073e0162023c029005a097c42e81d1004a169402380a700f6093469580a308a2315c171819b000a0a3c00d81b903a6048a03dc047005a00a401285a500f6116c014825f0b4a21740cd81d102d608540928105820a010a092c0670605041624d859100921144323407b808e00b40e8816b0052097c42e802508c631dc06380cf1a0e01ec24f40cf8a562ddc0244047805a009402380a30136029612f85448137097c28c84fb03120142023c02d04be21740e880290b4a041467581770a120a3c34287ea806f02a4181402d8052009401b8047005a1144658809b006a16940528c5d0dc9026e13c80a504d9011e0678037049209340128047005a35a404d803504b21c4c181409b819e011c014802d0135033e01b85f7008e00a419e823e806f011c0168125006e033c283813f006a05241b640cf82aa0c6a01bc5f70052011c092802d029a00dc01a8149019e05362d2814d006a09dc0b585f5097613240e5414d839a130c0e24125804a00b40238197024a096409f81fd006a05320cbc00900c2019c0a6c149060504fe014809b84f2165404d4125808e00b401280290b4a041401b81fd006a09dc08d816d069e066c263403784f200dc067c50906d902962978cd50ae502160fe8302808f17dc014802d010a09e401a800d008d02160f38028808f1054106402d804a00a4231890b005a02142fb804704b20294014804704b2118c48580cf018e04941a08be702da1b7a092c46300f70c9c03d40a588c617dc13c80cf006e01ee1cb83030a6614ac03d4085805a0094231890b00520f5c2d285f7018e011c042847d04ee0c2a042c27904c614043a7823b0299011e19d8084805b0094231890b005a011c283807d8d0e0fc4180405998d20ac407d859708fa14cc18a8396808f118c485802907ae16940238c690a12163c63b80cf093205dc2998b76808f06b413c402d804a118c48581050bee011c1f885010601009601485a5004a074442e825f005a05642db86e50bae0a3c0dc84bd047100b6014802504be21740e880590b4a01f4185802d014a04942f684510dca175c62e41258052016401281d110ba01f401680a5016b097c2d286e50bae174a052c25f0b4a0c2c1eb80c718d211f45f386ab0a120e8c147840b00ad00b612f80290b4a0c2c42e81d102d600b45f385ed018e0f7c05a8451082501f603e80590a12065a03ec02500b200b40ce40518d360a2a016c1d104be00a40c486f1051e175c18382090e49009602c802d0b6e00940288503005232742db85a504c20d8a028c02d004a18142db85a518b606fc17f8c7905c20d02012c02d005216dc0ac80590b4a181402885e5024a0bfc17d8c79070e04fc65880a5006a19bc37280d3004a007c21285030dc60e0c01e807d00de0a040cf412580520564130803501a602dc16d842480a3181401680290b6e17dc0df816b02e60bfc63c8cb1082a185a016c059005a014411d8125039207540b981bf08a20bba04dc4510136003c2f68cb10825072601680510bee0724014820102d61abc1888305037e169402b827708050806092802d00a208ec02c81d58a0205320e4c12500b20676280819786020d9c343414d84f207241318196824b0144082c6eb0051021624c86e718ed01460ea826100b200b406780c700a2169413c808501fa05b41858be681fb09540a6408580a200b42d28331024a0fcc0824051805a00a402c80cf018e014413b829b010a03f45918509027e00ea028c0cf0ffa1a74014827904c61424028819d0d5e0cbc35b806716460e3a016c059005a0804195850106d90806100802d0bee00a42d28223006a09dc0b5841508a20ee417a8338844700a413c81cd038a1654261820d88a22202100c02d03ab01640c9c45107720da2016c02d00b2098406380cf0bee00a413c829b02ab05ac071c5010e9d00b6100802c80a30cec2c7402d83aa014413b826300b200a4357820d0a0e064c0ce80e3060a1c140aa805715fe) (ReplayFast.packedGroup 6 0x42c4438016816700e413080410bee069c01585a506160452048c057044200e2017c1a103d200ba02bc5a504c200e42fb8090808300e4130866100aa17dc0d3802b17da126c302817302d6033400085a50382010402b832b1b96112405987570173025417340418c0a070401c82610cc201542fb81a700562fb424d80c502e605ac0668040816732c4163810b01e9027e20f8b6112d901062d285f5003a0cac483402b807217dc0d382610cc2015424d860502e605ac06680010b4a00ac68a804100ae01ce078805301d5015e6c285f50891010601c80010b4a051431b8039019a00ac68a8605065613f407881c10bee098465882c703ae042c1db8046805700e42d286370072098433080550b4a000406686050bee069c6588451077201cc015854101660cac02081a100a6015a020c261007203341dc8451000217dc16381d70216093c175839c805718dc1958339017200ac02f830f0082027a039c03904c203342288cb10cc218142fb81a70b4a070408d807301e9046e28084bf169a0c241ac4115892e133207ec44906b103de34c83e281e30224045855281df31b452440eb81d6089c10e40eb8aa6095c0ca40e393de1e5c4f140d38b7e275203dc07b195102a61688742814f02a41ab80a7182e0d4460840b9877202a605481b6816714fc2a3814a81530d3460a8353181d029e1ae834b184100f6152803c813f01dc19581b7184e306c5e882590716084404f40a58a0201dc444854d1839028e05189e1063a0c844d840a3863e0c844cd407b963201ea047c8a9011d005e286801701372e940758b6e811f29a4030408d85ae0b3c3b14087825a04ac4bc407b8c5a278a03cc62d072101be2c885e704f901b60e581870bf9016e23c8488807317dc32880390b1a000413080c700b5019e03b85010075019603280f101d629fa032cb2b01da2a62030c59b199d00e6302817302d600e400085bd071a008c05b8394807318140b581730071016e080839480b327e45884051849a07b200bc0170c1100de51389bf1492378c4f8402d8bce010a014c59b0b3a277a00dc01b18ea28645148b6313c100964ef8b61142d006e50e8b6113c9005e00b801b09b20dea00dca1f08da281a00bca2d09b228aa002ca37144e11b450740018002331c17f8ce7000300a400b80250002177c17185dd16e607442d2825d03fe00b403c4001802e0094000807b018a0744066825f10ba16940cd80050032006c0bb8d15013611445f38358800b0004012802904be21740e885a5000a327468a8ceb056210141474005804a00a4000885710ba097c00b80cd0b4a066c0e883b908a200dc0028ceb05620a3c342805b03e62f445828c1b022a068c485815c800b0094171802904be21740e885a50a32093404d816b00a222e4002403780520094000801704be21740e885a5006e05dc67582b10a0a054c147840d057e35842f4856b010d00de00b8025019a114442e825f0b4a066c0d3800786160d62000c02503a2057c0148017019a097c42e85a5000212c40cd803700ce013402c8c9d0b6e1064281881300da169412f836300ce018400384bd08b215541e7838f0dfa1bec37984310df1001e047808d00ce0184032828b051e01bc3ad840905ee001c19b8aa10aa21bd437d847b0e4101b635b86c30d8a20e435d4037804a217412f8029002e03342d28001033612c4062807d10560c2c28185b7006d00060128029002e033412f885d03a209ec17485a504e2066c05180630032019400d806100ce023c0bb8199060601b42d885b7037e06e405282ff022a172c29a850b000200f415e861b0c3218cc6618b7d17b6080c55f835517ad01b60cd808f003611441ac806d014b06e4109828e8147009442e825f0052005c06685a5033603140e880a3056233ac2c8828f0aaa103464e80368147009412f8029002e1694048c1a7010b372c24d86d6806f114401b8122804b005c01480250bba169412e808500f207fc30240798b4a0aa4638840100f1021600b80250bba177c10d802916e600b62e1809708e231c2012c017004a00b403dc8fd0fe900b62fb8017005201ec01285a50b6e01f4016801f001e0f74281826107ed01ee2fb807a80fb15a40b6801480f7009401680170b4a203c0668192805b005c01481a702de09040488021003e0f74066802c80e7015408a8178804b00942fb80170052098413c80c50192015402480c90b4a0bfc2cb810b02a21052036c14f00ad00de2d285090a0217340d3402d8996071412284c30a01009600b8605004a00dc12680c90e2600b42db836e805b18142fb8037049a0d1c00b802d002a054c01280c90e2600a42d2856d0ec20bdc65880f50b4a100c02340378bee181401286a3002e00a42d2802d018a032401b81770e26054c02c8c9d0b6e155420185030132060409a804680b314241b74037802e032406280290b4a069c0df85cd0b6e0ee42288077196212ca016c2770c0900960668017806e005c16f82fa802f00a401b825f004a00b417b801710ae152c2a48292805b00dc0128029005a005e12f885d03a2169421086e50bae005c14781b50f661afc0528471048d00de0128029088a00dc036805900e614c41d44073804a169401b885f0c0a016401488f70a96046a02cc02500da0bfc09d80370bee0bec014805902de076c23884870b1a)))) (q (q (ReplayFast.packedGroup 6 0x5c0af80cd0002169401c815b19120154088807f00661b8411a4039802e0334302802b04c219840af8001006614a4272844b173611cc00280a306563062019c06d056e0194019808105820e64167868b0cd231d45244033805a0b3c0358876805b0adc02c868b13ca27844b589ec803b0cac1dc8451003900a62db81b91c25009619580a30149005e13086610c0a05cc0b5815f0bee00042d282650062005c00980a9005a06d40dc848d0d1a126c3578033088a34542dd8419004a16fc06989ab1436287c2878a24804b0b140a080250052020c40e4025858a1744353868b0cb619043348039004a21d4254403982821dbc04780728067004c13080170c0a05ac330803102e617dc2d2802d09361abc132868d015206e40e7815f0056000403680390d82183a00bc605002e05ac0b982610cc200c40198091002500ce2fb80c704fa01246ac8012802f1814130866102be00ac000806f002e00ac13086610c0a0004019845d07de05040f18473000a015a01cc2b70146019c01c808d0d16295c43685e30ccd01be03682b70146019c19985f9011a278200bc02b0c0a005c130866102d600c42d2860f00dd005e01582610cc218140008033010e00ac2d282610c0a05cc2fb816b04fa198401880c700921abc132815f0002183c03b80a706320fd42078016814f01b403380ee812b004c12f8094813f02440e8409384be031c709861d00f5024612f85d70c3a0a3a043c00508e6050422781e300af015c0438ba48107166c2ce8083025e1da2046c6a70d16190433484a90b0a123c1f389e4810725544ba842d129101be280806e80730adc01c899080ff27844d88a01148228ec50c837916ae124c31f86390cea19342898d411b7501be226807706560ccc0518c1a80cb01944c840578282019c02b883480d720fc438884f0a1e21b201cc98100722572032c981021a261c4a5850f12b9015e3b1894b00ca01aa015c6510002015c01584fb017e004c0c481aa8057015c009825f005618140b5806f006201c668f82e504be181464480b70bee16940ad8055022201fc5db8cdf08e20a3c23b81b901b101be009802b0c0a097c0b5806f019a00c2037c02b0026097c3028c8902e216c4000806f02b604446c386e100e2024405385d5013d01be009802b04be161a01ec1b903a100ae015808900ae00ac05885f700f605cc0b5801304be16c42d281050b62000402b802b016201ec009817108962e6c01e82290736050c286403d816200042d281c107361624046402b80f605cc0b580570a52004c0b8825f0b6200042d28093015200ac066806f0bee1abc3d7849b028210fc227804102f600f40e0850c80830a44163403d873603d2015c01300f6024c054817104be16c4199844d0056175c01e8083096500f6015801300f6024c05481c1016500ae2d8801300f6024c05483330226057c02b852902e2166400085a504ba16cc34886930cca18ec015803d094a1a2402040b38b621134195846f0ab902a60b9816b04be1694016828f093603842fb8388812701ec0dc81b503da015a048c113195101ee0e880128077017c01d4057887e004c12f800100f6015c0c480bf092a047a02bc01300f603340b8825f000217dc302815f02d605cc0638031009231dc08985b30d22199404885b30d26166458c805680f7004c12f827900f60624147839b0bee1bc203dc01304be024c13c816b02be032406280010b4a17dc0b880a900e2029c348863b00f502a60b880490086044c2d986910c7602a403dc09f00f502a633284a50d121604020c5850c760f9402040a7979628f2049c01304be024c0c480958bae0a3a049c001002605c4302815f012615ec2d386270b321a94654863d0b4e287c5b089e680f701ec21580e2812716cc348866500f60246061867918ea189a00bc45d07e2005c18b408d828203d2044c52b0779021e098812b0ed901ce4d98a2b0782260a036c5bf144d00f601e86a480cf023441a808d01510196043876280b72a8438583611201015e4c18a1b10de0b3c376404190961a0c4ab403d8866027a01cc98712960c946684037859e1a02017c231058100ae2c183e501a500760f280a31829005e52e813d0689004e00085a50072005c23080130c1e1c040a584610b4a183c38082610c0a32240588095070a08f4044810f02d6056c65880cd0002024c195805300da13fc0dc81850916122422684070079004e0158261007232c40008017045a198423080130296022404a805300ce111402d401384c200e46588001002e08b42308013005e010403280b90d71004e01c85a5005e00dc0d285b7002e00e42308261008232c4000822d019a1814195802b02d603140b985a509ae007403982ed0026015a039c9691306257c06d8988802709fc076893509e6004a02bc8cf165900de13080391962000411680cd0056140403b844d06661432017c261007218142fb81a70056000400b815f0cc203342d284450a0201dc0178bed088a2b0419580a708320e7415c80368083014c6638250805f00ac0008072805700e4000801704c208b40668c5b00561184226848a805700e42d285f704c218140d38173018a173200bc0390b4a17dc13081a70cc2015424d802b002e14a45ec8520802f00e413086610c0a05ac06680010082015c04880b30bfa00bc2398cb1058e) (q (ReplayFast.packedGroup 6 0x20419084e900d21d0433586310cbe106c041c4350792020a04fcc5b00c5021e0318d150026021c64e8c5b083201a4040808d811a01ac464408d855625a419083d116fe1d02043c0630026021c64e844700f1021e03180130836004c68a859b00fe16fc04083c908461a844b4408191da0aac4c9407f8ca625ca03cc8bf0556257a034c8e505562622032c31f113a1312031c01307a9018647782cd1329010e021851080bb17e42c0858301ed0166247859b09461f74335858319b101462c085831a8a13a444a40438cf600fa020c59b0d161a94334863d00861d04020404387d227b2020c3e913c900e6036800a805b30c432a8a328033166c34586690d12010c471400b8032002c2cd868b0cd20064344802d063e20fa00cc59b00321f74438402d82ce128462688ac8057077452a40198b3636043ee88e280170c7c4da4009813e002c0048019005605dc0e8800b0056018c2d88d0b03c100ae0058013010d002e01c8001005a027c005802b0072106415480590b360acc07984371012034c3a586a70bd635ec083402d8c02002c04f817100820acc0164041801600e401585b10bba0aa426d823b012e31c4238844c801718040158039013e00f4032800a807b04e46bf400b88ba168c13382df1a52010417d85f1036a002a015c039000210fc015402d917e00f403c402b8566236c01582b3007205c430088bf18ce34b402e81eb11d900ae21f8051013e05c415d802d0a9e00aa016c171013e014401c82b30b361d4446a803d0b7e1dec2e880dd02be196c472808d005a23b2028c43f0072027c02885a304ce0b7c356805505162c5418384950da501460308039013e0b7c028805480c3027c37f803902e20204633805d00d21a42021c59b00c100ae021802a807300e403f40658f92034413580e1051e0624032408185a60202051cbaf104d027e04f80010072027e300808500fd026e19087ca812b097c2d284210bae02ec147828d0982130c25e82848127097c13c816d08de175c2298caf051d024612f85a50bae108414780bb097a165a047c2df0d8d01a63328068810f0acc36d408397520dd203fc5b107a90146295832900a214ac193837f104101ee29583ac80c31a946b8806080af0cfc1da8c7080a30b240ef82a0805b236c02883c90415002e02b800b19d200b40e8800b0c2a015c00585b1105200b421f817100f5015e0e8802d801600b400585b10026190a015c1630ef5002e005802b03a21802015c00b005601c2005c00b0026024201ec03d05aa0b4c3a2403d9a1e1d42005c03d0016004c21e82b311b5014621c88da801701fc00584d7015a139c028805680170acc005807f002600f447688db115e1d4416b881904820bec17f82df025231ec32e83c6801701fc04182d505a61d9c3a2800b1a5a07bc3b88755039e1dac24885ab06f2051a041c07f002622bc3a882d71032002c69688e918f61c3203fc4ed056601fa040c1670ef501fe00988af00f718a42bd85b3114a1a4202bc0130105010e1c9877a807b01fc0e8860100fe0214159804300fe05c40e8859900ae020419686930079015e03f81d1008605c447088af119201ec196404380fe0744048807f03a2021c0478093055a015c02c80d70085024e03f81d1010e05c4159843f00f222fa047c07f03a2023c30040438566010a048c2b311c1023e696807e811b093427d81c6810f110427b408585be04ca041c7110559020640582d70e9900f601e875080ff000414b407b863e0a52039c02b052d01c615d842e80df004c669406b89d2036a034c8af098a2392007cbbb0d7a292a005c2190016003c034859302021782034c525023a0e02033c5f50046165419d841680cb1f241eb844110a6191c068405d9796134202cc43700af015c16a82d30e6d015e40482d70e95010e3a482d705aa201a01ec5c1111a0b5440c403980260ae415d87b0805700040154033818a097c2d2816d002a03ec189804c804f14b4013403180261694141402f84ea00b615c863480570aec00982f280370f4c081401784f205b435740138026006c2fb83fd002d00a627485608037005c3878012802f00042d28017003600a4222802b08ce181c0d38261010900ae03d80130056024400d402b80360564014c01b0056004c12f81d1018a00a2015c013005e00b4015402f8126006a016c01b00263274223809e8057006c2248095007a16ea012c45f0be1006e00b802b0b4a17dc1308013096207440b58173004a010c00d855f00920174524401b802607440b58261096200c400985f703a205cc0b585a504c20094021815f0962005c01580010a560224054857d036a06e416581cf0a3e1a342ba806d056e019c43d86a70b8a1a2c320860b0cd207d40348c5f14ae0ee400d4025802e16940128589002612c40e8816b04c200c40128017016202245cd8001005609842eb8141089611cc002809a804b004c2588017005600042d28025019a06946c8805d130221b450089e1059e349a012c01303a205ac25882610062004c01584b103a205cc0af8261002e000404482b700ce15f416581cf00da21ec0168c47005e043200bc5a5002e17dc1308605034e19840b58173018a00940098029088a1b52012c0170c0a05cc0b582610cc217dc0d380cd0056169400980330086126c0388024806700ac13086610c0a) (ReplayFast.packedGroup 6 0x1400180091001001600285f7007100160018005088a327422385b7002e13e401c800d84be0034008816d03a1005e00285b709ae32742238419002e00e40e8815f00aa00040224017800a32742db800309ae111c222801703a2057c012801b013a18fc3348cca804b000c3e64021993a111c04a85b6802f001464e84470832000c0168021031e06ec3c58025002e0f4c0fb88e905561eaa010c005193a16dc00184d7088e1064222859b0376008401280170b7e0c841f4863f0c7a19a444c84ab0f0a1e840b28d26805b16dc26b8c9d088e106400181bb004a005c2ad85bf0ac1009601282af056a224a012c7a305561e22010c02d0e520aac396401780421e1a007c3211129001e0e8825f0282175c01d828e800b001464d8006800b005c0018039000a07440b68001004a003c027817502be097c2d08011082a024c2db80c5193a135c02584190099013e15a8952801f00940018005002e00e40e8816d000205d40af825f0b4205fc20a800f0b6e13e464e84d701261064062804b008a013615a868f0642129c4c2400f800a00e400b802502fe003c2db85a103a205b40ba825f069e000c00084d7037a1064022804d0d1e0ad44c5404d89ae3812022c2b512bd00960018039000a07440b6817504be005c2d08025008a105400385b7193a135c27c84190126031402587cd0d1e1fea003c0050072000c00b8006808b07440b6825f089200442da87fe804b000c00280170072155c003c0070b6e07440ba816d082a140c04a83ed08b1001e03781d102da097c2d08449002216ec0488865000e01f2010c2ab0f3d005e0028003004a097c00b8021008a097c2db815909f20042022c025019a00142d0825f002e008400183230a06110c00840258006009401ec03d05b21ec2012c159011d003612f8015001900667098caf102d005612f81d1019203146758e12800b00e40018005193a112412f854504be16840e883470192005467581530aaa0a3a002c1bb003200e40128005056a00940ac8039019a06ec00c8005193a16dc27c84d70006013c20c8045063e0c644a6876f028214bc231883b072e2c7c186805a808b12ac335863106e625a419a8988800b327420c85b709f2135c00180450fc6123c34486630cd619b4320804d000a1f12026c5b709f21f8c26b825f02b21f442d68335096e05f40638e12808b327420c85b709f2135c0018045009a01442db84f909ae168414e82cf0b121de43bf84df0eed0146028805d0f99014619087cc809b1e7c3d48321094d011600180cd02820a743978159193a10642db84f909ae155c0018045063e0c6433b87bf0cb614bc231848106920d8441d8397163e0c3454e40459bca1b2436687d7010e1fda012c01903760094022804d056a01444ad84f1087601561908d0909550146275843b0792013c02887830642257a028c82701460c846fb4045804a00640dd80030fd2014421d80450f02026c3e582cf00b9011621d813109d20f2402283c90ff21de2028c79f0f5a0c845d884e9008318bc32d8082804b000c0dd801900720094020804d856a25ea020c003004a0ad412f804f106e264c27883c9045e159433e867f0cca17ec25281b3091a05f408f40258fd203340ac802509d21ffa012c29d08761cbc33b865b004a11fc1e48608807306ec01c803d856a0abc44f403980061ec400182d8805b0ad41578746804b1dbc240401982be074400c401d8642016200cc003117900360068011845617cc368400f8b6e140c001c6110012004c001800f1a5a3454030400f8012004c008800f00c2000a007c0110026003c2228078801f004400980810006004400c801d004a316c00988e90c2a01a444f84d90a720bc42b1867d0cca19c40078bad06320ddc02688af06f201fa012c00318b60b344bd82cd04e6004c4c7806909d214445cf8688803b00640088003002614b4133820f0bc207641728c5b06b6185424d80ff009205a403a82068033004400180131021004604280030376004c00488ef001235ba001c0631a5a018c001803d00c602140318d29002603540318c67002200240098077011200e2005c5a10049000e001808500c5001619083e88007002c02a800500c6007412685290032136c0018572803b018c0028009037600740318c6700c6001400581bb001201b4016831907720102016c0bd0a56119c0098dd9074100ae13586448033004c06a4005800a00460dd8062800b018c00480050d5a319c69681cf111200aa002c0050017018c16f82fb05fa31e428e400580f6018c00480110b46119430780050b461194307800900da004c03b8121001500162d18189092a162c08f8269050e0014065806708ea33541da84d4800b11cc002802d03c6113c61240118032119404f80190022168c232860f011900462d18189092a1c6c21381f10022032c028849c80331194052806d0b46183c00980770a02002c12082f9026a032c62c81cd02be0062052c1890e3607c407282fb092a092c28e81091079027e06580bd019e358a046c50100ee113c0f18473000a30aa028c49506760dfc1938316805300a4190805080f3327462d8419088e0204034808d00f100fe5e18673007d021e19a85ad091e1af4331866b0c2619b431883ff096a12dc6178217074e14f41e5865880c7018c68a8087088a004c04f815900f2))) (q (ReplayFast.packedGroup 5 0xc48e841d121d00ce00f85a1005e0aac0108003088a00cc27f80350ea623fc47c88f5043e10a44788023863e13143278022806b00cc0018755003e32742238021088a000c2ee8139038603a44398cf100ae011a019c01f0b4212b4010802d000600f4395825d0bba15b42814031805a005a017c003111500b61518003055e222a002c00501d22d72015c00111d9009e035891c804b1374032402389c20df2004ccc119c21312003c007004600040044023802623ba00ac0210532005446d80130042005414f82a300021e92010c01b0b6e007e00182971281006e00080198006240c15582b51116004c3ce4009800601c4301800300e2002200ac0190002005400d88cd0006006c00a89408037000c03940158032005443c800101a9005600a80198b6e001a00ac0190bbe17741548b73043631c404b80af0156046423c8001080e005418040198b6e0064003c00707a9006604582a918e20ed4238844d07e2014c180401780061e3c14c879c800f004c003401587e217ba002c005024e0d0c00f80e70351003627484e111b900263cd82990f19001e001802e800b0d141a1808b0181000e308800d000a097c2d280211056004c00180170032111464d801b0dd200d4004816d00fa008c01385f5016a00ac32484bd0832189400a82b5000e13d44bf40098006001400980170042003412f86e91bda167400d80350032326c2d2842504a600c467583f9051e1554342840d09ae02640048cd30a6e009421a8160804b1e9c3be80370fdd0086006800504be004c2d28003000200642228159193a37b4010802b051e15540128093101e0324024802d056a260a016c7ed0fb21ee46df87e0804b0034002825f051e101401580130b4a006c1a3847c8043001400680210006004c000801902b22c5401285310fea024c0e881170f660812012c005002608cc00d4021802e001400980031742006200ac7a70fc21cc43e387ef0b3a06c2006c00d00060014009801700320094010801508c203140e880cd1bda27cc12f86d100be06342d2825b032200cc0fd809d0c7219341cd828d014203e4085802d1bc2115c2358488805b05744624025800a00840e8825f001a1b4402f80c50026033400180170032169422485bb0986064407e4021800600140098017003200340128021012a1152012c00d000a097c368818b0b4a0c8c357400d801a001200dc1d10009006631587f1056a2602006c25f00260034063801903a1005e000800480231384021400580062384002800305662922004c5bf1435001600181bb0cad000e00880050006002440082b5132900460008011000a002415788ee8023) (q (ReplayFast.packedGroup 4 0xe0078299053e227c00782990056003c14c88e1000a000c0078299054e001c0188c5b003a22fc0ac88e51192002401288e9048622ba004c8e500222322002c00f05320a9c003803118b60032001c00f053200b43c78015001e0a64153800711b6111414f800309fe13f400b80091136225c4488429066a037c002806b111d001622380048013007c004800f05320a9c003800b11b500260078299054e001c46d8c9d088e005400b84ff09ae111400488df118622dc1b888a68013003c14c82a7000e236c2238419002e005427f844500120084458850f1145008603580231141002645d88c7001222aa00fc00f05320a9c00388db193a111c00a801709fe135c22288e911c200ac464803f117d005e00a800f05320a9c00384fd11c9003e01680170042007c27e800f000624da00ecbb106420102007c02f003e00a4019802d002e318c2228021000613fc49a802109ae000c247801d124224640078b56803b0b540018027003a2442013c003004d00a600f802d0052005c0ac8021000613fc01a8089127e248c4978011127900a600f8021005e327420c803305aa000c01884ff126a24fc4978029123900ce00f80330b42000c01a86370ea900d664e8419000600d40ac8935000624bc001890f000600944914035800624d4247802109ae) (ReplayFast.packedGroup 1 0x30002001400987b1053e0062002c2a30036000e0078299054e001c0018d150061))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20640 : (runProg 6 (evenMask 217) (s20640,get4 s20640 0) p20640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h74 h76 h79 h93 h94 h100 h104 h109 h114 h123 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s20640 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5192 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1121,(R Z5805 u114 114),Z1121,Z1121⟩,⟨Z2216,(R Z7723 u104 104),Z2216,Z2216⟩,Z3521⟩,⟨⟨Z298,Z5317,Z298,Z298⟩,⟨(R u28 Z1349 28),Z6756,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2480 u46 46) u64 64),Z3829⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z5441,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u1 Z1666 1),(R Z6877 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2713 u100 100) u114 114),(R Z4566 u114 114)⟩,⟨⟨Z938,(R Z5641 u114 114),Z938,Z938⟩,⟨(R Z1919 u109 109),Z7384,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z2942 57),Z5070⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5218,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1169 71),(R Z5833 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u12 Z2246 12),(R Z7825 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3610⟩,⟨⟨(R u7 Z340 7),Z5363,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1401 28),(R Z6788 u104 104),(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2570,Z3874⟩,⟨⟨(R u7 Z719 7),Z5478,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1726 36),Z7016,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R Z2766 u125 125),Z4722⟩,⟨⟨Z976,(R (R Z5724 u63 63) u127 127),Z976,Z976⟩,⟨(R Z1976 u104 104),Z7476,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u126 (R u121 Z2992 121) 126),Z5118⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5267 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1219,(R Z5858 u114 114),Z1219,Z1219⟩,Z2269,Z3713⟩,⟨⟨(R u65 Z428 65),(R Z5382 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1485 93),Z6823,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2646,(R Z4166 u114 114)⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z5508 u63 63) u127 127),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R Z1814 u100 100),Z7223,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2854,Z4934⟩,⟨⟨Z1012,(R Z5753 u109 109),Z1012,Z1012⟩,⟨Z2038,Z7608,Z2038,Z2038⟩,(R u62 Z3183 62),Z5148⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5289 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6043,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R u126 Z2390 126),Z3763⟩,⟨⟨Z535,(R (R (R Z5407 u63 63) u114 114) u127 127),Z535,Z535⟩,⟨(R u93 Z1581 93),Z6861,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u36 Z2672 36),Z4334⟩,⟨⟨Z871,(R Z5617 u109 109),Z871,Z871⟩,⟨(R u36 Z1831 36),Z7276,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R Z2899 u54 54) u64 64),Z4988⟩,⟨⟨Z1072,(R Z5777 u114 114),Z1072,Z1072⟩,⟨(R Z2131 u109 109),(R Z7668 u104 104),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3385,(R Z5172 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5198,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1128 u94 94),(R (R Z5813 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2222,Z7783,Z2222,Z2222⟩,Z3531⟩,⟨⟨(R u71 Z321 71),Z5325,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1384,Z6760,Z1384,Z1384⟩,(R (R Z2504 u104 104) u128 128),Z3837⟩,⟨⟨(R (R Z678 u10 10) u46 46),(R Z5458 u114 114),(R (R Z678 u10 10) u46 46),(R (R Z678 u10 10) u46 46)⟩,⟨(R u65 Z1694 65),Z6882,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2718 u100 100) u114 114),Z4602⟩,⟨⟨Z952,(R (R Z5646 u63 63) u127 127),Z952,Z952⟩,⟨(R Z1923 u109 109),Z7438,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u57 Z2947 57),(R Z5080 u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5239 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1175 71),(R Z5841 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 (R u12 Z2251 12) 36),(R Z7845 u104 104),(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,Z3620⟩,⟨⟨(R u71 Z362 71),Z5369,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1405 28),Z6804,(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R Z2585 u54 54),Z3878⟩,⟨⟨Z758,(R Z5485 u109 109),Z758,Z758⟩,⟨Z1756,Z7182,Z1756,Z1756⟩,(R u126 Z2800 126),Z4905⟩,⟨⟨(R u28 Z984 28),(R Z5730 u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1992 7),Z7495,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3021 57),Z5122⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5271 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1223,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1223,Z1223⟩,(R (R Z2290 u76 76) u100 100),Z3719⟩,⟨⟨(R u74 Z483 74),(R (R Z5389 u63 63) u127 127),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6832,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2655,(R (R Z4185 u63 63) u127 127)⟩,⟨⟨(R u1 Z817 1),(R Z5602 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1819 36),Z7247,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2863,Z4941⟩,⟨⟨(R Z1020 u92 92),Z5759,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u36 Z2047 36),(R Z7618 u104 104),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u126 Z3207 126),Z5153⟩⟩,⟨⟨⟨Z247,(R (R Z5297 u63 63) u127 127),Z247,Z247⟩,⟨(R u121 Z1276 121),Z6343,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2396 u109 109),Z3780⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z5414 u63 63) u127 127),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1606,Z6865,Z1606,Z1606⟩,(R u36 Z2678 36),Z4358⟩,⟨⟨Z891,(R (R Z5624 u63 63) u127 127),Z891,Z891⟩,⟨(R u36 Z1835 36),(R Z7284 u104 104),(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2908,(R Z5015 u114 114)⟩,⟨⟨Z1079,Z5784,Z1079,Z1079⟩,⟨(R (R Z2162 u10 10) u46 46),Z7675,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,Z3447,(R (R Z5177 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5202 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1141 7),(R Z5821 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2236 u123 123),Z7801,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3550⟩,⟨⟨(R u71 Z328 71),Z5343,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1392 u92 92) u123 123),Z6764,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,(R u57 Z2512 57),Z3859⟩,⟨⟨(R u74 Z685 74),Z5464,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u65 Z1701 65),(R Z6912 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2741 u54 54),(R Z4642 u109 109)⟩,⟨⟨Z966,Z5650,Z966,Z966⟩,⟨Z1937,Z7455,Z1937,Z1937⟩,(R u121 Z2961 121),Z5089⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5243,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1197,(R (R Z5849 u63 63) u127 127),Z1197,Z1197⟩,(R u12 Z2255 12),Z3658⟩,⟨⟨(R u71 Z368 71),Z5373,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1409 28),Z6810,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2623,Z4062⟩,⟨⟨(R u12 Z777 12),(R Z5494 u114 114),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1762 u100 100) u114 114),Z7196,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u126 Z2813 126),(R Z4915 u114 114)⟩,⟨⟨(R u28 Z990 28),(R Z5741 u114 114),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2018 71),Z7572,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3071,(R (R Z5126 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5276 u63 63) u127 127),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1228,Z5869,Z1228,Z1228⟩,(R (R Z2294 u76 76) u100 100),Z3737⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R Z5394 u109 109),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨(R u62 Z1516 62),Z6836,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2663 u123 123),Z4254⟩,⟨⟨(R u65 Z845 65),(R Z5609 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1823 36),Z7265,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R Z2875 u127 127),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z1046,(R Z5764 u109 109),Z1046,Z1046⟩,⟨(R u57 Z2086 57),Z7628,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3331,Z5158⟩⟩,⟨⟨⟨Z288,Z5305,Z288,Z288⟩,⟨Z1288,Z6723,Z1288,Z1288⟩,Z2432,Z3803⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z5432,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 Z1617 28),(R Z6869 u104 104),(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R u36 Z2682 36),Z4514⟩,⟨⟨Z902,(R Z5630 u109 109),Z902,Z902⟩,⟨(R u36 Z1839 36),Z7288,(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R Z2926 u128 128),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨Z1088,(R (R Z5788 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u74 Z2177 74),(R Z7707 u104 104),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3498,(R Z5181 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5207 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1161 71),(R (R Z5826 u109 109) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,Z7812,Z2242,Z2242⟩,Z3581⟩,⟨⟨Z334,Z5348,Z334,Z334⟩,⟨(R u28 (R u12 Z1397 12) 28),Z6784,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,(R u121 Z2548 121),Z3863⟩,⟨⟨(R Z702 u94 94),Z5470,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1712,Z6965,Z1712,Z1712⟩,Z2755,(R (R Z4670 u63 63) u127 127)⟩,⟨⟨Z970,Z5714,Z970,Z970⟩,⟨(R Z1972 u104 104),(R Z7463 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u62 (R u57 Z2966 57) 62),Z5099⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5260 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1210,(R Z5854 u114 114),Z1210,Z1210⟩,(R u36 Z2259 36),Z3707⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z5378,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z6814,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,Z2640,Z4150⟩,⟨⟨Z800,Z5503,Z800,Z800⟩,⟨Z1803,Z7200,Z1803,Z1803⟩,Z2826,Z4928⟩,⟨⟨Z1000,(R (R Z5749 u63 63) u127 127),Z1000,Z1000⟩,⟨(R u71 Z2023 71),Z7598,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z5142 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5284 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1234,Z5963,Z1234,Z1234⟩,(R Z2319 u46 46),Z3756⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z5401,(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨Z1553,Z6857,Z1553,Z1553⟩,Z2667,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),Z5613,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1827 36),Z7270,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2884,Z4981⟩,⟨⟨(R u93 Z1058 93),Z5771,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2117 121),Z7661,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3373,(R (R Z5166 u109 109) u114 114)⟩⟩,⟨⟨⟨Z293,(R (R Z5311 u63 63) u127 127),Z293,Z293⟩,⟨(R (R Z1336 u92 92) u94 94),Z6748,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R (R (R Z2453 u79 79) u109 109) u127 127),Z3824⟩,⟨⟨Z599,(R Z5437 u114 114),Z599,Z599⟩,⟨(R (R Z1653 u92 92) u94 94),Z6873,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,Z2697,(R Z4532 u114 114)⟩,⟨⟨(R Z914 u114 114),Z5636,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1879,Z7347,Z1879,Z1879⟩,(R u57 Z2933 57),Z5063⟩,⟨⟨Z1103,(R Z5794 u109 109),Z1103,Z1103⟩,⟨Z2198,(R Z7718 u104 104),Z2198,Z2198⟩,Z3505,Z5188⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5193,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1124 u94 94),(R (R (R Z5806 u63 63) u114 114) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2217,Z7728,Z2217,Z2217⟩,Z3522⟩,⟨⟨(R u7 Z317 7),(R Z5319 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,Z6757,Z1358,Z1358⟩,Z2487,Z3830⟩,⟨⟨Z652,(R (R Z5442 u63 63) u127 127),Z652,Z652⟩,⟨(R u1 Z1672 1),Z6878,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2715 u100 100) u114 114),Z4570⟩,⟨⟨Z940,(R (R (R Z5642 u63 63) u114 114) u127 127),Z940,Z940⟩,⟨Z1920,Z7385,Z1920,Z1920⟩,(R u57 Z2943 57),(R (R Z5072 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5221 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2247 36),Z7828,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3611⟩,⟨⟨(R u7 Z342 7),Z5364,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z6789,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,(R Z2581 u54 54),Z3875⟩,⟨⟨(R u7 Z720 7),(R (R Z5480 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1728 36),(R Z7022 u104 104),(R u36 Z1728 36),(R u36 Z1728 36)⟩,(R Z2767 u125 125),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u28 Z978 28),(R (R Z5726 u109 109) u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1981 7),(R Z7482 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2997 121) 126),(R Z5119 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5268,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1220,(R (R (R Z5859 u63 63) u114 114) u127 127),Z1220,Z1220⟩,Z2271,Z3715⟩,⟨⟨(R u65 Z431 65),(R Z5384 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1487 93),(R Z6824 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2649,(R Z4168 u114 114)⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5599,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R Z1815 u100 100),Z7227,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2855,Z4935⟩,⟨⟨Z1015,Z5754,Z1015,Z1015⟩,⟨(R u36 Z2041 36),Z7612,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u62 Z3190 62),(R Z5149 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5290 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1270 121),Z6270,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u126 Z2391 126),Z3775⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5410,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1584,Z6862,Z1584,Z1584⟩,(R u36 Z2674 36),Z4342⟩,⟨⟨Z877,Z5618,Z877,Z877⟩,⟨(R u36 Z1832 36),Z7277,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R (R Z2900 u54 54) u64 64),Z4989⟩,⟨⟨Z1076,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1076,Z1076⟩,⟨(R Z2157 u46 46),Z7672,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3388,Z5173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5199,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),Z5814,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2224,Z7784,Z2224,Z2224⟩,Z3534⟩,⟨⟨(R u71 Z322 71),(R (R Z5326 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1389 u92 92) u123 123),Z6761,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,(R (R Z2506 u104 104) u128 128),Z3840⟩,⟨⟨(R u74 Z679 74),Z5460,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u65 Z1695 65),Z6883,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2719,Z4610⟩,⟨⟨Z958,Z5647,Z958,Z958⟩,⟨Z1925,(R Z7439 u104 104),Z1925,Z1925⟩,(R u57 Z2948 57),Z5085⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5240,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,(R (R (R Z5842 u63 63) u114 114) u127 127),Z1182,Z1182⟩,⟨(R u12 Z2252 12),Z7849,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3644⟩,⟨⟨(R u71 Z363 71),Z5370,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z6806,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,(R Z2586 u54 54),Z3879⟩,⟨⟨(R u12 Z770 12),(R Z5486 u109 109),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1759 u100 100) u114 114),Z7193,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u126 Z2806 126),Z4906⟩,⟨⟨(R u28 Z985 28),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1993 7),Z7499,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3022 57),Z5123⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5272,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1225,(R (R Z5865 u63 63) u127 127),Z1225,Z1225⟩,(R Z2291 u76 76),Z3722⟩,⟨⟨(R u74 Z484 74),(R Z5390 u109 109),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6833,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2658,(R (R Z4186 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),Z5606,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1820 36),Z7258,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2864,Z4942⟩,⟨⟨(R Z1021 u92 92),(R (R Z5760 u63 63) u127 127),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u36 Z2048 36),Z7619,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z5154⟩⟩,⟨⟨⟨Z267,(R Z5299 u114 114),Z267,Z267⟩,⟨(R u121 Z1277 121),Z6345,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2401,Z3782⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z5415,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u28 Z1611 28),Z6866,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2679,Z4362⟩,⟨⟨Z892,(R Z5625 u109 109),Z892,Z892⟩,⟨(R u36 Z1836 36),(R Z7285 u104 104),(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2911,(R (R (R Z5035 u63 63) u109 109) u127 127)⟩,⟨⟨Z1081,(R (R Z5785 u63 63) u127 127),Z1081,Z1081⟩,⟨(R u74 Z2166 74),Z7676,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3456,(R Z5178 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5204,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2238 u123 123),Z7806,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3566⟩,⟨⟨(R u71 Z329 71),(R Z5344 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1393 u123 123),Z6768,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R u57 Z2518 57),Z3860⟩,⟨⟨(R u74 Z689 74),(R Z5465 u109 109),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u65 Z1703 65),Z6926,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2744 u54 54),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨Z967,(R (R Z5651 u63 63) u127 127),Z967,Z967⟩,⟨(R (R Z1945 u46 46) u54 54),Z7457,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2962 121),Z5091⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5244,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1203,Z5850,Z1203,Z1203⟩,(R u36 Z2256 36),Z3663⟩,⟨⟨(R u1 Z398 1),(R Z5374 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z6811,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,Z2632,Z4126⟩,⟨⟨Z782,(R Z5497 u114 114),Z782,Z782⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z7197 u104 104),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u126 Z2818 126),Z4922⟩,⟨⟨Z993,(R (R (R Z5742 u63 63) u114 114) u127 127),Z993,Z993⟩,⟨(R u71 Z2019 71),Z7582,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3092 u64 64),Z5138⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5277 u109 109),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1230,(R (R Z5870 u63 63) u127 127),Z1230,Z1230⟩,Z2310,Z3738⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z5395 u109 109),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u62 Z1518 62),Z6837,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R Z2664 u123 123),Z4262⟩,⟨⟨(R u65 Z847 65),Z5610,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1824 36),Z7266,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R Z2876 u127 127),Z4953⟩,⟨⟨(R Z1047 u29 29),(R Z5766 u109 109),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u57 Z2089 57),Z7637,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3335,Z5162⟩⟩,⟨⟨⟨Z289,Z5308,Z289,Z289⟩,⟨(R u28 Z1299 28),Z6724,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),Z3805⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z5433,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 Z1623 28),Z6870,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u36 Z2683 36),Z4516⟩,⟨⟨Z904,(R (R (R Z5631 u63 63) u109 109) u127 127),Z904,Z904⟩,⟨(R u36 Z1842 36),Z7301,(R u36 Z1842 36),(R u36 Z1842 36)⟩,(R (R Z2928 u104 104) u128 128),Z5057⟩,⟨⟨(R Z1098 u54 54),(R (R Z5790 u109 109) u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u74 Z2180 74),Z7708,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3500,(R (R (R Z5182 u63 63) u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5209,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2243,Z7813,Z2243,Z2243⟩,Z3582⟩,⟨⟨(R u7 Z335 7),Z5349,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1398 28),Z6785,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u121 Z2550 121),Z3866⟩,⟨⟨(R u7 Z707 7),Z5471,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1715 36),Z6976,(R u36 Z1715 36),(R u36 Z1715 36)⟩,Z2758,(R Z4674 u114 114)⟩,⟨⟨Z971,Z5715,Z971,Z971⟩,⟨(R Z1973 u104 104),Z7468,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u62 (R u57 Z2970 57) 62),Z5100⟩⟩,⟨⟨⟨Z88,Z5261,Z88,Z88⟩,⟨Z1213,(R Z5855 u114 114),Z1213,Z1213⟩,(R u36 (R u12 Z2260 12) 36),Z3708⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5379,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z6816,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,Z2642,Z4152⟩,⟨⟨Z804,Z5504,Z804,Z804⟩,⟨Z1805,Z7219,Z1805,Z1805⟩,Z2829,(R Z4931 u114 114)⟩,⟨⟨Z1003,Z5750,Z1003,Z1003⟩,⟨(R Z2024 u104 104),Z7599,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R Z3123 u92 92) u128 128),Z5144⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5285 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,Z5971,Z1235,Z1235⟩,(R Z2320 u46 46),Z3759⟩,⟨⟨(R u12 Z497 12),(R (R Z5402 u63 63) u127 127),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1574 u29 29),(R Z6858 u104 104),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2668,(R (R Z4312 u63 63) u127 127)⟩,⟨⟨(R u65 Z854 65),Z5614,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1828 36),(R Z7273 u104 104),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2885,(R Z4985 u114 114)⟩,⟨⟨(R u93 Z1060 93),Z5772,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u121 Z2119 121),(R Z7662 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3378,(R Z5168 u109 109)⟩⟩,⟨⟨⟨Z294,(R (R Z5312 u63 63) u127 127),Z294,Z294⟩,⟨Z1341,Z6749,Z1341,Z1341⟩,Z2463,Z3826⟩,⟨⟨(R Z620 u29 29),Z5438,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z6874 u104 104),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2699,Z4540⟩,⟨⟨(R Z915 u114 114),(R (R Z5637 u63 63) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1894,Z7364,Z1894,Z1894⟩,(R u57 Z2938 57),(R Z5065 u109 109)⟩,⟨⟨Z1109,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1109,Z1109⟩,⟨Z2207,Z7719,Z2207,Z2207⟩,Z3510,(R (R Z5189 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5195,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1126 u94 94),Z5809,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2219,Z7729,Z2219,Z2219⟩,Z3524⟩,⟨⟨(R u71 Z318 71),(R Z5321 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1378,Z6758,Z1378,Z1378⟩,Z2493,Z3831⟩,⟨⟨Z654,Z5454,Z654,Z654⟩,⟨(R u65 Z1689 65),Z6879,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2716 u100 100) u114 114),Z4578⟩,⟨⟨Z942,Z5643,Z942,Z942⟩,⟨(R Z1921 u109 109),Z7417,(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R u57 Z2945 57),Z5075⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5236,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1172 71),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u12 Z2249 12),(R Z7843 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3615⟩,⟨⟨(R u7 Z343 7),(R Z5365 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1403 28),Z6791,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2582 u54 54),Z3876⟩,⟨⟨(R u7 Z723 7),(R Z5481 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z7023,Z1729,Z1729⟩,(R Z2770 u125 125),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R u28 Z979 28),(R Z5728 u109 109),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1986 7),Z7483,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2998 121) 126),Z5120⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5269 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1221,(R Z5860 u114 114),Z1221,Z1221⟩,Z2274,Z3716⟩,⟨⟨(R u74 Z472 74),Z5386,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6827,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2651,Z4176⟩,⟨⟨Z811,(R Z5600 u109 109),Z811,Z811⟩,⟨(R Z1816 u100 100),Z7232,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2857,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R Z1017 u92 92),Z5756,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u36 Z2042 36),(R Z7613 u104 104),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z5150⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1271 121),(R Z6329 u104 104),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u126 Z2393 126),Z3776⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5411 u63 63) u127 127),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u93 Z1590 93),Z6863,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u36 Z2676 36),(R Z4346 u114 114)⟩,⟨⟨Z879,(R Z5619 u114 114),Z879,Z879⟩,⟨(R u36 Z1833 36),(R Z7278 u104 104),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z1077,Z5781,Z1077,Z1077⟩,⟨(R (R Z2159 u10 10) u46 46),(R Z7673 u104 104),(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,Z3437,Z5175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5200 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),(R (R Z5815 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2230,(R Z7798 u104 104),Z2230,Z2230⟩,Z3545⟩,⟨⟨(R u71 Z325 71),Z5341,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1390 u92 92) u123 123),Z6762,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,Z2507,Z3854⟩,⟨⟨Z680,Z5462,Z680,Z680⟩,⟨(R u65 Z1698 65),Z6909,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2735,Z4614⟩,⟨⟨Z961,Z5648,Z961,Z961⟩,⟨Z1928,Z7440,Z1928,Z1928⟩,(R u121 Z2951 121),Z5086⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5241 u114 114),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1193,(R (R Z5846 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u36 Z2253 36),Z7851,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3649⟩,⟨⟨(R u71 Z365 71),Z5371,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1407 28),Z6807,(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2613,Z3881⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1760 u100 100),Z7194,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 Z2807 126),Z4908⟩,⟨⟨(R u28 Z987 28),Z5736,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1995 7),Z7506,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3032 57),Z5124⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z5273,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1226,Z5866,Z1226,Z1226⟩,(R (R Z2292 u76 76) u100 100),Z3733⟩,⟨⟨(R u74 Z485 74),(R (R Z5391 u109 109) u114 114),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u62 Z1513 62),(R Z6834 u104 104),(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R Z2660 u123 123),(R (R Z4187 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),(R (R Z5607 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1821 36),Z7259,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R Z2872 u127 127),Z4943⟩,⟨⟨(R Z1022 u92 92),(R (R Z5762 u109 109) u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u36 Z2049 36),Z7621,(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3319,(R (R Z5156 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,(R Z5301 u114 114),Z268,Z268⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6470,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2402,Z3784⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R (R Z5416 u63 63) u127 127),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 Z1612 28),Z6867,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u36 Z2680 36),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z895,(R (R Z5626 u109 109) u114 114),Z895,Z895⟩,⟨(R u36 Z1837 36),(R Z7286 u104 104),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2917,Z5040⟩,⟨⟨Z1082,Z5786,Z1082,Z1082⟩,⟨(R u74 Z2171 74),Z7699,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3458,(R Z5179 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5205,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1146 7),(R (R Z5824 u109 109) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2239 u123 123),(R Z7808 u104 104),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3568⟩,⟨⟨(R u71 Z332 71),Z5345,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1395 28),Z6773,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R u121 Z2544 121),Z3861⟩,⟨⟨(R u74 Z691 74),(R Z5467 u114 114),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u65 Z1704 65),Z6940,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2746,(R Z4650 u114 114)⟩,⟨⟨Z968,(R (R Z5652 u63 63) u127 127),Z968,Z968⟩,⟨(R (R Z1949 u46 46) u54 54),Z7461,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2963 121),(R Z5096 u114 114)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5245,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1205,(R (R Z5851 u63 63) u127 127),Z1205,Z1205⟩,(R u36 (R u12 Z2257 12) 36),Z3675⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5375,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z6812,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,Z2634,Z4130⟩,⟨⟨Z798,(R (R (R Z5498 u63 63) u114 114) u127 127),Z798,Z798⟩,⟨(R u36 Z1773 36),Z7198,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R Z2821 u114 114),Z4926⟩,⟨⟨Z997,Z5745,Z997,Z997⟩,⟨(R u71 Z2021 71),Z7584,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3118 u123 123) u128 128),(R Z5140 u109 109)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5278,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1231,(R (R Z5871 u63 63) u127 127),Z1231,Z1231⟩,(R Z2316 u46 46),Z3739⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R (R (R Z5396 u63 63) u109 109) u127 127),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R u62 Z1519 62),Z6850,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R Z2665 u123 123),Z4278⟩,⟨⟨(R u65 Z849 65),(R Z5611 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1825 36),(R Z7267 u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R Z2877 u127 127),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R Z1049 u29 29),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2095 57),Z7654,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3337,Z5163⟩⟩,⟨⟨⟨Z290,(R (R Z5309 u63 63) u127 127),Z290,Z290⟩,⟨(R Z1313 u10 10),Z6725,(R Z1313 u10 10),(R Z1313 u10 10)⟩,(R (R (R Z2451 u79 79) u109 109) u127 127),Z3806⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5434,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R Z1630 u64 64),Z6871,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u36 Z2685 36),Z4528⟩,⟨⟨Z907,(R Z5632 u114 114),Z907,Z907⟩,⟨(R u36 Z1844 36),Z7326,(R u36 Z1844 36),(R u36 Z1844 36)⟩,(R (R Z2929 u104 104) u128 128),Z5060⟩,⟨⟨(R Z1101 u54 54),(R Z5792 u109 109),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2183,Z7712,Z2183,Z2183⟩,Z3501,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5212,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1165 71),(R Z5830 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2244 36),Z7817,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3608⟩,⟨⟨(R u7 Z337 7),Z5350,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1399 28),Z6786,(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R u121 Z2551 121),Z3868⟩,⟨⟨(R u7 Z710 7),(R (R Z5472 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1723 36),Z6986,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2761,(R Z4682 u114 114)⟩,⟨⟨(R u28 Z972 28),(R (R Z5716 u63 63) u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1974 u104 104),(R Z7469 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z5101 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5262 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1215,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1215,Z1215⟩,(R u12 Z2261 12),Z3710⟩,⟨⟨(R u65 Z424 65),Z5380,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1416 28),Z6817,(R u28 Z1416 28),(R u28 Z1416 28)⟩,Z2643,Z4154⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z5505 u63 63) u127 127),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1808,Z7220,Z1808,Z1808⟩,(R Z2849 u63 63),Z4932⟩,⟨⟨Z1008,(R (R Z5751 u63 63) u127 127),Z1008,Z1008⟩,⟨Z2033,Z7605,Z2033,Z2033⟩,(R u62 (R u57 Z3129 57) 62),Z5145⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5286 u109 109) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1239 57),Z6006,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2386 126),Z3760⟩,⟨⟨(R u12 Z500 12),(R Z5403 u114 114),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1579 u29 29) u63 63),Z6859,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,(R u36 Z2669 36),Z4326⟩,⟨⟨(R u65 Z856 65),Z5615,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1829 36),Z7274,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2888,Z4986⟩,⟨⟨(R u93 Z1064 93),(R (R Z5773 u63 63) u127 127),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2123 121),Z7665,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3382,(R Z5170 u109 109)⟩⟩,⟨⟨⟨Z295,Z5314,Z295,Z295⟩,⟨(R u28 Z1346 28),Z6751,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R Z2475 u46 46) u64 64),Z3827⟩,⟨⟨(R Z625 u29 29),Z5439,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z6875 u104 104),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2701,Z4544⟩,⟨⟨Z917,(R Z5639 u114 114),Z917,Z917⟩,⟨Z1898,Z7377,Z1898,Z1898⟩,(R u57 Z2939 57),(R Z5067 u114 114)⟩,⟨⟨Z1114,Z5800,Z1114,Z1114⟩,⟨Z2212,Z7720,Z2212,Z2212⟩,Z3517,Z5190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5197,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1127 u94 94),(R (R Z5810 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2220,(R Z7782 u104 104),Z2220,Z2220⟩,Z3527⟩,⟨⟨(R u71 Z319 71),Z5323,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1379,(R Z6759 u104 104),Z1379,Z1379⟩,(R (R Z2501 u104 104) u128 128),Z3833⟩,⟨⟨(R (R Z675 u10 10) u46 46),(R Z5456 u109 109),(R (R Z675 u10 10) u46 46),(R (R Z675 u10 10) u46 46)⟩,⟨(R u65 Z1692 65),Z6880,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2717 u100 100),Z4594⟩,⟨⟨Z950,Z5645,Z950,Z950⟩,⟨(R Z1922 u109 109),Z7428,(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R u57 Z2946 57),Z5078⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5237,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1174 71),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2250 36),(R Z7844 u104 104),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3619⟩,⟨⟨(R u71 Z361 71),(R Z5367 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z6793,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,Z2584,Z3877⟩,⟨⟨(R u7 Z725 7),(R Z5484 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,Z7024,Z1743,Z1743⟩,(R Z2771 u125 125),Z4904⟩,⟨⟨(R u28 Z981 28),(R Z5729 u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1987 7),Z7484,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3020 57),(R Z5121 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5270,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1222,(R (R (R Z5861 u63 63) u114 114) u127 127),Z1222,Z1222⟩,Z2280,Z3718⟩,⟨⟨(R u74 Z476 74),Z5387,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6831,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2652,Z4182⟩,⟨⟨(R u1 Z814 1),Z5601,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,Z7242,Z1817,Z1817⟩,Z2858,Z4939⟩,⟨⟨(R Z1018 u92 92),Z5757,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2044,Z7614,Z2044,Z2044⟩,(R u126 Z3204 126),(R Z5151 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5295,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6341,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u126 Z2394 126),Z3778⟩,⟨⟨(R Z543 u76 76),Z5413,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z6864 u104 104),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,Z2677,Z4354⟩,⟨⟨Z882,Z5623,Z882,Z882⟩,⟨(R u36 Z1834 36),(R Z7283 u104 104),(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2905,(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z1078,(R (R Z5782 u63 63) u127 127),Z1078,Z1078⟩,⟨(R (R Z2161 u10 10) u46 46),Z7674,(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,Z3443,Z5176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5201,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),(R (R Z5816 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2233,Z7799,Z2233,Z2233⟩,Z3546⟩,⟨⟨(R u71 Z326 71),Z5342,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1391 u92 92) u123 123),Z6763,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,(R u57 Z2509 57),Z3858⟩,⟨⟨(R u74 Z683 74),(R (R Z5463 u63 63) u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1700 65),Z6911,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2740 u54 54),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨Z964,(R (R Z5649 u63 63) u127 127),Z964,Z964⟩,⟨Z1931,Z7443,Z1931,Z1931⟩,(R u121 Z2953 121),(R (R Z5087 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5242,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1195,Z5848,Z1195,Z1195⟩,Z2254,Z3653⟩,⟨⟨(R u71 Z366 71),(R (R Z5372 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z6809,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,Z2620,Z3915⟩,⟨⟨Z774,(R (R Z5493 u63 63) u127 127),Z774,Z774⟩,⟨(R (R Z1761 u100 100) u114 114),Z7195,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u126 Z2812 126),Z4914⟩,⟨⟨(R u28 Z988 28),(R Z5740 u114 114),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2016 71),Z7516,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3034 57),Z5125⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z5275,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1227,(R (R Z5868 u63 63) u127 127),Z1227,Z1227⟩,(R (R Z2293 u76 76) u100 100),Z3735⟩,⟨⟨(R u74 Z486 74),(R Z5393 u109 109),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u62 Z1515 62),Z6835,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2661 u123 123),Z4194⟩,⟨⟨(R u65 Z843 65),Z5608,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1822 36),Z7261,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z2873 u127 127),Z4949⟩,⟨⟨Z1023,(R Z5763 u109 109),Z1023,Z1023⟩,⟨Z2083,(R Z7623 u104 104),Z2083,Z2083⟩,Z3326,(R Z5157 u109 109)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5302 u63 63) u114 114) u127 127),Z270,Z270⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6510,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2408,Z3801⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R (R Z5417 u63 63) u127 127),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1614,Z6868,Z1614,Z1614⟩,Z2681,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z901,(R Z5628 u109 109),Z901,Z901⟩,⟨(R u36 Z1838 36),Z7287,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R (R Z2925 u104 104) u128 128),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z1087,(R (R Z5787 u63 63) u127 127),Z1087,Z1087⟩,⟨(R u74 Z2175 74),Z7701,(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3472,(R Z5180 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5206,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1148 7),(R (R Z5825 u109 109) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2241 u123 123),(R Z7810 u104 104),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3570⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5346 u114 114),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u28 Z1396 28),Z6778,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u121 Z2547 121),Z3862⟩,⟨⟨(R u74 Z696 74),Z5469,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1706,Z6953,Z1706,Z1706⟩,Z2751,Z4654⟩,⟨⟨Z969,Z5708,Z969,Z969⟩,⟨(R Z1971 u104 104),Z7462,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),Z5098⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z5246 u63 63) u127 127),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1207,(R (R Z5852 u63 63) u127 127),Z1207,Z1207⟩,(R u12 Z2258 12),Z3677⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5376 u114 114),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u28 Z1412 28),(R Z6813 u104 104),(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2637,Z4148⟩,⟨⟨Z799,(R (R Z5502 u63 63) u127 127),Z799,Z799⟩,⟨Z1791,Z7199,Z1791,Z1791⟩,Z2825,Z4927⟩,⟨⟨Z999,Z5748,Z999,Z999⟩,⟨(R u71 Z2022 71),Z7586,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z3119 u92 92) u123 123) u128 128),Z5141⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5283,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1232,(R (R Z5872 u63 63) u127 127),Z1232,Z1232⟩,(R Z2318 u46 46),Z3741⟩,⟨⟨(R (R u74 Z490 74) u76 76),Z5400,(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R u62 Z1520 62),Z6856,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2666,Z4306⟩,⟨⟨(R u65 Z851 65),Z5612,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1826 36),Z7268,(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2878,Z4980⟩,⟨⟨(R u93 Z1051 93),(R Z5768 u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2112 121),Z7660,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3372,(R (R Z5164 u63 63) u127 127)⟩⟩,⟨⟨⟨Z291,Z5310,Z291,Z291⟩,⟨(R u74 Z1322 74),(R Z6726 u104 104),(R u74 Z1322 74),(R u74 Z1322 74)⟩,(R (R Z2452 u79 79) u127 127),Z3823⟩,⟨⟨(R u12 (R Z568 u10 10) 12),(R Z5435 u109 109),(R u12 (R Z568 u10 10) 12),(R u12 (R Z568 u10 10) 12)⟩,⟨Z1640,Z6872,Z1640,Z1640⟩,(R u36 Z2686 36),(R Z4530 u114 114)⟩,⟨⟨(R Z913 u114 114),Z5635,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1871,Z7337,Z1871,Z1871⟩,(R (R Z2930 u104 104) u128 128),Z5062⟩,⟨⟨(R Z1102 u54 54),(R Z5793 u109 109),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2189,(R Z7713 u104 104),Z2189,Z2189⟩,Z3503,(R (R Z5186 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5216 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2245,(R Z7823 u104 104),Z2245,Z2245⟩,Z3609⟩,⟨⟨(R u7 Z338 7),(R (R Z5351 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 (R u12 Z1400 12) 28),Z6787,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,(R Z2556 u114 114),Z3873⟩,⟨⟨(R u7 Z716 7),(R Z5473 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1724 36),Z7003,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2764,(R (R (R Z4692 u63 63) u114 114) u127 127)⟩,⟨⟨(R u28 Z975 28),(R Z5717 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1975,Z7475,Z1975,Z1975⟩,(R u62 (R u57 Z2972 57) 62),Z5117⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5266,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1217,(R Z5857 u114 114),Z1217,Z1217⟩,(R u36 (R u12 Z2262 12) 36),Z3712⟩,⟨⟨(R u65 Z427 65),(R (R Z5381 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1484 93),Z6821,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2645,Z4162⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z5507 u63 63) u127 127),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R Z1813 u100 100),Z7221,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2852,Z4933⟩,⟨⟨Z1009,(R (R Z5752 u63 63) u127 127),Z1009,Z1009⟩,⟨(R u36 Z2036 36),(R Z7607 u104 104),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z5147 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5288 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1265 121),Z6041,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u126 Z2388 126),Z3762⟩,⟨⟨(R u12 Z503 12),(R Z5405 u114 114),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u93 Z1580 93),Z6860,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2671,Z4330⟩,⟨⟨Z864,(R (R Z5616 u63 63) u127 127),Z864,Z864⟩,⟨(R u36 Z1830 36),Z7275,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2897,Z4987⟩,⟨⟨(R u93 Z1067 93),(R Z5776 u114 114),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2125 121),Z7667,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3384,(R (R (R Z5171 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨Z296,Z5316,Z296,Z296⟩,⟨(R u28 Z1347 28),Z6755,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R Z2477 u46 46) u64 64),Z3828⟩,⟨⟨(R u93 Z631 93),Z5440,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z6876 u104 104),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2710,Z4562⟩,⟨⟨Z926,(R Z5640 u114 114),Z926,Z926⟩,⟨Z1903,(R Z7383 u104 104),Z1903,Z1903⟩,(R u57 Z2940 57),Z5068⟩,⟨⟨Z1115,(R (R Z5801 u63 63) u127 127),Z1115,Z1115⟩,⟨Z2214,Z7721,Z2214,Z2214⟩,Z3519,(R (R Z5191 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20640 ok20640)
