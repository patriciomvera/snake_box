import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s29704 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117015862219309152) (lf 155653) (lf 155653)) (node (lf 3288670217) (lf 918839884214009920) (lf 3288670217) (lf 3288670217)) (node (lf 14966972615) (lf 1130522265537675312) (lf 14966972615) (lf 14966972615)) (lf 3178761)) (node (node (lf 42334217805837) (lf 8486511165991677591580) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494649641645491191824) (lf 8855473106447699329120) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526963769429) (lf 1103512765488545886) (lf 66526963769429) (lf 66526963769429)) (lf 3342667)) (node (node (lf 14295474325) (lf 9150620980841263448104) (lf 14295474325) (lf 14295474325)) (node (lf 1564735) (lf 1103486371706159116) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 7969660049559096819724) (lf 1892455) (lf 1892455)) (lf 3408255)) (node (node (lf 12953313437) (lf 9150449850652492824628) (lf 12953313437) (lf 12953313437)) (node (lf 5973352457) (lf 138004279803930) (lf 5973352457) (lf 5973352457)) (node (lf 132506789224625) (lf 7231979452087373643814) (lf 132506789224625) (lf 132506789224625)) (lf 981883683873701940))) (node (node (node (lf 1597575) (lf 8264898035527627112476) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 1008911876761583680) (lf 58827831877675) (lf 58827831877675)) (node (lf 132505178579089) (lf 1130522266477199422) (lf 132505178579089) (lf 132505178579089)) (lf 3227927)) (node (node (lf 81605370723245044590002182) (lf 810740295796162600) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080969475564830864) (lf 137999716098084) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1558297154224275482) (lf 6125012661583527231496) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408225)) (node (node (lf 14563860617) (lf 981879282807029804) (lf 14563860617) (lf 14563860617)) (node (lf 4362575921) (lf 855765300913094676) (lf 4362575921) (lf 4362575921)) (node (lf 9076843046387410583718) (lf 7231979442191768993812) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1008892087766876188)) (node (node (lf 3422904355) (lf 1008905279691817012) (lf 3422904355) (lf 3422904355)) (node (lf 120410416439491) (lf 134705745002532) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023651) (lf 1044939578563608618) (lf 2023651) (lf 2023651)) (lf 116557561364538))) (node (node (node (lf 11074084997) (lf 7527082315773431414812) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 1117004865827799116) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794259) (lf 1130534361507938372) (lf 1794259) (lf 1794259)) (lf 3244331)) (node (node (lf 5435957257) (lf 92366090747944) (lf 5435957257) (lf 5435957257)) (node (lf 134152566636692) (lf 1103473177297993736) (lf 134152566636692) (lf 134152566636692)) (node (lf 14832738461) (lf 7674638242969750470664) (lf 14832738461) (lf 14832738461)) (lf 3391851)) (node (node (lf 8043492070650799079562) (lf 8265096202707324796972) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 1130494776001740822) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 7674701301061115166742) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 92365687947275)) (node (node (lf 55528894341157) (lf 105560230330426) (lf 55528894341157) (lf 55528894341157)) (node (lf 130305886871749) (lf 1130522264866586662) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007253) (lf 1044943977952362558) (lf 2007253) (lf 2007253)) (lf 105562445217856))) (node (node (node (lf 1122313) (lf 7527136358968959959068) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 9150666041026793046100) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 138004280197194) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3473723)) (node (node (lf 3422773267) (lf 8043735271623384268840) (lf 3422773267) (lf 3422773267)) (node (lf 34638576050203) (lf 1103503963624030216) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321433) (lf 7969930263337716285448) (lf 15101321433) (lf 15101321433)) (lf 3408249)) (node (node (lf 4228112411) (lf 954862082686664756) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 1130534358420930582) (lf 1630279) (lf 1630279)) (node (lf 131957436235982) (lf 7969903251635556663322) (lf 131957436235982) (lf 131957436235982)) (lf 1008900883859898412)) (node (node (lf 6912548903) (lf 119853881704506) (lf 6912548903) (lf 6912548903)) (node (lf 5436465223) (lf 1130517867088445482) (lf 5436465223) (lf 5436465223)) (node (lf 2007261) (lf 1071984267817238596) (lf 2007261) (lf 2007261)) (lf 1080980468130512980)))) (node (node (node (node (lf 286739) (lf 136348770959460) (lf 286739) (lf 286739)) (node (lf 97318121824393) (lf 8265096213702441074752) (lf 97318121824393) (lf 97318121824393)) (node (lf 1712209) (lf 138004279984176) (lf 1712209) (lf 1712209)) (lf 3178765)) (node (node (lf 112710479126669) (lf 85769021325340) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030833321) (lf 9150666047623862812768) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711885013) (lf 5460866824533992112136) (lf 16711885013) (lf 16711885013)) (lf 3178833)) (node (node (lf 99516339626117) (lf 7084360466799689891884) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228341807) (lf 1130514566540247052) (lf 4228341807) (lf 4228341807)) (node (lf 1612349146651181126) (lf 5682272791614206427148) (lf 1612349146651181126) (lf 1612349146651181126)) (lf 756690508365234204)) (node (node (lf 1286289) (lf 8855355988668131672116) (lf 1286289) (lf 1286289)) (node (lf 58829174317131) (lf 1103478676735262756) (lf 58829174317131) (lf 58829174317131)) (node (lf 1085497268139327664) (lf 8781505954281794551846) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 98962757812231))) (node (node (node (lf 1335443) (lf 9150341751067296202780) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 1116998268758032448) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080978823360118928) (lf 1103512763341062206) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3375389)) (node (node (lf 1695889) (lf 8043591156435308150824) (lf 1695889) (lf 1695889)) (node (lf 483379) (lf 138002668888144) (lf 483379) (lf 483379)) (node (lf 9224371956933029609626) (lf 6493992579054663139336) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3514795)) (node (node (lf 118757323341960) (lf 94565114003500) (lf 118757323341960) (lf 118757323341960)) (node (lf 1597507) (lf 1130512368053829652) (lf 1597507) (lf 1597507)) (node (lf 132506789404841) (lf 7674728321559367811092) (lf 132506789404841) (lf 132506789404841)) (lf 1116978478823964700)) (node (node (lf 12013838499) (lf 98963160858676) (lf 12013838499) (lf 12013838499)) (node (lf 981896882577490058) (lf 1130496976098770982) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056403) (lf 7969903260431649685546) (lf 2056403) (lf 2056403)) (lf 9328951354))) (node (node (node (lf 13221601413) (lf 810733701544968220) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 1008922871475208276) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972369477) (lf 1103500669249847366) (lf 48933972369477) (lf 48933972369477)) (lf 3178801)) (node (node (lf 11879456909) (lf 7822284270745919422504) (lf 11879456909) (lf 11879456909)) (node (lf 4228276263) (lf 1103478674856214536) (lf 4228276263) (lf 4228276263)) (node (lf 15101321435) (lf 7674701293364533772296) (lf 15101321435) (lf 15101321435)) (lf 3309935)) (node (node (lf 1286173) (lf 9150539918246993887276) (lf 1286173) (lf 1286173)) (node (lf 5704884293) (lf 1103486372377247766) (lf 5704884293) (lf 5704884293)) (node (lf 15906480301) (lf 7305793441184017317910) (lf 15906480301) (lf 15906480301)) (lf 1080956278874701864)) (node (node (lf 99517145063587) (lf 981896874993221690) (lf 99517145063587) (lf 99517145063587)) (node (lf 130306155323589) (lf 1103512761730449446) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023655) (lf 7969930293024530235454) (lf 2023655) (lf 2023655)) (lf 105562445267008))) (node (node (node (lf 11342585993) (lf 864776897073512476) (lf 11342585993) (lf 11342585993)) (node (lf 4228243499) (lf 1080983764853358682) (lf 4228243499) (lf 4228243499)) (node (lf 14967054487) (lf 1103503968455868496) (lf 14967054487) (lf 14967054487)) (lf 3547567)) (node (node (lf 10403111059) (lf 8855392010868080934952) (lf 10403111059) (lf 10403111059)) (node (lf 11584825526706189451290) (lf 1103512759717183496) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1013431976714764496) (lf 1071984263790706696) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3506553)) (node (node (lf 6375858207) (lf 1035926877187293236) (lf 6375858207) (lf 6375858207)) (node (lf 15503777987) (lf 1130496975293464602) (lf 15503777987) (lf 15503777987)) (node (lf 1974385) (lf 7231871364596804927524) (lf 1974385) (lf 1974385)) (lf 1080958477629521964)) (node (node (lf 126455112851590) (lf 1117015860944044090) (lf 126455112851590) (lf 126455112851590)) (node (lf 6375989323) (lf 134705745051690) (lf 6375989323) (lf 6375989323)) (node (lf 25636487262) (lf 1044953874094030918) (lf 25636487262) (lf 25636487262)) (lf 1035947770123173978)))) (node (node (node (node (lf 1106053) (lf 136348770959466) (lf 1106053) (lf 1106053)) (node (lf 128104984289445) (lf 8855392024062220468288) (lf 128104984289445) (lf 128104984289445)) (node (lf 7584096337) (lf 1130511271360757822) (lf 7584096337) (lf 7584096337)) (lf 3211535)) (node (node (lf 7526974222789667537028) (lf 8855473069064303984668) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751733905) (lf 131948912394340) (lf 106114751733905) (lf 106114751733905)) (node (lf 2040025) (lf 7305577260705321746440) (lf 2040025) (lf 2040025)) (lf 3424597)) (node (node (lf 1237015) (lf 8264952087519248678956) (lf 1237015) (lf 1237015)) (node (lf 12886466718) (lf 1103503963892465676) (lf 12886466718) (lf 12886466718)) (node (lf 131407277777063) (lf 7231979437793722482700) (lf 131407277777063) (lf 131407277777063)) (lf 810733704162213916)) (node (node (lf 1581201) (lf 8855392017465150701620) (lf 1581201) (lf 1581201)) (node (lf 58829979607107) (lf 1103490771363348516) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 1044946175365038118) (lf 679987) (lf 679987)) (lf 1080962875676033076))) (node (node (node (lf 872488965) (lf 7822194192156302082076) (lf 872488965) (lf 872488965)) (node (lf 11476942986) (lf 1080969471202246720) (lf 11476942986) (lf 11476942986)) (node (lf 1728595) (lf 1103496271069052996) (lf 1728595) (lf 1728595)) (lf 3162407)) (node (node (lf 1695879) (lf 8855247895680004816936) (lf 1695879) (lf 1695879)) (node (lf 4094074917) (lf 1130480481410842632) (lf 4094074917) (lf 4094074917)) (node (lf 14832853205) (lf 7010510420318724866056) (lf 14832853205) (lf 14832853205)) (lf 3457381)) (node (node (lf 50031738740763) (lf 7822284272944942678060) (lf 50031738740763) (lf 50031738740763)) (node (lf 6644392003) (lf 1130525562193559572) (lf 6644392003) (lf 6644392003)) (node (lf 1117024664621465768) (lf 7010510428015306260502) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 864783491727163403)) (node (node (lf 15235080355) (lf 1116991671688314932) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 1130507971215212582) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 7305793463174249873470) (lf 1728691) (lf 1728691)) (lf 136348770959418))) (node (node (node (lf 73735) (lf 864776894657544220) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 9150593983432754987092) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486623764) (lf 138004280164422) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3424565)) (node (node (lf 14026940553) (lf 864783494545932328) (lf 14026940553) (lf 14026940553)) (node (lf 434217) (lf 1103489669972656136) (lf 434217) (lf 434217)) (node (lf 14967070879) (lf 7305793433487435923464) (lf 14967070879) (lf 14967070879)) (lf 3441009)) (node (node (lf 10537361557) (lf 1080958476085919788) (lf 10537361557) (lf 10537361557)) (node (lf 117111747289283) (lf 1130512368188047382) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584211051) (lf 7969741122048971030554) (lf 7584211051) (lf 7584211051)) (lf 810742500255236140)) (node (node (lf 99517145063557) (lf 1008922871206674490) (lf 99517145063557) (lf 99517145063557)) (node (lf 8707854109071898132676) (lf 1103486373719425066) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905708437720) (lf 7674737355146901635140) (lf 136905708437720) (lf 136905708437720)) (lf 1116998270033264704))) (node (node (node (lf 221195) (lf 918820092602056732) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 9150621008329054142554) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568621060294) (lf 1103512764549021776) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3342663)) (node (node (lf 46732801187861) (lf 981877084857778216) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124077) (lf 1130485979237498892) (lf 4094124077) (lf 4094124077)) (node (lf 7181492323) (lf 6124985642184786214924) (lf 7181492323) (lf 7181492323)) (lf 3391869)) (node (node (lf 1826975) (lf 7527136372163099492404) (lf 1826975) (lf 1826975)) (node (lf 5973270597) (lf 1130507970409906202) (lf 5973270597) (lf 5973270597)) (node (lf 202317723467824) (lf 7231979450987862016036) (lf 202317723467824) (lf 202317723467824)) (lf 864790093561856052)) (node (node (lf 2751782949) (lf 126450951569466) (lf 2751782949) (lf 2751782949)) (node (lf 7449862223) (lf 1130507971886301232) (lf 7449862223) (lf 7449862223)) (node (lf 3195139) (lf 1044953874765119568) (lf 3195139) (lf 3195139)) (lf 1117012563415990362)))) (node (node (node (node (lf 1597573) (lf 7084306414808068325404) (lf 1597573) (lf 1597573)) (node (lf 1044928033423917192) (lf 8486484164185122619456) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132505178595533) (lf 1130514569895690302) (lf 132505178595533) (lf 132505178595533)) (lf 3195157)) (node (node (lf 139271) (lf 8043555127638289121320) (lf 139271) (lf 139271)) (node (lf 864788446778294416) (lf 9150666050922397696102) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1794139) (lf 7231799291609604079624) (lf 1794139) (lf 1794139)) (lf 3391835)) (node (node (lf 1237141) (lf 9150395803058917769260) (lf 1237141) (lf 1237141)) (node (lf 1564830) (lf 1130534357749841932) (lf 1564830) (lf 1564830)) (node (lf 131407143297191) (lf 7969687075554907602964) (lf 131407143297191) (lf 131407143297191)) (lf 954848891969896476)) (node (node (lf 1335331) (lf 8855419039062914973748) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 1130517866685792292) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007267) (lf 7231979454286396899370) (lf 2007267) (lf 2007267)) (lf 1116991672963498036))) (node (node (node (lf 1409392645) (lf 774704904928591900) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 9150539935839179931724) (lf 26941055131661) (lf 26941055131661)) (node (lf 1745107) (lf 1103503967650562116) (lf 1745107) (lf 1745107)) (lf 3309863)) (node (node (lf 1140957193) (lf 954855485616898088) (lf 1140957193) (lf 1140957193)) (node (lf 99517816152213) (lf 1130485978969063432) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305037) (lf 7969741112153366380552) (lf 15101305037) (lf 15101305037)) (lf 3408231)) (node (node (lf 85232590957989897477251082) (lf 864785693569187884) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235326147) (lf 1130488178931875862) (lf 15235326147) (lf 15235326147)) (node (lf 136355549880488) (lf 7453250300183650320406) (lf 136355549880488) (lf 136355549880488)) (lf 981877086803935272)) (node (node (lf 55528357404707) (lf 981890277923356730) (lf 55528357404707) (lf 55528357404707)) (node (lf 1495239061920055308) (lf 1130514568285077542) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 958565) (lf 1044942878440718398) (lf 958565) (lf 958565)) (lf 981890281211904064))) (node (node (node (lf 1122439) (lf 85768618328092) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907596) (lf 1035944469642133588) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834406084) (lf 1130517869235929162) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211577)) (node (node (lf 1204243) (lf 8265060171711282511912) (lf 1204243) (lf 1204243)) (node (lf 991273) (lf 1130514566271811592) (lf 991273) (lf 991273)) (node (lf 193520556818520) (lf 7674737322161552801800) (lf 193520556818520) (lf 193520556818520)) (lf 3391859)) (node (node (lf 10537312397) (lf 1116987273641803820) (lf 10537312397) (lf 10537312397)) (node (lf 112163408068740) (lf 1103500666028621846) (lf 112163408068740) (lf 112163408068740)) (node (lf 110620845065368920025317422) (lf 7305766421785276301338) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 954857688062918700)) (node (node (lf 810740302977712260) (lf 1117009263874179130) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8707854107422429315212) (lf 1103490771766001706) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 25502318652) (lf 7969930296323065118788) (lf 25502318652) (lf 25502318652)) (lf 981901276328181844))) (node (node (node (lf 1269899) (lf 8486484144393913319452) (lf 1269899) (lf 1269899)) (node (lf 62126769446957) (lf 123152416669792) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568620961942) (lf 1103512765085892696) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3162443)) (node (node (lf 14295408787) (lf 9150593959243499175976) (lf 14295408787) (lf 14295408787)) (node (lf 4362575901) (lf 1130494775330652172) (lf 4362575901) (lf 4362575901)) (node (lf 1603345245797105700) (lf 7231790286609372577804) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3506557)) (node (node (lf 12819095703) (lf 864790091213045812) (lf 12819095703) (lf 12819095703)) (node (lf 5973270537) (lf 1130514567479771162) (lf 5973270537) (lf 5973270537)) (node (lf 132507191877809) (lf 1044928583178731558) (lf 132507191877809) (lf 132507191877809)) (lf 918833289090400308)) (node (node (lf 2751782921) (lf 136347495776314) (lf 2751782921) (lf 2751782921)) (node (lf 16040730831) (lf 1130514568956166192) (lf 16040730831) (lf 16040730831)) (lf 3350935) (lf 1035951068658057312))))) (node (node (node (node (node (lf 286725) (lf 131950455947364) (lf 286725) (lf 286725)) (node (lf 97318121824421) (lf 8855355995265201438784) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040714439) (lf 1103503966308384816) (lf 16040714439) (lf 16040714439)) (lf 3211529)) (node (node (lf 80999653353768227677749252) (lf 1008892085552283676) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494649641645491159056) (lf 9150621011627589025888) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8120901717) (lf 1130534363252768862) (lf 8120901717) (lf 8120901717)) (lf 3391821)) (node (node (lf 12147925125) (lf 1116985074618548264) (lf 12147925125) (lf 12147925125)) (node (lf 4362592315) (lf 1130507969470382092) (lf 4362592315) (lf 4362592315)) (node (lf 61029808365607) (lf 8191020978444014092300) (lf 61029808365607) (lf 61029808365607)) (lf 3441023)) (node (node (lf 1581215) (lf 8043699249423435006004) (lf 1581215) (lf 1581215)) (node (lf 1477229061658427460) (lf 1130534358689366042) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1085498367919587536) (lf 7305766428382346068006) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 981883684142137396))) (node (node (node (lf 1204363) (lf 756690506016423964) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 9150593972437638709312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132506252353681) (lf 1130525565012131902) (lf 132506252353681) (lf 132506252353681)) (lf 3277079)) (node (node (lf 1187979) (lf 7084360464600666636328) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 138000521404464) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 7010456377123196321800) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440993)) (node (node (lf 1220745) (lf 1008900880973905964) (lf 1220745) (lf 1220745)) (node (lf 1441187619047702576) (lf 1130507970007253012) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9076870068535266164902) (lf 7969849205141493235732) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 85771235967004)) (node (node (lf 6644129827) (lf 8855446060660679245876) (lf 6644129827) (lf 6644129827)) (node (lf 8043708269824413548682) (lf 138004279885860) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023635) (lf 8781505956480817807402) (lf 2023635) (lf 2023635)) (lf 119855827861562))) (node (node (node (lf 13221568645) (lf 7822230220953321111580) (lf 13221568645) (lf 13221568645)) (node (lf 11068316686594672508964) (lf 1117004865827848268) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1728707) (lf 1130514570432561222) (lf 1728707) (lf 1728707)) (lf 3309867)) (node (node (lf 5436219409) (lf 1080956277062320168) (lf 5436219409) (lf 5436219409)) (node (lf 516135) (lf 1130494775062216712) (lf 516135) (lf 516135)) (node (lf 8265136760400524181660) (lf 1044931879700398088) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3441003)) (node (node (lf 981871590655615114) (lf 954857685714108460) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8338874188302428700867) (lf 1130496975025029142) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630361895557480490) (lf 7969849206241004863510) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 92368305684520)) (node (node (lf 88253503491431971867082756) (lf 1080969471201902650) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 112713566560397) (lf 1130525563401519142) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007221) (lf 8781541996272953114686) (lf 2007221) (lf 2007221)) (lf 1035933476472012864))) (node (node (node (lf 2751602697) (lf 7822284264148849655836) (lf 2751602697) (lf 2751602697)) (node (lf 4228259887) (lf 9150593986731289870426) (lf 4228259887) (lf 4228259887)) (node (lf 14564352199) (lf 1130534361910591562) (lf 14564352199) (lf 14564352199)) (lf 3522875)) (node (node (lf 5570256915) (lf 8265096200508301541416) (lf 5570256915) (lf 5570256915)) (node (lf 32439015923739) (lf 1130525561388253192) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321425) (lf 1044949471886704648) (lf 15101321425) (lf 15101321425)) (lf 3424633)) (node (node (lf 6375596059) (lf 981883680853540916) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 1130493676758532122) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16108085454) (lf 1044949473094664218) (lf 16108085454) (lf 16108085454)) (lf 94567328940076)) (node (node (lf 88859811084653856798556166) (lf 1080983764853276730) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 1103500667370799146) (lf 6376005711) (lf 6376005711)) (node (lf 1941725) (lf 1044946177512521798) (lf 1941725) (lf 1941725)) (lf 1117009264881107028)))) (node (node (node (node (lf 548883) (lf 1117019160485757030) (lf 548883) (lf 548883)) (node (lf 128104984289447) (lf 954868680830386240) (lf 128104984289447) (lf 128104984289447)) (node (lf 6510223437) (lf 1103512762401538096) (lf 6510223437) (lf 6510223437)) (lf 3195149)) (node (node (lf 112711552868493) (lf 1080949679992897564) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751766673) (lf 126450951569508) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777877) (lf 6124949611188743929864) (lf 1777877) (lf 1777877)) (lf 3342673)) (node (node (lf 117110136348821) (lf 7527082324569524437036) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228341791) (lf 1103496267310956556) (lf 4228341791) (lf 4228341791)) (node (lf 1612349146651181094) (lf 7010456379322219577356) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 756690508633669660)) (node (node (lf 1581213) (lf 9150503893848021368884) (lf 1581213) (lf 1581213)) (node (lf 50032947060803) (lf 1130507971080994852) (lf 50032947060803) (lf 50032947060803)) (node (lf 958563) (lf 7305793449980110340134) (lf 958563) (lf 958563)) (lf 98965107015732))) (node (node (node (lf 1597587) (lf 6641602571436743295004) (lf 1597587) (lf 1597587)) (node (lf 94569476931722) (lf 1035933474525855808) (lf 94569476931722) (lf 94569476931722)) (node (lf 8855446076609906966672) (lf 1130534361105285182) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3490077)) (node (node (lf 1302667) (lf 8264952085320225423400) (lf 1302667) (lf 1302667)) (node (lf 12148170915) (lf 138003608412254) (lf 12148170915) (lf 12148170915)) (node (lf 9224362949183415074970) (lf 7674584199774221926408) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3375461)) (node (node (lf 1269787) (lf 1080958476085575724) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 1103496267847827476) (lf 5033730115) (lf 5033730115)) (node (lf 136904835915945) (lf 7674737328758622568468) (lf 136904835915945) (lf 136904835915945)) (lf 810740300963545128)) (node (node (lf 15235063971) (lf 1080962874132430900) (lf 15235063971) (lf 15235063971)) (node (lf 981897982089117834) (lf 1103478676869480486) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056371) (lf 7231979457584931782704) (lf 2056371) (lf 2056371)) (lf 9329000506))) (node (node (node (lf 11074183301) (lf 810733701947621404) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 8486511196778003169364) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 1130522267014070342) (lf 46734814781461) (lf 46734814781461)) (lf 3211569)) (node (node (lf 14026940557) (lf 8043645199630836695080) (lf 14026940557) (lf 14026940557)) (node (lf 4228177943) (lf 1130500272620437512) (lf 4228177943) (lf 4228177943)) (node (lf 15101321423) (lf 7969849198544423469064) (lf 15101321423) (lf 15101321423)) (lf 3342703)) (node (node (lf 15944730714125) (lf 9150566939844758159404) (lf 15944730714125) (lf 15944730714125)) (node (lf 6778626117) (lf 1130507970141470742) (lf 6778626117) (lf 6778626117)) (node (lf 131957301805228) (lf 7674728322658879438870) (lf 131957301805228) (lf 131957301805228)) (lf 1116985075625295912)) (node (node (lf 99517413499043) (lf 1035940071326974010) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912724033677) (lf 1130534359494672422) (lf 114912724033677) (lf 114912724033677)) (node (lf 2039929) (lf 1044949475510583358) (lf 2039929) (lf 2039929)) (lf 1080969472745799744))) (node (node (node (lf 756683911430455428) (lf 864776897476165660) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7449468971) (lf 1117012562409193562) (lf 7449468971) (lf 7449468971)) (node (lf 16577667271) (lf 1130525566220091472) (lf 16577667271) (lf 16577667271)) (lf 3211591)) (node (node (lf 12013756563) (lf 9150539916047970631720) (lf 12013756563) (lf 12013756563)) (node (lf 11584834533905444192282) (lf 1130534357481406472) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1859683) (lf 5534689831825006821388) (lf 1859683) (lf 1859683)) (lf 3187075)) (node (node (lf 1302683) (lf 98963160514612) (lf 1302683) (lf 1302683)) (node (lf 15503843527) (lf 1130500273828397082) (lf 15503843527) (lf 15503843527)) (node (lf 62129856716849) (lf 7674593222366639472676) (lf 62129856716849) (lf 62129856716849)) (lf 1116987274648551468)) (node (node (lf 126455045701766) (lf 7114358842) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449731147) (lf 138004279935018) (lf 7449731147) (lf 7449731147)) (node (lf 25636487230) (lf 1044957172628963398) (lf 25636487230) (lf 25636487230)) (lf 1035947770391609434)))) (node (node (node (node (lf 1138821) (lf 1117024658043895920) (lf 1138821) (lf 1138821)) (node (lf 128104447385737) (lf 9150539929242110165056) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223377) (lf 1103490773108179006) (lf 6510223377) (lf 6510223377)) (lf 3244303)) (node (node (lf 7527046280383705464964) (lf 9150620974244193681436) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607913) (lf 136347495776356) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101272277) (lf 7674512142180183867400) (lf 15101272277) (lf 15101272277)) (lf 3473749)) (node (node (lf 1252017190627065862) (lf 810742497637990444) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1573055) (lf 1130525561656688652) (lf 1573055) (lf 1573055)) (node (lf 128108608413863) (lf 7674701295563557027852) (lf 128108608413863) (lf 128108608413863)) (lf 85771235573788)) (node (node (lf 1843345) (lf 9150539922645040398388) (lf 1843345) (lf 1843345)) (node (lf 99739700883462732043010058) (lf 1130512369127571492) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1666395640378834994) (lf 1044949473899970598) (lf 1666395640378834994) (lf 1666395640378834994)) (lf 1116991671687872519))) (node (node (node (lf 1409359877) (lf 8043555121041219354652) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 1116998268758081600) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 1130517868833275972) (lf 6107603027) (lf 6107603027)) (lf 3211559)) (node (node (lf 1695903) (lf 9150395800859894513704) (lf 1695903) (lf 1695903)) (node (lf 4094074901) (lf 1103463281693196296) (lf 4094074901) (lf 4094074901)) (node (lf 14832853197) (lf 7231871349203642138632) (lf 14832853197) (lf 14832853197)) (lf 3506533)) (node (node (lf 50031738707987) (lf 8265006130714777223212) (lf 50031738707987) (lf 50031738707987)) (node (lf 13356277955) (lf 134705744871444) (lf 13356277955) (lf 13356277955)) (node (lf 131957033582760) (lf 7305658333195195957270) (lf 131957033582760) (lf 131957033582760)) (lf 918826692020633640)) (node (node (lf 12013887651) (lf 9150666023434607001652) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 1103489671985922086) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224480056518695862450) (lf 7453367415764194721854) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 918839886428602432))) (node (node (node (lf 188423) (lf 918820090991296540) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 116555346903124) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308434414017740820) (lf 1103512763877933126) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3473717)) (node (node (lf 1450129) (lf 8855301938875533361192) (lf 1450129) (lf 1450129)) (node (lf 991285) (lf 1103490769484300296) (lf 991285) (lf 991285)) (node (lf 1008928926708908190) (lf 7674728314962298044424) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457393)) (node (node (lf 10537361549) (lf 1116987273641754668) (lf 10537361549) (lf 10537361549)) (node (lf 117111747289221) (lf 1130514567211335702) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584211047) (lf 1044926383350136858) (lf 7584211047) (lf 7584211047)) (lf 94567328596012)) (node (node (lf 99517413499013) (lf 116554944118842) (lf 99517413499013) (lf 99517413499013)) (node (lf 8117504253868195217548) (lf 1130507971483648042) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1121531563521933528) (lf 7969885260326791331908) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 981896878281670732))) (node (node (node (lf 352267) (lf 9150503880653881835548) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 1080983764853407834) (lf 1450033) (lf 1450033)) (node (lf 999917878626533526) (lf 1130534362313244752) (lf 999917878626533526) (lf 999917878626533526)) (lf 3408201)) (node (node (lf 10182836931262867980292) (lf 9150566937645734903848) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4094124061) (lf 1130488178260787212) (lf 4094124061) (lf 4094124061)) (node (lf 15504007363) (lf 6272559594774731063308) (lf 15504007363) (lf 15504007363)) (lf 3416479)) (node (node (lf 10671579287) (lf 7822284277342989189172) (lf 10671579287) (lf 10671579287)) (node (lf 4765294601) (lf 1103489671180615706) (lf 4765294601) (lf 4765294601)) (node (lf 132507192107241) (lf 7969849213937586257956) (lf 132507192107241) (lf 132507192107241)) (lf 864790088797028363)) (node (node (lf 22542605918217) (lf 1080990361923141690) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448523) (lf 1103489672657010736) (lf 14027448523) (lf 14027448523)) (node (lf 3227907) (lf 1044957173300052048) (lf 3227907) (lf 3227907)) (lf 1117012563684425818)))) (node (node (node (node (lf 1138823) (lf 7527028272577902870556) (lf 1138823) (lf 1138823)) (node (lf 1044931881915957384) (lf 981890278997311552) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 132506252353743) (lf 1103496270666399806) (lf 132506252353743) (lf 132506252353743)) (lf 3227925)) (node (node (lf 385041) (lf 8264916056523206393896) (lf 385041) (lf 385041)) (node (lf 1080969475564863656) (lf 1117024657037197418) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 52232909840411) (lf 7305586267904576503816) (lf 52232909840411) (lf 52232909840411)) (lf 3490139)) (node (node (lf 14563860629) (lf 864785690750566444) (lf 14563860629) (lf 14563860629)) (node (lf 1581121) (lf 1130485979774369812) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394310) (lf 7674593213570546450452) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 954848892238331932)) (node (node (lf 2617548835) (lf 9150566944242804670516) (lf 2617548835) (lf 2617548835)) (node (lf 113813212455107) (lf 1103500666968145956) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007251) (lf 7453340383171314171946) (lf 2007251) (lf 2007251)) (lf 105557411708935))) (node (node (node (lf 2483134469) (lf 9150359765465805717532) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898341) (lf 9150566957436944203852) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698586323) (lf 1130525565414785092) (lf 14698586323) (lf 14698586323)) (lf 3326247)) (node (node (lf 3288473613) (lf 981877083783774248) (lf 3288473613) (lf 3288473613)) (node (lf 134152566751396) (lf 1130488177992351752) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101304989) (lf 1044926382142177288) (lf 15101304989) (lf 15101304989)) (lf 3424615)) (node (node (lf 85232590957989897410068490) (lf 8855301941074556616748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 1103472078725873686) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 1044931880639922198) (lf 61030076604459) (lf 61030076604459)) (lf 1008898684568207400)) (node (node (lf 29140078370853) (lf 1008911876090232890) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724082885) (lf 1103496269055787046) (lf 114912724082885) (lf 114912724082885)) (node (lf 958549) (lf 8781532989073698357310) (lf 958549) (lf 958549)) (lf 1008911878707740736))) (node (node (node (lf 1237127) (lf 85769020981276) (lf 1237127) (lf 1237127)) (node (lf 1062944631225090188) (lf 9150621005030519259220) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406036) (lf 1103500669518282826) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3359035)) (node (node (lf 1543675923) (lf 918826689671823400) (lf 1543675923) (lf 1543675923)) (node (lf 8120705077) (lf 1103496267042521096) (lf 8120705077) (lf 8120705077)) (node (lf 193520556818512) (lf 7969885227341442498568) (lf 193520556818512) (lf 193520556818512)) (lf 3424627)) (node (node (lf 990878240020267148) (lf 9150666019036560490540) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 116561454579844) (lf 1130525562327777302) (lf 116561454579844) (lf 116561454579844)) (node (lf 132507192058063) (lf 7453340374375221149722) (lf 132507192058063) (lf 132507192058063)) (lf 954857688331354156)) (node (node (lf 810742502000967812) (lf 1008926169741606970) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8707854109071898083468) (lf 1130512369530224682) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056429) (lf 1044949475913236548) (lf 2056429) (lf 2056429)) (lf 1008922873824018516))) (node (node (node (lf 1400971) (lf 8855419025868775440412) (lf 1400971) (lf 1400971)) (node (lf 62126769446953) (lf 1080987063388242016) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568218308758) (lf 1130534362850115672) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3195211)) (node (node (lf 99516339626131) (lf 92366091092008) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094074925) (lf 1130496974353940492) (lf 4094074925) (lf 4094074925)) (node (lf 1603336999258325028) (lf 7305577262904345001996) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539325)) (node (node (lf 14966579351) (lf 8486367063997741006900) (lf 14966579351) (lf 14966579351)) (node (lf 5973352517) (lf 1130517866014703642) (lf 5973352517) (lf 5973352517)) (node (lf 132507057856721) (lf 7231916401692590342182) (lf 132507057856721) (lf 132507057856721)) (lf 918833285130780683)) (node (node (lf 3288670245) (lf 1117024657037197370) (lf 3288670245) (lf 3288670245)) (node (lf 13893198023) (lf 1103496269726875696) (lf 13893198023) (lf 13893198023)) (lf 3416479) (lf 123154631311456))))) (node (node (node (node (node (lf 548869) (lf 136348502524004) (lf 548869) (lf 548869)) (node (lf 92919941079177) (lf 9150503900445091135552) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040845519) (lf 1130525564072607792) (lf 16040845519) (lf 16040845519)) (lf 3227913)) (node (node (lf 81000833945388945089052676) (lf 8855446047466539712540) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751766697) (lf 1080987063388291168) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120967257) (lf 134706148212846) (lf 8120967257) (lf 8120967257)) (lf 3457357)) (node (node (lf 14295408773) (lf 9150666016837537234984) (lf 14295408773) (lf 14295408773)) (node (lf 4362592315) (lf 1103490769752735756) (lf 4362592315) (lf 4362592315)) (node (lf 56631493189671) (lf 1044916486805815308) (lf 56631493189671) (lf 56631493189671)) (lf 3473791)) (node (node (lf 1843359) (lf 8265060178308352278580) (lf 1843359) (lf 1843359)) (node (lf 1477229061658411016) (lf 1103473179177041956) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 1085498367919587504) (lf 7969849215037097885734) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1008905281637974068))) (node (node (node (lf 1335435) (lf 756690506419077148) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 105560230625344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069898670284) (lf 134705745215550) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3195163)) (node (node (lf 1187975) (lf 7527082322370501181480) (lf 1187975) (lf 1187975)) (node (lf 434227) (lf 138001460928574) (lf 434227) (lf 434227)) (node (lf 9224371956933029675210) (lf 7969687068957837836296) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473761)) (node (node (lf 1777813) (lf 94564711350316) (lf 1777813) (lf 1777813)) (node (lf 12953575601) (lf 1103489670777962516) (lf 12953575601) (lf 12953575601)) (node (lf 9076870067985174806694) (lf 1044939577087213588) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1080949681536499740)) (node (node (lf 11208532131) (lf 9150593965840568942644) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 1103512761596231716) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023603) (lf 1044942877098541098) (lf 2023603) (lf 2023603)) (lf 119856096297018))) (node (node (node (lf 10000375941) (lf 8043591149838238384156) (lf 10000375941) (lf 10000375941)) (node (lf 11068316684945203691532) (lf 9150666036628746534988) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1728659) (lf 1103496271203270726) (lf 1728659) (lf 1728659)) (lf 3457325)) (node (node (lf 9731940489) (lf 1116985074618155048) (lf 9731940489) (lf 9731940489)) (node (lf 516119) (lf 1103475376321282056) (lf 516119) (lf 516119)) (node (lf 1826911) (lf 7231979435594699227144) (lf 1826911) (lf 1826911)) (lf 3457387)) (node (node (lf 981870491076804746) (lf 8486457131592242069548) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1613893) (lf 1103478675795738646) (lf 1613893) (lf 1613893)) (node (lf 16175177933) (lf 1044939577221431318) (lf 16175177933) (lf 16175177933)) (lf 1035920282600914984)) (node (node (lf 88255274414891845003001860) (lf 1116998268757737530) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121509793849485) (lf 134705745018918) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712130791) (lf 7969903271426765963326) (lf 16712130791) (lf 16712130791)) (lf 105560230330375))) (node (node (node (lf 9740061023700435124228) (lf 8043645193033766928412) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449485359) (lf 1035947767908565082) (lf 7449485359) (lf 7449485359)) (node (lf 14967054535) (lf 1103500669920936016) (lf 14967054535) (lf 14967054535)) (lf 3350935)) (node (node (lf 10403094675) (lf 954855486690852904) (lf 10403094675) (lf 10403094675)) (node (lf 11584834534455804051498) (lf 134705744773128) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101305041) (lf 1044953869933281288) (lf 15101305041) (lf 15101305041)) (lf 3449251)) (node (node (lf 4228112407) (lf 1008905279020417076) (lf 4228112407) (lf 4228112407)) (node (lf 13893165251) (lf 1130494776270176282) (lf 13893165251) (lf 13893165251)) (node (lf 131957436235982) (lf 8781623041275036631066) (lf 131957436235982) (lf 131957436235982)) (lf 1035922481624170540)) (node (node (lf 92370185240710) (lf 1117012562409111610) (lf 92370185240710) (lf 92370185240710)) (node (lf 7449747535) (lf 1130522265135022122) (lf 7449747535) (lf 7449747535)) (node (lf 137455329968348) (lf 7969930297422576746566) (lf 137455329968348) (lf 137455329968348)) (lf 1117009265149542484)))) (node (node (node (node (lf 548899) (lf 1117019160754192486) (lf 548899) (lf 548899)) (node (lf 128104447402121) (lf 8486457142587358347328) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965261) (lf 1130534360165761072) (lf 7583965261) (lf 7583965261)) (lf 3244301)) (node (node (lf 112711552966797) (lf 1116978477548732444) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607917) (lf 1080990361923141732) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950553) (lf 6124985639985762959368) (lf 16711950553) (lf 16711950553)) (lf 3375445)) (node (node (lf 117110136283269) (lf 7822230229749414133804) (lf 117110136283269) (lf 117110136283269)) (node (lf 516155) (lf 1130517865075179532) (lf 516155) (lf 516155)) (node (lf 128108608643271) (lf 7969687071156861091852) (lf 128108608643271) (lf 128108608643271)) (lf 774704907143184412)) (node (node (lf 1843357) (lf 8265096207105371308084) (lf 1843357) (lf 1843357)) (node (lf 58829979623499) (lf 1103489671851704356) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 7674728331454972461094) (lf 811091) (lf 811091)) (lf 98962757812235))) (node (node (node (lf 1597603) (lf 774704901707366428) (lf 1597603) (lf 1597603)) (node (lf 11544125578) (lf 8855473088855513284672) (lf 11544125578) (lf 11544125578)) (node (lf 1080987069898670224) (lf 1103490773510832196) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3178789)) (node (node (lf 1695883) (lf 810740298614734888) (lf 1695883) (lf 1695883)) (node (lf 12148170899) (lf 138004682154094) (lf 12148170899) (lf 12148170899)) (node (lf 9224371956382669815962) (lf 1044925282630533128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391845)) (node (node (lf 50029725442067) (lf 1116987273641410604) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033746499) (lf 1130517865612050452) (lf 5033746499) (lf 5033746499)) (node (lf 136905372803241) (lf 7231862349700968775702) (lf 136905372803241) (lf 136905372803241)) (lf 92368305340456)) (node (node (lf 11476983971) (lf 1116991671688265780) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1130500274633703462) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 7674701315354766327856) (lf 1859795) (lf 1859795)) (lf 136348502523962))) (node (node (node (lf 13221666949) (lf 8855247889082935050268) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 1008922871877861460) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933972254741) (lf 1130525565549002822) (lf 48933972254741) (lf 48933972254741)) (lf 3244337)) (node (node (lf 1187977) (lf 8265006128515753967656) (lf 1187977) (lf 1187977)) (node (lf 1396149972701069334) (lf 1103486371437723656) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 15101321375) (lf 1044939576281907208) (lf 15101321375) (lf 15101321375)) (lf 3375473)) (node (node (lf 33537051025429) (lf 1008900881242652716) (lf 33537051025429) (lf 33537051025429)) (node (lf 6778691653) (lf 1103489670912180246) (lf 6778691653) (lf 6778691653)) (node (lf 1957999) (lf 7674737329858134196246) (lf 1957999) (lf 1957999)) (lf 1116985074618007563)) (node (node (lf 99517413531813) (lf 112157300195386) (lf 99517413531813) (lf 99517413531813)) (node (lf 121509793800333) (lf 1130500274902138922) (lf 121509793800333) (lf 121509793800333)) (node (lf 206716307144792) (lf 8781587032269226901566) (lf 206716307144792) (lf 206716307144792)) (lf 1116998269764829248))) (node (node (node (lf 1138699) (lf 9150449837458353291292) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 1035947768177016922) (lf 4228243495) (lf 4228243495)) (node (lf 14564253847) (lf 134705745363024) (lf 14564253847) (lf 14564253847)) (lf 3227975)) (node (node (lf 7748434236364146507923) (lf 8265123222106065813544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575931) (lf 1103463281961631756) (lf 4362575931) (lf 4362575931)) (node (lf 6913040483) (lf 5682263784414951669772) (lf 6913040483) (lf 6913040483)) (lf 3219847)) (node (node (lf 1302679) (lf 1080962874132086836) (lf 1302679) (lf 1302679)) (node (lf 1035941177349128326) (lf 855768599447978010) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 202317723713616) (lf 1044926384021225508) (lf 202317723713616) (lf 202317723713616)) (lf 1116987274916986924)) (node (node (lf 1384489) (lf 131948912345146) (lf 1384489) (lf 1384489)) (node (lf 6375989319) (lf 1130534359763107882) (lf 6375989319) (lf 6375989319)) (node (lf 25636356158) (lf 1071984267951456326) (lf 25636356158) (lf 25636356158)) (lf 119855827992666)))) (node (node (node (node (lf 1204357) (lf 1117024658312331376) (lf 1204357) (lf 1204357)) (node (lf 128104984289417) (lf 8265123235300205346880) (lf 128104984289417) (lf 128104984289417)) (node (lf 101553901350691461298487312) (lf 1130512370872401982) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3293455)) (node (node (lf 7527046286980976582794) (lf 1116978477548781596) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132503030800529) (lf 1117024657037197412) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711885013) (lf 6051207670890045292552) (lf 16711885013) (lf 16711885013)) (lf 3490133)) (node (node (lf 1237139) (lf 810742498040643628) (lf 1237139) (lf 1237139)) (node (lf 12886466718) (lf 134705744805900) (lf 12886466718) (lf 12886466718)) (node (lf 131407143526599) (lf 7969849200743446724620) (lf 131407143526599) (lf 131407143526599)) (lf 864776899422322716)) (node (node (lf 1843393) (lf 8265123228703135580212) (lf 1843393) (lf 1843393)) (node (lf 99740291179273090748661770) (lf 1130514568150859812) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 1044957170481479718) (lf 2023669) (lf 2023669)) (lf 1116991672695062580))) (node (node (node (lf 2483101701) (lf 8264916049926136627228) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 9150666030031676768320) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933443) (lf 1103500669115629636) (lf 5704933443) (lf 5704933443)) (lf 3227943)) (node (node (lf 927828394321723526) (lf 864783491727310888) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 3557072917) (lf 1130484879457419272) (lf 3557072917) (lf 3557072917)) (node (lf 14832853149) (lf 7305658325498614562824) (lf 14832853149) (lf 14832853149)) (lf 3539301)) (node (node (lf 85231410240267290920763402) (lf 864785693166534700) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 138004279754772) (lf 13624713411) (lf 13624713411)) (node (lf 136355080093864) (lf 7969741119849947774998) (lf 136355080093864) (lf 136355080093864)) (lf 954855489039663144)) (node (node (lf 15235113123) (lf 918839882200645690) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920104516) (lf 1103490771497566246) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007157) (lf 7674728344649111994430) (lf 2007157) (lf 2007157)) (lf 954868683179196480))) (node (node (node (lf 319495) (lf 954848888547131420) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 1080980466318475348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308436063486509076) (lf 1130534361642156102) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3522869)) (node (node (lf 1712273) (lf 9150449844055423057960) (lf 1712273) (lf 1712273)) (node (lf 532521) (lf 1130512367248523272) (lf 532521) (lf 532521)) (node (lf 1843297) (lf 7969876220142187741192) (lf 1843297) (lf 1843297)) (lf 3482023)) (node (node (lf 14832345243) (lf 1035922479409578028) (lf 14832345243) (lf 14832345243)) (node (lf 116561924366530) (lf 1103496267982045206) (lf 116561924366530) (lf 116561924366530)) (node (lf 7449960551) (lf 7010528444612839030810) (lf 7449960551) (lf 7449960551)) (lf 864785695515344940)) (node (node (lf 810742502202319010) (lf 1035944469373550650) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8707800064226900869260) (lf 1103489672254357546) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905574121688) (lf 1044943978355015748) (lf 136905574121688) (lf 136905574121688)) (lf 1117004866834595916))) (node (node (node (lf 614411) (lf 9150539909450900865052) (lf 614411) (lf 614411)) (node (lf 35737416605737) (lf 1117012562409242714) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568621060246) (lf 1130525566756962392) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3457353)) (node (node (lf 10182981059645083369476) (lf 1008898682622050344) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362575925) (lf 1130493675819008012) (lf 4362575925) (lf 4362575925)) (node (lf 15504007331) (lf 6493920523659648335884) (lf 15504007331) (lf 15504007331)) (lf 3441021)) (node (node (lf 12819095707) (lf 8043645206227906461748) (lf 12819095707) (lf 12819095707)) (node (lf 5973352519) (lf 1130511268944838682) (lf 5973352519) (lf 5973352519)) (node (lf 132507192074449) (lf 1044949473765752868) (lf 132507192074449) (lf 132507192074449)) (lf 864790093830291508)) (node (node (lf 3288670247) (lf 1117019159478976570) (lf 3288670247) (lf 3288670247)) (node (lf 14027448519) (lf 1103490772168654896) (lf 14027448519) (lf 14027448519)) (node (lf 3252619) (lf 1071984268622544976) (lf 3252619) (lf 3252619)) (lf 123154362826848)))) (node (node (node (node (lf 1204359) (lf 7822176177757792567324) (lf 1204359) (lf 1204359)) (node (lf 1044931881915941000) (lf 9150566950839874437184) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 132506252353741) (lf 1130517868430622782) (lf 132506252353741) (lf 132506252353741)) (lf 3162391)) (node (node (lf 647199) (lf 774711501998358568) (lf 647199) (lf 647199)) (node (lf 1080961228892078224) (lf 137997837049864) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 50033349713947) (lf 7674521149379438624776) (lf 50033349713947) (lf 50033349713947)) (lf 3539291)) (node (node (lf 1237129) (lf 918828887084318764) (lf 1237129) (lf 1237129)) (node (lf 35738356260913) (lf 1130488178797658132) (lf 35738356260913) (lf 35738356260913)) (node (lf 9076870068535266394278) (lf 8191102047635353419796) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 981870490002604060)) (node (node (lf 2885984291) (lf 1008905279289163828) (lf 2885984291) (lf 2885984291)) (node (lf 120410416455883) (lf 1103503965503078436) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007219) (lf 7674701312056231444522) (lf 2007219) (lf 2007219)) (lf 105562176487482))) (node (node (node (lf 2483200005) (lf 810733698726395932) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 9150593979034708475980) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 134705745264708) (lf 14295916739) (lf 14295916739)) (lf 3162411)) (node (node (lf 5435957261) (lf 1008898681950650408) (lf 5435957261) (lf 5435957261)) (node (lf 134152566751380) (lf 1103472077786349576) (lf 134152566751380) (lf 134152566751380)) (node (lf 14832804045) (lf 1044928581165465608) (lf 14832804045) (lf 14832804045)) (lf 3457383)) (node (node (lf 120407194837147) (lf 9150449846254446313516) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161600707) (lf 1130493676490096662) (lf 14161600707) (lf 14161600707)) (node (lf 58830516477995) (lf 7231979443291280621590) (lf 58830516477995) (lf 58830516477995)) (lf 1008898684836642856)) (node (node (lf 55528357437477) (lf 105559827677242) (lf 55528357437477) (lf 55528357437477)) (node (lf 121510062301387) (lf 1130517866820010022) (lf 121510062301387) (lf 121510062301387)) (node (lf 958517) (lf 7674737351848366751806) (lf 958517) (lf 958517)) (lf 1008911878976176192))) (node (node (node (lf 1368199) (lf 1080949679992553500) (lf 1368199) (lf 1368199)) (node (lf 1062946280693858444) (lf 1080980466318524500) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9002984002601856041108) (lf 1130522267282505802) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3391803)) (node (node (lf 1812111379) (lf 8855355982071061905448) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058732654632) (lf 1130517864806744072) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 193520556769360) (lf 1044943974328483848) (lf 193520556769360) (lf 193520556769360)) (lf 3252619)) (node (node (lf 1302559) (lf 864790088797077556) (lf 1302559) (lf 1302559)) (node (lf 954875284410613892) (lf 134705744887830) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131957436235982) (lf 7969849208440028119066) (lf 131957436235982) (lf 131957436235982)) (lf 981879286095626284)) (node (node (lf 810742502202318980) (lf 119853479051322) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1695823) (lf 1130514568553513002) (lf 1695823) (lf 1695823)) (node (lf 2056413) (lf 1044953873959813188) (lf 2056413) (lf 2056413)) (lf 1008922874092453972))) (node (node (node (lf 1663115) (lf 9150566931048665137180) (lf 1663115) (lf 1663115)) (node (lf 91880723694654925561987088) (lf 1117015860944076896) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1777753) (lf 134705745477726) (lf 1777753) (lf 1777753)) (lf 3244363)) (node (node (lf 117110136283283) (lf 1080956277062664232) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074909) (lf 1130500272888872972) (lf 4094074909) (lf 4094074909)) (node (lf 13134604253569890156580) (lf 7453151215494289850380) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3359103)) (node (node (lf 14966841503) (lf 864790091615698996) (lf 14966841503) (lf 14966841503)) (node (lf 5436383241) (lf 1130525562596212762) (lf 5436383241) (lf 5436383241)) (node (lf 132507057856689) (lf 7674638259462424887334) (lf 132507057856689) (lf 132507057856689)) (lf 954862086109429812)) (node (node (lf 26940786647049) (lf 7822338327135587500096) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972619) (lf 1130517867491098672) (lf 14966972619) (lf 14966972619)) (lf 3482023) (lf 1080987064931844192))))) (node (node (node (node (node (lf 548871) (lf 136347495727115) (lf 548871) (lf 548871)) (node (lf 128104447402149) (lf 8043735284817523802176) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297862) (lf 134705745100848) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3293449)) (node (node (lf 81000834017446539126980612) (lf 9150593952646429409308) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390276241) (lf 1117015860944126048) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101272277) (lf 138004683096174) (lf 15101272277) (lf 15101272277)) (lf 3490125)) (node (node (lf 14295670933) (lf 810742494819418156) (lf 14295670933) (lf 14295670933)) (node (lf 532543) (lf 1130512367516958732) (lf 532543) (lf 532543)) (node (lf 61029808136231) (lf 8781316788803793485836) (lf 61029808136231) (lf 61029808136231)) (lf 3506559)) (node (node (lf 15101075615) (lf 918833286741590068) (lf 15101075615) (lf 15101075615)) (node (lf 1663051) (lf 1130494776941264932) (lf 1663051) (lf 1663051)) (node (lf 1085498367919390896) (lf 1044939578295173158) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1008905281906409524))) (node (node (node (lf 1597579) (lf 8855193845887406506012) (lf 1597579) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 1080969471202197568) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1008921229322190992) (lf 138004280098878) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3244315)) (node (node (lf 1302673) (lf 7822230227550390878248) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 138001997799494) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675162) (lf 6125057697579801018376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490145)) (node (node (lf 1777801) (lf 1035922479140782124) (lf 1777801) (lf 1777801)) (node (lf 12953567408) (lf 1103490770289606676) (lf 12953567408) (lf 12953567408)) (node (lf 136905372803303) (lf 7305793440084505690132) (lf 136905372803303) (lf 136905372803303)) (lf 1116978478555529244)) (node (node (lf 11476967587) (lf 1035926877187637300) (lf 11476967587) (lf 11476967587)) (node (lf 981897982156300426) (lf 1130534359360454692) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056419) (lf 1044943976610185258) (lf 2056419) (lf 2056419)) (lf 123154631229498))) (node (node (node (lf 11074117765) (lf 8264952078723155656732) (lf 11074117765) (lf 11074117765)) (node (lf 11068316686594672459788) (lf 9150566961834990714964) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14698569923) (lf 1130517868967493702) (lf 14698569923) (lf 14698569923)) (lf 3522861)) (node (node (lf 1187981) (lf 7527136365566029725736) (lf 1187981) (lf 1187981)) (node (lf 319511) (lf 1130496974085505032) (lf 319511) (lf 319511)) (node (lf 6510338139) (lf 7305766411889671651336) (lf 6510338139) (lf 6510338139)) (lf 3285391)) (node (node (lf 981871590588432522) (lf 8855392013067104190508) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042021443) (lf 1130500273559961622) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175177901) (lf 8781505945485701529622) (lf 16175177901) (lf 16175177901)) (lf 92368305733672)) (node (node (lf 95119098552483) (lf 954875276826345530) (lf 95119098552483) (lf 95119098552483)) (node (lf 121510062301381) (lf 138004279902246) (lf 121510062301381) (lf 121510062301381)) (node (lf 2040055) (lf 1044946176975650878) (lf 2040055) (lf 2040055)) (lf 105562176831552))) (node (node (node (lf 11342520453) (lf 8265006121918684200988) (lf 11342520453) (lf 11342520453)) (node (lf 3154468903) (lf 119853881786458) (lf 3154468903) (lf 3154468903)) (node (lf 16577716441) (lf 1130522267685158992) (lf 16577716441) (lf 16577716441)) (lf 3522881)) (node (node (lf 14161191059) (lf 954855487093506088) (lf 14161191059) (lf 14161191059)) (node (lf 11584834534455804051482) (lf 138004279656456) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101272273) (lf 1044957168468213768) (lf 15101272273) (lf 15101272273)) (lf 3473785)) (node (node (lf 6375596055) (lf 98962757861428) (lf 6375596055) (lf 6375596055)) (node (lf 127007486173379) (lf 765696606900404250) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040902862) (lf 6494001601647080685604) (lf 16040902862) (lf 16040902862)) (lf 94567328989228)) (node (node (lf 1035920284480454790) (lf 123152013983802) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302214727) (lf 1130525563669954602) (lf 5302214727) (lf 5302214727)) (node (lf 7449862207) (lf 1044949476047454278) (lf 7449862207) (lf 7449862207)) (lf 1008926172627337306)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495776267) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121808009) (lf 954868681233039424) (lf 97318121808009) (lf 97318121808009)) (node (lf 62128917192781) (lf 1103489673596534846) (lf 62128917192781) (lf 62128917192781)) (lf 3162383)) (node (node (lf 6346382602072256233604) (lf 1035913683316555804) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132503030833297) (lf 1117019159478976612) (lf 132503030833297) (lf 132503030833297)) (node (lf 1843417) (lf 7231790284410349322248) (lf 1843417) (lf 1843417)) (lf 3391829)) (node (node (lf 7822230220957683957892) (lf 8043591158634331406380) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228341791) (lf 1103500665357533196) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777095) (lf 1044926382410612748) (lf 131407277777095) (lf 131407277777095)) (lf 810733703893778460)) (node (node (lf 15101075613) (lf 954862084163272756) (lf 15101075613) (lf 15101075613)) (node (lf 58829979639883) (lf 1130511269615927332) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 7674737338654227218470) (lf 811059) (lf 811059)) (lf 1035926879402246196))) (node (node (node (lf 7158066364012550996100) (lf 7084324429206577840156) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94569476931722) (lf 9150620994035402981440) (lf 94569476931722) (lf 94569476931722)) (node (lf 1080987069898653840) (lf 1130512371275055172) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3195173)) (node (node (lf 1302663) (lf 810740299017388072) (lf 1302663) (lf 1302663)) (node (lf 1482805) (lf 1103458883646619656) (lf 1482805) (lf 1482805)) (node (lf 15101305051) (lf 6494001586253917896712) (lf 15101305051) (lf 15101305051)) (lf 3424613)) (node (node (lf 50031738724379) (lf 7527136367765052981292) (lf 50031738724379) (lf 50031738724379)) (node (lf 5570650179) (lf 1103500665894404116) (lf 5570650179) (lf 5570650179)) (node (lf 136355549880550) (lf 1044925283570057238) (lf 136355549880550) (lf 136355549880550)) (lf 864783496492089384)) (node (node (lf 12013854883) (lf 9150620987438333214772) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 1103486373450989606) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 7969849220534656024624) (lf 1859763) (lf 1859763)) (lf 136347495383051))) (node (node (node (lf 13221798021) (lf 9150395794262824747036) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 8855446078252865290324) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308436063486623812) (lf 134705745281094) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3309873)) (node (node (lf 11879456905) (lf 864783494143279144) (lf 11879456905) (lf 11879456905)) (node (lf 532533) (lf 1130507969201946632) (lf 532533) (lf 532533)) (node (lf 14967070927) (lf 8781505937789120135176) (lf 14967070927) (lf 14967070927)) (lf 3408241)) (node (node (lf 1279055281468424212) (lf 9150593961442522431532) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 55531042086981) (lf 1103490770423824406) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856929895) (lf 1071984264730230806) (lf 62129856929895) (lf 62129856929895)) (lf 1116985075893731368)) (node (node (lf 95119098552453) (lf 1117004865827602490) (lf 95119098552453) (lf 95119098552453)) (node (lf 130305886822541) (lf 855777395541000234) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905708437736) (lf 1071984267414585406) (lf 136905708437736) (lf 136905708437736)) (lf 1116998268757737483))) (node (node (node (lf 106507) (lf 8265060165114212745244) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 8855473103149164445786) (lf 7449468967) (lf 7449468967)) (node (lf 14966907031) (lf 138004280246352) (lf 14966907031) (lf 14966907031)) (lf 3293511)) (node (node (lf 1220629) (lf 981877084455125032) (lf 1220629) (lf 1220629)) (node (lf 4094124085) (lf 1130484879725854732) (lf 4094124085) (lf 4094124085)) (node (lf 7181475939) (lf 6051198665889813790732) (lf 7181475939) (lf 7181475939)) (lf 3375485)) (node (node (lf 1564831) (lf 1116991671687921716) (lf 1564831) (lf 1564831)) (node (lf 5436399685) (lf 1103486372645683226) (lf 5436399685) (lf 5436399685)) (node (lf 202317723713584) (lf 1044931881579446308) (lf 202317723713584) (lf 202317723713584)) (lf 98965375107124)) (node (node (lf 26940786663461) (lf 136347495727162) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 855780694075883568) (lf 7449731143) (lf 7449731143)) (node (lf 3162371) (lf 1044949476315889738) (lf 3162371) (lf 3162371)) (lf 119856096428122)))) (node (node (node (node (lf 1335429) (lf 6641584557038233780252) (lf 1335429) (lf 1335429)) (node (lf 792726454291169416) (lf 981890278594658368) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 123709085573325) (lf 1103492972131467326) (lf 123709085573325) (lf 123709085573325)) (lf 3326223)) (node (node (lf 7527046286980775231620) (lf 9150666010240467468316) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607889) (lf 1117019159479009382) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711950553) (lf 7010438362724686807048) (lf 16711950553) (lf 16711950553)) (lf 3359067)) (node (node (lf 1302679) (lf 8855247897879028072492) (lf 1302679) (lf 1302679)) (node (lf 12886466718) (lf 138004279689228) (lf 12886466718) (lf 12886466718)) (node (lf 127008828350631) (lf 7010456383720266088468) (lf 127008828350631) (lf 127008828350631)) (lf 864776899690758172)) (node (node (lf 1008911880251736208) (lf 981883681524891700) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 99740291233317385855918090) (lf 1103496268921569316) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056437) (lf 1071984265803972646) (lf 2056437) (lf 2056437)) (lf 1116991671687872523))) (node (node (node (lf 4630585349) (lf 774704904525938716) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350187) (lf 954875278302806092) (lf 33538393350187) (lf 33538393350187)) (node (lf 5704933395) (lf 1130522266879852612) (lf 5704933395) (lf 5704933395)) (lf 3260711)) (node (node (lf 1187857) (lf 918826688061063208) (lf 1187857) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 1103464381204840456) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101305045) (lf 7674593206973476683784) (lf 15101305045) (lf 15101305045)) (lf 3359079)) (node (node (lf 85232590831888008332066826) (lf 8486367059599694495788) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 1130534358286712852) (lf 14161584323) (lf 14161584323)) (node (lf 1117024664621465768) (lf 1044926383081701398) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 954855489308098600)) (node (node (lf 1351717) (lf 954868679756480570) (lf 1351717) (lf 1351717)) (node (lf 1495237412451287052) (lf 1130512369261789222) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 991349) (lf 7969876249829001691198) (lf 991349) (lf 991349)) (lf 954868683447631936))) (node (node (node (lf 581639) (lf 1008892084880883740) (lf 581639) (lf 581639)) (node (lf 1062946280693907620) (lf 1117009263874310228) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307415701) (lf 1103496271471706186) (lf 119311307415701) (lf 119311307415701)) (lf 3424567)) (node (node (lf 14027202705) (lf 7822338313941447966760) (lf 14027202705) (lf 14027202705)) (node (lf 991297) (lf 1103492968507588616) (lf 991297) (lf 991297)) (node (lf 1585320401457315920) (lf 1044942874816839688) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359091)) (node (node (lf 86322065875085) (lf 9150620983040286703660) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284410613892) (lf 1130517865746268182) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449960527) (lf 7969759136447480545306) (lf 7449960527) (lf 7449960527)) (lf 918828891312324652)) (node (node (lf 774711505958748292) (lf 1080980466318344250) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8707854109071898132620) (lf 1130511270018580522) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056411) (lf 1044946177378304068) (lf 2056411) (lf 2056411)) (lf 1117004867103031372))) (node (node (node (lf 1155211) (lf 981870487385358364) (lf 1155211) (lf 1155211)) (node (lf 62125695672361) (lf 9150666044325327929434) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108004269683425430) (lf 134705745428568) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3490121)) (node (node (lf 12147925139) (lf 8855446054063609479208) (lf 12147925139) (lf 12147925139)) (node (lf 4362575917) (lf 1103473177566429196) (lf 4362575917) (lf 4362575917)) (node (lf 1603345245797105732) (lf 7010429357724455305228) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3473789)) (node (node (lf 14966579355) (lf 8265006135112823734324) (lf 14966579355) (lf 14966579355)) (node (lf 5436399625) (lf 1130512368456482842) (lf 5436399625) (lf 5436399625)) (node (lf 132507192074417) (lf 7453250308979743342630) (lf 132507192074417) (lf 132507192074417)) (lf 918833285130780679)) (node (node (lf 26940786663433) (lf 131948912394298) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966989007) (lf 1130512369932877872) (lf 14966989007) (lf 14966989007)) (lf 3318163) (lf 123154631262304)))) (node (node (node (node (lf 1335431) (lf 8043537106642709839900) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 1008911876358930496) (lf 1400875) (lf 1400875)) (node (lf 123709085556881) (lf 1103500668712976446) (lf 123709085556881) (lf 123709085556881)) (lf 3211543)) (node (node (lf 647215) (lf 9150359772062875484200) (lf 647215) (lf 647215)) (node (lf 1080969475564863632) (lf 137998105485324) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1558297154224275530) (lf 1044917586049024008) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3318163)) (node (node (lf 1777815) (lf 954857684640153644) (lf 1777815) (lf 1777815)) (node (lf 4362592305) (lf 1103472078591655956) (lf 4362592305) (lf 4362592305)) (node (lf 8781695141208057757862) (lf 1044926382947483668) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1008892087498440732)) (node (node (lf 2886000675) (lf 8486511179185817124916) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 1130525563267301412) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056439) (lf 7969849217236121141290) (lf 2056439) (lf 2056439)) (lf 105562444922938))) (node (node (node (lf 9463472261) (lf 7084360458003596869660) (lf 9463472261) (lf 9463472261)) (node (lf 33538393350181) (lf 112157300392012) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916691) (lf 1103512763743715396) (lf 14295916691) (lf 14295916691)) (lf 3195179)) (node (node (lf 3288473609) (lf 92365688094760) (lf 3288473609) (lf 3288473609)) (node (lf 1098977826827436180) (lf 1130493675550572552) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832803997) (lf 7231916385199915925512) (lf 14832803997) (lf 14832803997)) (lf 3359083)) (node (node (lf 711654513434574986) (lf 9150503889449974857772) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235342531) (lf 1103473178237517846) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098570) (lf 7305766419586253045782) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 92365687947271)) (node (node (lf 55528894308389) (lf 1035933474257109050) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912724082829) (lf 1103500667102363686) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040053) (lf 7969885257028256448574) (lf 2040053) (lf 2040053)) (lf 105562176782400))) (node (node (node (lf 1630343) (lf 1116978477548388380) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 1117009263874359380) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 1130525565817438282) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440955)) (node (node (lf 1812127763) (lf 9150503887250951602216) (lf 1812127763) (lf 1812127763)) (node (lf 33539064422427) (lf 1103500665089097736) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025179345) (lf 1044946173351772168) (lf 123710025179345) (lf 123710025179345)) (lf 3375481)) (node (node (lf 2080595991) (lf 918833285130829876) (lf 2080595991) (lf 2080595991)) (node (lf 116561924366468) (lf 138004279771158) (lf 116561924366468) (lf 116561924366468)) (node (lf 16108085478) (lf 7969885237237047148570) (lf 16108085478) (lf 16108085478)) (lf 1008900883591462956)) (node (node (lf 1368103) (lf 1035947767908483130) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 1103496269324222506) (lf 5436465227) (lf 5436465227)) (node (lf 2007277) (lf 1044957172494745668) (lf 2007277) (lf 2007277)) (lf 116557561544788))) (node (node (node (lf 1155085) (lf 1008892085149630492) (lf 1155085) (lf 1155085)) (node (lf 91882494582086001678942224) (lf 1035951066711900256) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510288981) (lf 138004280361054) (lf 6510288981) (lf 6510288981)) (lf 3293515)) (node (node (lf 12147990677) (lf 1116985074618499112) (lf 12147990677) (lf 12147990677)) (node (lf 4094009373) (lf 855760902866583564) (lf 4094009373) (lf 4094009373)) (node (lf 1603345245796859940) (lf 7674512144379207122956) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3383707)) (node (node (lf 1302685) (lf 8855301945472603127860) (lf 1302685) (lf 1302685)) (node (lf 5973254153) (lf 134705744920602) (lf 5973254153) (lf 5973254153)) (node (lf 132507057660081) (lf 1044931881713664038) (lf 132507057660081) (lf 132507057660081)) (lf 954862086377865268)) (node (node (lf 2751766537) (lf 918839883811356736) (lf 2751766537) (lf 2751766537)) (node (lf 16040714443) (lf 1103500667773452336) (lf 16040714443) (lf 16040714443)) (lf 3383707) (lf 1117015861950873696))))))
set_option maxRecDepth 524288 in
private def p29704 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18661198619064e27041838bf11eb62f4a7b1c1571d3a2dc45b583271ec30c7c4e04f5d8aa62a427adc2391eb5055e1868f571d123d645a58f611eba055a7b0cf591d123d7e1638b4a9e8f30641f58c2a8c3301e411641579d123d645a5805300f208cc2cb859f17623d7c5c58205034a081c1018acf045e173c5f88f4517a602fc11c80651606180c0ab86ed1646186406d8f47059e0b4c5194f5f9ebe05ac73b4f5f8b56165c0db82bb1eb201e4119859f005203941178b2317a60ad411a897d17e20b5c10585cf13613d767ac807904660b1c1938bb102d6080c75a822d17162c0c11e8bd29eb705ac75a8b029eb305d418c4f57861a3d5674e8b709ea706641174f4b861a3d2a58ec233056a3a0458e4f5186020c9c1018f4f85862d927a6c16b0316050a7a5c2f11e930aa41734e8982e63a227a3c0790bae055c59180f30292050c0a280a7002a023a0abc0790bae055a7a2c0790bae00c40198b031646055e072815702893d0e154830d05cd3a060638e808d3b198c334869d0941196e17385ff8bfe196a7a0c5750ac51bf637f86fd0bd93cfe30c86ed0c053cf65b4853b16f138867108aba9e7707d45e14f398bae176c70b84050b12158a79bc3f901693cd61bb8be09e6710142694f31865a003a792c3ed07d23c92797c0c51de118f6375863c9e5b175c5ee8e4b17b5181636e86049d6701540fb8eb29e57014c0894f298a762ee2793c5d707d60fbc792cbb91c962eda791c55105053c8637f865a9e3f02cc18c4f1d8bae01f472583a7160e0efc6234a2d9456154c516427f8c7e3b2c13f4f1b9772141c6214f198dda182a78bce8504fd382e2c985d91c161b5a78ac5b71e2717b4788c5d91c161bf2787ce010d553c36623846f18d53a662c98e990d553c2e72084f88deb1bd42ec4f0981963c1e023808e9e0b04745634f0380e601540cf8ee3044a18cc780c6ed0c7d3bfe1fa80b49dfb047456c4efb80aa3b8a77cc34b1c853bde08f84709deb183c37586089de702ec120827e9de301dc01f808e9ddf15444f848918bae29bc4f9812f11213a561f98e949ddb0fac1f78c428bf302842fc86169dd7184c0504ee98dba19b2773c05500ae2eda772c24f03b53b8e0cf81e29dc3141c76e4edf82f20c6274ac0770bae3a5276ec32d06c53b6e01482309db32fe47258bf69daf14ec196849b07313b5670b8c049d1301e47444ed39c963132768cb771c962de2713c0411c4d0a0614080a09d9f01040354ecd8c163b2e376864a9d9301f41f980b49d8f1b743104a2d946215545164ec580ba01aa327c5a90b3e11ea140c615050217de2fb864e9d8701c40398b689d0301dc0ac8e809d4b014c7524e8380ca028474186009d83062c18a4ebf82de02d25c7cb8f157e0dcc5c94ebd835a08c275dc6cd0add3ae628083629d6f0a140354ea383da0792318cea30c613ad60a98ea69d6700cc0324eb18dd618c2757cc8307be3a4a756c5d71c960f0c1df8c5518820dbc6394eab82de0c9418a4ea9807e01aa753c5d700f2050a752c0df0beb028430985f50c42044a751c6eb0c013a8637686189d3f05bc18a4e9d82de0c6274dc20b190d3a6637f86d69d2f01ec1164e95877e0e9a749ce1718e538fe03e8e3e9d2317dc31c4e8f9c9611ea746c7010d831bcc3604e8b8c7202842fb86149d13175c74441dd9c2e320a0eac1d5002e0772744c0e9028d3a1e13e8e8581421924741c6eb0c1d3a06022808e9cff175c1f683e91cfb31547258c62913702bc18c48998bae16a42cf8899098e226c24784749cf7017473cc1a503c91b4e382856f0bfb17f43694e038bd6380c2e64e778bae39d603c81468d47121420886a29ce706bc0d885b2892b125472b4e718b821792707c4850b991bc6097814e8bf717ec3788e0e9cdf17342db8e6d9cca1b82735c0d5032d17fe2ff86ef8dde1762730ce6709ad136e2ec84db1cc21bc2734c4d91ccf1a84732c5fb0de21762731c4910ba112262df84390912042c22d4e618de61a8272fc5c10872122c25f810108b5397625985e49cb7171c72cc4911caf16fc2e846db8db6164a72ac4210b0d1a4637286909ca70fdc728c0d50169149e2df85270b8a173a346c68d0d2f1bfc34b46518dca1942727c297016939362f4856d0dfa1bfc36646a38b9a135c217c6e30dca1a8a212c425015210ba1d1c33b0745392e03e83fb06760eaa724c5c30575391e1ba8cdc9c8b02b4058802e9c8716e427f8e418bb21abc37286f488e71724239805f07f60db271fc3fd075538f62c18e3b880a02d271cc4b907ad174e2e285d29c6f0f7c20a4e358932385c7104e3389720f6a718c0a5015e065a717c5490bc917562df85d49c5b138c715c3f7085938a602c80cf041e01aa713c059042601aa712c0d3053d388e07b81cb005d0e8e03e83fb074511e623c85a308e5139627285e49c432b6424d8ae29c3f11d423985c91c39384603e83351c2138761fa8e1b80be0ccc1b64e1987ea10b270bc17109c638561fb84d29c2701641fa836c9c230eec1f983a29c1f16dc2ec4e0d89821792705c6ff0ddd08ae0d6822a9c131b84356c6f30d59381e12185d90c8a1b5437b4e0589721792251c38d094537e628c8df89c071b7c700c6ff0df937fe21e843f005d37f61548dfb86060bb41724df9835a07aa2e6c5b70b9937de20684111479) (ReplayFast.packedGroup 6 0x382a7efc2811eca05ac7eec1431e7a2e0a7edc53b07313f662f38c629faf05c47eac5e717cd3e2e1348f8a9f2702cc05585d7070e0e9c1dd8f811f260dcc2f38c409f2705c47c94fd39f020fbc1f6817119053f4606f81129f9f0eac5ee4f819d1602cc2b1857905023e047c2c37718dd3a2e7458f851d3a2fc27e6c2ff1c153f2e13482e10016003409d839104513e167458c091d160a047c08c0d0bce30140bd82c5168d3ae62f38c049d1705ac1408f651d86057405980ab00a2175c74585671f02140428c8eb904c605c47c280a10c261b743368c511dba31841b1832907553e1662883ed18fd3ae674582811f0205bc6134e8b82d60a047b28ec302ba014474e8fbf1f0a05c45b88aa518562f4c611816d1f962d2c05080df0c223ae4376853b0936189433d8e8b02753f2e1f58fca9f0b05c40b68e9d1f0a179c1628b5a9f0b05b47c28b609f2702cc05585d71f253f2e2eb83f107de05c47694fc99c96317a7e3c2e31c153ae60ae8fb90142184c36e866d1d713bb67768c5507ce318a7e2cc2302f62d2a7e1c60f01413f0674a8c189f7f3e541318bd2850305b41404ed18bae0fa41f68ed09f7b30242878bf69f773dac5c04fb98bae0fa41f68c191c9630527dbcfb704de09c45d84fb7979609b46154fb586e63102769ced318bd3ece24d8bf89f630cd47d6c37316e93de62f38bd29eef0ddc60a4e8b87320b7e16f82e31f5d0b261648e0a8c2b14ec4f0428182e20a040b5815d0156014459c8b4116b601c47d68f770c2a2d0c118802d034e2cf40f98e8b16c209bc7d88b5f017e02e47bc8b469f6302cc05785010a0e0db45a84e8b850205ac59c817116b602ac0598615168608c45a081a7167a07cc7bb8fad00e2057402885670ac614047da8b5f04da3ec25afce8b03c51856140817116b63ddc5a08fad02d62ce4038815d016601441338fb316c2159c2b1850116be078c31c869f0c2a02847dac0bf01822d1c2bc8b5696bf07dc5a38f6b16bd3ece140817116b6179c7d8ce9d16953ebe19783311c153dae0598f6a9f5b02ac0cc819f04622d0a7d5c53b17a50a0616382809f531bcc36cc6d90b253e960cf82e10466088a792c58105413a3e0b88b7c85033a745d8830702e22f0c7928e9d176205ac5b2807102ba02cc05580510bae3e945e585630ad23a3c5d48231045a00b411983ab1772126c7d3828d175a02fc13182809f4f175c18689b89d1f05c45e181111d3a2ec40b58b650bae167c2d482e1030626e424d8e8f17713e960b88bc31d3a179c5d84fa380a207cc7d0c03500c93e7e302864c9f3b0e0460a846518413e6e28085669f332fb47ad8ba69f2f175c2cf85a900e601d47478bdc9f2b09a412f8bf09f27317c72583ab189a0cd41b98c3a9f2302cc1f383eb189a320c7c7c5190acd3e3629d8c5e9e4b175c7924f839f06159a7c5c27117d93e261628c18971f02cc05580610bae2e5472583ab066a2e3a75cc0b3015e02ac2eb8c191c960eac60a802d06523ae40f54f87858a2f4a7c2c2c518553e0e28c8c511f0302cc28885669cff0fc473f4f7f8bce2fb27bec58105393dee11982989ef3092c5784f778bae0fa41f68b531c962d427bacbf105962d1a7b9c3071381190e34f86429ee315dc2af4f6f9ede2e0a7adc1a71eb53dbe1708bec9edb069c12c46718cca19c2125c077049608b27b5c5770ac53da677a80a09e7f3cfc0794f67979a0b845f84f6580f63af27adc07b049208ba58ec5a70b3e2c727aac6050c193d3603982229e0f156c2d3859f0bb6146c1fa85829def1c0432ec6f30cb93a7e067806a9cc70ddc5bd468b80ee03241288f068bf317e4345417596b6179c5b0414382860c340ba489b9dee11ea0abcb7b06ee2dda0a1c89b02862ce408c8156915f15e42b141438f56175c457816b028522be0a881578b2e16ac0ab82bd12d5055e168815691370b140bace6302ae165c2eb85ab02ea2dc403c816b115e051c07282bc82eb07b444d831902ea05e459c82c71cf22d92731c5970b560aec457c1570b2e167c16c82d11cc626c234cc6f30d31055e2cb85d70b56055c3a38f4d11a23a7c0b5814701ca0b3c15e88ae9d3f055c4608f4d11a20c1474f8b709e9b3d6c7aa85d702ae1d1c7a64f5b82ae0c3446046e38dca1b8a7abc61501411a3e5b88e891695192e379868e82af055c30c8e9d0c963d5a48ac40308f5192e7ad8f650c96175c0b581471d6a00a407282310b2e16ac2ed825912720af416789148c972fc42eb831b02d6051c0a18eb5005203940a48b03164601bc05d80390106182c376864b04fa097c1188bd29ecb0c1c1938f609ec715ac4fb4f61861a27027abc6191d3a0c9c7ab4f5b8bb601ec03b82590ecd3d5e30c8b6b1d3a2dc47ab8f608c33055c7558f5b16e20c3430c4f5b9d1218641868b4b058e2ec47a8c20b184d18662cb85ab12520a144e083130c323a241838b4b058e0b3c5d8896b04060aea58ec51d0a4227ae20185628c330c1c5b84157963a3d6458e861902ae27ac76f8f5093d7165c2d5820316c60aec4f5896a9ea32ce41638b64963b055c7ad8b710f5608cc2cb85ab060e27041168b691ea22d8c15d823d12d62c745794f5b8b2e16ac2cf8e891eb627041838b4b059e0b5c163896b13f22ec415d82070b9d3d6e3d585d71e9918660ab8e9d0c323d8a4f5c1c113d5)) (q (ReplayFast.packedGroup 6 0x307276bc37d185d006e24d817500360fe42b1857518c2175c76b401b8036175c7988fcf00fa0eac19a8ffd06ee0dcc6194fcf80363f3a7e0c17506313cc600d849b07fe3fe200dc49b02ea175c00d83f90ac6319c76bc07d075600847c84c6787f2158c2ba8c60826701ec118801f1e61006e0ba85dd0bae176c00d807d07fe0e9c1d5802118cd006e00d849b1fce3164099837718863e3c584c2cb1771006e24d801b02ea176c02d8ed707f2158c2bc8f311f222f745fc80d5016a01dc584825904721d4a7c8c5d700fa3f041d34f318bb601ec1168231016a069c7fa4ed780b605d42ee85d70bb63e4424d8c591dae159c1bb8c430a1e318276bc49b0267316420183771885006e09881331dae05d47fb82e11e622f9c00f801b04613b5e76b83f902ea175c2b18ffb00fa0e9c1d584212003008405a4ed79dae3ff47ffc3771d3a30727fece9d1f013fee76b8fcf89363fe276bc49b0bae0b8476b801f0036008405882311f9d3fde18c8c229e6301c40ba85db05c22f9c03d8ebd045a3fb41188bc318be06640d3826d173e07cc01a8f3118d60fe47fb4f3180a203041ef8b5f0142140430885670dda100c2f88f3118993fe60ba8feb863230627e0c42101693b5e24d813100e205d42ed82e11f823b5c03d8ebd045a08c40cc81a71fda310c7f583f51fef158c05a85791feb032c12e4fed80f608c401685d707fe0eaa7f5c051188631645dc8b95080603041f1826d03e6159c2808b5e9f830b8424d817506c23f0406a83f905c62f747efc07d01693f0624d81750bba175c2ed82811f2301f41ff83a70756319e19a83db0c4f031c05a42e387f2169c2cf807b1d7a158c2b385750a410a061bb8c5882eb02cc0b58175017e02e4060828116d62bcc5bd8e95115e3f7a140c175018202e405f82810166175c0b781711f223c741718faf1f82189c6118c5f19060b8430a46279f820b8c0ba80b9018202cc7c88f1d02de175c7f589e10c4e179c633462782ba05ac1408f651d860b8c0b6816f1f8202cc0ba80bf01823e447d78ff70c4e1b743108b6101be3e827f5c17102da167c2d4847502de02cc1408175017e03047e082e1183a3d947b380a709ce10b47f2c581184d3f06059828102ea02fc0608f911f5e05c40b78fb39eca3fb27d7c5631f1e2fdc2bc8c4685c705d405c80c101663e4478e817102de02fc1408f8105c63f947f58f9102e202cc1408175017e02e406082e31fca3d9476b816f1f020b8429d81831ee50b8e2b18f8f05c6311a7c8c17102da2cc27c1cb191d2a31ca745cfeb18c52cf66118c1d1606126c7e04afb97ce2bec5f0849b1d2a2f72171c57915fa301474a8fb282eb0a040b580b30bae05d41718b771c963e3c7ef42e382ea3a2c0b582811eca3b0c0ae80b300a23e0c0b6816f02e23f4c7c880a10c221bb4312863f0cf63fe47c782e3026e3fd459e42e38bae3fe47258fed1fee3fcc06f813b05e60b841718aa518323ebc7ed4ff796c23fdc6154ff996a22f6c60a8ff781be0b8409d4ff5826e04e406f82e116953fce5a58b531fe33f2c7ed4f8d8bce3e327f6cfe917a5185e30b80a09f0705d4745816b05023d94761815d016601442eb816d02de05c47c08fd31dae3e4417080a10c221bb4312863f1f063f5c7258fe51fce3fb406f81349fdb3f847f5c5e718bd3f86170853b09361274113822915560bfc7f04fe796b6126c5a94fe59906126c73e4fd798aa179c6264fd596c20fac5a94f939eca2f6c7c78f929fa73f4c134826b182a3e3c6154fd39eca2f4c5ed8f8f1f153f1636e86211f4117ce36e85f29f273cb41f58bec971f3e2c5c74f918166175c7c98e7f189a3e447e44f938ac63e3c2bc8c4d07c6311a73ec5d71cf93e0e0ba828101663e0a7c0c5d7182a308c725849b18313b5e796849b17cd05d60ba8fe498cf14ec60c4b3d81be2d0a0bac17506c2167c2d48b3c971f2f4c1358c2a82eb05d47e98f8102d60a047b28ec302ba014408881791f8a2f4c615826b01421844376867b171e3b5c60c4b8f82ea02cc05585d707560dcc19a8c10967b05c423d4b3186c2193a0bacfd31f023a2c0b582811eca3b0c0ae80af00a23e2c05086110dda189431f8fe502da05c40ba8b31171e04d47f4800901ba037c1118b1b04663f9c7408b3d047a2bc25c7c2811eca05ac7b782e11fad05d67618b8f0276037c0ba4b8f9ede0b847ea4b31829205ac1408f651d863f4c0ae80511f023e2c0508fe502e205b47c986110dda18fc3128e8b025e3fa46338feb1fda2cc47f78233171d3fbe05980a7015617742eb85db011e025400c804907560f427f6c68b16632cc42f38b189fd701fc0a58b310bce2cda5c7c16b05023d947618223044e06745d3853b171d319e7c9837906ee04946334fe99faa2fb27f3c2031cf13f967c0816b016602ac2eb8fdf1f620eaa7f1c3ad074d3e8602881129f270a047b28f811f263f5c5f64f939f023e4c7ef816b05023d947618fd302ba01447c580a10c221bb431f82e11f42088c1198fe29f433e040b582811eca3b0c7e9815d00a23e2c050860f0dd6180474580af03323e840f24fe39f0205ac1408f651d863f4c0ae80511f16028430786eb0c020d8474580a7015e169c2cf8fa1053a07a42c0851a9f4301440f6820304163e845d14b3196b62cc458980df029604d27f0c1a30342) (ReplayFast.packedGroup 6 0x175c80681a10346134c113c37906ee317426f8c58834704b4134807102c2014405086110dda189431f867b201a068400d83f705010686170826902c201c424e8fcb0a760e5411487ab044e0eb4004819d03460684119813502920bfc0408e0b153e2a840238096a023159c2888588a01b40346318c670501403e2b185670aee1482806c12d04d201c40b080510142184c36e866d0c221bb431f862500363f2c1bb9008a017137c1bc8c7aa01305d402885d71fee134c1b183790a02159c63984df18f53fde1fb840518e504b600d812d0bae0ff403e83ab005a08c459ec3fd070e2cf4796412d8036175c7fb812d07ca0fac79ace1718b104b67fb827102c2006c03880510142184c36e8621025a3d941c58b9397b611bc7e88b4287173d941c58b3d82ea175c269837906ee2cf21c5cf6507ee3cd2096cff704e201c40b080510142184c36e862100360b24096838b1e362e4c7fdcc4308de0b2c5a94b9380360584138807100a2028430986dd0c423c6c24e8b929e3701445db846f1fa22d025c9c27100a2028403d81750bb608b41188233003e06640d3825d172610043134b938c261b7431a860f0dd61924316827100a22a9c5fb8b9303ee00d40e181e304fa0a9417a8ffa871709c4038816100a2028430986dd0c6a183c375860106c20e2c5dc8f1b17f207dc0f1800300c90e2e038805101420e2c8028bac97832f0426f8bbca00b01ec30786eb0c02014411881a7170e00d40fe806487170cb402880a10c261b743369004825b01ec03880510142006c0ba8f5b049608b41188233003e066409690070716310a803c40115eb034c05a438b8c221bb42f8860f0dd61824038805117262c1c01a838a825b01c402880a10c221bb42f8860f0dd6182457a80351dc22ee457c832d02593b86028850703e62d7a57ac6110dda17c430786eb0c1201c40288b9515ea0cb4018812d825a020a164c27100e2058402880a10c261b743368bdd17523b845ed846f05913b860288ee0a00b141c1b14ff7803622445f6807b1d7a2f2c7fb900198aa11bc7fec2cb16c13fde0ba85d706f20ddc63d8c731fd70fdc26f84d29fc7183c375860117da01ec75e8bcb1f463e62448c40511223d94756c5670a222faa448c175080a19047c088911d5a3f867da8c4317b60f7c1718c469f6b0d841f383e117ba0b8c62c4f8184c609b45d6489182ea1904202816100e2014405086130dba19b431a88911f023e6e7cd8be49f031014756c46f075230ee2ed85630ace143c099858897cb01445db8bdb17ee01ec11881f70332078a448c40500a222441968f9b06c52cf65f084df17c922461b08bdd05c60a02320c4050b4e167c2b185670aee148402f846f01a602d403d83a997520b261658b4280370ea400d809b8bae392c626837306ee30ec7088c6a8037006c1d48c8300e2317c16480b7017e02e40608c05162631ac7558c2304962f9c29d82e1013631fc105858111820a740ff8251173d026e05f8c0501722c4c1258be7018231ac04d8c831786067c11486410dba18d4448855313ee2aae2c08c7e9123026c02880631dc5140e292831d8a0e27c2164c3a918be05d47fb801b0752320c1f5807100a2058413880a10c221bb4312863f05923d945f3853b05c23f84114800902690b2600d83a919060fac038816100a209c405086110dda18fc5e182c917ce14ec170819f04510b261d48bc30036320c1f5807102c2014413880a1093a224460281f7059215ac6358c0503ee01ec0ba8051046204cc0cc83f516be141c62642c980f609c4050860f0dd6192455582831e2e0c74119822f03322d7c28182c8912301ec30886ed0be2183c3758609075201c4028824b045a08c45898233033200c41c5d00301060e2c096c12d001d0ea600d8feb0752224475680b901823a7459e4ead8752006c7f58891185609ac03e8e7f02c601c402885d70142183c37586091d5a3a745f88f8106ee30747fe8b3c9f0708e47f14ead80360ea47f58ead1123058c0388fb51122179c73f826900a2028430786eb0c12175c7258c55181a0ddc03e85d71f0631cc7fec23907e63f8e7f190029123179c4484fb5817203042f38f829d5b05d44478ead0bae392c1bb8eab1829223e03e85d7111d3ab60ba831918392bee19a80c907b522462eb8e4b18aa01f40ba837718e6223e1f980d720020eaa1d4c1751d5a0ea47b2831917a50ea67da801b1d5a30ac7f58afb07523edc132826f1d562eb21d4c5d700fa08c401683a9075a0eac1f9822d0466167c72585a70a4a39fc0b1807100a2176c050860f0dd6182434490031ffa092c0468587098e223c4488415177a141c623488f8aa2154c777812f111d30ae74e8c2a9f6b3ab47e08bd29eff3ed462a4ead9fd6006c57d8ead1eca3dfa57dc07d02ea02dc05f80b901822bec118801f016a0fcc5fe824b16193ab600d83011f6e3fac73f816300e20144050860f0dd618242f38eaca00700c40434ffd961a0ddc5834ead80fa01c42eb8bed045a08c4119802d034e0ea45d383ad1d5a00d40438b189fd7006c24d81751fb23faa7fdc5031c153fe61618bb89feb01f41ff85d7075600847c8cf910ac5006e7fa83f90036158c2ba8c7e9feb006c6358ff50ace006c1bb8c4d0a1e31fa7fac01b18d6100c1bb8c4c95fb02fc05c8afc9f9f08dc7054f3186ee))) (q (q (ReplayFast.packedGroup 6 0x4e411183ad010205241198095163114167db801b02ea175c2d3859f0a4a3f5c28285070fd229b44ef82e10bce15445f38c7514dd141630886ed0c7e18940b0801b00e2175c5568fe305c2067c09c813b0446277c07180e105fe14147054a9f800a2a7c7db8fff1fae0fd4811cc6b0bce31ca7ffc5a70b3e0d84292901f0036175c7ff90218a0e0c344ef4fff82c201c402880a10c221bb431f86250036175c6418aad18e63f8c1f98fd905c2067c4f081390276088c7cec53d01c603847e64a9f82c20014038805107fe0fe42018c59177a311c196826d0142184c36e866d06c60cbe2808a9f0abd0016002832f07ba0f841f283df1ffe39f2197c005065e01c402890211ffe3edc1bb8f9ca04310047bb4fa58cd63086376867a800b0cbc00d8175000a0f741f083e507be190473e400582c20cbc00d807102ea01442eb80050c823edc05086110c261bb436e86250c7e19ec310837718421a2478d805f1c9611bc1658ff30592034c71bc07b016930861bb8bb705962d442348e36960f01f41d346418bae31bc02f90070c820cc617087a4800b0cbc20084051f6e00141bb8bb6800b01c40b0805101421844376867b0c7e183c375860907fa1004056801b06ee0a046218fa5072e0e4c29d8005160d0cbe00d807100a2175c1bb832f1f8e0cc46118c1502c6392c60c90211f6e30ac05086110c261bb436e867b0c42406c0058381184211b40898b4aa043158c2bb8c269f8f175c1f183df1da50cc619783310586407a198c1750bae31bc2b1856700be392c2bb850118ea0cc45e38161003601c40ba80510bae09b405086110dda19ec6308beb07260ec41708b170f4a032405a433186622f1a63ac07b045a2e8e14780b4866300340b0807100a209b40508b5f0c2207cc3768c611746189431f8fcb1eb62faa197c377003601c402885d7015a0f7463a8c23154a30540b18e4b080630647db8c2b0142183c30886eb0dda1824312867b20360014005832f066204ec09b82f320423f1c5e95021849608b458182330762021a80dcfdb07262f4c1d8824b160531d61bb80510036406c1ee807102c23edc050901d1fae407c1c082cb0bce2d6c2368c74a03b1844376863f0c4a05840388e7d1fc63f2c80e501f9786179c5e5501d8c221bb433d862502c20f7405480ad003601c473e8fe307260b841d683af076204e46208b1902920124048501b82c20f74056807107fe100c6218bb704da028430786110dd61bb430486250c7e19ec7d28393000a3f2c583cbdb049608b45838233010d3e9613680a9015a01c41d683af076230bc583824b00922f6c7d2809293e72ea41258af8825b2c0c1258bd280373f0400d812d13e63bba80bc48f08ed3e7660a846f1696037c0af85f493e73f044f9801b025a3e727ffc5630aee3aac61349f38036175c0ba89f309a604b41bb8e9d06f23ffa777c5d71ddd3ffe60e84df18413bbe70b8c1c939b175c70b89cc93ef175c0ba84d313ee0ca4196822718bb175c5e0c07d075527de1f785d702ea134c028836306f2141c5e049f3825a006c20089f31d3a30524f9c12d00360fdc7ff49cd9d5630724e5c9cb0aa627da4e5ceef13e506862ee85db00fe0ec41eb89cd0aaa272a096c01b02ea175c09680b70172030480b80770342140c80c8e17098a3c341658bbc8a070fdc2008c468343006c09680b90182405c03b80bf202a404c17080b702ea175c28184d3203206841d383c318b9406602e80b48a07006c1fe8502a02f175c70b8b0c83430d842eb8c6f1c2e3164639853b034140562eb8e1717f9404e2eb8e1720232c341258be0a01f2fb41258b1898df169c2cf900e8a0704b406080b9017e006c1fb84051fee31645fe8b0d04962f84170853b034202fc0608bfd00c6230424ec20b18dd06861b085a70b3e140c5de412d834204b424e500d8bb610241f28ffb1cf9127603e85d700360ff41d583351c9630bc1be849c825b04b400d81a107c230ca7fdd0110ac530ce03e85d707fa0eac19a81751866134a7e8c4df186f0de41b98c36825b175c00d817503420ff4269807d07560cd41d383ad1c9604b4134816100e20144050860f0dd6182462e8c2f006e3cd45fb837d1e3a08e40434f3580fa175c1d5833500420e9c2ed888f016a03247194e378702312a62ec37718670de41b98c3709be30ca0d0c01b0bae06841ee81a318ba310c2378b091f1e318c1f28f3496132c245a94c5d803604b40d082e1071e175c0ba83dd09a60c1c0ca89c0893b385c62341a38bae05d41ee84d307ce089a0d0c12d04d2058400d807100a2028430886130dda1b74312863f0cf618840d1849d0342310c2378fd116a512760d1812d04d201c40b080510142184c36e862100360a043448c511e3612747fd4c519f1e159c2888c508d1301447e88c5c89ab3e3c2b1857718a112762eb801b02ea0a0426984d5025a09a4038816100a2028430986dd0c421844376863f0c1e1bac34482e1098a3c6c0cf8229071a0b2c62e849d1f7a15742b48e372003385c786cf0d16ad3ef6028850116be07dc7de4c5d98aa11bc5b0449d85020144050860f0dd61a2424e90011543158c2bc8a9f8aee31ba24ec5d702ea0a0426984d51c6e15a41c0856318f6119462a42818802101462a41a3825a09a4038816100a2028430886ed0cf618fc312801b02ea) (ReplayFast.packedGroup 6 0x15ac7258a72955b179c5e14aa780e201440fb8aa3860e3a1a36cce7d17da3dbc7e589e3081a0e4a29ec5a70b3e31542928c5089f7102400285db01c2161c1bb801b17e22fdc6068aad00f63af4071cbad1d7211bc7ba40e182ea0c641bb8409000a006c03880510bae1b6427d8f6517263efc20283ff0806058c5538c43182a2f6c05082e10c222784376853d0c4a18fc09d800901c603847e7822289f70ddc27d816102be058c60a89dd88de2d2a27dc3770db22a8c002807102ea13ec60a8bb1187609845e9819f1f7a159a27dc40906ee1b642a68005003601c402885d70bb6098c05086110dda189431f8e110b122f5c17089e102760df40048223046a3c9c4ef84f10a121adc37f86ab09f62772793c50f1f7a2eda5ebc0050812176c708858900e201441bb86d904c6028430986dd0c6a2a8c7498bdb00be143c1be836d06662f5a749c17518763e6a708c3770db2158c551c00500e20144202840302c62edc60a826d03ee028430786130dd61b743248635154614042af8be58ad20c1c1414aa3976e01447718be48db31534002801b00e205d402885d717e22fdc55181611c96100c61d8bf91f1e2f347b38bad1f02067c4f08fbd014214f44ef86110dda142431286b902761bcc07180e10db1320e2a88a6c98a315ac16f4c4b97e23ae46064b938bb63fea539cc190a7629ca556c5d71ece30344f089cd8aa2278a16fc5d714e61554537422797e2179c6064005803605d42eb8273000a01747b2822707ba0b7c4e68f931f5e39fc5568c2b07d61a2406b80b50aae1fba556ce7f003605d42eb84d505c230bc3d29006939b0b7c1ee836107ce0fb4344888f115e3bb2344c5d718d6316479a84d285bf0f742eb83e107ca0f7c7e38e7d09a63e3c79a8c42844f0b7c11381611d5627340b142279d56089c16f80051eca0174139801b00e205d402885031f5e3f4c05086130dba18846258689155a2e4a625cc1d1856035c4478c4a955b175c5564b939ef22fb2281c50307161fac5508aa98bce1352550cc1d07ea30523f5c38b18e60fd462a450597c20fd45ed438b87f2100c623422782ea0c6416f80051eca006c038817500a2175c2828aa1171e028430886130dda1b7433d866d15521fac04d84d31e6a0e2c113832d154a40223f5c07100a200147b282df0a0a2a845c780a100ba006c0ba85d70fd62ab617087a50bce02d406b8c728a0b0b7c0028f6500e201442828641171e028430886ed0cf60b7c32080051eca006c0388e9301360fdc1fe8ff7154a3162320c40507f231aa282c2df000a3d9400d807102ea01442828b8f01421844376867b0c822aa65e98c1d1856223c5528c188c8301c402880a10c221bb431f862505be006c2eb87eb05c227841b9813b0272179c620800901c603845568c731c22088c7ec82ff0a7a382a282c0710bae0ffc1fc8c59183a2aa42828be085bf0b7c0b0815f1d56058c5a5846f1eed0b7e7558641000a017400d807102ea01442eb83771fa6028430986dd0c420b7c62886891856308c60a8e4b200e286460c46899eca017400d81750bae135426986891e6a185417089e10f4a14ec8038c428c2b01445c944d58bae31345f38c831c960b8430a8c5e85bf01c40288641000a0ddc7e980a10c221bb433d8f650036175c26a8f2705bd135632084d50009026e00d807119062f9c04d8aa518bd3c9e32080051eca017400d812b02ea175c06980b50f4a179c7b747d387621f4a320ceab0c812a961968fda8c830ddc320816102c6100460a464186ee00147b28641171e006c03880510bae028430886ed0cf63c9c16fcaa517a630546158e4b183214ec80d82df13c13c9e0028f650c822e3c038805101420ddc204801b0bae176c80e85e71e4e0b844f0853b0aa215544f189df0b06144c62683fd18853c9e5f3840117b53a4e7b2838b17cd1fae2f38fe28c8300147b2801b00e201442eb840507fe100c0b18377182a2a9c5ed8c430a0b0b8413489e1014214f430886ed0c4a18fc09c813b0012038c0708fcd0445058e0b081631845001675580050a0a307406b801b02ea175c32088af18561fac60a805f1c96312e60c80b51433175c03d8fab0fdd1fae6158bb10bae169c2cf83610a0e14943f487eb016919060028505183a2ec400d85d70b4e167c1fa83f9182a1494615850714da15447f28a6e8a0b001400d81750bae14141ee8a190c823f246178e4b08de3f5462582cb1e4d312e2eb8e92985f175c1ee817509a63bb46238e1109be30bc1bf8c4a9f93175c1ee817509a60d841f78eed18e62a7e7088fd09433175c50c8e7f19060fbc1f58fc91fad28661ee85d718de158c725857918d60fa462c450582c2001400d807102ea01442828a190c823edc05086130dba19b43108a9f13ee3c6c282800514320584038805102ea006c3208fb70142184c36e866d0c422a7c4fb85d7098a0b2c8004a9f8bae05d42698c7320161a2250cc01b0bae169c2cf80ad07ee100420283fd1fee140c5de8c590a4a141c53689df0a760c142a882c9143229bc146822c8a0b001454f8aa1203e05840388051000a2a7c5508fb70142006c2eb850506c2392c7ff902705c23e344f0502780be05d4812c5e718d62f9c06b8e369fff0584038805101421844376867b0c7e189400d85d718e63f8c73e80d705c2067c7e583930f4a)) (q (ReplayFast.packedGroup 6 0xfbc1f58e1704e3175c76942278bae077209bc00b1cfe03842eb8c7318d60fbc1f58c2f1c963162099c00b000a05d40718bd302663cb41c383e911222f9a099c3ed1f6a2cf45f340e387ba3fb461d8fe081372ff40998bcc80173f0407180e1000a006c03880510bae0b8c04d8f651f7e028430886ed0c4a18fc33d8271059215741138c1d185630547258c19143214ec7ed8397001600341d68137044a052411982391606032c04a42278a063efc17180710bae0b844f087a5027604e41c5800901ba037c0a48223046608e411a8f1d044e3fcc2f3853b09aa11bc621455d859209c407082e300e20144071800501363d947df80a10c221bb433d860f0dd6182400d85d70aba30746158aa5183201f474a83f31f062c0a2aec2c904e20384171807100a2038c002809b1eca3efc05086130dba19b430886ed0c7e189400d85d705c227843d2813b0272002c00480dd0292088c1198239046a0e2c113855506c5089e59b8b19174e012c113438b8bae27842ed8587139a31ca164c27101c20b8c038805101c6001404d8f651f7e028430786eb0c92006c5f68bd31f7e175c193831f04023c8c50d427181c20b8c038805101c6001404d8f651f7e028430886ed0c7e189413882c9183a0fe42b38511184d0b2602e80e1000a006c03881750bae0b843d2813b0272002406e8149044608cc11c823505920fe42b380b50a22032c58b42c9965a2c345cc8b93009602a404742719eca2f841fc8eac8137038417180e3003601c402885d704e23edc050860f0c22184c37586ed0dba1804312863f0cf618d404d82c90716307460a8bb11856392c0fb8c191dc63f6c280832b0a7b3874608438b8036038410f85031f6e0b8c03885d705c2278409d8009044608e478e838b1e522f2a1c5c0e105c601c400d82e10276000402881f700c90b2604d80e1000a05d41648c1d154204cc5e942c981360384171807100a209c47db80a10c261b7431082c917963c6c55642c981360384171807100a209c47db80a10c1e1bac32480e3000a006c0fb853d05920e2c280855d0bae15542a989e1060a0a0a2aecc551c3a31041bf8bd68593026c138801b17da3cb41c382c9155114f62ed8be10b0e31cc1c585010aa60b7a1c5c07b0142183c375864916be0664183822f046609f204dc0e105c601c402882711f6e028430986dd0c6a1844376863f0c4a038c002801b06c20e2c04d853d05c22ec461581f70a0e3b8a29ec59f0b4e149400d80710bae27843d2813b0272277c00480dd029215541118b371efe08cc11c804d1632089e065808e8137167c13885a706c214947db80e105c6038c00d807100a2175c04d8bb117a630ac0fb807b0a0e29b45af81990aa208bc1198f168137038413882e300e201447db80a101c6026c8028ba88137006c00280e104e20e2c2cf85a706c214940ba809b0266175c8108bec8137006c00280e104e20e2c171807100a23edc05086110dda19ec07180ad07ee026c113822c81372fb47bc809a8717167c2d383610a4a175c2ed8bbd0b0e31cc2838c8314dd09c607082e3000a01c4138838b0a7a3e544ee86151762067c7de855d0aea309a30ac07100a2028430886ed0c7e1894070838b01c6001400d85d705c21e9409d8139001205241118233047208d430a86d980a2028430786eb0c9207dc36c49dd81c20b8c0388051000a14f47ca80a10c1e1bac32482710716038c5de8c1d03ee067c36ccfbd17ca157229ec0e105c609c41c5800502ea14f460a8c3b17a514f607082e304e20e2c071800500e2014413180a10c1e184c37586dd0c9218d47498ba903ee2f94070838b0ac50b8e0b08eef02c509c613882e3000a3e54071801b00e201442eb80a10c221bb4312863f0a7a2ec417087a5027604e40048149044608cc11c82350c2b2be47848b868a7b184c36e86350c1e1bac32483f900a207dc77185010aba15a42ba8283060e309a171c00501c2006c2eb8c1d05c20c9c18389b884e30d8413883f905c63d045f5427181c603845de8be1183a09b403d822d02c2089e1198aa681c73a74002801b00e201445f881610a7a303413880a10c221bb4312863f0cf6089c5fb84fb01c63d947f88bcc81c72fc40718c0c844f00145f8816100e2014429e8c0d04e2028430986dd0cda1844376867b01c22ff40ba85d70c2a3d94113837901363fac6004615981a2ff462583f713ed14f600280e117fa0fe42b185751811038600285d701c20f741f083df1f8e40347e0853d1c9611bc5848c188a7b0f841ef83dd0bae310c03e83ab066a3b5a27dc5d71db1038674e8409000a176c070858706ee006c03880510bae13ec29e8f65171e29cc0b080a10c261b7431086d90ad6179c4f184d505c2185236cc0e10a7a3d945c7807100a2006c1bb8409000a176c2c384fb14e6058405086110dda19ec31f86250256175c36c453d89f6102400285db01c2161c1bb801b0a7a31440b0815f13ba058a628c0e11f6e13ec20480050bb6161c1bb801b00e2014463d8c2b176229cc2b58c5103ee01ec2808f1716be08cc7a94c7b81c23edc03880510142184c36e86210c1e1bac32484fb081200142ed858706ee006c2eb8c7b0ad6179c4f18305050607dc78d8bc298f7038400d8377081200142ed858709f614f45e5838117af31ec2368ffc94e7175c6158c1517a6) (ReplayFast.packedGroup 6 0xcbe04e85d702ea0cbc269836100c63edc2cf85a909f63a2480b44fb86c23bb4002805117062d945bc82810a0e0cb47ad836316c619bc0cd81f30d3e18e40f1432f80c602740ba8137044f175c1134281800a3f7204ec005028605d42eb809d05023d9419787eb0a0a14ec29e8c4307ea3162197c0b100c63d941c885d7015a05d40a3802903d6169c2cf8361065d0e46002814302ea2dec5c1888f1e790a06002809d09f602b403181750bae0a042818e89028e00a411883910a7b392c4478c468a072dec1fa8b7689f702b4002814302ea175c1fb8ff707fa2dec62c81470a7600a41188be08503018c04e81750502223c8114281800a002c0318fb7015a05d42eb828107133a240a3802904620e42140c3dd015a00140a18b8316ca2de479e80751eb6092c1188b6315e6066405c8ee0813b02c40568063000a05d42eb85a70b3e0ddc04e800b05023d947c58389028e00a40f584fb1c960cba27dcf65000a10240a184070a263fa4643853b04e3179c1384281800a0ddc04e800b00c63edc27d409d816202b4002814302ea0a0480383fd013a14ec62144fb815a05d42eb83891d12051c01482310722392c24ecbb707db0b2c5a84391800a050c1d483910a762c221c8cb6105962f2a1c4c0c107ba02b4002814300a2175c5bb8b831c963cf45bc8f5b049608b403a8b6315e608cc050803507623bd4043432f8a36082c0f242df82ca2d845a981dd8a762d0a09bc005170604b62f38b7c80c700140ba85d7013604b404d800502ea175c0ee82df03ba018c04d8005065e0e240ba8136871307742b1806302ea31bc02f8e4f05910cbe2ee85d70bb601e403b807d15e60f5c3e98b7883bb026c002859f0b52101420181dd06ee2dec744847a83bb0014202800b08060f7405880ad0136027c028809d16ee01cc1348e8901422d4430786eb0c0207741658bb685c709b45d44063813600140ba85d700c604b65b88c1d00f2051c00e8af508063dda031c09b013e00140ba85d700c604b416fcb7b044f01e40a3801d15e904b604d809f00c600140ba8377025a3e3c5bb8079026d04b604d809f00c6158c2bb8005025a01e45c0412d8136027c0318c6f00be05d457a409f800a05d405c80c1161a3ad45bd4063800a1014005840307ba02c4056806304d201cc04d817500a2175c050860f0c261bac36e86010c42027c0ee837716f63a240a3812d16ad0776002817500a2175c5bb814700520394594803303473a8c032412d81b2044a04fc06300e609a4002840500160f7402880a10c221bb42f8840307fe02b404d812d06ee027c62c412d80e600140a1817500a2175c5bb8bb71886051c0cf839101b2039400780331651018e04d800502ea018c7b28be116d201e4096813781a64062096c00516d201e420183770139026e1fc88ae803700140ba85d716e22f4c03c801a80c705d40318c6f0ace158c02f850f18ea2faa031c12d000a02b41ff84050806026c04e8063001609b404f412d81720304808409f80ea0f7402880a10c261b743368377065e3b7204ec00502ea175c5bb801b17b5026e00281750bae2d9400d8ba880c700140ba85d716f22f7400dcedb028d002e0b2816916b63a245be40059d3a001406080bf0016027c04e81750036001405f80b90182002c04d85d7025a223c09b8c2b183214ec0318f5111e104de0ba801b000a02fc05c80c10016026c096888f013a02dc2eb82e113c21e9480c83f71f1a006c005812d0bae018c74d88ba825b02740ba801b000a02fc05c80c10016026c05b85d7025a2c0c61580771d2a306429d87ed1dfe04ce5d88c2b0bae169c2cf8525182a141c536412d8bae05d400280b70036027417087a50f46030400580bf0172026c05a85d713c2169c2cf83f50a4a277c2aa80e185862f2a04ec005017e0304005809d013f4054625409d800a02e4060800b202604b47d98005017227cc06090130016403c0ba801b013a027c7eb805f2049027e2eb85a70b3e0d8428385250fd2409204ec1750036001405f80b90182002c04d85d70b4e167c1fa85251fae141c53685510bce2aac16f409b8bae2ff460e8c7320220b842f389e118d614ec62c83fd0d11002e0ba800b07f222bc00280c1017e026c5f882e10036175c05b8afd00ee1e8c05a400b800a030405c80bf0036175c5fe8c1d20220b840058063093a22ea031c0630009002e60e82c3177900167e0800b0036175c09980051cfe04dc04e82e113c2155c0ee409d8016001473f80e10bae3d1c6158c231c960fbc61740058266002c1ee817505c6001402e8f8f1fea027460a83e7183102761ee856302ea3fd400d85d705c2319c4f087a5071202d421089c8800b0b8c11381330016027404f8051034600147dc8bb1184630540fb846f1696037c7d0861d0c461bac36386010c6e019477180370a0214f2002c01b000a0e2e19382c883470b8c113813300160f740ba85d707ce0fb40d18c2318322a7c26941a380160fb41f380e1000a006c170838b1866068a1c5c21f0bae176c62f8e9504b22c4c11c892085c7002c1ee80e1000a175c60e8b93177a0b8c6238e4b18b20fa41658f0c85c7002c07083e707da31646198c6a844f00140708bfd0016175c11384fb07d23b52164c3071f4d089e00580e1000a0f9c1f68bf918663012099c00b0bae04cc73f8137044e)))) (q (q (q (ReplayFast.packedGroup 6 0x2b0c02a816281bf0584038800b001201ec118801f025a059418e8b09049601ec11682330462167c2d385251dce066410f80df02ea0b2c5ab8af1061a068206fc07116c231cc8078f9918aa037c136416580e20584327812d80163bb4773800900f608c400f822d0466092c7ad812d063a04740b2431d81ae0fdc05a412d801604b4171c00515d6006e2f38ae280170024002859f0b52006c202840300160b8c55d400b8012006c2018405000a167c2d4800b159e0b8e096847a803701ec118801f18ea158a005c0710016026c004807b045a08cc1258f5b043e3b9c00d8fe102ca04b4584801b18de02a477380710496026c03d82310332007c00b822d04663d6c0d180df05c6126c75b82c885c731ac6268b9f162609b6196803b076202f4043800f0be618320d1c5db0bba0f5c2eb8fe716ae2bc41d8830d139105960028ad902c700145618add157e2ac4136803b076202f4099cf69010d00262d3859f0012002c7ee816102be058c60c8bb117a630ac5a5846f0a76149460a81330a0e04c44f8400b85c62dc40b2800b03462ce2171c16102be058c5a581a388de006a004c00903460b7e16181748503089c26a85e701c1089e24d8fe705962f0a0d1cf5f176105d61628b408277085403540d9800a2b0c1658ab8813f00145618ab905962b3a004c0d900123f7408e809e82731604299409f800a175c2d3859f15862b3c56c8aeb05c214ec4f08e2108de149418e8ad48013036402d800501a6002463780b508de047455d80050bae38841988ace80130014004811d157500262028005013e002408e8ae2813f001477e400988063b9c1ee80d9013e3b0c00486ed0c22028408e849b080a026c00285dd0bae2b3c56e82e10826276c08f84e88013101408e863f0c4a126c0028ac3159e2a740cf82e10452002409d8f9d027104b62cf85a90227048423840d9800a3c1204fc09f04d2099c5d8409f85c62f4a004c2230012067c09d8bb909362f0a04ecb1d0abd018e2028b92800b3f04002401b880a31ba002c00502ea01442eb8063013a2dc434780791d12051c19780290056036404f8c191c960eac60a83dd07fe0fcc1fe801b04622e3c611807302ce044c050409f800a02743478b710bae01e40ba8147003a00a4031832f1e8a050c03a809f17623d945e981570a7630ac09b812d02ce308c2028e17172504b6028812d014104de1ee83e71f1e3052096c0510c1e1bac30081a2813f01d4002809d0d1e2dc42eb807902ea051c0728b231d4e0524031832f1e8a2fc475986030dda182c04f816718463bbc75a8b030762021204fc063013a2fc4002868f16e2175c03c8175028e0394591832f1d661804375861d01b23e8204ec063000a05d42eb809d1c96027c7b28157050204b42eb8e4b00fa0e1c0028175026e39f45bb814700560eac1fe8270826f175c03e817500a204dc1138147065e00ac06c83ab07ba0fcc1fe81131f2e0282089c0510c261b74310837702262d5a09bc0051d1204da140c05d07fe3e445c9412d80160ff462e812d066a3a242348c3716ed027e2eb809d1c96001404f8b77176e3a241f6409f813a027c2eb807d02ea0a040a3802b07560ddc1f983fd20450a0604f8227800a04de09b8fb118b904de1fe8136813f175c725800502ea0ffc62e802b066a39dc5ba837316ed02760028143013a027c7b282811d120b7c04e809f1eca0a042eb807902ea051c06c8063065e3a247c5822700a20e245a98bdd00e60e4405083dd201a39fc62c8e1718bd0e2604e809f1eca0a042eb807902ea051c06c8063065e3a247c5805100ea0e2405083e907d63aba1c4c00502863d941c443919f8a184a113c09d00c600140a1809f1eca0a04744832f05be3e2c14085d700f205d40a380d91d120d84776800502860144113807501420e2630986dd0c423e840eec1dd16c1089e0288bdd16a601cc2fa409f813a027c2eb807902ea0e2204fc0051e9d0276031800502ea027404f822700ba2e4c7c78b7700f23942113c063013a027c11380791d1205d42eb8147003a05d42ed85670ac602d406a85890a1e1272113cf81000a2de45bb8b65044e11bc1658b38844f00140ba8b7718762da40cf807516d602fc0058b7d1da21b6204fc09d044e027a096c00502ea175c2cf85a9025a002a197c1751d6a2bf2113c5d702ea3a241b0859f0b522cc4096d01709a5027e04e8005013e159c2888b80813f0d8400285a70b3e159c2b185210aea398a04ec063000a05d402885d7015a02c41ee83f9080a100c04f800b013a051c01480e50462055c0968bf718862ca403a80330142183c37586011d6601947518bb6825b02b42eb8175013a051c01483f9016204b40f585111f09055e7ca8fbf179904b605685d702ea018c04e8147005208c40728e89000a101400583f9013e0f740288f81075201cc050860f0dd618041bb809f177a2cb47598bfc813b00141fc840302ad018e002814302ea175c031809d16e230ac03c8147005604b429d8c191c960eac60a83f31e6104b600d809d80c605d42ee85d70bb602740968f65044e0e44140840900fa0e9c1d58afb203104b604e800502ea175c197812d00fa392c1d58b770056051a096c32f00c602740ba8227000a05d45bb8b830502017c03d900702590cbe04e800502ea175c197807d075600ac19a8e771f59) (ReplayFast.packedGroup 6 0x1a5222ec6a90d0d116e354867688b31aa431544138daa1b121f6c6d50d790eae36a868487531b5433a43a78daa1ac218ec6ff06390e9637f86be87231bfc35b438f8cca1b2a1c5c69f0d91003e376800e87131bb4317436d8df61762198c6f90bb10cbe37b85d8863b1b5c2c9400f8be2003a187c5ef001d0b8e25f848885bf171c24a42c98b7e174a160c0d11c310afe06a8e2c812f01dc04b409380ee024a15ec5c3057d0aee02e8df883cb01740f2429980fa0e920f5c05d03d5079e02e81e683d301740f4423180f608c2115c07b045508be03d822e8503170422d42718bae129a136c5d70951092e2eb84aa845b175c252422780be0db2048c0770121023e03b808e812b01dc04a42238b8211820eec5c108b9068e2e084588343170422f41818b860af20abc5c3058105462df85ce828301e40a0413f80f204fa0a2c0790289051e2eb84ac82870344713413b800a2aea09bc005159d04d636a8644826702fc759412d8a92095a071cecb0c7d038601681da81bf139c21640d989a61104255400b8cca1a02004c0091d12088c004812b0286038403c85d700ea05ac75a8ea7028e05240a88029003a03643478bf116062c8c02980bb0072037c7b28bd30a7608e46158083001604dc30681eb182a1b74280866d1db9037e00480d90256037a06cc0091d120384193816b1d6a3a9c0a8812b02860b241c7838d01b23d940ab82c50bb63d9412c8075168e2c6c5788b43063e00e405d823901c6246c187813281b3036400440e39eca015c3e28b5100160772070c0090256038409681ed0c320824071412d81c2017400480790bae05ac0a3802903c9038e0708f65000a2b6456380e30a762baa070c0090256036406fc68f058e2ec206cce8905bd01ae015801506b5018e02c806a8037010471440098012001455d8b71023a0b1459c40098012006c070801b0012018c5f88f6517a630640028acf0bb6047406c8c2b0a76037c5c58257046a07ec44e40df800a2b3c066805d1d9d03665f88f6517a601742ed81e503d206942888b8b04ae3ce411a81fb1132308a031c005159e04ec104805d019a176c7b281351d52096a00dc0091eca165c2cf85db0302068c17080630036083410285cf064e095c09680d91e72047406f81a0825b2fe41138b9481b316ac2cb82bb05c204b406c8b9f044f0c7c11a891a825b301406cc49b0259018e0d181810012006c031811d01b2068406f82239f122d4a0d0c2c516c1036602e82c903d2144479c8fe71f12126c63f406383020c9a00dc1a305c206040048f65000a175c565801b064e018c18f89b880c700147108e3500c5006e0028acb15b2175c2ed8aeb0036385c2c380d88303002402e81a11eca068c11182090276176c09a825b007e3a7a09ac20901a6017414e8299030204d2111c2e100ba00142eb85a70b3e176c56c8aeb003614ec0b88e170f56401c111820b0b06146c4e54223800a2bac29d88c100ba165c2d582d11cf20aec4b541a380123d940028ac7023a3e1c5a141358412034c02e818303ca07a401281351e0e40620d0c00901c60586104805d02c2060600b81e482eb05b405a41618412034c762413b841239ea096c5d71372279416d896281c7001457385111ee103860028acf041a309a04fc1a503ad002e2018f8e80130024005409b823a11d2004c00917620014567811d1ebd002604d80090bb6175c04f8e170b0e0c9c07080e3063e04b418689c2825b15447b040e385862eb206fc2e1025903660028ac715ba0b8429d8f6281431004292409f81363a2c00480a105862f0a00dc0050035026e0048f8102c201c42ed809b043e01ec11682310466007c0d3825d018e036407180b501be0fe42018bb917f22e5462c8ee703de027a06cc59f0b5205b40b881a302da036206fc5db0012026c03d822d0462069c12e80c7003e08cc10f8f8102c201c407180b5080a100c77380df0716126c3208f3b013f030c551409b8136167c2d4816d02e2068c04f41358a5201aa04dcff90012026c09a838b0bae385c08e8226826b175c70b8009000a38841c540df8142301204dc0091f02058403885970bae167c04d82c3177a2ea45d683df01860b8409a840509a6138409d80df04660c9c2e8831f0f363a1c0b2c2d9138904ee5d68ba9177a17742ed825907ae2be41d88239123904d60508bc281bf03340c68ef08143126c1c5409b9f020584038800515862b745638acb00aa030c1ef82e1033e028430886ed0c4a18fc1118233047208d45588abf00ee011c74080c7156a023c06e814902690026004809b16e23eec5c185e71d1d026e04d8009176205b47af409b8012026c06f8c630bce05c462f40df801205c406f412d8a763dca06fc59f01be026c0b283610012057405585a705023d6c125822d046208cc016812d05c604ec28e8e12825b01c4096813b02e9026e0048f6b18c200240b8859f01be026c00480050b5206840c082c91c42068e0938474830302cc2b1809b03020a347f741a1858a068a0b2c00902e2193c06fc16d00130024005cb6505862dc2004c00900f608c4002800b159e04ec613400b80e2002c004807b0462007c116823304963d6c0b080df06c2401c0b18165023a04ec0ba827118c505d60d182cb178d04ee067801f002e04ea0b2c005025a2b620b1c0d71dfd04b60028aeb07d6)) (q (ReplayFast.packedGroup 6 0x13e4277830a88b30b643a14247836e09cc17985b7002600940eb8211065e0db41d38135094e0b9c12387670ec60ece27784f8848f0bcc123814b1a490c2e16c87468613073412d406d8eea1c5c0558311013e1dd43cf807d00f20bcc03687b90882051c2628f1480db0bcc154807d00ee01e40978d0b1ab60b9c32f869105ae053c24784b7097201b43db87b301de10cc1d98452829f02ac0518196813f047c05587bd0eea1e7c08c809f0e3a1ee418c87bd0d3e0c3403b814f032a1f44134cd23029634520a7c0791aba06543e8409f8156046434f87750f3e027c188806d80da0b5c24187b680db1c5c03d8079025e355c6ae811d04d20c2c036409f832a027a09dc4a71e85027e08c87750f3e1a7c388812f05e6027c3ee878702ae04ec0ab81b70b6e1fdc1988e4308b211340a7413b80f601e46ab82d90e7a07343b082210ff5027e154812f05e616dc32d8079023a04ec34f8309061601b42408301002601e416982d905861dfc39b85c302ae0c9c2f282530422027c6a9406d80fa01dc036802500f234646b08d0d194a0b64161803900a202e40328d510c0207ac33484ad1aca0f9c28c8d5e8e231c8438d848105a60b64388870b02ae073438682f11cdd279605c8f3f00c91e1e169878693c710b41eb47e78046004c2e185c1021d1ee616b87b88e2f0b5c38b47d9898e12823dec07d00f21e9e220824a8eeb1e7c08f87a70f7a1dd40558ec08fa31f6424087e68eeb062c3ba47bd80ee01e42f1811902b51dd603e80091cbe01ec03c87750b8617940c684c1096a0b5c3de87b30f721f241c68da91b8a0b846b047bd8f6e12043de477585ae0b4c3ba47a7823e397c3cf818b02321aec3f287d10b760c0c17682a9059e0b543cc874f02ae07343b681b510211e7e08f879f0d761ec23cfc7a70e261e7c07f82d30edd1e7e3d38713023e062c3cf89e303020b3c3b749e38b4a395c16b87b08f4f047c3d349df8aae1c0a3d3c0ab06321e9a35ec6bd089d1e9e4ef8e5b0f6216dc4f082d30ede0c9c142819502321d4c3d3815705fe1ea40db89e30f42120434049e38d4e0d1472149e19cb61ec416c872c93bf277c72d87b093bf0b5c3cf48e5835a079a04fc203013d235e472834b11ad27762aa83479cca1c042f541b584420d1a0d9c1b3036a16ca4edc07304be3d5a4e6c1a5040e079a1ccc3e7065a015c7d28398861f01540cd830e93970fac196850700ad272625986da92c701d41f484ac9243040c0ab48bb81a63afa457c0d302e202d244ec89d198607e46bf489d83ea080465d48998dfa1b7a448c34d1c850ec602d83b0911f13bc1ca463d8ade17f437343b180be11e205ec0d5018e33fa006c51903d5001e1f5853b04d602f41d880850c1218f42558363072e001c0068669026208a23f6cf55010517d602985f481c7097c13e80e31e991fae00b80628fd315ac14146d587f61b523e9c4610e0e1f162a885e88f4b08842a88da28f47215417c89b68f370b1469a46ff89da13e237dc4ed0aa613e428583910d551be638084ed0d5a13e237bc6910e051bce07f81808d0712fc34146ed8b4a1bae08381808dcb12dc2f246dd896e068a36dc44104e10396072813e8db315442f546d78876068a36ac33b044d1b2e27b86c98a061b0a363c5bb0d7a11521afc04d06b10d561aa801906bd1b16208832f0bfa15c235fc3c3066a0d5a35ec45f06611aee2e38e568d6f131c26c46b1896210ec14046af8c961ab427b86a98b1a113a353c43903b91a7e21c82808d37170c2f2469588a21a3e22f86e90b991a2635084d68d0f1b842e646858902113c1a283db08121372341c10105011a0673685cc8cf70a342c34679854e0ba233bc07500e6150a33ac10b02ad19b614283268a8713bc2a1466980ea0fac256462780ee189a333c4b30495199602480908cc72c1c5e083351c65195e0b88e528cab170c0ec464f807e0242323c4cf088208b20b9c17301d204fa322c0a90ac519061088f7c81d703ac09f463f888212bc264822c8c7307540eb82ab030109fe11a819d04fd177602685dc8c6f12f473846358982024a317c33f067a16ca315c3f5044d189621c81a28c47100c113462181ae3c9230ec2a90cb505d602d81748aff15fc2f2461b8a8e096a30cc17d1c75185601980648c1b0104031433986720d6a1a3c5ff05c907161a381c489ab020c07984d50c19184e15382e48c2312f4140460f87ea109a305c57b0bc917ce19983568be300b41ac45ef8b7e17922eec45706b512a6254836c84ff097c13f82248bb739041ca45d9818a018a2e9c33306b50ce619c83370b65174630280648b9f035421340e1803203822d3c05516bd11ce23984748b2f040c711416380be058a2c9c06f200515761338f0289fb0e04723406580a201921cac5b909f9021e0378086844b01cc112408380de020a1b1c0750729015e02b836283c701540f1439380ea0e4a1cbc075072d02160378084856f16f415b44558b761152229c5bb08a511462dd8450845301cc114439980ea0e62227c5bb089d13fe2dc84fe89ef16e427b44f98b7213e22abc6e50db514f637286ba8a0b1b9432b45038dca1aba27dc6f30d05135636e861a895b1bac7e1430f8dd60c3a255c6eb0cf112a63348666894f19a433144a58cd2195224ec6690c8d122635486a688c31aa434d445f8d52) (ReplayFast.packedGroup 6 0xcd40d04b79805a08ba33cc07100e619e2122c1c104892dde27687dc8ebb14ac3ae4b75869613fa5b8c4ef0fb92db60d281e696d716bc2904b69840639ea5b3c40502fa134a3d1c7a305da0bcc4314b65869e223a590c2fd05fe2462134c2691ab91ca63cc88090e521f5c078834f16492be625b828095bb0ddc59044fd95ba338c27e8ce495bb2be456e47ed80621fb2327c76f0add0316062864e96c708441248b61834e075a5afc43b04e12d6e0bb80e489eb13d40174b57890239ba5a9c50f0c451fb605c87ed00c92d4601980bf00c92d2e2e4851a82f305e418b4b47834a07aa5a1c049011d18d605280110c6a023a5a0c4bd03412cf6219844e96731a8426e4b37886211ea575c19b15d52cc673384dc965b166c2ca847a8e131cd438480f10e552ca602d805f08f202c405786b109a52c8e0b38f2a964337541be8de6963b01cc0cf800e963712f421c81a080df01bc13080bb0c2d17e61b78c9c810f090404344158bf2105258cc2211bf92c5e2a985089627154c586c3070bd52c262d885a508f52c0e05f81f704c212b42fa86010002019257fcdd506fe37a257ec37306f2377257dcc4506fa30b257cc37906ee37c257ac19f0b4d2bce1338efa95e333741b88cd695d707bc50d4ae780420044571c5c106b52b766f383811bd12b662e18e0c8b4315f429c45238b922a9a28fc5230b42147a56ac4bd0d3d2b3e2a4808d07b52b2e1968392958f057c7524ac3815e00747068140957f13b427b4abb86ee0df45588d8a957312cc34d4ab580be2ad41bb837d1a4d2ad602f805919220dbc6474ab1804200441ad4aad8b8e0542555c12901fe38c2554c05f00ba01641ba838119692a9605880af00be016c55284d2954f017c02d843908ed2a9622084769547175c05880a5084e3974550c0b1014a10b42a28426953f12d42f24a9d851a075a539c05d14e608040ff8d6694e7017402c8caf03f6329a344c7b90d1129be32a825a94db0c7c0fa8282943709842d34a19833609bc0f149f79c8a089a4f9c0a90acd19fe73981e487170d8c2ac838b0cfd191e259839d0c8d27c62e18e2e93c30cbc209853e902b01740f38025016920361a687fb89de13da3fbc441045a1b5423d47dd869613da3e9c16f1c6d1f4626387d10b1a14fc74685e88fa3131c3e987a48f7311fc3dbc34d0d5d112e2c6844b07291ece36785708f530bfc3d447ab88ba1aca3d4c081065e0eac1dc46cb8aa213bc365853e8f4b131c24f4749864e09cc2b7472d826a1cb43a485c70e591d2638b87488f3f155428547498a660542396c1350e2e14c409a87170e5a00940f281350e2e01b43a482d90e8a02b43a385610a9e353c1638d968edf140c36847539c821bfa3a4c02503ca1c4c055807b00f220343a781e11af2354c17083191b0d1cb640a82d90e911c4e09a807700f61d4c3b7871304aa0a1439647138ea61c4c3d4472d85a21cb2389c1b70ede16f43d5818b09de1c4c17e8f0a8ea704d44f0871d80ee01ec14281cd04a904d609a87531cb61ec4169876f0f521c743d0848303161c4c17f8e6e8e3b041c37581570b6206dc0c5871305fe39bc721847d0d530d140ee45ff85fe3992166c12302ad090e1638d88826b1aa472d82a90f3e04d416687f30eda01dc03c82430e5212fc38e42438fae01b4055807700f202040978d09058a0c646854135902212f416687f30eda0bc403b8079044217fc09a812f0b7a1ca43cc810b02b504d611084bd059a1fcc178807700f20cbc0da85ff026a0c04097872902b60c9c08582730f3220240e082428f3f1aa472d87e50eda1d6c40847878f3203c4394475b8b760aa43ad47839a5a0b1c6b4477f837a13fa3bac40d0ad91d762e2815089af102c26b471b892e395a246c48d0d751c2e25c870a8d531aa43ae871b032a1fea3b1ce010bd51d8618687a48ebb0aa42db875b861a06d23abc34f09ed1d460db8e428e1b16dc386474389820f5a39bc2930b111c6e35485b705e21c3673286e11c1d1aa638d875b03161c341698751032a1d8417984810d521d5c39b85b70ec60cc422f873d869a113a354c5b706621bd422f85030e7a03bc0ab81b70ec60d3c35483948e7b11541a787628e6f01f403c84310866199c3ae471d8202056a38dc71b05a610e42458751020e0a0238dc2cd0eba16dc25f870d02770bcc097813b06d91c2e2a2870a8e2f01dc03d828d0cb51c4625b84870d3d1c2e03e8077083a0f5a228c43308a10b3603e807909620b32282c221071a366c69c82cb1aed0b3621d824a80db02ac3cf877500da1c2c18c82cc861700c403242cd9cb61ca417982a906160b9c32f8505023201e40888d17023e04746ae8ca3059a01dc03c8d0b017200e403d8d55015a009c13381f9033e01943008eb103c614041bc82271ab10c2e38882f3025e1fcc788807d00f20c2a388c07700f216ec2de8aff16da1f943cc814b020e2c82385c30d0f3d17fe03d807905d22d9c2ff465b8a8e096222cc4130cc1091e19783a709ed027e0de86fe80db1e7c186809f0eea1e7c03682470bc616dc03b807b08b21c3412c828505b21c2a22cc2a90e4606d617881b4848f01b43cf80ab0632091c17985b700fa01e41548e6506da1c0425382e7025e0b4c3c1830b8882051c26285ec848f0bcc2db83270232055c15481b7048e073419783a708b2))) (q (q (ReplayFast.packedGroup 6 0x89629d822498bb31740044eed8b6206025dcc5bd17712a9655283b0953f175c54f413d827a09c2773c8eb08fe23e276bc3071dad3b8e1998edc9dc325bc11089b081f703ec0174edd85560ab40174edb929e11fc4a44ed987ee109a581c307061a22d202ac05516053b5e18689c49dab102c26e4ed393f215544fa417f82b605fc73a4743811a1d0a768c0ff02ad3b3e71882cf1d9738cc509847f144538ce2418e329d8b0c344db4e4d896a08b2716c40b1c5931ae4518c6a9c5b0d2423f8dd898d738b463548a385a6228a71cc5511c99352e6a58e389d870f5c6a5c663073638fa6a4c5c90a3932666a58c9906ee3522760c2d111e506fe0e081bf113d3af629c851a9d73169472b4eb789de14fa75ac2d705a625f2759ce931c9118f62a8863d0b993abe2a585e49d5b256c0e089b297e31ab45f8477f869a1dfa754c54f046d3a9e20f841701693a961698996984f0b4c613423b84761732751c5c90b6613d627984f49d3f0d440d04e9b809e0d64743c02d03ad12862c884a084c7098c0618e869d2b0b3c49e4e93839207440174e8f85ae232a746c2d7119135de6bb8a049ce704947394e8b8aa208da6cdcd9b13493a2616b82d312e939fe16789b09cfb0b3c4d94d77859e262a6aacd771335182625586088477355437042378b7208dc73286ef18c61b3c1d2856f046a150211bc2370d9e1ab436083b30476150273cc2d7141d2d962dc8b649c13173470483b28ec71d8c366468988fe1a226fccf0f07651b262608df8846f13bc2b78237047e1b242a042478b72091a73bc5510a812f1e5e3854189de1502739c11908ed15c63b785708d1310443444e7188221ee45f84d0b88fe0d342198d0a96cb2d9437a4e6d8b72318a733c47508ee10042694e63881a0ed272ec2d70f75394e05984269c8f1b442b74b0787fa2c1a049c0930092056a349c1171e65113e219838d08fe0d24205844f076a0eac349409382b6031c04944a38866128a3ecc4330fb136a66d4898105ee2462451c2d7114538d616888ea9c3f046470f4e33890a2822718ce31134a11fc4c94e31890a120c4c64e2d859e0b4446a49e380ee01f405180ad13c538a602d80590251388e278854f0a8138862b1851a98d731ac4c04e1980f201dc0ad4c5998b20f62708c335053129fe5f68a7e8fa30e343e84e0f87f210b2706c2d31b350b2629582c88d1b10cc3464df98a8a17ba6e2c2fb107536a617a82fb1279366e1678a229b130114064808e9aef0b3c50e4d6985fa0bec41b4d658b9216ca6b0c33506bd1a062db86808cf7151c33d4c9d993a20ac17b883e9abf0bd417e82fb105d356e17d81c11c85356628d85250a52079239ec47f0e79355e21986bc9aab0d3c35748ad85b222b2685cd0b0d26113a6a8c0c7011d353e2ca85990a35346625c8d188b1f0cbc37a83a70ca20adc2c784f898ff03c463f888e863b0a9418e41e183c235b269cc293064d34d624289408d7b16ec35e4d2d876e2032693c34d08a9349614985869a3310742744d17852a02d2686c5bb191d1a0623e86809a170e9c3fd4ca38b7a0bec65147dd8fba1bd2684c2db10d1330e2d28150994b14b40a84ca38382318a123c4ef048d327617f82f9121132461a784ef0b76091a647c8a10de92d962818b64990f011c0484c839856264c1678a1298570b4c6154c7f8d661ad4252845f056e164422940cb819602421dbce090b9901fe1db81b700fe096a451c2d911451f7628187dc98f7396c4d84c758bd631ce180832698df0cec1fd829898d70b544594c67898e3c4a631c4ef1e15278627789e098c312f41dd83f3034610f421d8bc098bf17242924c5997820fcc1ed4c5589b210be21785cc98a30b5c50f4c4d8b6e16e44d6496b92d60b3c625c2d30f99311e2db85bd0f29310e08c812508f1310617a82ef138929962aa8a64987700640ec4c37823211e2619c443005d30be16b897a98570b5c4b94c2785ae25e25d3c2d712ed1a1626086e10dd2192c244868490972e9c4254c238b9211c260ec1f10a15306606a842c981b0bf417a886c9813213c17c8980980b123c2384c0187fe158a5f0cbe10b992ff6276824697f310445984bf786e214225f8c6cf0ad92fb62a985e897cf2f9c52e4beb8b8a146a5f3c55314b12a062a885551501111622285b28f4b11f423c468d8f4a1a342274be58aaa380a5f0c34d0d5e1b825eec04f06b52f6e54384c714e92f5e16c88d09143140c40644a985b22282191c4a906452f4e16b8770979b15447014bcb859e28a25e3c41317871c142f54bbd912e03c45304bb98b6e16ec4c94bb78aa617aa5d8c04f04b92eb617e82f510cd2ea617782fd10ad2e9e17782fd10b5213642682f312d91b2636484f8973f0bcc41f4863973e0bf417a8862973f210c17c897297330a341934b9592fe0b5c4d94b9381e22e3e16987e297173bdc2f54b1d85de0bf442a496b8ee20b5c3ca484b92d60bcc425438b87d60e2a537c5df14dd2b0e5c08ac294db098c53647e981861fa256ec40915b91bc617986f0810f00ec043406f80aa01ba57fc05516392bf657e8afe8fa315443e8464181ae19025b1c04f16c52ca63888b28959f13045674b87860e17b25c1c17d062d164e05c8592970300842eb80b1178219e674e80088bb30bbc33c403f807e17625bec529044d2dee58382990876) (ReplayFast.packedGroup 6 0x11fc76a4d1d98ea07f468e45238b82175c2914e858bc60962734c80d09060eda72ec711096e121c70ac04d0345384618682a905c9360e20285629aff12fc0d04d6f80f63ca25e1c30d137d162e5e184130a7e1b642c58f109abf357c0f881fb1afd357e6b781f51ad9175629685d4901316ec73241bd91fe22cc0e0889e837706ec0de89ac8f3320243b681c10f31351e05a802503c931d601a8c748dcb17043724d33804e0d62041c031010534c60d9822e828312640a04d1d9f3e09f263ac1fd00c92fde2f283c90afe035c2144b7587e638424efc01513bd2d7e0bb813e846b099474287e881c7067411a80e293bf00ac1ac48858a02066c0f14779858e1de20bdc17b1c29220e0d681e49103151c12b486f85ae0b4c4b848579dba00bc07b81808edf13cc1b485208e93277c2f644678b62169423a43ed86021b3c3a44395881a0d2c2b6876f09ed098e0838156840720844338d1b1042219c101888510fe220c2a882630a9220d41ca86cf0e0215bc63986d8872b1b042a0822110ad098e44288830aa221fc437854b050a0c9c18086d90e021c1435686c10bfa119a11bc6f918e60e52101c86710420fb40db8263108e073443f88350b7208dc1018b5f110a161429488810dfe0e9c19782f110ad2d7e410887f036e080c6988b5f18ea221a366c3b709fd080e11b827304220a4c10188851a62365c2b786cd1c021c8616185ea872b154c32786fe846f153443f81cd106a06dc1ca88810e4222142a6823711051c8669c852902de0c04390439596ea22141498d3916be0c041ca888696eb13b437f86ab0722142435686cf074e1b9c2b6856f06ea09cc2e68b5f110d098e1f688671042098c44282d317da221a1cac4ed0bd6380c38087030d5a14f45fb83948e430a4c39084eb0b1216141fc854d016a17ac210870110de1ab45ba42639a3a098a63acc750e021c0c38286ad0dc617f427f85cd06f615b268ecd1d1041349e0b78f289a3b1d7444081b70aa621fc5af86ff04e6193a1f6c86710420fb444385b71a3634741398285106a221442b8d270d9e15bc698c5511105349e1788e649a3b219c41083ed110e347410b82d3059a211a68ec821110e0b4c4238e4902ae0aac2d885a503d6048c08c8125043a144c23b4d1b8526327674e832684c70b4c443416987c605a41314c73860232721f6c87f07da2fb444243ed8eba2204276855307da09cc2b786d10d9a14f4700850b05862eda1f6c75d11020fb43828c73176d0fb62a984ed074e0fb458bc5fd09ee2c5c1b7856c97db14b45564bd38aa213e25afc72109d61d744408327060205bc37c88850a5a162479485848df31be45db44f989de0e9c2098f3d09f12ae679082e69553175c55c47ff945e0b3c4d747fd8cae0fd423847f982d604fa3fac28903b51f6e2588b5e88cf15b46af87fa85b70b6c2e384670f0a0b3c3ca47859cb61f3216dc46705b61dc42e58c4a85b70b6c2338bd28ef30b146c1475f80be017402d8d471a62141c69f473b864a086a291c4b10bc9119e27585c7188e119c29187950916397c1d88727098a0bf473484db1e260b0c554452388ce13ac24583b1098a121462a446788ce38a400e80110316043a233c5c90b8e1654275847d08ce148c3ca880b0fc61cec3af812509d6017402c818b0e4e03c468e8c8d098e0ddc3f88aa31a351d7e057805f00ba016c69982c50632360a39dc0af00be016c16382c30e760c6469f473b8fc61e5428385eb0e021c1c325848903161374393836f0e3f03c422a452388ce0b4c275847d015e00742e686e90912062c26c8ed5098e1de43c084b3027e1b6a275ce5b0ffe13ac169878489d7148c3fe84eb0ff2017c02d875f0e3e16c423b847b08fa13147a086df1c022fb238fce5b0ffe3cfc39d84eb0ff216dc38f475f9cb61ffc79f873b09d61fe42db85a50e3f3cb472486f30fea1d7c0db871f0dfe0bfc72047bb898a2262291c4eb0ff2396c3ff8f3f0e76017402d805905a60b5c3c287bb0526085c0db87f509da13e435983a708be1b9c291812901de041c3ed84831a4d148e72d87ff08fa1732275ce5b0ffe3cfc39d805d00b213ac3fe852904360a4c72e44eb89d6122c29144eb9e721fd472d87ff00be01743ed834d1e8a317c27583b709ed3d1602c856901620294216801100420d6c02f805b0fea1f6c1a68c99058a3d1479cce5b0ffe11f42418f389e8b396c3ff854d1c053d0672d85cd0ffd3cfe16c8e5b0ffd3cf62a081b7043e095a79dc547051a161279cc5230fb5357e1d78eb6993b09cc1934c0d83de15ba604cc0d18111fa613287e88177357c64e40878176021a77fc4af1dfd1b5e25886d6989b16f462643d58b7239a21e9c3d50bc60f4a563c071158d3cd62dc8e649e630a2c05a4f2d839a3922795c04d06ad3ca606a8f369e4f06dc27f4af989262be2792c2f31cc93c8e24184851499226644c85cc9e3b131c2f643d980ee01f41ec4f1b80f201f41254f1795fa339278ac36b0ab62d2a2d1c5a30b4a03b25d3ce0d174d3c362198452820312fc0808e189e13029405884269e0f110c1a14f058462096a781c2ed120d3bfe26486da9df7121445544458b921112136c07d1df5036606c826c9dfb08841724e53814e394a77dc335005d3bd6242848313a13bc606d8f2a9ddf0a3412e461385de184a770cee11231)) (q (ReplayFast.packedGroup 6 0xb0418d8e030a7207b429780db023e31945ff8adf0186356206dc0db17f62b245a282c706ee2eac2898bf481b707b418082c104ca036c56d8b55181618541638607177617dc103827d172e08fc73740db8582030c3f4864d0c0a3b1c30a8ab701b62262701cc77180e31b409380c315ca08046acc6151f3e1fa2614c191032a0c9c0b7805f08ca11bc6144c258b2a166c44d4c0f8bbe01ec03b825902692f46003832706020b047014915858216542cd80b1122a31e430c8f62922b001c2df85df023e049c48a8ae90b0e3214638852f06d60ddc6294915816216542cd861912292ebe292852e96931c5c09a4b3f98ee0ad40938c6d17422b9459dc37706fa2f446274b2386ee313a003c007058231dc003811f16ba0b147558c24959b26cc63b8c6d0822123c4d240db81b62c8a0bcc3731869001e003820b042a0b040778acd177e04a41618c1f064a05e2566c0070416047c75587d3967e2ebc1638b488bcf0d3c4c540078b7e170c63585bf000e15dc29c4007858229bc2f3800718ca3d5c7a985bf0a6a14e4727836b06ee3122003c2c10bce00cc537832501a616642ca85bf0b82166c566811f0316060c29a85390fa60a34292847b1ab2220c80c83fd002e00b4047835b000e0b145a7837316992b3653785990b2a16fc0b58acd0fa62cea59fc2c505862cfa3e9c5bf181d179e19287d3024e179a607c05f0a6a14e41b58e4e9677149429a4acd82d60794014818b027d179e5668ae9058a2adc23485e715c11f4e53785950b7e166c56f8f531eae047423b84750802393c29c42c185822cec60787d29adf16fc2e085c31ade38d44c94d6f85a617042e18ae785b2229a3e9c5bf0b82170c71887d315cd29be012807b002601dc5378134985316542cd847508ee10042f080b51e36399a607c5bf0b86062c6354c0b818202fc5fd4bd5890a238a5e5cb970b022e2259dc19505821eae2df85c318d50ee61dc87ab09fd2b9e16882d311d51f4e2df85c10b8638c4078847f0906221a0d3c5c3008207640d381d50bbe00fc00d8258889b3a6427b42e18b7e170457342c1889a0b842df85c10b861f4c5e58069032a38c4160852f0a26389c08e82b5170a0b1c59d42c1979606540338f61187a0b041bd8c6c979711f407785bf0b82170c094816d032a0644718806d17962b9415a8ba106fe2f4661e804f1ec12f2e2df805f17a214ba573cf7314bd1f4e3e9844d05c211f407785990b2a16fc2e085c30b3604a47a98195032238c415a847100da0afc27e852f15ce0c9c30c8c5f040e2af45bfcb9106ee2e5a573cf110416317a45dc5950b3619be08e8476889b19bc033844d1ec21f4e08e847d0b2a166c23b444d8cde01a402c82e10bc2177c2268c3d06e20dec6278c6d05820fd4214818507b23a9a226c66f041a16fc2e085c30fa6113464147d3976604741638b4c8f430dfc1c08c3084df09bc1308c0a8cdf19bc17081ed08fa03bc2f085bf0b82170c094805b15ce2f2c5bf848307021e1c3d08f6108de013c3e984e9172e0ad471847d3825205b402d83f51ca11e862df8c3d186214bc289850f07ea0afc06a8501176630fc61c87d31d6218045a88bf311761e823e9c2c315e6303c3e98bd4982f0de46164b7f88fa0b8433785950b360e041bc8c45057e11c25b7c60100c919be3378ad115cf11345e5466f8b820d543378abd15ca0b8423e80ef0b7e170c09482b51c62064c0368ae700922dba573c16d15ce16fc2978b7f17a30dac05a4b7f8b820d542f085950bbe166c23882bf09923b0a337c2e10b7e2b94297850103da11f407785e10b3216542e085df040e08440948ac11592016c0b68261179611345688355009e174c1ad8ad30a4a0ca419a8ad707ce015c3378e9115e62dfc5628d6f07ad2f2e2df85c10b86320a5bfc0470b86078c57981991dca2b125b7c5d307962b4c1ba8ada960316fc2e18e7c8e6f16fc2e18315979626b2003cb6f17a22c046148c1b182e052c00342e18e6e065439b8f6b08fa0c547a982e10836061405a47a18bce303a20dc5e10996106c27442e188fa170403c807b0026009c7b7835b187a2dfc5f48c25089a0b843d043158e6e061418a4f69890630aa39bcf6b08fa16542cd8f530e6e3dbc7b4847508ee10047ab80b49ed317042df847d0b2a177c2e1859b1eea3da423883f50806161c1498ece9ed3177c20283f71a4a3da27bac11708fa1cdc7b78f531ed602d27b9c5bf0b8216d46318a569ee3221c0788a509edf16542cd8027015a2df403684768e6f3dac23e80ef1eae1cdc71e87fd9eae3d4c2ca859b0ffa02d239bc5e10bbe38643de8737032d3dae0c981911ed316fc2e085c31d9d3d9e2e185bf0b8238c476d81c118b3295c23f8a7c8f7b17842e085df0026009c03b80a3015a1ef41ad8c59084d38f62ef85831ea616542cd8e3d016a3d8e20184709ec317042e94f5f8166177c1fb8e3c9eaf16542cd817102da11d23c3c0ef0bc216fc2e085c31c321e1c3f24f538b2a166c02d805f08ed3d462df85c10b86296c07889ae9e9f3c442c14235818608d27a6c2a704420ba27a3c5391a913d1618682f3068d37e66fc86d89e830a1c12e4f3f84e613e279ece7b03ca06bc7244e418b72390279cc2a31c913ca63338b5b96b608b2343c6af0d0d17c600b85f09e231014457457183fe08042b884fe9d3b) (ReplayFast.packedGroup 6 0x33c41268cef049233cc29d855c83330cb402b866b1e0207944418198849b08cc5778a19033618cc7808539044a17bc1268cf28ce334146ac8c8903da08441058cef19e233b46838a190c7619c41bb8cff07e6272c67e4ced9ab235b464441399ab2322409c8cf119da33ec2838d071adb16b474c4ced9a0a14046768cff0b020fd4216848d0a5d33b66ac8c89027233c41c08d0108da3b1a5fbc167102b047c67541398a0234141058815027233fa40ac5011a0a082c32088150ac227dc7bb4b6f81a235b24fbcd05041606bc5b740df81aa037a2d6c4091a0a02f406f8d011ab232241bf837919f233ec2d1c33316a5037e2ba83f901bd12b65fb8cf884cf10a425c842c836339d4676415f81ae3cda076c01d004a004c013807d19fa34141f38cfb0a1e27da00ec01d19da3d64076411580e63dca076ce1319ed007608a8ceb1eea007401481ea803b00a40f2826719ea04ac00e811519d6057c0388e0319f6014c0d88e7d1a0e03b46ec83ef040e32242568cef0c0231d2133c02904cd0076701811500523dac00e8cf501da082c0f240ed8b46196c28d85ad01d93dde1fa8cfe9c0704546758f751c060454675802903d63dd61638cf09ea3340c2328f629c270454709426b97820a642598270803b00740118641016e030405a83f919fd099e7a881e4836306c41338d0704d63dce7b28cf284cf099c1fc84031edf33fc2b0cd6519f5099e0d8801d004600a432080b5046233cc12f8cf51cfa158414a81e6836333c41338cf3005208c20d7caef15da06bc0d884631a0200b400b822701520e04644820d00c53d8e1c08d00833333cc0cc822584d60892060c0c11ec519067b7816f19ed092612486409ee315e421641b3836608c2053c0b3014e10b27b7c16d1c253dae05f8f639ab232227aac0bf18e93d4e1038d049ea3082c6824b6f8a26079a2d3c1ed1ab232240f281a51e35000e2d384ad00062dba78dc1ff19dd05d606981749dcb0ddc67d4e13858a33aa6b6ce130032018a6accd59019a35b46ec80629adb376400b81e71a0a144c6b68cfa9d8f0b1c6754ec396a6100c01380b49ab333c41638d58943701cc0cf8aeb143633bc0f681f70c1a32220f1c19d04ce07cc0f14e9986ee33fa748cd65017939f62888d049ca311946804e3586ee0de467f84df1a0138361be8cf89c07144c6824dd9841a34126b6c11d19d60b1c678820d024e34040668b2306e233e26b2c37706ea32240938d0095eb01cc57a4b7587762dd26acc11d19d533861658cea99ab2bbc57685e498c7318c66a83771bb1318e1b7837319c1077e2a3828903bd287e50f848114152f0e5e882f105ee25722d9c307061a26f2235c3071785118e23584630b6530a6183830d12352f4e08b8128827b12d409e4bd185ea0bec177891a96d713041e84b5f82362d160038ab2967f170c2df8289051a31aa59ec045021d1afe02485c10d7d2ce6026810e96630df45a64b238086018a580c10f15652b360248f6093c30cd41ad491585f22cc23facd6d03fe32ea37bc6f716791fa61bb836f19ad1f8600b87df805a0d6a3e9c53b0bd51e1e21c8d648e6f042c25f8e188e3b03fc70c46cb8d961f8230dc61b0d721932365c7c50fbd0c2603b807b0611186e03b807b0c351ae600980250fea0762191c0c301c5036617683228157175c05680ab00fa01e406c46af8b722782352c71d0269196e2d285af0a35193603b807b0cb5164e2d28b6a89b319b409a41478882051a1eac1cd1da10ede01584470cce2d7c11642e1876e1fea159c3db07ae0d141c386ca84fb096c064c0c90121077e0e6825683130d3c3fd40db95ca2c8c636400783be193406d8007058216fc2e0827d03122984078889703162c0451a41898582001c06d864d03be09f415a85bf0312047c247853905660b840c584111c190b862df85c108223dc2159cb9716aa081c1638bba83130b0400380db0c9a077c13e82b50f0e31945ff8f571ea62e6c2b58c79056606241708327183e1eac1618207177d06262df85c10312064450980f110d90ace160800701b619340ef82cf04fb1e1c2df85c313660acc0c989a504fa1044632431f9eaa164a159c5c30b7e26cc3ca82b3130209f46328bff1eae0c7c2b582e118f109f62e085bf0b86264c4d6848f04fa2692159c5bf0b861e540ca81830316269442780b50b8616fc4d989ad0bbe0acc61284c509b21a944d883d517a62c82159c5bf06d614ba0efc0db0f0e001c2df85df0b86161c159879503be0c9c0c8818305c3186405a84031849077e160800701b6193415982e10b7e170c4c085c1132626b42ef8587069a1eac29486af063e047c0ef46af800e036c15985c30b7e1e542ef85870a9a1e1c0b789150169077e2df85c3135a26bc27685c1132615340ef42e18b7e170c4c085c1132626b42ef85870a9a062442787ab0a520d341708f5109da0c7c08f81df8fa6077c28586af0d710c7e5ff831f183d0b8605383168567036c39b82b505660b8239bc0db0b7e03c43f4888d03161cda3f4c2b5056616d463180f101b616fc44a85bf03160b3c51945e78bce264a326c0070bbe162406d82c1167e16fc2e18acc81b70b4c06d82d70582170c4bc85c117c225ca13ec411047f1ee459c40db800e16542cd80db024e047423a8c2908ed036e00385df064e2f442a685870b7e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192632489a1090a31ea324c649032a25f2324c2d70c9115762ae86dc8cd316e427687dc8c9f171472b4649891a26c209cc1391bc9076e02787df03b5190e5ca82cf05a628d2320c6411532155454d46418aa2154c54b463b87f23dc2319c5c908ed1886278879e827b134409e409f84ee027a2f7c55117e21fea2e8c7630ad916b67a785888b4f12f40d1457b89ce173a2b0c43b0e22121c264863f066a0464239455d9c3e13a22acc1eb042d13ce75c8e4889cb13b43ab44ad836e3b42250c34d0d8d10fe202856688531c0432e869909420b9a207c40f105e0bb4416440f85ee0bc442843e585fe0bcc496419987fa06620a2c05f1dc504fe09f814502ee08b21eec3dd11b60d2446b43e1809a0ce21eec34d11ad0256063809487b71f1478787fa83cf08240f34397875e39821c7c2211c450b966f88ddd06fa3392073c0e718650aee25b8107050216c421e843f1d260af213fc5470a45032e5ad87a6808b01140654267818e09360228090848b2e9c6cd42358fea07e40f88cac802b00a400a81d6813f154c327809e8453103c2b642258a8a38120f1ca6514cd06c62a3828d0b1106be1a98b40834313cc1b4851a833f152412e4199866a2f0209ccc6306fa336a098c0d71c55045621d86b1034211f41a282e081db0a9c17e81c11e9a0884122814b056d0306245869e817b153c2b640b784420aa418682f105c901d61a28f2680e7169437940578a921d0a01ac2db154900761e985491c9612cc1ed4003800602f46ac8c8901a633d4772801d04be33cc1328d0704c20aec678401d8006007405e803519f6356464483e31ea100d600183e10179007600e8cf10b4e015c00e8cf1022a000c05b8d591912014401a8e82803b007476340578006007467580bd02ce340c6ac8c891aca0e047288cfa806b00d402b401d80063564644801d19f611b468083810179015e67781a51ea6079200ece91000700740018cff033233ec6ac8c8900ae33ac0b38f5080af000c67f819919f63564644846d1ec500760398cf300f6066467d805f0c8202d46ac8c8900a203047b5805719e209840cc8cfb07f633f40fb84011a06258c324800319fe100c683856b05060c6c320801d0182015c67882611ed635646448051033233ec1fd8cfd0802340c4b18649000633fc2018d070ad629b2039c00319fe03b40cc8cfb0182015c67882611ab232240fb8f6b00a21904039819f15ea276c280864306fa33e419986d50c4633f4683853b046a08a418d8305003b0c5c67b40038b5a066467d8d591912030402b8cf103ee3dac00185011c3a33e401b801d0ba219f200ec19919f60fd40018501044e0ca409c8cfd1a0e190402f8e3719e614ec68280ed15de2bb41b183ad0852183c2bd84e4800704e467e8d07033233ec1fa864100be000c71b8cf30a76015c678819f01da03041308d59191207dc00e8af30c6618ec7808c21071e08a42ac856908520eb41cb8499026206c2001c13919fa01d400180c100ae33c41308f6b027233f403a8d5919120144076819919f607dc2808e1d19f200dc741400381da030402b8cf104c2356464481f71ed601440014139833233ec1fa80ed00be356464480c100ae33c47b586411c6e33cc36a850116ea286c67c837f1a0211b42328ceb02ce340a076c13901da33fa09cc1e31a06015c678813919c233dc0cc8cfb00be0f941ef8d0719fa01f430c40ed8c82066467d805f01da341c1f581ae81db078c681805719e204e46708cf7033233ec02f80ed0c31078e0cc8cfb00be19041f183e919fe06be7648cfc8273066467d846f1a060f8c1f8813919fd06666ac8c8906f2340440a80571ee904e62d68d0680af01740608d591912190409c8cff1d9233f40cc8cfb0402015a0ccc13919fe017432083f5016a009c68285130c55015e09c8cff00ba030432080571a060fdc71b80b519e616b4683853b03320fdc6ac8c891c6a10b20cccd0519e63dac2b4827f19de081c3a34057827233fc0608d5919120de468285ad1a02341c5fb8265065a0f9c03a8f6b1ab232240288eeb1dd2015c1328f6b1ab2322402886690c0214044e68c7519dd04e668285610a2606bc0f540c199ea34140cc824d19fe0304678851313ed03066ac8c8903f233d40cc805f027219040608cef04ce33cc57986331e0208940f18fdf19f9078e0608cef04ce33cc67a813915e618cc780822503c6066402f8d050c8202d43a2850f1a0e14ec3a34225833e078c67a819907f6100c1618cfd1a0e33dc11283251ef5099e1268cff19ea34146ac8c8916c63832060c24d19fe33d40cc805f0272356464486410181078e1268cff19ea066402f81391a0a3564644864103da08441058cef19e2030606086011d62078c50c8cf31a0e100c71b40c19ab232240608fa2849b33d40cc8d051ab232245778aed0b020fd4133842d09ce34041bf84ac849310a41338e2e83333dbc67d8d050b0206646ac8c8906f210b42738d00833333ec09c8d051ab2322433881990492188474c424984920a346b28cff1ab232241b98cf9078e109425b8354849304e43388d051ab2322414e85811d31066609c8cfb0ce234146ac8c8915de0664124829d0afa1a6c0ff81d519dd09266ac8c8919aa094c78d419999f635646448e99027219c41ee8d050b5a16041f98d07053a33f411985810332) (ReplayFast.packedGroup 6 0x12cc5b387e315621c9c09c81250f7e2ad40c080f10f2918d616c87550bc21d7c27584091e122a8c25e87f10fc610cc23f84dd0d42192c39e8804829707b43d6814b0b021dc20a5c7550ebe13ac16c805f00ba1f2c20587d5097a052c0fc8aba82971d7c27582d90eaa1f2c20587d5097a1f8c23f84c10e4e178c25985e1158602bc3d6828d0c6a017402c87cd19723284645814b024a32323e6c05b00b207c43e682c719291f3605787ad051a07b4008801f03ad1f2e05787ad051a07b402e80590022007c3e58cb703e2075c65547cb83da0174008801f03fe07e40eb8d6a8f5b1d7c27582d903da02c4052805d085a204c20887ad03f214e46c947ad85b2204c3af84eb082207b405280b1085a016429c8ce28f0b1e1402e80591afa07e4660475583da017402c87cb113a1d543d685388f9707b45c0805d00b2004400f87cd0d3616843e582348f9b0b6416887948e2b122c38a8b288f5b2e04008801f0f5a27340eb41ef83de2b023e5c25303ad1efe02f805b16111ed62a2869a8f5b004400f81d88eab1d540fc8a728f3b017c02e854d0aa6317c405478580ba0164100879c8ef3062c0574771815e017402c8011003e227454e82348a6702bc02e8059050a14ca3afc195015d1cbe046819e8e2b041c42e4533839a085a1d8c2ed13510c460858eed1afd02be29982d70a66396c1d880af0042004418887ad06061cbc38a83730f0a017402d875f1a7918a61d384fe87631dc472d853300b60164094818d01de0ec426284c905ae1c9c3f886290f591dc63b8805b00b22aaa3b8ce5b12d51cbe02f805d00b61cba121c05d04851d7e1638d808487154c121875e8e5f1de469f471580ba016c02c8cb1058e325a299ce5b0a66312c3b845338e2a1cbc29982d909221f323cec1f5196d14ce38a85328eab016453981f10af307d46544533968615e429c864f0a651c562bc87cb0e2a1efc2dc81cd0eaa1ed4714879d08fa0bc42478b5b97f213aa3dac0590af21c543df81b700be03bc08387b515620d3427f86b308be115423e83b1057e04e238ac579014a017402c8217053e3cb453285b10b4a03bc3df805f00b61c5423e84768e2b1e7476882630e2a1ed417984a0968715e4052805d00b21cbc150889c939b151c34d47c780ba016c162c2c5058634da3e1c9cd1b0d15e6057805f00b601642bc87c30f3a0c4418687c71a8a325c69f875f0aea0ddc6a047c78f3a0c34057831100be017402c802100221de41638cb106f20dcc6c28d810f0b122c1ad45798f0a017c02e805905b21cbc29482190436147c0db85790f7e1f1c27e847d1c112d062dc8bfc95f335a448982ff10912bb617882f310752b763208dce954f35e40fc8cbc8e7716bc2d285ab0b6219fc29046eb8916083a337c5390a41083e08381571c52083c05186a500da1834094420f820e055c37585b103ba013c0a28281097a178c3418af90b4a12545538add084a083c5328aec841f10940278639041e16bc2d285b10cde360c238466f809e18e457a851b03d619bc39d4af5840e2eba107c3270422083c27e4aed8bc6013c0eb853915da0c9c00d84fc95db2054192866504b12b760278aed15ba075a577c18306312bb669c819108e23b6430c8d2495bb199457647e995de2b743f48cdc95df338c6ed83731bcd2bb61468547159708c412c4aa785561baa29fc54f0a7e15b2552cdcf1b8e14ec6d04a858bbe160a536cf3d18d508165448483149d01060208205019a018a2c5cddd1bd20dbc6f8427b8aa2162a13ac27504f6256a467c5b90b76295a45ac10503b9059617c82f302ca22d240cc81911fe0b54514481985b20b5c46744d589aa0b5416c886c89ab20a416b8818807300e426a4279920a227c13c88d492e325c417a82fd10c125c64b882f91081299e17982ef109d108e211858694cb07340ab4a1b95022a1250cc07b1c7527de19381911d7d14fe1d7853e93b737846d2853b1bad27361638d44905b0bbc41649cb888211d226ac0dd0296135206bc0d708590f461eb8b4307a11c1e0438ecd1de51bf6066860c8de3004c699446188c21c1c2f64629860a1bc437e8628821f00ac00c810e8d3b04bc219869d1e9126c602785d2839f071c0e7802e861702e418546dd88721b7248ac915109d26a61818f48934320243508e9c931f28342aa8a0e92fb10742c444738c7e132423949638992346246dc12b098a3d0c77b85ec91af082c7b28254910321bc6bb485d85b62a9a239c4410db605cc23948518b4a11da426c9ab05a62a5240ac5a50b3a2052425c84d05de0bf442e482f8b4a20562d585b103651f7e5d487df108d04fe09f824a8fbf2ea417989648fbb0c342f6478785de3992082c0f9020a00ba1dbc5c10f0d0e7e1cf83b68fb30f9c565463b81ae18ea0d0c5c903411e9e1198bc28f3f12f474f476f851a22023b1c5c90edd099e2a38eee82b305641334757887239723a3cc150bae392c00447298b861ca23a2c5471e091d0e17e8c7e8ccb031c332469f8b6e16f44cd46879d123552041c23901050f0e024833507860d6209cc13918c60de41ba837119a504e609c868706fe0dec66c46879ba20e0466841398272374a338c34f09021a1a24fc10701810e5e21983311aae11841cb849e8cd704bc3ec46498c92396c4d88e6f0cd6263c72f884a8cd731ec3248be11351)) (q (ReplayFast.packedGroup 6 0x216616b891a8f1f16cc3c7405b8c6a016a41bc83710b20bfc492483785e20bcc41b48f191e2216417c89bc922f25b4178891691e30bb41798868915f0c3436c405b8d0200a402d48a7820e1c42428ca5d128e02dc4eb483d83a22482415c8f110560bc441e479591561204453473b8f221e522cec59d0e751eb63d682f705da249a3e3c8510f8d1f2e3e588af10d124d61698c2e925708745a3821a9247110436d822d02e631bc23c40e581ca0602084c2f11375016608481d103920162084ce4902ae042431a40598c6a01640c047a797a21e9c7818908923724c44db80b7141d023e00c808e91e30bfc17989068eaf1d5c193870f0b111576264855c8fc71f8c12b48c1818e0962174c2a9044204bc17446378a9218da45ac63501fa0602457c2ff1269224644882ed05ee24aa448c93b05e2270a42ec5cb0e69215e17f82fb1079209647a88c1104a10a4478485185da0bdc492482f8b8607340ef882f1c91204e2418a0a90171d6c4f64805864e200e0c1842e840b1214102442b81aa10aa3f8ce531cd51f8e643825883633cec0d8870f17311f56210841901691f3605480b3032d1f2e17b82f9106d1f1e49a82f113791eb649b82f1137d103e20787ad05e60bfc48d47bf805a00640eb43fd8fb60ff43df413d888204f23dfc43b0f7712c4065435385ee248a086c5df0b1103f608680fc854312f4150828103460d4408242a1897a10f4150810506a6088a393c2570e4e09623d6c2f9081d1e7670a82808eaf178c2c246dd8eae121c1ac86dc81fb03f401747959a1221223c8c2f905fa25e23c7c6d91449039e07380f70d891e2e2f181a28f0b0b4c718444388861b123c1c5490e660cba3c0c551045110a6179830d1e3a131c09784288577124c15d477d8a8a25f22aec439096e15723bcc4870db9157638884870ab91dc626489ca8ed71514554476985e23cd23afc5470512095a3acc54515b11d5639c86ee8e9708845e34739861a380479085ed098a3d2409587da8e6b0b5c76547338aa202c2395c4b913e11c9e02381d88a830a5c72a43a58d560e942a04287850e02d2392c2630302074c0e585b10f3e1a02008c01114311c6600888b48e2b00444fb41cf8022073a082c01102091c3e0088d268b5b00442d647098022345a15dc0110575039e00880e689eb004427a46c580223a8a358c0111d85057e008815e8d47004475f46a180223d7a34ac0111a8d1a160088f308d03004442b465780223c42136c01104d918d60088edc8c4f0044753461980223a4a2eec011115d16860088e368b2f00445d145338022189a28fc0110cad13ae0088618885f004472742db8022165a05ac011016900be008802e854300446ff42438422161a11fc6850b99083e1008cb28297352c06383d1011e006471f40fb8a92023412d40b18bfa3cfc2b740af85e23bf2052c4ad0765017e24586b080b7004475940598022042407d402181a60a82008ce5b0021007e1b98d8c80231d7c38a801f002208fc0a580af00421cd414282110eb21a8438a805f00b61de472487190b62169417f868108ed008600f84eb09021de42e686e1015e08fc052841100420a4c14287250ed20bfc79a8802804313ac010801f002212040a585cd0dc2192c37484891daa08fc2d087330eaa03bc2288058814b007c240842e80bb1ba424484dc80b32aa439c4021803e016c16d84eb0902017c62a84c508f611042638532803f08fc139814b015e1d2c149828510261dac00f8021188e1e5417d848f0d8a13aa01ac34d0f05008611f80af02961d2c1498813050a004410882730ef2392413187270b5e1f8c1f288090d9e1e742b7401f847e052c3a580110422017c02d80350d463922008c011100a007c23e87790b7208fc057814b0e960a143b5872705fe0a4c409819516b5007e057814b00221d2c02c823f052602c402f875f01ae13f2008c0af00be01640108011003e0174107875f09d612141ad8f16803f02bc11f814b0162017c02c80210022123c24584eb003e03bc3aa829306b6035c3f4401f891e13ac24580af047e052c05880210022007c3aa829306b6035c31a401f88fa01743e3801f1c921eec3df401f847e017424782430b8608fc0578b810162029402f80590042004400f81d70bba0a3412487e8848702bc058805f00b2008414980d70bba1fa202ec75f0e2a1a8402e82d305b613ac11f814b015e1cac14986950f2101760a5823f015e02c402f805d064a062c38482930ac6147c3878b930f221e3c3e382428d432e3c3be453385a61e0201ac75f006908fe05781950a6608fc5c08aa10c6e3c2211fc4eb0a66102435088050fc611fc11f46a189d61024242842f885e1372299c75f0e2a017c02c85330d411a8e2d888508a6704942994695890a017c02d86a30d2a131459b475580b2016c094847d05a61dc4395453380b2016c3af812908fa13ac29987550ee306043b887be8eab13ac29982db0eaa1dc62628c548e1f0b4c38747558a66017c02d847b08620b4c3be85cd0dc2192c39e878a8d432ac409c4533815e14cc0c587268a671f8c02f805900ba052c3a58217156204e409281b702961d2c31a80f10f2a14cc1f28891100918d602f8059156a34ac69483731925052e057805f00b20b643af84eb0eaa178c0a583270c6a1e14208840b10261f542c384bd0982) (ReplayFast.packedGroup 6 0x68e05280110312066416c85cb034638cc2e68d2d0dc21f0440c864b14ca03bc081845100b60e7c50b41a38b6e282c3d188c9065e022c4944199897a127a0c4c5cb031a397c1ea82d910323b4446688c9036e12047044011802206242e582d30c86309c7458908831302942a480110b960b4c3218c270e66154438285eb061a25720b2c48b0872169a05dc8cf1415004600880a50a8a066405d814b891e12e420e89630296346205dc0bb0312172c2458439097a068c1a281648333004472f818d0f4e06220a6c97505fa2192008c0a50a8a186c0a68199091e107468c81850326131426585970b0e15340088257036e08147368c26840b1cec2f484f90e0906660cc80a5029a062439d8e6910c506262e58188833302940a68545091610e425e81a3068a08fc102835303323462102c205092508fe25e843903460d142e5856102cb09140b28c26840b081439d8165890a0b820a6ce5f031a05340b24189848a2d5c6414165811a15142e58245190610c47448433047d053630d813d0c8e165c39781b70862382461340a585ae16dc0a680a502ca229c0c686f50a060b64737848f095e172c0c4808b0906282c498898f0d5d0536052814d031a103a0b2c2d70d51053616b86a9029a059405285cb0b6e06347378e650dea0cbc16c86cf0e02140c209818901160a2479686e505461e3c27782471c1611244fe853f1419062640c88c90312231a0a6c77502ca02940a6891f0b99053637084c90d5a251c73486ad128e16dc4348813029a285a264c48f095f12bc26489228eeb063405246e59422289c0c48a028d53172c4408165184e3da44b6416582ca02943bc8345114e124e1238c2682cb029472f88a70d5205921a9c6e505d30c4c004416585a62572052c2d7014a172c765816506a60294207848510ce24cc2e585b706da0914253810700be0ba21a9c2d7014a397c719410982120bb41a9416585ae05943ba80a50b963b2c23e85cb020e29943538345048e20620b2c7750926029416b81650f46120442e41658b96041c532816509a91dd605285cb090a0912354c2ef173d124e16b80a509260f54354848105b22332354c3d51cbe0b6446444939cbe0294218c5cb048a12046414205975a25da052ce6f014a124c10288f0829b192c0a68450840b17343708e09036e08142458430814b39bc24980ff102a173437086ad0149124e24985cb048a309c641867110dd124e7378e5f0b9a1b8435686a8886316dc0838f3908610a262498288835f10f40d786f28d33028c14f44a38aa21dd2144c5c30a8e29940e682891e5a0894081825d051e02420a6c69913fe39940a684a2919f1ccc508444d89de113239dc79110d11aa6467873a886313bc3568fa90ff610c4354496d86960b824a3c947141525ae1868bcc82130424499494796e227f24a2c1af030120562e587c7184e299440c47c58bae12bc4e6407580ea19d2136c6351c910086010872e80af2b3c1368056851f151c147881504ad05a62a8863d179a1f140b4856c92772a445898a8a926f29645bb8a36926327f41c68a06871f24c45088a0d071e26da05ec41101791f2e3e58808923b0bb417b891c925f24bc17889b4926b251458c89d492531524144898f09f10ba650a82e91375233e5b889708e5316fc39441af8b6206ba2a0c5450a81020e05c808290af0bc442b439f89660e7a350c0a90d411e7e2db88ce887b10f43cf47e78b721bd2028c0511d051ca63f38728915f12cc7944861817e347218ec5bd06391ff606a87fc8fff24d43ff485b90b63b6a350c0ad0d41216e2418d34907320e417f82f110b520e649482f31071022e04588af08fa24dc20786f30b621a0c2418860926f07341ea8263123f120c3d148af811622bc20786cb1da21f1c0db8e08915f022c0e683d504c6088c3d18d2d11e12186430893105e226da430c2f705da247a42ec86705e626ea365c6cb12720bc44e046cb85ee0bb449444cd899a24e417f886a899b0bdc17c8838840b081411d87a2840b08144da82f310c1088e11189c105e621aa111c2f905da216a102c2f905da214a096c5470dc9022e111820501163cb40e68285102a04b2045c22314ca040c10285490612016c0e6808b1e5a16942d8826306d2217460284cd08cf132c05a4205844620bc11181cd04c6119c0ca88af040a39ba233c223039a098c79685af06aa16942d88a65020616dc732870110ba123c49b805b00da119c2628e6f09061b2a49bc3691e0e30142648b06811715240458f40924b377c6f5837319cd21666e08ccd06e636e23a5c5c90b5e249431a40fb846203ea349c5af0b4a16c41a18c010a49124e2d58f2c84471d2c68d874b0d26088c73784830b6e1bbc79088588447041c15d8493096e004c013870b06b2088a349c69310bb217473746938e9614a408385c9091610e402f8ad50d4e098c0c086f103a218d40a281a108e21a4c3194927869a0d2c4e342058b96081203ac07506211d2e3a585b7124e1bbc7378f2109062142493c74b0916041c35388a702ae0d140db8e431cde121453d492586d214923a5c9251cde065445384831cf2154449382d7136e24c4762874a924f0b5c4094925924a22be2db8e650e0239bc77a88af1e45249624586eb020e055c35381b7068a390c3868c5081fb03f430c8156835f0aac07e81af0c69))) (q (q (ReplayFast.packedGroup 6 0x39ba124c11708d2101c05a40e78b86004c01380a3015a1a9409a8b49049214e41ad87e88167172403c80b30a8a2aa468d8291030239240258e7b01ce00a40d5857f0a4215dc2ad8714852317242d885af1ce6060c2ee81571cf63ccc29240b38b920a4405982970302012c07381ab034a19ba14bc29705230a440e481d101ce06042d784310b262da464e44318b92084457a8453064d039e2e182b901cd0a462e481571c9216c473940e5826a15244f140b3852e392203cce5b0166109421880790d4a0a4407284cf0dd60a740e481d1042214542f9833f8b86118c19f86808a2b18d41b284f5830602d214ec52f0539133e05984250dd6051c07280b30a5d1166267847a87bb32ec1618ccc853b392410c82ab03d5039603c86a501ca0da414e81c903a21a0214ec6a502ae0a6672481030c69039603c84310166109437580e5028f0d543f440e58d4a084410581571c920d54081869300b501e621880b30dd601e42be81470e5a06040ab80e503a618d41b281830d09051e1aa85fa80f310c405985c900f2055c0c08b690b5e14e428e89eb0b3901e637584310166109429c835507ba0a745b4804b057203dc2ff836b0ec61e7c05984250b8617cc231846509ea145414c807900f61c4c22c81470e4604ec3f745ff8a721fa214ece49046a0aac0f240e5853a0392218c0b30bfe10c433f469b8986055a33fc52f125510c62ff86a50dd602cc212867f02ae06040e883550c6a0da43f48139040e047c218467f8d4a170c33f804b05720724073467f8b92392410e82170b62144c73945ff8afa06042e180b30dd616942d8853907ba19fc44e43dd884a0d541ee870f1bb515f637580b3084a040c29c81250be5133e08d847089870724249c52f08910fee1b4859c852f14e42ce40e58f7e089a059ce5b193a0a341498135052e1bac2be80b309860dac1fd840308020d940f484cf02ae06047ad80e5071e051c29a8589092611642ff88391cde2f6a249c4931049133e0928f2b0a6a0b92261c57d193a1bac14b85dd099e130a2eecc43030216c42d2889a8aff172427a85248afb3274146813515de2012261c4c30d360d542be87e88863007c1638430871f0e3c0a243f382da177423d4297993a0a5c2e18e530afe109c76c83f30dd6130c0728146853b02a414e457f8afe10922f9c4fd0be60b921a8c3511e2d1116222869d06e60df46de44459b6a33141bb8db088871114221802e8bf714d42fd42e585ca16262c4837f06f6338a2c4ccd70702376a1e3c5450d360f1c2c485a30b0d1c9641488f911e610a4462470f8e1e102c20888dc8e1f23dc20688d8840b1cdc08582048e1b10941cd8c188df30fd460c46e5897e13041aa46e38e1e0c9a357c8391c1220da354c16911f91a76663836f1991192e1c7807d066a22d22fcca93112a27e43258a748863326421885f91935192e2dc813a8c8f3bb40ee461b9bee29145308e2d151117fe67381f91b2917ee21287e88bd301341ad45d1803632720d8c7170361165e1a987e88ab3392415585588ac3158416382c31a8515863cd8d848a7f1c5c35144cd85063e7c03242cd8dfa0b32228ca5f0692290a00fc01f08a1132647a88e70f7223ea257c89514be27e434e8a7486a73a1c1ad423f86a6276c1b9823e89270f744ed446787ea035a22cc35303f22a9c6cb853b1b21115e10081ff03f2359a228c451196d114e78f856288a332cc1b78cb4803f007c1be83771b15007e00f8d8e889307ac10d443186fa0dcc6a6438f809a013c0ab435399be32f429d8ce880070c2c30a800286a32bf457842bb9bda0a3e1bb8df4847f37b46f1853b1b4d08ee2a885d08447115c102c351128906be2d783428347274c1108942831308844a440eb8816291205dc6f914b102c62dd832f074e0d3427b858d0d79024614780910e89022e1a2816480230b5c0088a25017603ac05881890332283c0c684cd1382202438082d911a2022c0478a2b14620c345db41898022289405d89391442062450784810b9a1b843b489c08313004451080bb127216dc24285cd0dc206242ff886a8313004451280b101d6041c3e481ae81d7004450080b1017603ac0c48a0f090608ea0c9c6e30fcd062600887c905762f5a075ca210d961c3205dc2d7002202c407580bb0b6e21ac4e082d911a2022c1448a2d1e8903ae16b8011016203ac05d8a21044606245ab8a0e83131f24083872481d70b5c05d80111402289407580b1114e283c1a782d911a2022c51582231681052e27b858d08a503ae0088a01144a28843388a0f0162041c5328bd681770b5c00880b107aa2f5a058ceb500230b5c00840a580f601dc12d408f8a8a052a008c0b1014a00440cc80bb01d6023c16c81891cd2289c3e587010f1d0626464808b123611641c7408f8972123c2e18545083a258c68c8313032617942658d4b011e3172075c0bb016202940088199081e172c7658e6e817706340088ed1036e02940cc80b10b963b2c2e68e090dc21f1c2fd40b1814a00440c485b70162068c05d8a2710d215447a289bc8177004405281990a9202c40d18e690175039607580e48177284405d87051d8a1b620d1c48f0e1634640c2819308cd02c60528011031206640588a1f11e239ba058c0a50022068c0cc8549031239a42db8a0b14220b643d188c9065e022c058854f1419) (ReplayFast.packedGroup 6 0xc1c76240fd891e00ba07bc34d0295029e2dd8bcf0346294a017ce5b005d01064f78a93055209aa017c10303a207240db801501fa103c0a28ed70082029c017839f00461a02053c79f014d010600a840f01fa040c0db81451dae1e7c37a850301ee07440e48041029e1a0207bc79f01ee075c54940f786321bfc4478a968083051400a80fd02060d5476b80f7062614a43b1836900821fc422240f7802a040c07e879f03a207240db840f0626051476b81b3045e0a6414e818101ee00bc053c0a71cda04c214ec40f0f3e1bd42818ed705460ab416d824285330d542128df71b6a367422883190672068a0a2c01501fa0a62081c1451c920aac1518157020603dc077801501fa103c189879f053a3b5c1178243057600bc053826b09420db442d847f094e02dc4f442bb86aa025c19c8d711a2236dc15d8d9886730d241a68a4086330d2c1a68a3885b700bc053880d02610aee11e885a853b005414cc40f0e6a39ba14bc75b152509ae4f781b512a5090e1358948828b04940ab40fd802a041c1318181039207442d885a5055a12540a780fd0532122c06086470bc6051423b8471022e05ec79982970486160a14bc297020e060415685af0b4a16c413181d1039200541898ed7029e03f414c848b0c8e192c0a2822f0bf211dc23881171e662bd45524299887a12c409f83a116f50a5e00a8010852301042c9428f85fe0bdc436428b86de36e2135ca5f036a276212ac0111dad09262d9846b1c8213b427b8b77069a249c18189fc847f372466583771b7d02ae2dc8f0a805f0e7c25980ab005d06ce4ad8a9b13f61d6c53041358366095200ac015024617440ab40e7823a049c23b407980f20d346fc8a4c81cb2a2454383db14f9035e4f38a790ec22532025c04b12a100560c580148167294c1a48a3e80f329ec1a68a4e809729544058a90802b065400a85ab0302175c2cf85a90cf2392c73940159cb601e405980150a8a1ed402583c7064e05bc07280d70daa08fc3ab86b10b0e106429f801500f215143da804b01ca1d5c06b8535002a012c03c80d7064e151455486eb0ab2039c0db8181054604d211fc421018e0f4a09ac79f060208fc42d824918b2029c09a8e6c84933c8c0da8ef4847f1e7c14880a7026a39b40ebc9dd151d04d657683e510bd04c64468a6b027627ba073c01501ae012c2ac81cd01661b5403c832701ca05bc1e38e810faa0f4a06bc0150096035c072c64d0269035e02580b306d61c52053c83917b612ba025c015016601e4149828d026a029c36a804b02ae0604345838f01ce0f4a025c0a7002a0a34149807901661bac6c480d700960394073c7bf0c55039636a835307a5035e00a828d1b12029c05986d5026a01e4724838f07a6060c3ea40a7802a0a3409a80b306d6200a00ac0b30dd601e400a80e501ae1b5437c80a702ae06040db838f07a6011c31a839f0d3614dc5b6889d0b120a3a053c0e70a6e04c402585d3014d04c6073853701ca3924155838f02061a041b28c19014d039e261855881af01e400a80e501660dac1b480d702ae06042d882ad071e18d430c80470a7230641b4836b07a60b9423287f904d5039603d8077026a3a1407240d781660dac00a86eb01ce012c2e98c190572012c06b83690b860b6c29c81d70356118c17240e786d20a6206bc5c3003a012c15c81c90886143428b821a803b08742898216802b02cc375807908ce039c00a815703022da434585af055a0e3c1e9833b0daa18644f58f46802b01e437580b308ce039c00a86d5003a1a2c02580d681cf004c03b807d01af174c1e9401d803a14dc72482ab071e040c340836501ae029e09282e4803b1b541428d89053a07442e983d3014e058a00ac0b30dd601e42e185c906d60da406b80e705321a2c02582b9002a0ce400e40158572012c345836b01ae170c00a83530d8a0f4c2208e4a81cf02cc2e486eb0b86039c72483e103920744108833f05c9039e0598369107a18d2059c0790262151455480b3064e17742a28b671c2e161a059c0790dd6039c05981310492151411f81810b62169414584190bba14d42d6428b87e610ba11fc6eb026201e42a28aa901ce02cc124828d080e012c0db87b50a6a2d841a9828b08321f5431d83bd100a05b40be87a5124a08fc1488bda851714d42cb42498a8a2aa469c816f06321772098c6eb01ce02cc14b8537080e04c402782490fd104c60988249857e1772098c6eb01ce02cc14b8537080e2db415d8079030218d4098889d09fa11f41cf81b7051d04c60c082ab03ae14dc145824902621772147c3dd104a3824737882305e622fa124c1810b6216943f489e109fa11f42af828f0492190423d85cd098a1b7c62a8e0114362a0453f42bb880e1bac07380b3052e14dc15d835b08610aee5b681b70a6e0c6c3df8233057622741ee84530b9a1b8437386df0d5a13242fe8e0107661cfc3a086a888a7120c5ea43dd920a23ac47c88ff0c8239c215dc53707ba0aea218c12506a1101e0ab8e490b62169473943199e3e134a147cded051e33a214bc6eb01ce02cc297892b052e060418c83dd8262310a18cc52f0577049427e4297855614bc22485a50b620a740e6852f036e2da414b80a7026218ec18c847108fa0a443208d970586373a14bc1cd0a5e13f423e8b69036e157c75583dd0522190415d42918d5e)) (q (ReplayFast.packedGroup 6 0xc4c05e40d7828e12b472140bd814e0ddc2b6814a8177297c0c489d8804700bc188819d003e00b400680fb16f200ac00a8313014e008c03cc7c70096035c1978e650bfa1c04208856d0083154449d8a248047008c0178041001a007c01680fb005614bc0ce8b79075a0054194831300f236ec6cc8db30a760fac1b1867d0c0a0d843a385c303da171c3178ed10422084c15c8dab198a2d446904079833a007c017802b062200b407d8015069a3b440db8079076602ea011c02f0346008a03cc6ad0d9e1aac790834d00f2214405d80bd026d068e0ce870d01ef005418980f6833b00bc016801f01f600ac00a817f068a05820bfc015005e007c2d9802d01f600ac1888103069a058207dc1cd01f505862d985b908d630a455f83a7029616e41978ea90d95052e448832e8057003401581a08213196c379402b86d200bc00680190056009c2bf82071da1007e0b0801f0666052c0178311002a010419e802d001a04241ea80b3862608bc6dc8dcf154a02cc1a68be6821300541ea810882c30da400f4109812e12d408185b3012e0924116889102121314344414b803e0da472d852e828f2244365854f0f59025e614824905e20bdc44881090d96025c3e889b8826f02ec49a8a0c803f00bc00a8313003e00240a385c3026d051e00f802f0047008c37941378dca0d540858a651d5d008e2d881ae803f00341a0801f004600bc19a8311002a170c0a583d5084a0c4c2a5814700760e1c23e8a9f026d052e01783d5084a0cd40a5802f01ca04e20a5c01f0a9610940068341004600bc19a8311070e005418985c308fa2a7c09b80f781ee111200fc02f066a0d04006801500223b5c1898425003e19046e18dcd06de36ea0a3cdc10516372a09bc5b3020630a4124834d05e20bdc084868d137103de01780e584263b42011c52b17d5007e5a585c915ea3b42006c015062600bc00f804100120034260871d00b21d64072400d805e007c0208015062604dc02c802500f6004c011806d001a1c742f184b50612004407b875d10221fcc3eb876d0a0a1ec209bc01f08060da42b340e586d2157a020c07d0676016200fc015062600bc00f804100121d64072413593de254c14b8a5682630cbc36386bd074e112a072c0e50eba157a072c01506260104004802f003e13040a481ed13e22b640088e970abe191476b829f02620d1410283cf079206cc37980ff1da216c42d285af055a05fc72684c5080a388410980e5082236746d68d13199208e43f64131805e1bcc07f85b10b5e38641a180588083007c0178c0100821b242cf8ca4808300bc03e8059005a08c460081df002a004419a83110626170c76b86f31da216ac151879f0486010409a805b869a36e200fc02f00b6007c039c073194903de7228566815302a42b2405b802a00bc02d801f00223b5c189801500223b4400485c3026a04c418880f71b7104d62b981350dca179200fc02f1da21bcc098801f0abd04c672f8354803f0054188801e80b700bc37985a500b6395c248805b805e3b4403e8059066a0ffc09885cf00b504c623e8015005e3b440db807d00b20cd418883ff062604c409385cf088904d62ba8213088904c62d98ed7020603261a686cc803f109400f8291028d007e189851104261114161801e814f16e40534097923a24ba02dc139042600ea022c2f9107500ee2c5803b1bb60dd46ea403b86f60dc46f3402f805e073401d84f3092200ee017805b1e5a16ac395805b005e0a240178a6501de0734131801506260d5404b801101ee00ec29786410abe378201dcf2d055616942d585b114ca073441e85c3055e1404022803b1ae101160228134807708cc0f680c9046234446cc803b033a070c31683891d62180c579830b1b0205846624045818a011400e8444812309f412b405b805e3cb4155805b0462077a02dc02f1e5a16ac048801513e220f42a4830900b60aac0e6826314ca03bc1898097002204c41e68f0482630aac2d785b1039a04c409b81458a5e2b7209bc549061216bc2d881cd06d206843a58343078a235a098c5490abe08c412d83c50ac60d9c1a140978b663b5c0818145069a1a3c22a4091805e07341318f2d0556299400a8313107a00440488ed706aa109404b80f786320ce452b40979b6a049430d402f805e03dc04b80fd892e175204bc0f7005e0054189883d0b86025c3858225083a151402d85d7001200441cd86631dae3cbc09b4097802a20f401788a701fa0d5404b879f081e0c4c00880411dae0c6468881a30632304420785c31c9235c42d882a30b4a34c41218d99047a323c4ac40fd802a00bc453879f01ee0104294835501f901060088ed7008103f600a80111dae00bc4538313063236e207bc02f114e03dc24680fc817702ec52e40fd802a0044207879f029503de0178131002a03f4008802f114e1e7c76b8041114e1e7c20786f50d22140c0088ed7097203dc0db8e6d0bf20e7c0a7c48f08e503de3cf81571c9203bc15180f7048503f6017848d01f904c624b82c881fb005407e85b3005e229c3cf8011008103f601788a7002a103c07e8131029e13cc0d1c1b70b721bd47368e430a060d3449b414f802216e40a5c6411dae0d1a0a2ced70906040a098c0fd005e229c00a840f059216e400886f50d22140c76b83190ea216e40ab8e4901de0a8c0a582428207) (ReplayFast.packedGroup 6 0x644351404580ba1dac022819503420392022c05d0a8a12cc2eb8293008a19b40d881ad0bca0c0478f856702de166c33d85410b421dbc12c8213077e08b433380cb098a05cc094847d1131011602e876b0b72068402282d30c920db473784a7090a0622022c29300ba1514259841d0efa0424294804507a20e742b341878b720704703417f8342210c5ab884682ef0ecc0db876f043e203442a8843163a3842085c2f30e71042620e81870e1612e42a285410b0e0f441ce842e820305fc17e817f05f620ca07bc9991322268c24086b680bb004400a82d301ee21bc07b819500ba06dc324810b1c1103de07b831b002103de00880f700ba06dc0bb805d036e19247048e6d032a052c0db8e0907661ab436786ab1c020e440ce81010946042409a81ad8a5206c20cec5550e4218820bbc2fd1df103de169805d036e20fc0ca88470696121436640938f220bd4424407d89320e8a02ec01100ba01f400a81d680fb03dc02e8195012605dc16c86eb00f9024e00a819c80fb01f41798092833b065402e82d30c92052c4b6419389da140c29e8c1d0dfd05de16981d081ef01740ca801501cb052c73740c581de029a02ec05d0012039407b80c5130e0bf443840f7832a002402e848510fe0bf44ce40c580ba00240728af9046607b40ca831b0b9a1b9c36f85fd1c02031407b878d13561e240c940f785fa06ca062c05d001203940628af881cb065402e80091cde1214169899c80bb0b4c02e80e5090a00240ca89851346192427785510729017602e80c584ce03143b782930362085c29481ad03d501760728009032a04241698009032a017407b898480bb0394004819500ba1924123834508fa05dc21c878a82ef00242db8d390a460c0463380fa81ef00242db832f074e070a072ce6f01ca0bf41778853032a07b418d8e6f01ca0bf410185cd0dd2122437383a90dc213ec35681ae81cb173436f8e010dce17f4737800903da0c6c07b817701ca1ddc3bd89890466064e0b4864882ef17343708009039103de2e686e9091239bc02e8009032a03dc0bb80e481ef0a4c2e686e909121b9c1d486e109f61ab4737805d032a0c6c07b854704ce06740ac80a681ef00240f681af01ed05de4c2827f0d6e260a02ec2d3032a00242e58e3102ee26744c385cd081601720bbc1950012172c71885cd0b6e1b840c9817683af0b4c45641d185b222920e6caf50a710456258811481ef03dc10141938b6e1b840e686710fbe064a0e6c8411e4a257a0e4c6ad03872dc432441b390fe222c3c08888835f2ddc24284d708160d2c5b884c7076a0e641c141378f6e04da0d1c43909161c620d0c82b10ae0bf4416419d8cca09720c4c2d3122202dc4b24145922e05120a3c2d9028d05fe48782ff108905de4218f2512c1058616c82d31155052e16982d91df5051e16988b0828b26445ab89a2826f04dc17e82fb106104de48682ff108503960728840826b12144d1410b890a2612084c48501ee20d417d884681ef0bfc07b4101890a267a07dc485132903de17e891081cb0bfc17e890a81af0c7c18540bd82ee02d2037c15d00dd02ce16c8e8c80f301e413c40a789161a9a03cc275146a09d403c40a3874a0eca04bca0514660e3450e4093917222fc45e8671116d01f64118821103a19c440d407984ee24f203aca51069e28f202cc05910da0bcc4e240738b72176a02dc40d0771016617c82ed10bd009e009802706b60f62025c4ed0a1501164f9842280830a3c49e828f008900be191856e80570d3c5fe402394660bb44fc401f86263b5c42c400d803e0bc417b89c4801300240c6802e801300bc00a800900b2004c006871d0bc6004418484c1096a040403e802506ae008c01580730eba025c059402b805e002402c801502021c7425a84c10bc60c240098011004602b4051842706ae14b42958097044e03da011c8110fe61f5c400844f0fc9007e49682ed1279002600f882f002a00bc00f8073001a00240088ed7004e0c4c011834506660cdc084802b0f3e04d40208dce80571b941a2810b0502088c0c08093054604ac03a8dce804700b4117801500220c4c18880731dae04d405381a100b602ea004c01f001a0054189802f0b8614b4294802307aa004402584c100560d14102833506661e7c09a80090c16039403c80419da602ec02089570eb62a5a015c01f0096151401784c1005a0f5400a800d045e0044011852d0a520c4c2e18311026a029c05d834d1822182c5b5833b1b6211140158507041a360205dca5f0aaa296a053cdbb1b460d3405d404b805e007c1ea8015001a0044011852d0a520c4c2e1804b068a0cd419983550dca002408586750c1606040498213054604ac03c807580ea2a3c2aa8a9280eb3b4c03a802b0d562ae42aa86ca80f3370c6e68377199d012e008831306221e7c09a83191b7600ac020cabf0aaa0e9c365832e80571eb41238a96804700542968254803f00b40068015062600bc00f802b01f62de4011804b068a08140b080a700f2051c732870101ae010203cc3131b9d012e006802f004600ac0bf8078808301040254079802a0c4c008814519861bca011c01f005e00b400680fb16f200ac00a8313033a008c10280a700f2003400f802f005a03ec011802b066608141a2819d16f2005418980d71b863b440db821309fe333c1d386ad0d9e)))) (q (q (q (ReplayFast.packedGroup 6 0x22f20a9c00912ca054672d82d313d103d600a82d5137503ce6278373187903764418e7b04ad02b600a8648813f0b444cd40978022025c3438881071a39fa04ac5550c91023e05685668107054463540719356011e05485cb0c8500ce189809f1b0a00cc0bf823103e2006c6b9403383b2096c1898d23013e36141578ccb008e00cc094806d02e6357403880dd01e6020c6d781330c02180c750838901ea023c0ab8181049e074c6cf863506522bfa047cd51036a01246b98db7033607141874083855e03cc0b680d3032e020c14d808f012903ce6918d5d01ba00cc68a826913c9020e11981570d16345413487ec808f0184189809f010605fc02340838d760952023c25b03020aac0a482af0626027c5818d851a4600cc0238daf0266180c78c8ea101e603746ae81531a2a1fb40418233045e367a023c25b06262c0c0a480d3008e09ac68a404782ae011c128863884d73dec3f6425b8626027c08c8560846336140fa8dae82ff36140fc8cca813f29b432781e8805f027c135802e813f096c504402f91c6027c1188a090eba05fc4a08221005e2922118c8e300120b3c4c6417f82fe0bc44e8417f84ea263413b85bd05a208c40bf8a48813f294416982d9013d09de1698a5084eb096c00a8a0884d70054168898c84b70b3c16a809f931a0024471402f9496293c04f802f1281027e2dc809f11c600244c682fb02ff07043a9402f949600bc0bf88e2805f154c18d85b903da0024336898d06020d1c177802f149909264d982ef13f5090e2718ed8847f090406b423b966a2ccc2f241d78152075a118c8e30eba292a113cbbd1365061e0c387ff044e00244804227830e0b545174187830e27d2111c4c71c7100be36c87050bfa2f1c6fc802f0475061e54785b9030e088c11389ae84472a645478a970012240429886410abe0c3436c8df90e0a07a42fe8c0d1b2d061e118822314b62a5c54782a9030e151c450865f0e0608fc4d785c3061a090c17985ed0bd6224c29d8a9f05d6126c5384243861a1f4c708423f952e088c52d8a8f069a2034359845f031606544498a8308fe1c7a118c22314b62a3c54b818704622a6445086c30a86087c3b781b7002a0d344d787430316224a118c22314b608c4547422785de089a118c569152e228436186411d6d088e54782310b72190418685eb0e021e1c1114239861a319a118ca8f0b7208c40ca8a828463061c186827f14e2319c1778222844f0c343208346844b1bdc78e418792ae2a5c4fa8223030e2a3a111c015135d076600482cc837b08fc0de81d8810b182404241bf858a1f0a0dec38106f236f20c9c193123106ee0de8223037606fc48c422391fe06ec4a9419d833a2c84427404b8aa638041c88bb70586012a0bec17d0b41088629681b0842702dc1868b8a840b235418288c48287050c00d858683ff02a400841fb8c4618ac2c141df85ca18ac1a8407389de01ca0eec43915aa169c53e80ef068a077400489a503fe221c17e81df036e07ec314865283ff10e434141df83ba00244d28ad501de29f417e81df0d561ad479084a503fe253c2a48009048a0a1412b821f1c2227a20ffc1c103f70a9415b41df8872169c1a28a7d0ff62a1a0eec4bd11f2127c16889a483b3331c1ba8cc883a3058c29240a1880a028208ac5b90229072619288c10fc5024e3c8809310d105a60b48c4112dd070e3ea83d6836b011c6a841b38aa219220d7c5b90ddd068618284c708c219aa0cecb211b8903c607888ea83272524078883a830f088415382fb0b7206d4639818682130bec084418988fe0622072c55303261b442b781fb01c905fe2a9817f046d06261a687b9082219cc2b8838482ff064c0fd8e46826316e409841798b720d34098417782ee115c2bc8ca682ef07ec0f881ff195d05a617682ef130100ae2dc802a829f18441ac81dc815713b4055414594ce25bc17e885e826f04dc48c82f112dd04de17d82ef125904d61a681348157070405541358b721bd4348832f074e13dc2c6873c81d737dc0758a88822b091c7218bfd0c9207044aa4109838203ee2dc858e81ef01ec03b8258804b0d3461e4013804a004c0ec40e386d602d2065ce5f008902a60c58044813302a4707408b82f2312202ec02d18750116008801500ba01140ca831b05a60b642dc80ca80bb0b4c324809901160172065c0fb090a080c09d89648133026400a82d30196038a04cc009013206540844099801201142e686e90912065408a82d30c9202644b580f6822b1734370865d0d5a1b9c004805d0b72151414982d30c9239bc09b84f9035a05dc792855512d104262e587848117022c17040e583ea1bea071c2d315cd032e73486488133002432481ed0636173470486e10dce1b7c36085fd1c0219dc0658e8b0c7a39dc0b4809901c5032e00486491cd22642022c011002a0b4c16c80cb008a16e4254881705e639bc37787390f29032e02e839f0966053a022c04500ba12cc00480cb0a920b4c0ca8649028a10ec08a88af01ca11f436b8c61021204d20a2c05d0a9200242e58e3101cb173473786e70e66212a065c009008a017425981a101960b4c32480e5087604544578e6f08fa1b5c6308135078204261e182b281cb0b4c32485b9028a05fc2a88e8b1e8a241a065c00903420174737847d073e12cc239404580222d240228b991e3e) (ReplayFast.packedGroup 6 0x39437783910a1202ec04a80b1063a10cc0f141158b8616fc6d48187029a05541be8115019905565dd8c710a0e31120a6cac115a6141c57441038b820df41bb8c2d000e0cd42f48b26803f040c0f48293041616fc2e085df03d600b43f081fb0022007a081c1e70412033c3f540a58bbe029434c40fd85da0c14633402f890600ba074c4b9004d039627684f11525037600288fe81972f740cf405f82ce017a059ca0b000a23240048c8301661d7450640b38166284408181728167282c05980c9142600145f688c8816702cc509800501fa2322059cc2b001202ca017c485005d02e62cc8bae80a3032c028409f81962baa02ac0cb00a90186065841480bf032c2fa400f8196003a014c0cb0c2d00363928005801a00140f68f3c801b07b400281e500520b6416880b918d601840b6800d032e060c0c581910ff2213c34a8429013e0ff402f40b985be0032030c48d001a07b4635855d02990036168800d00c2396c038406180c20654168816d1cb60b6416880dc80c30b4416c82d513020184168800d05aa02e2030c5c50e36018206ec993031226b205cc97f12f603944bc4061801a0b54168897f12e625e40c4816c8073006c13681cb0d01006e0e98920800b00340f68e5b0a72001416381f1003608d408e8d2e8037001416381f903ea00e469d801b193d00e676f8005058606fc08e817e800b0b4406e8061000a1fd444e8bc5037a06fc08c8d1f036208cc12982510bca343c05c80391aa603a40aa87f88363037403081ed0fea075400a81b0837b2ab40d8801501ba0c04100800d05a201c432486d90aa21b4a06ec0dd03630b6455683131dae361a06ec19103da32ec30681e0801b037400a800c82ef223453e842913dd003672d80dd03da0034083826303320064097ce9b014d003606e8e5b05b20b54006812f0f8a027c509843314520d344e282a903ae28ca097c00d0a8e037472d82d905aa28a4509834d0b863b2c5118ed7044a027c5198d0d153e0162006ce5b05b20b545148a13127a1dfc3558f21025e3b2c00680b0825f0b5472d82d9127a063443689c51e9604ac0978eff013d037616882d905aa037472d898081bb06c40f680dd1cb614d206ec2d1029a0b640f68527135a037402e81d504fe0a3473d899317ba1bf410740dd8a4e0b4416c80dd123207b40dd8279135903760f6828d0a8e099c06e803f02ed06c616882d903da06f42938c6b135a06c40dd891904f319241d986ab1e4202dc4b741bd83da07a40de41e1846a357c192811d037d06f616882d905aa07b40de81b103aa396c0dd81e1030d06f65568980831f00540da41618dda12520a6c1610d760b4416c81bd109e397c35d818f02da264c04f814d135906f60b086bb05b20b4404f81ed032a05b4214819682c3396c168848f02da122c04f81ed036a26b44c9814d9a16192204fc2d9029a005472d809e829b053416c82d51cb228720a6c2d905aa171c50e414b85ea053204cc14b043622740b085010362051c0ca8aad11f210442a98d930132365a0b0c21b113a052c0d8814705862ab40b988fe8297005410d889d036206540a58161028e173437484890347104426e40f181e222ca0cbc96f05a223120c0c07105a2051a0bac0cd069a320a05ec3f70179056644b85511129054e2dd836c825b005400c40cb81960b5c0968015019602a4169878c825b032c096877305b20024398412d85a6032e0658e5b0f9e04b43cb800905aa1d32096c0cb1cb60b3c3e740cb9cb600543cb880f0f5e176433084130cee201a064c0a90192172c0658c8302a612045f040c9819602a400480b30906011476881b7019602a400480c90165025e00c855d0a921c443bc8487012e0f0c1dd8d4b1c9630da04bc01905d218da00cce5f0032041c0498c4d110204b412280cd06621174205834b076a0e1c00c8e5f08721eec00c8107025a091434384c71cbe0914440840b189a024c00880970662068c22e834b076904b600c81071102313472f80930ef20d146b0863f025a190c198845d012e398a096c2e90259053e199835e819b309c18a4019814e122c3888e5f0872006402180cd023a053c0cb833302e211e200cc7111cbe1f343f880a70be21bc402f848b02b210e45e98129062e134c0ba8019029e0ccc2388c230b4a060404988810ffe19a42d981bc82b3397c0ac8665014d068e26d8a7c8033122c21c80190f3a068c2f18bb084ef3db412e4093981201140494275851a0a1429c40ab85f602aa135c04f029d067e1aa835b0092067a134c62709d1096e1a38e6507d9090e17e8246846307f411f420f869a083c65f81f91af5083e0fa820e845f061c05487fe83b30bf4721419b88221ee43d9417382e62eda0abc30d0bd5051e0198e5b028d00ce0ab80ef020e23a40cd88f708fe00544698033104e0be425088fc82af0764482819b11ee00544698033104e0be40ab8181036e169424a88e908fe05e447e403383b22414171801511a6076448288c30606066c47b88e908fe124401941d985ae005446941d78b7211320e2c0d5048506d60eb88a280e301c44d9419b891a24140cd82d711a5066e72d8015028f051c482417f999a07e46c3417389da154c38087030e0a1ab429e8b1682db05b472d89a482db172c4ce8153815209120a8ca350c86002416a890481eb05444b2815301ea)) (q (ReplayFast.packedGroup 6 0x1ea041c083011e2af40fb8b84811f07f40f74083803e2b245c481f31755011e00f85bf0bbe170c023808f0a6223940418ba104ae02ea041c01f0bbe170c0d28082811f007c04c8047011e087204cc1a5040e011c00f8448808f01bc00f85bf0b82177c2e18099019e011c0658ae515b6144c288820715a62ba412e8abd06de15ac56880710c8601ac02482b503162c02065c0470466033c04c806f003e16fc2e085df0b86036c2898511040e09745bf80e318e2311413283ef06e60de44308c311eaa0c6c190835501961afc3008c83075a0ca462b84ab1aae0e4a071c5bf0b860ddc62982650ad6218418d864281b701bc067809918da038c642851901b5038e0f685990b2a1534072851a808f033c0f6809900de038c02385130a3231b464280e581ca2cec5d040e58ad609942e0837d187a0d5456683ad0e0e2c52023c06f01c6033c04c80db0a22081c5bf804718a60ddc63840478b82011c62283ef06e630c47aa83550c02180c1d684ab1e32021c58586bf18ae08ac19683630a762f7a023c5bf0b86011a071c0cf013201bc2df85c315ca2b6c288820715d22af4023c56b109a011c75640d380de16fc29c80da819f034c04c806f0a26146463680cf1909034e03780d30a22036a069c5990b2a16fc75e40cf8ad600140a3409980de007c6038bfb1592144c1bb8bf480f72e8400f85bf0bbe170c12e80ba80df01bc00f85bf01a6038c297853901322b7c03d8ad106e20074569407b957a2b7c00f85e10b82177c1aa83cb004e097403d8417083e028e0c280b4813316fc03780d301c614e400f852f003a07b400f85c10132028c5ff80cf1891038e5728ba118ee013405140df803e085a069c11f01aa0afc273842d07ea2cb2067c373186a0d541e583ad047e2c3a051c01f0b820dfc1bc8c2d17ea0d541e581fd075a08fc5824099957a2e441bc8b9a80f717040178f66809b17842ef807b1ec20134160823a811f16fc29740838e4e0752037c1b70812023c0378ad101060d841fa80a50b2a16fc2e085c3019a320c27f86b308b6117c1c1847d1d9e0b045928f0d0d0e04643b840838b3216542df80f3185a07341bc80df186901be2e085c3009e3d840378ad301a603841198355000a0eb4041406f81c6013c0678ad7065a0f9c00f8ac91ec202640db85e10b3216542df85c10bbe170c1aa8bdd075a009c1e580e104b22abc10f8ae5040e0734560854d012a190c0668c831ce2028c12283630c4e002c03740e38b820d542e180d301c208cc0278f61000a16642ca85bf075a0f2c06b8379162a2c3c06f81cc81a7013c57140cf8b820cd41dd835c8157013c00f85c10bbe170c0ea805d0caa0d741e58276811f023c04cc5c303aa004c00f85990b2a16fc0028c6b036a39ec04a88ff0a72026428e822e811f16fc2e085c302ea007c193816f01aa023c60780ab040e06940f58d4f07ea02d2055c01f011e16642ca85bf043602941fa81cc814b065460c408f868a17842ef83f9011e02841ec8094814316fc2e085c302e9025600f86e2811f023c0ca842a811f16fc2e085c3019a320c1a7888081070f2c06b8b0480f70dfc61e404b959a0392012c1bb1735007e0128325004a007c26c8a6e803f00940c180d3003e038c0128595000a007c2cc85bf0b86309432b8d4f0a4a082c13a81b5113e240c4598ca311fd009600f85990f56009459f8529052a3c5404a80b50b7e17042da85c3019a320c08b81851b520914767834d0d8e05e46ab8007056a1a1c2048981027a2452012ce250f56007c13985e10b7e17042e180cd0c86320c02582110416029403d819b048a0614247802509d101ee2df85c30b82320c06687ab003e16642ca84c501421a2414381850489012e2df85c30b82320c32180cd0f5609cc2f085df009613141a68689187a09141aa81850996009c143404b8b8616fc32185bf0b86170464180cd0bc2177c1a6819b187a09141aa8185091e009c13440258b3216540af81d0803f007c2df852f00f616fc2e18025030e007c02586430aa6157c642404b84e6020c2df85c3050a012c03880ab12b5020e2df85c30302012e02585531d7501ee01285bf0b8626b400288ff019a0a144a982fb003e2a540c385530b6a096a012c01f0abe32142df85c3004a01ec1178a8a80f701ec2a88a8c80f716fc2e1822e804b15540ff8f5c803f170c59f8155003e01ec03b86b917422fa458a823d011e1d9c3b285551909007e0aa85950b86007c0128113019e020a089c709019f1a840a68b2c804b007c0aa8025019e16542cd81210e120454350811282430094090801f02aa009406785950b86166c71e8b6f08e21a84041c42f0105055601285bf02a9007e01285bf003e055610a8534822f16fc2e180cd030a032200fc01f022e2f141638b5c829b058c2018a84822b11b40b18e3c804b2cfc2df85c3004a0a4c0ea8535174202ee0da81ba812b004405d4025812a007c59f85bf0b82170c6418c6b019a08640708bdd004903961be8c3c81772cfc2df85c30d721e645d0409584e6007c2c087ab042215dc2df85c10022061c04a8abd170a2f2c5d280070a0e0df458f8b91171a01342e940958b7e004459f801f0b021eac2bb85c30f3202547ab8709062e106c7b38c1f05862efa04ac5c30b7e36a40c385e10b2a17042da847d022a0d84232846d0fee) (ReplayFast.packedGroup 6 0x2df2013c2c108de0464593401d803a0034001801f0bbe04342c38adb06ea0dec56985a315a10076006847d000217842e085df038a009c3fe400d8002003456f804b15a60074568836f15b6137c3de851e803b17041aa801f0006177c016801d0796161c21f8000805b0034016801d800a0072016c5010b820d5400f8ac90002000c2ef85c30796012435f810d0b0e2b6c1ad8ad70a521014288804f07be01745608abd013e0574299401d8b82177c1aa83ad001a007c2e1801d17ba03840168aca803b2abc00f8ac9000615a42ef8abd04ba1c1c130825f158208ac562400d8002007c2e08031080200340258bff186a0d5456683331c360eb45878bdd003a08fc5cd404b88ca0002006c0310002007c006846517fd0036018800108ca31dc2378b59001a1b542898037858e2efa006c00100620df402880030096119463b846f16b215d463c826508420eb401b85690b7e316c19580a10636014c29a81ed0019014e0008401000615a4280851307162efc29d82cb17c605f460f405180021194632404b838a0002018c001006200a41be8373038a3112014c5c106aa00040e28028806300c4025801f06e62fd400180f306fa31142ba8c5304ca15a4002801f06e62fd401b800d06360282025c04b01e617042ef85e1004e0004001801f00522fcc6168421017e15d461f846904ca0fbc5a68ac7017a2dca018c3ad003e17042e1803118922fd402883cb160a014c06b82330482076c5c84053803e2fd40f681fd01562e42028c01f0b82177c2f080270002000c086858708d22d3c02883d700920d6c0168053176a0b2c60980c709d5014e28881ea80a3040c62240318b8201ac0008377006213842e0806b06ee00c41d68001003e11a40288bfb16aa014c62b83350d7e2f745858231172d014e1bb801f17f6000c2ef8587021a170403585e1004e00041c383e707ae01241ad802d00be14440298bbb02ba015202fc1eb17760b2c60d8b83032213aa029c001080a17842cd84d3016a022409f40518002385c1e583bb0b8200042ef85e1004e000c26881c280630eb40008003003e17842ca859b18ca2ffc20e83bb079602fc62d8b0f006211dc0bd8499027e1f640a480848097022c1bf8c16803b07f404185131741002e00285bf0b82170c0da88291dce03c45974001801600740004047986a0b04592401d80da047c3fe40018016007c2ca859b08ea2cb41fa8001091e1ef438a80a0801b02fc26640018006002c02385950b3611d4596804b07ea007c006800117e500362e0800d06a9000605f8005169a059c1638bb31f1e30fc13283f100be0004028400d801616542cd8475165a123c00f85e10b7e17042e18e1d06662f741dd801d045a31ac0da818b0019012e1fa801f0b82300c002857b075a012c61c8acd06662f74588823f1739012e2e18005003e300c05f85690b7e170401b806518fa181c2ba85f719020994141831b02e9011e2ca859b008e11d40238ae100162cb424783f5156e059c2df85c10b861ef409285cf15660eb4778861f1e32012c568817501aa13d2025c01f15921704566833317ba2abc0438abc808f047c0238ade8017012c0058053156e2d7c56f4053803e000c08685df0b0e002c029804b00c2319408d80071655018600f8003021a177c2c3800b00a6012c2ca859b06ee0df403085a308b2001c5934061986a11b4014405396aa2cb42d18b30805330b4618837715a1002e03d80290016059c634837d15c100a600f8bfb06fa2b22005c5df003e000c037810d0a52044459686d50b0e01ec5a98329005a014c2b4808f15b62b8456b804f075e002c13081eb1581002e1f1802900c2002c2638392811f0df46348c5707d207ac02a8bba80f7007c001806f0bbe161c0868111165a2d4c01685a30a5230c45688bf318720f8c0b3805503d62eca037c1110006007c2ef8587021a16fc596850f0a69012e2ca859b08fa012c0888474809f007c037404b8096013a037cc0b01862b22027c00315b6013c02bc2c11655013e00f85df0b0e04342ca859b0f42168c22c404b87022adc023c2c102322aca001c04b008e007c10b85c100f6000c568806b06aa01bc2f085df0b862f74027802d066a03841eb8057167a2d12001c06f00f62b6c00185bf0b82170c1b78ad315ca14bc2878ae90ad6190c426818b069a0114530407b808e01bc0478bbb00f630c43d0837318ca3114163846d16a901ee0378047011e2eec00f8c0b009607b42f085bf0b82177c2e1835500d631b4297850100f62f74027802d066a03841eb8057049e2ce45ef8b2b15e618c430a408f8006012c0f680470b820df41bb808f178a2ecc5da8355159a26c42d183ad15ee2e145e482650ad61c1a047c37707020df4001804b03da01bc2df85c10b8601ec59d852f0a02023c57d8c350a1e30fc2b58643109a062c0228125044e2c92047c5e10b82177c2e1835500d62f7402789b1005a0cd407083d700ae093c0878bd9164e2bcc318813280f7012c02380de8007012c0f6804700de007c2df85c117f62b245d58c0b00061804758837d06ee2fcc5fa8c071362168c2978b8904de2212001c01f06fa2fcc2e0837717ea0ccc56685e90005012e2df806f009601ec047853918d9023e2df8539167501ee2df807a809716fc025807b8a722b92025c5bf00de034c29c8c6d0096))) (q (q (ReplayFast.packedGroup 6 0x1fe06a80710172017c18280d70192151c00085910bda0b9c6fd84c50256087c29d86db13921f6c25a806f012a01fc05f40db81aa01c406480b9189a0cbc1d3805f01b603f40b640db81aa01c405c8001012e203402b40d781aa01c405c805f189a016c0528305068d03562b4801101aa3134732870102ae016a06ac09903160292069c0170426016a068c0090179033e0028028819b001401940cb848e005a064c0a50172027a063c06f038201da061c0b9003102fe000888101262d9464140bd800a00c205dc00500a502e60c88b990e2e3c7c3514055800a0092013c0650852011200bc01700aa0014167802700121922003c0071d2900060038000816f001c0ac40b5800e0922058c00702a102b600381928157001c0c340a9800e0812052c00702d1028e00381dc8143001c770409f800e04da04dc007033902660038144812b001c2f34075800e01d202cc00700b101060038040811f001c0754079800e01e2045c0071b5102260038792810f001c16e4085800e2712041c007144502060038a3480f7001c51c4077800e24fa037c007131501b60038a0480d7001c5224069800e28f2033c00710510196003887280c7001c4434061800e225a02fc0071301016e003896e80af001c4c94055800e28ca029c00711f10146003874e809f001c4a4404d800e256a025c007129d0126003893c808f001c5444045800e273a01fc00713f500de00389d8806b001c4364033800e2312018c00711bd00be0038918805b001c44f4029800e2352013c0071205009600388ea8047001c43a401f800e298200bc00713f2007c0018195150e062c00b401f800e008c0c589f9112a0bcc52f85bb0dde380479081950fba2a1c262801e8047397c00389f9112a0bcc08581af0001007e003801f1e861ce40958a5f13922684521401f800e008c17780ac802f10a444a4011836601c2000c017002205dc0018441004a12cc4f7830d003e0bbc000822d11b6092a012c01102ee000c0128a5713de29f400f82ef13422902000c3870bae27bc186801f05de2a4c13d8001152900964f7801f05de16f43aa401f803e26b200bc017032a28a2008c18b002100062a28000803f002406e401d8916189200bc31b0023206400480cc800300042f2400b8966000a003c01105a600540058195015226ac00385cd0dd212240d1816c8017005400380150152002c48986490b9a1b8432e80b712cd002e00a818f000e02a43248b99035a0c045f289a6800f12140ca816c8007396c0018007001600240548ea48017001416980151151001e00280030d0e002474740038006001c0c586868007396c001800b0d0d000e00e80171cb629ac005869f0006007c53a84ef0aa20e543c18a3a803f007472d801714d6007c005899b0006252c0e080251ab603ec1a280ef16350096005899b038221f451d834b0102016a00fc0171cb629ac5238003026a0654531401d9cb6007453b804514d1005e1698016803b005c16980171cb629ac00e8ec1051a151c0058e5b0d3e000c53a832f035a13e42aa8186803b396c4a581c1000639b453a40178016396c4cd8045132d001e00480068017005c00480070012002c00e847f000a1234476401d82c2007a005c1610012007400180b10012002a00fc009003b0014470400d8012003200bc01500120014747400d800a00ca005c00511dd001e00288f28007001c00280030012232c17c881e800f0054001c00305fa265c00182fd008a396c4cd4003820221140a5800310fa21dc00588790eba001a005c007044221ec1588236800f001440f400385a62112000c0170006000400f85c10bbe001c2c3800b001a010c2e9801d189e0dd4636400b800e005c000837b0246015a003c017000216fc2e085c301a200941fa800b1d9e320c24180070145002e01283f50002034400b847d0006007c2ca85df0b36060c0c58195014a0474091800b0c1e16145be839f1ccd009600b847d1176000200bc017023a000200bc02518ee005c0128b59000216fc0138538802f000c012801f16b200042ef85850b0e050c0688017004f083401b4025824e000200ec0030039005e000803f00c62c8c00b85df003e09742df85c3000a06d46b788ff0376079401a401d800216542df8539041a02e2001c0030b7e170c2e08195000231ac03385950b3600742e980e6803b000c0ca80a1001b00040938123008d001e2e085df01d206343788728800700040938001003e16542df85c10b86166c0018069000e3b3c1938c0f09d6026a003c01f0b7e170c00680c9019a303c003400d8b8216fc2e1800d00ee001c12280cd190600746d48134800f000404a8123000d0076000800300ce17042e180a1186a0d541ad808d0796043c003c007165d003600f8001000601a42ef8b0f003a003412e401d803e2ffc00085bf0b8600745cd824112320ad40918b2e803b0004006ce2718ed000e0028001003e16fc2e085df0b8600fc0d381b504ba3b9c01240018002009c006801d06f20dfc1c08003005210746224001804e003400e80010006138c00f85df005d009e006801d06f211f40008003003e16542ef859b004e11dc016802f821a161c2d187a0805b003400e847d00020de40138129001a00742ca847d0b8216fc2cd800106f2009c23b804d07ee00bc00185c3000a3b3c773818b021e) (ReplayFast.packedGroup 6 0x41a680b90316006c04f831b0d8e02b409886bd007a07040dc8435086e02240078659010d0026004800d01290026004803f003e00740308019008e16ec37786970cd6002c732870106da129c05a87dd1e861314069401d8316000a00dc015000500660ca8002801301ac00b801f19220002001c003001202c2009c1350001002600480131905002600b80090b76154400c80591cca1c045864019810a005c00485510b760164732870102ad002612a800300120abc05285bd003200740404019859e0026004806d00b5002600c80090036033a00ec3470aa2005a00dc01900360bb40688009000a3b4401281b700020d3c039401b80320c4c12a80030012006c03c829b17de036200dc2ed00060024022808d0f3e1874095802102b60ae4379401980fe017c0528bb90141000e0018bb90036009c00e807f02da022c73286ef0e023c84014804500b608e45c3804d003100a65dc80da804f006c0018bb9003a063406d401d859e006e000800300be0214052801b17721bbc790825518d6184c10f8073000206dc0e0875f0091006e06f80031905006626280dc800700240028029000600b417b80250b760c1c1b684a700660aa405780168007002400280250b7600a418380510a8e00e4019800105da006400d84d51e26187409d84c50256002c06a80028037130404680ff02b604ac30e40198012006c0188153069e129c708821f00e606dc76880908027002402a400785be00ac72f8007036e000400980190332024c0134013891600bc0158e5f000e10e405c8013050a00d407c803b0b4e007421285e3064e03dc091819102de07240e7813906ca168201dc035002600ac1428007038e0b7c05c848b087200ec2a48123029e046431984928077001c0158013038e0d1414282df005e02e400a848b1cbe06dc00080f7054213fc35686cf1c8601fc17e806500c6018405b8228806b004c015828505be00bc00a807f1cbe001c0db80010182029c05f8327068a0c0427f8e430d560bf47008f1d00c5004e00a848b000e10e402e801304d6029a009c007002a017400982df005602e429c848b1cbe000408281ab0352069401a812303be0d1403340359a9202741db402f80560b7c0ca80968057001c01580090332041c097402b85be001c0db8001013e009e7368016800f098c015819505be009c003808f005e397c131807f0002122c0b280a3068a104400b824300c100be131802b004e001c16f8001032a023c017804b02ca0d146ad402f82da1044038402b85be00040158e5f0126032a015c027000e0b7c1a2877902ca023a013c2df000210e4131848b005e009c1a2834b0b4e2202013c263005e009c01582df1cbe024c7218000804f098c16f8e5f005e024c0008027003100ae16f8e5f012600040158043018d00ae72f8165068a0b7c049802a805f098c01a80b90081001e16f8007002a397c0838059005e029a013c165068a032a003c069004e001c212803585be030c000803b068a0d2c0378077018a0422003c2df000216e40ca8007031a014a003c2df00321de41a28001031a16e444080070f5200d2013c027097a127c034c2df02ca0d1472f800100cf005c04c824680830b7c0b283450077000404f80ca804f009c16f8e5f0076029c00e80ef020e178c033809b0081019e72f82df003209d412e819104990106000804100870d2c0654041818e03ec037403b85be397c0008345007604b400a8041019500ee1a28e5f005e0b7c000809f018601fc17e80170bde0182017c34505be00ae0658000804f009c05f848b018200746f8814f1bce0de40918ce2804f009c03e848b1bce37c401d8379066a0d640218ce2804f0b7c0008def004e00bc0048015020e127c15e83fb005500be6f78d7505be000403380c70032030c0ca802f002d019e16f838d002d009e2458e5f0dba0b7c00080671bb60d2c013806880cf397c6f886dd13be0d640218ce306f2379c0338d63093637cc200817101ad019e0b5814080a7036c02f404d82560ec402d4035859e00d2022c053097e12ec064804d008a019c5dc8c8301c20912033c05309822202029c0c9097612fc022804d00ce01d4004830500a501d605980830b7608e2033c04d008a12fc01b85bb04aa3c4a029cf130b760152026c4bb0192131c02680090175013625d804d01910116052806d05da038c052402b81560114055805900ea014c015807a80a701d40368009000a019c0188029097a12e401281a100a501ee02c85b9001200140548025096e319c029407580b2002405f80550016002405e802b015501b600480cc808b13b42dc80c9098212ec25f804500da03d401b84c709ca1aac70082550bd901b62dc84ed008a01b4041807505da2d02036c2550b72319c78e82ed0e0202cc35684e4808b01ec034804500da10cc263830505521d22071c009019d013626382448097012c208804c81c33b3c1cb402f80d6088c0344011802200ba06fc34d000101ce039801681a704ac00140118022034a06dc0db00b5037605a800281b701fc04d80a186da129c0508dfc81af1264269400384e2000a06ac4470005032625a8002817f12c400140b58882000a04ac0c90169021e002808680ff016c00b80db0006313406a807101921bbc790832f07563994380800109de01fc06a80710192313437a82a90aad)) (q (ReplayFast.packedGroup 2 0x1400a807e800b001400c80f5006e007415780990025001617785bd1cca1c04000830d0db2005a000c0050006062c006800b032a11fc000834d0036000c00480b9063638c442d820303820762006c009000602e40c5801b013e00045dc8057009e008c01b86f506da194424e84a701da005a005c0090006) (ReplayFast.packedGroup 0 0x396c003801b000a00042b480110006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29704 : (runProg 6 (evenMask 217) (s29704,get4 s29704 0) p29704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h52 h54 h63 h64 h76 h80 h87 h93 h94 h100 h107 h114 h117 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29704 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z987 28),(R Z5604 u117 117),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2021 71),Z6520,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3351⟩,⟨⟨Z267,Z5037,Z267,Z267⟩,⟨Z1206,Z5844,Z1206,Z1206⟩,⟨Z2254,Z6706,Z2254,Z2254⟩,Z3670⟩,⟨⟨(R u76 Z479 76),Z5185,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1553,Z6066,Z1553,Z1553⟩,⟨Z2613,Z6897,Z2613,Z2613⟩,Z3882⟩,⟨⟨(R u80 Z787 80),Z5350,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u36 Z1836 36),(R Z6288 u52 52),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2923,Z7597,Z2923,Z2923⟩,Z4282⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4914,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,(R Z5634 u117 117),Z1032,Z1032⟩,⟨Z2072,Z6588,Z2072,Z2072⟩,Z3425⟩,⟨⟨(R u7 Z317 7),(R Z5074 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1233 u87 87),Z5898,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6766,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3759⟩,⟨⟨(R u76 Z581 76),(R Z5227 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1617 28),Z6133,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2663,Z7137,Z2663,Z2663⟩,Z4096⟩,⟨⟨(R u1 Z828 1),(R Z5399 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1908,(R Z6394 u52 52),Z1908,Z1908⟩,⟨(R u121 Z2955 121),(R Z7658 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4941,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,(R Z5741 u114 114),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6628,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3521⟩,⟨⟨(R u7 Z341 7),(R (R Z5111 u93 93) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5978,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u126 Z2394 126),Z6834,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3803⟩,⟨⟨Z647,Z5270,Z647,Z647⟩,⟨(R u65 Z1704 65),Z6184,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7260,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4167 u114 114)⟩,⟨⟨Z882,(R (R Z5517 u93 93) u117 117),Z882,Z882⟩,⟨Z1956,Z6436,Z1956,Z1956⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7780 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4448 u114 114)⟩⟩,⟨⟨⟨Z141,Z4980,Z141,Z141⟩,⟨(R u7 Z1135 7),Z5786,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,(R Z6668 u52 52),Z2188,Z2188⟩,Z3594⟩,⟨⟨(R u1 Z404 1),Z5149,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1461,Z6018,Z1461,Z1461⟩,⟨(R u80 Z2487 80),Z6874,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3859⟩,⟨⟨(R u7 Z719 7),(R Z5330 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,Z6232,Z1765,Z1765⟩,⟨(R (R Z2874 u87 87) u117 117),Z7384,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,Z4228⟩,⟨⟨(R u27 Z926 27),(R (R Z5562 u93 93) u117 117),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u7 Z1984 7),Z6476,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3205 126),(R Z7817 u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4580⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4688 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1002,Z5610,Z1002,Z1002⟩,⟨Z2030,(R Z6528 u52 52),Z2030,Z2030⟩,Z3372⟩,⟨⟨Z288,(R (R Z5043 u114 114) u117 117),Z288,Z288⟩,⟨Z1221,Z5850,Z1221,Z1221⟩,⟨(R u107 Z2271 107),Z6713,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3689⟩,⟨⟨Z483,Z5195,Z483,Z483⟩,⟨(R u27 Z1564 27),Z6080,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2634 u52 52) u59 59),Z6901,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,Z4050⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z5370,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1874,Z6358,Z1874,Z1874⟩,⟨(R Z2930 u128 128),Z7604,(R Z2930 u128 128),(R Z2930 u128 128)⟩,(R Z4289 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4919,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,(R Z5641 u114 114),Z1049,Z1049⟩,⟨(R Z2079 u100 100),Z6598,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3451⟩,⟨⟨(R u71 Z322 71),Z5080,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5934,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2345,Z6795,Z2345,Z2345⟩,Z3763⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5231 u93 93) u117 117),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1659,Z6144,Z1659,Z1659⟩,⟨Z2699,Z7147,Z2699,Z2699⟩,Z4116⟩,⟨⟨(R u65 Z845 65),(R (R Z5404 u114 114) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1922 u117 117),Z6404,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2959 121),Z7674,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4400 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4946 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R Z5768 u114 114),Z1103,Z1103⟩,⟨Z2138,Z6638,Z2138,Z2138⟩,Z3545⟩,⟨⟨(R u71 Z363 71),Z5117,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u27 Z1352 27),Z5986,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u107 Z2428 107),Z6851,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3824⟩,⟨⟨Z652,Z5275,Z652,Z652⟩,⟨(R u36 Z1723 36),Z6198,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u126 Z2818 126),Z7265,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4180⟩,⟨⟨Z892,(R Z5534 u93 93),Z892,Z892⟩,⟨Z1962,Z6446,Z1962,Z1962⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7787,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4985 u114 114),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u7 Z1143 7),(R Z5825 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2222 107),Z6678,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3620⟩,⟨⟨(R u65 Z424 65),Z5154,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1472 u61 61),Z6026,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2501 u128 128),(R Z6883 u52 52),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3863⟩,⟨⟨(R u7 Z725 7),(R Z5335 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1805 107),Z6248,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2878,Z7493,Z2878,Z2878⟩,Z4242⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5570 u93 93),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u7 Z1992 7),(R Z6486 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z7828 u52 52),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4716 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1009,Z5614,Z1009,Z1009⟩,⟨(R u36 Z2047 36),Z6572,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3384⟩,⟨⟨Z295,Z5048,Z295,Z295⟩,⟨Z1225,(R (R Z5857 u114 114) u117 117),Z1225,Z1225⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6741,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3710⟩,⟨⟨Z493,Z5201,Z493,Z493⟩,⟨(R (R (R Z1600 u87 87) u91 91) u93 93),Z6090,(R (R (R Z1600 u87 87) u91 91) u93 93),(R (R (R Z1600 u87 87) u91 91) u93 93)⟩,⟨Z2646,Z7001,Z2646,Z2646⟩,Z4060⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5379,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1888,Z6374,Z1888,Z1888⟩,⟨(R u57 Z2947 57),(R Z7621 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4302⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4927,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5647 u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2083,Z6610,Z2083,Z2083⟩,Z3498⟩,⟨⟨(R u71 Z329 71),Z5085,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1299 28),Z5956,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u126 Z2380 126),Z6809,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3780⟩,⟨⟨Z615,Z5237,Z615,Z615⟩,⟨(R u1 Z1678 1),Z6160,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2714 u114 114),Z7218,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z4139⟩,⟨⟨(R u65 Z853 65),(R Z5413 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z6416,Z1928,Z1928⟩,⟨(R u121 Z2963 121),Z7769,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4966 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,Z5772,Z1114,Z1114⟩,⟨(R Z2159 u46 46),(R Z6648 u52 52),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3566⟩,⟨⟨(R u71 Z367 71),(R Z5123 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 (R u27 Z1396 27) 28),Z5998,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R u107 Z2440 107),Z6856,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3828⟩,⟨⟨(R u80 Z679 80),(R Z5300 u114 114),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1743,Z6208,Z1743,Z1743⟩,⟨(R u63 Z2827 63),Z7328,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4192⟩,⟨⟨Z904,(R Z5544 u93 93),Z904,Z904⟩,⟨Z1971,Z6458,Z1971,Z1971⟩,⟨(R (R Z3120 u92 92) u128 128),Z7798,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,Z4464⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5006 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z5830,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2236 107),Z6686,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3651⟩,⟨⟨Z459,(R Z5168 u117 117),Z459,Z459⟩,⟨(R u62 Z1509 62),Z6036,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2518 57),Z6888,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3874⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5341,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u36 Z1820 36),Z6260,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7531,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4262⟩,⟨⟨(R u28 Z972 28),(R (R Z5577 u93 93) u117 117),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1997 7),Z6500,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3319,(R Z7844 u52 52),Z3319,Z3319⟩,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4908,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1020 u92 92),Z5627,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2059,Z6580,Z2059,Z2059⟩,Z3413⟩,⟨⟨(R u7 Z303 7),Z5065,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1229 u87 87),Z5866,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2295,Z6756,Z2295,Z2295⟩,Z3735⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5206,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R (R (R Z1605 u87 87) u91 91) u93 93) u127 127),Z6100,(R (R (R (R Z1605 u87 87) u91 91) u93 93) u127 127),(R (R (R (R Z1605 u87 87) u91 91) u93 93) u127 127)⟩,⟨Z2658,Z7064,Z2658,Z2658⟩,Z4082⟩,⟨⟨Z811,Z5394,Z811,Z811⟩,⟨Z1897,Z6384,Z1897,Z1897⟩,⟨(R u121 Z2951 121),Z7652,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4308⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4933 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,Z5715,Z1079,Z1079⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6618,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3505⟩,⟨⟨(R u7 Z335 7),(R Z5105 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1322,Z5964,Z1322,Z1322⟩,⟨(R u126 Z2388 126),Z6814,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3786⟩,⟨⟨Z623,(R Z5243 u117 117),Z623,Z623⟩,⟨(R u65 Z1695 65),Z6172,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7232,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z4158⟩,⟨⟨Z871,(R Z5513 u93 93),Z871,Z871⟩,⟨(R (R Z1950 u46 46) u54 54),Z6428,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7774 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4440⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4973 u93 93) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5779 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2183,Z6656,Z2183,Z2183⟩,Z3582⟩,⟨⟨Z387,Z5141,Z387,Z387⟩,⟨(R u28 (R u27 Z1403 27) 28),Z6008,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6864,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3835⟩,⟨⟨(R u80 Z689 80),(R Z5308 u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6218,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2848,Z7363,Z2848,Z2848⟩,Z4214⟩,⟨⟨(R Z914 u114 114),(R Z5549 u93 93),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1975,Z6466,Z1975,Z1975⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7808,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,Z4560⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5031,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1197,(R (R Z5839 u114 114) u117 117),Z1197,Z1197⟩,⟨(R u107 Z2240 107),Z6698,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3661⟩,⟨⟨(R u76 Z470 76),Z5176,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 Z1516 62),Z6052,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6893,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3878⟩,⟨⟨(R u71 Z748 71),(R Z5346 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1827 36),Z6272,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2914,(R Z7576 u52 52),Z2914,Z2914⟩,Z4270⟩,⟨⟨(R u28 Z978 28),(R (R Z5582 u93 93) u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2013 71),Z6512,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3328,Z4654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4682 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z997,Z5605,Z997,Z997⟩,⟨(R u71 Z2022 71),Z6522,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3352⟩,⟨⟨Z268,(R Z5038 u117 117),Z268,Z268⟩,⟨Z1207,Z5845,Z1207,Z1207⟩,⟨(R u36 Z2256 36),Z6708,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3672⟩,⟨⟨(R u76 Z480 76),(R Z5188 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u27 Z1554 27),Z6068,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2626,Z6898,Z2626,Z2626⟩,Z3883⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z5365,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6292,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R Z2925 u128 128),Z7598,(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4284⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4915 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,Z5636,Z1044,Z1044⟩,⟨Z2076,Z6592,Z2076,Z2076⟩,Z3427⟩,⟨⟨(R u71 Z318 71),Z5075,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,Z5910,Z1235,Z1235⟩,⟨(R (R Z2320 u46 46) u61 61),Z6770,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3760⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5228 u93 93),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6136,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2664,Z7141,Z2664,Z2664⟩,(R Z4108 u117 117)⟩,⟨⟨(R u1 Z830 1),Z5400,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1919,(R Z6396 u52 52),Z1919,Z1919⟩,⟨(R u121 Z2956 121),Z7659,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4390 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4942,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1098 u54 54),(R Z5748 u117 117),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6632,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3524⟩,⟨⟨(R u7 Z344 7),(R Z5112 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z5980,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2396,(R Z6837 u52 52),Z2396,Z2396⟩,Z3805⟩,⟨⟨(R Z649 u93 93),(R Z5271 u114 114),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1706,Z6188,Z1706,Z1706⟩,⟨(R (R Z2744 u54 54) u61 61),Z7261,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4168 u114 114)⟩,⟨⟨Z885,(R Z5518 u93 93),Z885,Z885⟩,⟨Z1957,Z6440,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7781,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4450⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4981,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u7 Z1137 7),Z5821,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2217 107),Z6672,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3596⟩,⟨⟨(R u1 Z405 1),Z5150,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1464,Z6020,Z1464,Z1464⟩,⟨(R u80 Z2489 80),(R Z6876 u52 52),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3860⟩,⟨⟨(R u7 Z720 7),(R Z5332 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1791 u43 43),Z6240,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z7390 u52 52),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,(R Z4232 u114 114)⟩,⟨⟨Z940,(R Z5563 u93 93),Z940,Z940⟩,⟨(R u7 Z1986 7),Z6478,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3207 126),(R Z7821 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4702,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1003,(R Z5611 u114 114),Z1003,Z1003⟩,⟨(R u36 Z2041 36),Z6530,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3373⟩,⟨⟨Z289,(R Z5044 u114 114),Z289,Z289⟩,⟨Z1222,(R (R Z5853 u114 114) u117 117),Z1222,Z1222⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6718,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3696⟩,⟨⟨Z485,Z5197,Z485,Z485⟩,⟨(R u27 Z1565 27),Z6082,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2635 u52 52) u59 59),Z6923,(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,Z4052⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5371,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1876,Z6368,Z1876,Z1876⟩,⟨(R u57 Z2935 57),Z7605,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4921,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5643 u117 117),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2080,Z6600,Z2080,Z2080⟩,Z3456⟩,⟨⟨(R u71 Z324 71),Z5081,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1270 121),Z5942,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2346,Z6801,Z2346,Z2346⟩,Z3775⟩,⟨⟨Z599,(R Z5232 u93 93),Z599,Z599⟩,⟨(R u1 Z1666 1),Z6150,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2701,Z7153,Z2701,Z2701⟩,Z4126⟩,⟨⟨(R u65 Z847 65),(R Z5405 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1923 u117 117),Z6406,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2960 121),Z7697,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4948 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z5769,Z1105,Z1105⟩,⟨Z2145,Z6640,Z2145,Z2145⟩,Z3546⟩,⟨⟨(R u71 Z364 71),Z5119,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u27 Z1358 27),Z5988,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u107 Z2432 107),Z6852,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3825⟩,⟨⟨Z657,Z5290,Z657,Z657⟩,⟨(R u36 Z1724 36),Z6200,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2821 u114 114) u117 117),Z7267,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,Z4182⟩,⟨⟨Z895,(R Z5537 u93 93),Z895,Z895⟩,⟨Z1963,Z6448,Z1963,Z1963⟩,⟨Z3071,(R Z7789 u52 52),Z3071,Z3071⟩,Z4458⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4987 u117 117),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u7 Z1145 7),(R Z5826 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2223 107),Z6680,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3644⟩,⟨⟨(R u65 Z430 65),Z5155,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1473 u61 61),Z6028,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2507,Z6884,Z2507,Z2507⟩,Z3866⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5336 u93 93) u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u107 Z1808 107),Z6252,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2888,Z7496,Z2888,Z2888⟩,Z4246⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R (R Z5573 u93 93) u114 114) u117 117),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u7 Z1993 7),(R Z6488 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z7830 u52 52),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1012,Z5615,Z1012,Z1012⟩,⟨(R u36 Z2048 36),Z6574,(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3385⟩,⟨⟨Z296,Z5049,Z296,Z296⟩,⟨Z1226,(R (R Z5858 u114 114) u117 117),Z1226,Z1226⟩,⟨(R u76 Z2281 76),Z6743,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3712⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5202 u114 114),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R (R (R Z1601 u87 87) u91 91) u93 93) u127 127),Z6092,(R (R (R (R Z1601 u87 87) u91 91) u93 93) u127 127),(R (R (R (R Z1601 u87 87) u91 91) u93 93) u127 127)⟩,⟨Z2649,Z7004,Z2649,Z2649⟩,(R Z4068 u93 93)⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5380,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1893,Z6376,Z1893,Z1893⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z7625 u52 52),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,Z4305⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4929,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z5648 u117 117),Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z6612,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3500⟩,⟨⟨(R u71 Z331 71),Z5086,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1300 28),Z5958,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u126 Z2382 126),Z6810,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3782⟩,⟨⟨Z618,Z5240,Z618,Z618⟩,⟨(R u65 Z1689 65),(R Z6162 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2715 u100 100) u114 114),Z7220,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z4146⟩,⟨⟨(R u65 Z854 65),Z5415,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z6418,Z1931,Z1931⟩,⟨(R u121 Z2964 121),Z7770,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4428⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4968 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1115,(R (R Z5775 u114 114) u117 117),Z1115,Z1115⟩,⟨(R Z2161 u46 46),Z6650,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3568⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5124,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u28 (R u27 Z1398 27) 28),Z6002,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R Z2451 u127 127),Z6858,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3829⟩,⟨⟨(R u80 Z680 80),(R Z5301 u114 114),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1756,Z6212,Z1756,Z1756⟩,⟨(R u63 Z2830 63),(R Z7330 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4200 u93 93)⟩,⟨⟨Z907,(R (R Z5545 u93 93) u114 114),Z907,Z907⟩,⟨Z1972,Z6460,Z1972,Z1972⟩,⟨(R Z3121 u92 92),Z7799,(R Z3121 u92 92),(R Z3121 u92 92)⟩,Z4524⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5010,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z5832 u117 117),Z1182,Z1182⟩,⟨(R u107 Z2237 107),Z6688,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3653⟩,⟨⟨(R Z461 u12 12),Z5170,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u62 Z1510 62),Z6040,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2547 121),Z6889,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3875⟩,⟨⟨(R u71 Z742 71),Z5342,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1822 36),Z6262,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2905,Z7535,Z2905,Z2905⟩,Z4263⟩,⟨⟨Z973,(R Z5578 u93 93),Z973,Z973⟩,⟨(R u71 Z2007 71),Z6502,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3321,(R Z7846 u52 52),Z3321,Z3321⟩,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4910,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1021 u92 92),(R Z5628 u117 117),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2064,Z6582,Z2064,Z2064⟩,Z3415⟩,⟨⟨(R u7 Z305 7),Z5066,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1230 u87 87),(R Z5869 u117 117),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2310,Z6757,Z2310,Z2310⟩,Z3739⟩,⟨⟨(R u76 Z576 76),(R Z5222 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1606,Z6104,Z1606,Z1606⟩,⟨Z2660,Z7102,Z2660,Z2660⟩,Z4084⟩,⟨⟨(R u1 Z814 1),Z5395,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1898,Z6386,Z1898,Z1898⟩,⟨(R u121 Z2952 121),Z7654,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4369 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4935,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1081,Z5730,Z1081,Z1081⟩,⟨(R u121 Z2115 121),Z6620,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3506⟩,⟨⟨(R u7 Z337 7),(R Z5107 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5968,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u126 Z2390 126),(R Z6816 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3787⟩,⟨⟨Z625,Z5244,Z625,Z625⟩,⟨(R u65 Z1698 65),Z6178,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,(R Z7246 u52 52),Z2735,Z2735⟩,Z4162⟩,⟨⟨Z875,(R Z5514 u93 93),Z875,Z875⟩,⟨Z1951,Z6430,Z1951,Z1951⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7775,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4442⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4975 u93 93) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u94 94),Z5781,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2185,Z6658,Z2185,Z2185⟩,Z3589⟩,⟨⟨(R u1 Z389 1),(R Z5142 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1407 28),Z6010,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6865,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3837⟩,⟨⟨(R Z703 u94 94),Z5310,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6224,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2857,Z7364,Z2857,Z2857⟩,Z4216⟩,⟨⟨(R Z915 u114 114),(R Z5559 u93 93),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1976,Z6468,Z1976,Z1976⟩,⟨(R u126 Z3197 126),(R Z7810 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4562⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5033,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1200,(R Z5840 u114 114),Z1200,Z1200⟩,⟨(R u107 Z2241 107),Z6700,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3663⟩,⟨⟨Z472,(R (R Z5179 u114 114) u117 117),Z472,Z472⟩,⟨(R u62 Z1518 62),Z6056,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2583 u52 52) u54 54),Z6894,(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,Z3879⟩,⟨⟨(R u71 Z749 71),Z5347,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1829 36),Z6276,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2916,Z7580,Z2916,Z2916⟩,Z4271⟩,⟨⟨(R u28 Z981 28),(R Z5584 u93 93),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2016 71),Z6514,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3331,(R Z4660 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4686 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z999,Z5606,Z999,Z999⟩,⟨(R u71 Z2023 71),Z6524,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3353⟩,⟨⟨Z269,Z5039,Z269,Z269⟩,⟨Z1219,(R Z5847 u117 117),Z1219,Z1219⟩,⟨(R u36 Z2259 36),(R Z6710 u52 52),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3675⟩,⟨⟨(R u76 Z481 76),Z5190,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u63 Z1557 63),Z6074,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2629,(R Z6899 u52 52),Z2629,Z2629⟩,Z3884⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z5366,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6350,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R Z2926 u128 128),Z7601,(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4917 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R (R Z5639 u114 114) u117 117),Z1046,Z1046⟩,⟨(R Z2077 u100 100),(R Z6594 u52 52),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3443⟩,⟨⟨(R u71 Z319 71),Z5077,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5918,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2342,Z6775,Z2342,Z2342⟩,Z3761⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z5229 u93 93) u114 114),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u80 Z1640 80),Z6138,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2665,(R Z7143 u52 52),Z2665,Z2665⟩,Z4110⟩,⟨⟨(R u65 Z840 65),Z5401,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u117 117),Z6398,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2957 121),(R Z7665 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4944,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1101 u54 54),Z5750,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6634,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3531⟩,⟨⟨(R u71 Z361 71),(R Z5113 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z5982,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2401,Z6848,Z2401,Z2401⟩,Z3806⟩,⟨⟨(R Z650 u93 93),Z5272,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1712,Z6190,Z1712,Z1712⟩,⟨(R u126 Z2812 126),(R Z7263 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4172⟩,⟨⟨Z888,(R Z5519 u93 93),Z888,Z888⟩,⟨Z1959,(R Z6442 u52 52),Z1959,Z1959⟩,⟨(R u121 Z3046 121),Z7783,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4983,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1139 7),(R Z5823 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2220 107),Z6674,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3613⟩,⟨⟨(R u65 Z418 65),(R Z5151 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u61 61),(R Z6022 u52 52),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u80 Z2495 80),(R Z6879 u52 52),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3861⟩,⟨⟨(R u7 Z722 7),(R Z5333 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1802 107),Z6244,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2876 u87 87) u127 127),Z7394,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4236⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5564 u93 93),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u7 Z1987 7),Z6480,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7823,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4704,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1006,Z5612,Z1006,Z1006⟩,⟨(R u36 Z2042 36),Z6532,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3375⟩,⟨⟨Z293,(R Z5045 u114 114),Z293,Z293⟩,⟨Z1223,(R Z5854 u114 114),Z1223,Z1223⟩,⟨(R u107 Z2274 107),Z6735,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3707⟩,⟨⟨Z486,Z5198,Z486,Z486⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6084,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2642,Z6928,Z2642,Z2642⟩,Z4056⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5375,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1879,Z6370,Z1879,Z1879⟩,⟨(R u57 Z2945 57),Z7607,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4923 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5644,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R Z2081 u100 100),Z6602,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3488⟩,⟨⟨(R u71 Z326 71),(R Z5082 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1271 121),Z5950,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2347,(R Z6804 u52 52),Z2347,Z2347⟩,Z3776⟩,⟨⟨Z606,(R Z5233 u93 93),Z606,Z606⟩,⟨(R u1 Z1672 1),Z6152,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2710,Z7207,Z2710,Z2710⟩,(R Z4136 u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z5406 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z6408,Z1924,Z1924⟩,⟨(R u121 Z2961 121),Z7700,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4949,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1106,(R Z5770 u117 117),Z1106,Z1106⟩,⟨Z2151,Z6644,Z2151,Z2151⟩,Z3547⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5120,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R u27 Z1367 27) u59 59),Z5994,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨(R u107 Z2434 107),(R Z6854 u52 52),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3826⟩,⟨⟨Z658,(R Z5292 u114 114),Z658,Z658⟩,⟨(R u36 Z1726 36),Z6202,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2825,Z7273,Z2825,Z2825⟩,Z4183⟩,⟨⟨Z901,(R (R Z5538 u93 93) u117 117),Z901,Z901⟩,⟨Z1968,Z6452,Z1968,Z1968⟩,⟨(R (R (R Z3092 u52 52) u59 59) u64 64),Z7790,(R (R (R Z3092 u52 52) u59 59) u64 64),(R (R (R Z3092 u52 52) u59 59) u64 64)⟩,Z4462⟩⟩,⟨⟨⟨Z194,Z4989,Z194,Z194⟩,⟨(R u7 Z1146 7),(R Z5828 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2224 107),(R Z6682 u52 52),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3645⟩,⟨⟨Z436,Z5165,Z436,Z436⟩,⟨(R u62 Z1504 62),Z6030,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u57 Z2509 57),Z6885,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3868⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5337 u93 93),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1814 u100 100),Z6257,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7499 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4248⟩,⟨⟨Z970,(R (R Z5574 u93 93) u114 114),Z970,Z970⟩,⟨(R u7 Z1995 7),Z6492,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z7832 u52 52),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,(R Z4634 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4724,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1015,Z5625,Z1015,Z1015⟩,⟨Z2054,Z6576,Z2054,Z2054⟩,Z3388⟩,⟨⟨Z297,(R Z5052 u117 117),Z297,Z297⟩,⟨Z1227,(R Z5860 u114 114),Z1227,Z1227⟩,⟨(R u76 Z2284 76),Z6750,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3713⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5204 u117 117),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z6094 u52 52),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2651,Z7005,Z2651,Z2651⟩,Z4070⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5390,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1894,Z6380,Z1894,Z1894⟩,⟨(R u121 Z2949 121),(R Z7630 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4930,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,Z5650,Z1077,Z1077⟩,⟨(R u57 Z2091 57),Z6614,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3501⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5102 u93 93),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u28 Z1302 28),Z5960,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2384 126),Z6811,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3783⟩,⟨⟨Z620,(R Z5241 u114 114),Z620,Z620⟩,⟨(R u65 Z1692 65),(R Z6164 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7223,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z4150⟩,⟨⟨(R u65 Z856 65),(R Z5510 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6422,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2965,Z7771,Z2965,Z2965⟩,Z4430⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4969 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5776 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2162 u46 46),Z6652,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3570⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5125,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u28 (R u27 Z1399 27) 28),Z6004,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2454,Z6859,Z2454,Z2454⟩,Z3830⟩,⟨⟨(R u80 Z682 80),(R Z5303 u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6214,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u63 Z2836 63),Z7334,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4202⟩,⟨⟨(R Z912 u114 114),(R Z5546 u93 93),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1973,Z6462,Z1973,Z1973⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7801 u52 52),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,Z4546⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5019,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1193,(R Z5833 u117 117),Z1193,Z1193⟩,⟨(R u107 Z2238 107),Z6692,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3656⟩,⟨⟨(R Z464 u12 12),(R Z5174 u117 117),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u62 Z1513 62),Z6048,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u121 Z2548 121),Z6890,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3876⟩,⟨⟨(R u71 Z745 71),Z5344,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1823 36),Z6264,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2910,(R Z7559 u52 52),Z2910,Z2910⟩,Z4264⟩,⟨⟨(R u28 Z975 28),(R Z5579 u93 93),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2010 71),Z6506,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3322,(R Z7848 u52 52),Z3322,Z3322⟩,(R Z4650 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4911,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1022 u92 92),Z5630,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2070,Z6584,Z2070,Z2070⟩,Z3422⟩,⟨⟨(R u7 Z315 7),(R Z5069 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1231 u87 87),Z5874,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2313,Z6759,Z2313,Z2313⟩,Z3741⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5224 u93 93),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1608,Z6108,Z1608,Z1608⟩,⟨Z2661,Z7104,Z2661,Z2661⟩,Z4092⟩,⟨⟨(R u1 Z817 1),(R Z5397 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1899,Z6390,Z1899,Z1899⟩,⟨(R u121 Z2953 121),Z7655,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4370 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4938 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,Z5736,Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R Z6622 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3517⟩,⟨⟨(R u7 Z338 7),(R Z5108 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5974,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u126 Z2391 126),(R Z6827 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3789⟩,⟨⟨Z629,Z5245,Z629,Z629⟩,⟨(R u65 Z1700 65),Z6180,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2738,Z7257,Z2738,Z2738⟩,Z4164⟩,⟨⟨Z877,(R (R Z5515 u93 93) u114 114),Z877,Z877⟩,⟨Z1952,Z6432,Z1952,Z1952⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7777,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4444⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4976 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5783 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2186,Z6660,Z2186,Z2186⟩,Z3591⟩,⟨⟨(R u1 Z392 1),Z5145,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z6012,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6867 u52 52),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3854⟩,⟨⟨Z705,(R Z5327 u93 93),Z705,Z705⟩,⟨(R Z1763 u114 114),(R Z6226 u52 52),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7366,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4224⟩,⟨⟨(R Z916 u114 114),(R (R Z5560 u93 93) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1977,Z6472,Z1977,Z1977⟩,⟨(R u126 Z3198 126),(R Z7813 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4564⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5034,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1203,(R Z5841 u114 114),Z1203,Z1203⟩,⟨Z2242,(R Z6702 u52 52),Z2242,Z2242⟩,Z3665⟩,⟨⟨Z476,(R Z5180 u114 114),Z476,Z476⟩,⟨(R u62 Z1519 62),Z6060,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2585 u54 54),Z6895,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3880⟩,⟨⟨(R u71 Z751 71),(R Z5348 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1831 36),Z6284,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2917,Z7583,Z2917,Z2917⟩,Z4274⟩,⟨⟨Z982,Z5598,Z982,Z982⟩,⟨(R u71 Z2018 71),Z6516,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3335,Z4662⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4687 u114 114),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1000,Z5609,Z1000,Z1000⟩,⟨Z2024,(R Z6526 u52 52),Z2024,Z2024⟩,Z3357⟩,⟨⟨Z270,Z5040,Z270,Z270⟩,⟨Z1220,(R Z5848 u117 117),Z1220,Z1220⟩,⟨(R u107 Z2269 107),(R Z6712 u52 52),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3677⟩,⟨⟨(R u76 Z482 76),(R Z5194 u93 93),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z6076,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2632,Z6900,Z2632,Z2632⟩,Z3885⟩,⟨⟨(R u80 Z794 80),(R Z5367 u114 114),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1871,Z6352,Z1871,Z1871⟩,⟨(R Z2928 u128 128),(R Z7603 u52 52),(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4918,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1047,(R Z5640 u114 114),Z1047,Z1047⟩,⟨(R Z2078 u100 100),(R Z6596 u52 52),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3445⟩,⟨⟨(R u71 Z320 71),Z5078,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),Z5926,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2344,Z6793,Z2344,Z2344⟩,Z3762⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z5230 u93 93),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6142,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2697,Z7145,Z2697,Z2697⟩,Z4114⟩,⟨⟨(R u65 Z843 65),(R Z5403 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1921 u117 117),Z6400,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2958 121),(R Z7671 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4945,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1102 u54 54),Z5766,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u121 Z2126 121),Z6636,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3534⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5116,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5984,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R u63 Z2404 63),Z6849,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3823⟩,⟨⟨(R Z651 u93 93),Z5274,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1720,Z6192,Z1720,Z1720⟩,⟨(R u126 Z2813 126),Z7264,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4176 u117 117)⟩,⟨⟨Z891,(R Z5532 u93 93),Z891,Z891⟩,⟨Z1961,(R Z6444 u52 52),Z1961,Z1961⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7785 u52 52),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4454 u117 117)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4984,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u7 Z1141 7),(R (R Z5824 u114 114) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2221 107),Z6676,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3619⟩,⟨⟨(R u65 Z422 65),(R Z5153 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1470 u61 61),(R Z6024 u52 52),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u80 Z2498 80),(R Z6881 u52 52),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3862⟩,⟨⟨(R u7 Z723 7),(R (R Z5334 u93 93) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1803,Z6245,Z1803,Z1803⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7490,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4240 u117 117)⟩,⟨⟨(R Z966 u87 87),(R (R Z5566 u93 93) u114 114),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u7 Z1990 7),Z6484,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z3231 63),(R Z7825 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4715 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1008,(R Z5613 u117 117),Z1008,Z1008⟩,⟨Z2044,Z6570,Z2044,Z2044⟩,Z3382⟩,⟨⟨Z294,(R Z5047 u117 117),Z294,Z294⟩,⟨Z1224,(R Z5855 u114 114),Z1224,Z1224⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6740,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3708⟩,⟨⟨Z491,Z5200,Z491,Z491⟩,⟨(R u63 Z1569 63),Z6086,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2645,(R Z6969 u52 52),Z2645,Z2645⟩,Z4058⟩,⟨⟨(R u80 Z800 80),(R Z5378 u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1885,Z6372,Z1885,Z1885⟩,⟨(R u57 Z2946 57),Z7613,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4924,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5645,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2082 u100 100),Z6604,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3489⟩,⟨⟨(R u71 Z327 71),(R Z5084 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1288,Z5954,Z1288,Z1288⟩,⟨(R u126 Z2377 126),Z6807,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3778⟩,⟨⟨Z609,Z5236,Z609,Z609⟩,⟨(R u1 Z1677 1),Z6154,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7213 u52 52),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z4138⟩,⟨⟨(R u65 Z851 65),Z5410,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z6414,Z1925,Z1925⟩,⟨(R u121 Z2962 121),Z7701,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4950,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z5771,Z1108,Z1108⟩,⟨(R Z2157 u46 46),(R Z6646 u52 52),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3550⟩,⟨⟨(R u71 Z366 71),(R Z5121 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 (R u27 Z1395 27) 28),Z5996,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R u107 Z2438 107),Z6855,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3827⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z5296,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1729,Z6206,Z1729,Z1729⟩,⟨Z2826,(R Z7292 u52 52),Z2826,Z2826⟩,Z4184⟩,⟨⟨Z902,(R Z5540 u93 93),Z902,Z902⟩,⟨Z1969,Z6457,Z1969,Z1969⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7796 u52 52),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,Z4463⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5005,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z5829,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2233 107),(R Z6684 u52 52),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3649⟩,⟨⟨Z440,(R Z5166 u114 114),Z440,Z440⟩,⟨(R u62 Z1507 62),Z6032,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u57 Z2512 57),Z6887,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3873⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5338 u93 93),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u36 Z1819 36),Z6258,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7520 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4260 u93 93)⟩,⟨⟨Z971,(R (R Z5575 u93 93) u114 114),Z971,Z971⟩,⟨(R u7 Z1996 7),Z6497,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3317,(R Z7835 u52 52),Z3317,Z3317⟩,(R Z4636 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4905,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1017 u92 92),(R Z5626 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2058,Z6578,Z2058,Z2058⟩,Z3390⟩,⟨⟨Z298,Z5054,Z298,Z298⟩,⟨Z1228,(R Z5864 u117 117),Z1228,Z1228⟩,⟨(R u76 Z2287 76),Z6755,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3733⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z5205,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R Z6096 u52 52),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨Z2655,Z7059,Z2655,Z2655⟩,Z4072⟩,⟨⟨(R u80 Z808 80),(R Z5391 u114 114),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1895,Z6382,Z1895,Z1895⟩,⟨(R u121 Z2950 121),(R Z7632 u52 52),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4307⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4931 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1078,(R Z5713 u117 117),Z1078,Z1078⟩,⟨(R u57 Z2093 57),Z6616,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3503⟩,⟨⟨Z334,(R Z5104 u93 93),Z334,Z334⟩,⟨Z1313,Z5962,Z1313,Z1313⟩,⟨(R u126 Z2386 126),Z6813,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3784⟩,⟨⟨Z621,Z5242,Z621,Z621⟩,⟨(R u65 Z1694 65),Z6168,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2717 u100 100),(R Z7225 u52 52),(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z4152⟩,⟨⟨Z864,(R Z5511 u93 93),Z864,Z864⟩,⟨(R (R Z1949 u46 46) u54 54),Z6424,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7772,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4432⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4972 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5777 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2177,Z6654,Z2177,Z2177⟩,Z3575⟩,⟨⟨(R u71 Z370 71),Z5138,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 (R u27 Z1401 27) 28),Z6006,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6861 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3833⟩,⟨⟨Z683,Z5305,Z683,Z683⟩,⟨(R Z1760 u100 100),Z6216,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u63 Z2839 63),Z7339,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4212⟩,⟨⟨(R Z913 u114 114),(R Z5548 u93 93),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1974,Z6464,Z1974,Z1974⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7806 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4548⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5030 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1195,Z5835,Z1195,Z1195⟩,⟨(R u107 Z2239 107),(R Z6694 u52 52),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3658⟩,⟨⟨(R u76 Z469 76),Z5175,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u62 Z1515 62),Z6050,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6892,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3877⟩,⟨⟨(R u71 Z746 71),Z5345,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1825 36),Z6268,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2911,Z7572,Z2911,Z2911⟩,Z4269⟩,⟨⟨Z976,(R (R Z5581 u93 93) u117 117),Z976,Z976⟩,⟨(R u71 Z2012 71),Z6508,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3326,(R Z4652 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4913,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z5632 u114 114),Z1023,Z1023⟩,⟨Z2071,Z6586,Z2071,Z2071⟩,Z3424⟩,⟨⟨(R u7 Z316 7),Z5071,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1232 u87 87),Z5878,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6762 u52 52),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3756⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5225 u93 93),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u28 Z1611 28),Z6114,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2662,(R Z7105 u52 52),Z2662,Z2662⟩,Z4094⟩,⟨⟨(R u1 Z823 1),Z5398,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,Z6392,Z1902,Z1902⟩,⟨(R u121 Z2954 121),Z7656,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4939,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1087,(R (R Z5739 u114 114) u117 117),Z1087,Z1087⟩,⟨(R u121 Z2119 121),Z6626,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3519⟩,⟨⟨(R u7 Z340 7),(R (R Z5109 u93 93) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1339 u94 94),Z5976,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2393 126),Z6831,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3801⟩,⟨⟨(R Z646 u93 93),Z5266,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1701 65),Z6182,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7258,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4165 u114 114)⟩,⟨⟨Z879,(R Z5516 u93 93),Z879,Z879⟩,⟨Z1954,Z6434,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7778,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4446 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4977 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5784 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z6664,Z2187,Z2187⟩,Z3593⟩,⟨⟨(R u1 Z398 1),Z5146,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1455,Z6014,Z1455,Z1455⟩,⟨Z2485,(R Z6872 u52 52),Z2485,Z2485⟩,Z3858⟩,⟨⟨(R u7 Z716 7),(R Z5329 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6228 u52 52),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7379,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4226⟩,⟨⟨Z917,(R Z5561 u93 93),Z917,Z917⟩,⟨(R u7 Z1981 7),Z6474,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3204 126),(R Z7815 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5036 u114 114),Z247,Z247⟩,⟨Z1205,(R Z5843 u117 117),Z1205,Z1205⟩,⟨(R u36 Z2253 36),(R Z6704 u52 52),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3668⟩,⟨⟨(R u76 Z478 76),(R Z5181 u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u62 Z1520 62),Z6065,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6896,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3881⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z5349,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u36 Z1833 36),(R Z6286 u52 52),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2920,(R Z7586 u52 52),Z2920,Z2920⟩,Z4276⟩,⟨⟨(R u28 Z984 28),(R Z5602 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2019 71),Z6518,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3341,Z4666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29704 ok29704)
