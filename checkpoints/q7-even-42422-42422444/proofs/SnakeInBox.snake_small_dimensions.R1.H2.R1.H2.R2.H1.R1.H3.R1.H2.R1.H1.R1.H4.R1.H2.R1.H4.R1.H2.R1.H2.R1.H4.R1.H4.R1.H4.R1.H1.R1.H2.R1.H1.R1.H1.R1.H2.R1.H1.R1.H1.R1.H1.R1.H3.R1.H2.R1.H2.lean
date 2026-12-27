import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s37138 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864776899690758172) (lf 8560262102494514708488) (lf 90117)) (node (lf 10773132750418740527108) (lf 819740900799725596) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112163810721930) (lf 8043699250522946633782) (lf 112163810721930) (lf 112163810721930)) (node (lf 630829) (lf 1130514566271811592) (lf 630829) (lf 630829))) (node (node (lf 756683911430455428) (lf 98965375615028) (lf 999917870841004054) (lf 756683911430455428)) (node (lf 368683) (lf 100066833285174) (lf 368683) (lf 368683)) (node (lf 1744981) (lf 1035930176930496570) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 137999849668630) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 123154363039840) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 819749698234925100) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275530) (lf 8855473095452583051340) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162407) (lf 1103500667102363686) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897410068490) (lf 837753102030815256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 864790092957876276) (lf 13624713411) (lf 13624713411)) (node (lf 13134550210374361710628) (lf 1080983764853358682) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3277151) (lf 1130522267282505802) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1138823) (lf 100066833522742) (lf 8781316788803793485836) (lf 1138823)) (node (lf 56628540137507) (lf 963856090218020892) (lf 56628540137507) (lf 56628540137507)) (node (lf 121510062301381) (lf 8855419040162426601526) (lf 121510062301381) (lf 121510062301381)) (node (lf 131957436235950) (lf 1130493675819008012) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 81000834017446539126980612) (lf 1080963975187660854) (lf 7305766428382346068006) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 1080969474960392256) (lf 4228243499) (lf 4228243499)) (node (lf 47834326425623) (lf 954868681233039424) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884563640382) (lf 134705744510998) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 99516339658901) (lf 131950456012912) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120705049) (lf 8265096202707324796972) (lf 8120705049) (lf 8120705049)) (node (lf 15101305045) (lf 1008922871877861460) (lf 15101305045) (lf 15101305045)) (node (lf 3375413) (lf 1130522265135022122) (lf 3375413) (lf 3375413))) (node (node (lf 10537361549) (lf 954846690597830680) (lf 10537361549) (lf 10537361549)) (node (lf 116561924366530) (lf 963869283015376948) (lf 116561924366530) (lf 116561924366530)) (node (lf 135805324288199) (lf 123153758847072) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162479) (lf 1130534362850115672) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1409392645) (lf 837764092583575559) (lf 972858889278242836) (lf 1409392645)) (node (lf 8486322024707362447494) (lf 1080949680529866780) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6375989319) (lf 100063612059702) (lf 6375989319) (lf 6375989319)) (node (lf 16175136976) (lf 1130525561656688652) (lf 16175136976) (lf 16175136976))) (node (node (lf 647185) (lf 105560230330375) (lf 7674728344649111994430) (lf 647185)) (node (lf 1369155863667130412) (lf 117659019444310) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1777753) (lf 1008911876761583680) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 1103509462390210586) (lf 3227913) (lf 3227913))) (node (node (lf 47830836387863) (lf 92369178099736) (lf 47830836387863) (lf 47830836387863)) (node (lf 1126004372998078618) (lf 94566456524844) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364418591) (lf 1080980466855444564) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309887) (lf 1130525565012131902) (lf 3309887) (lf 3309887))) (node (node (lf 12953297041) (lf 1008889886126374936) (lf 12953297041) (lf 12953297041)) (node (lf 4765294601) (lf 98963160858676) (lf 4765294601) (lf 4765294601)) (node (lf 1908841) (lf 8456700004) (lf 1908841) (lf 1908841)) (node (lf 3187075) (lf 7305577260705321746440) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 819754091852234763) (lf 999890383049900054) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 954862088324022324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429430928) (lf 963872583295090746) (lf 131956429430928) (lf 131956429430928)) (node (lf 2056403) (lf 1103490770289606676) (lf 2056403) (lf 2056403))) (node (node (lf 139273) (lf 116557561659476) (lf 8191327255104513048646) (lf 139273)) (node (lf 1482805) (lf 131952670539882) (lf 1482805) (lf 1482805)) (node (lf 8120967257) (lf 954875277900152908) (lf 8120967257) (lf 8120967257)) (node (lf 3162391) (lf 1130525563267301412) (lf 3162391) (lf 3162391))) (node (node (lf 5972893717) (lf 810731502521712664) (lf 5972893717) (lf 5972893717)) (node (lf 106115691405487) (lf 8855256909476329340980) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025179345) (lf 117656200708182) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375445) (lf 1103512763743715396) (lf 3375445) (lf 3375445))) (node (node (lf 3422871587) (lf 774711505353801756) (lf 3422871587) (lf 3422871587)) (node (lf 7047159817) (lf 837769592960401462) (lf 7047159817) (lf 7047159817)) (node (lf 16108036264) (lf 137997836271624) (lf 16108036264) (lf 16108036264)) (node (lf 810731505138958360) (lf 7674701293364533772296) (lf 810731505138958360) (lf 810731505138958360))))) (node (node (node (node (lf 286727) (lf 85770967482396) (lf 5682263784414951669772) (lf 286727)) (node (lf 99517413499043) (lf 864776897073512476) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679437) (lf 918834387998048310) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 1130522262853320712) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 352267) (lf 864791188308672523) (lf 7969849208440028119066) (lf 352267)) (node (lf 95119232770189) (lf 1035930180151722042) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522401300) (lf 102263037968442) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577650871) (lf 138001460477974) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004497941) (lf 131950455947364) (lf 29139004497941) (lf 29139004497941)) (node (lf 135252212596902) (lf 8043618180232095678508) (lf 135252212596902) (lf 135252212596902)) (node (lf 12765570287405265141786) (lf 112158239965260) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309863) (lf 1103509463195516966) (lf 3309863) (lf 3309863))) (node (node (lf 120409073868947) (lf 8486367048604578218008) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 918833287144243252) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 8855473103149164445786) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440993) (lf 1103500669920936016) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1204363) (lf 112161461428300) (lf 7969687071156861091852) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1008892085552283676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990906280989769924) (lf 1008906379203444790) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1974385) (lf 1103486371706159116) (lf 1974385) (lf 1974385))) (node (node (lf 112710479126669) (lf 963872583899070522) (lf 7969876236634862157862) (lf 112710479126669)) (node (lf 7449600047) (lf 1008918477992099916) (lf 7449600047) (lf 7449600047)) (node (lf 103367511405016791359471638) (lf 963875880085143616) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195139) (lf 1130493676758532122) (lf 3195139) (lf 3195139))) (node (node (lf 117110136316053) (lf 702645111867277336) (lf 117110136316053) (lf 117110136316053)) (node (lf 1405189058732654616) (lf 963864884968865836) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 14832803997) (lf 1035944469373681748) (lf 14832803997) (lf 14832803997)) (node (lf 3277113) (lf 1130531061228175402) (lf 3277113) (lf 3277113))) (node (node (lf 14832345237) (lf 954846692342661144) (lf 14832345237) (lf 14832345237)) (node (lf 116561924366468) (lf 963869284357554228) (lf 116561924366468) (lf 116561924366468)) (node (lf 131407143526567) (lf 123153356243040) (lf 131407143526567) (lf 131407143526567)) (node (lf 3482023) (lf 1130534363252768862) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 963864887317676076) (lf 7969741118750436147220) (lf 4630683653)) (node (lf 128104447402121) (lf 954857690277511212) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223439) (lf 100064014827574) (lf 6510223439) (lf 6510223439)) (node (lf 679987) (lf 1130534357749841932) (lf 679987) (lf 679987))) (node (node (lf 647199) (lf 105562176995392) (lf 8191327250706466537534) (lf 647199)) (node (lf 1466419) (lf 1080983768611553370) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 1080969471202197568) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195149) (lf 1130494776941264932) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546404981246148614) (lf 92369178312728) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35738356244535) (lf 94566456573996) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195735) (lf 8855419057754612645974) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227975) (lf 1130534361105285182) (lf 3227975) (lf 3227975))) (node (node (lf 15100747921) (lf 1035911484024848408) (lf 15100747921) (lf 15100747921)) (node (lf 7047159879) (lf 1035926877456089140) (lf 7047159879) (lf 7047159879)) (node (lf 7584161895) (lf 1080990362460094566) (lf 7584161895) (lf 7584161895)) (node (lf 3383707) (lf 855758700152012808) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 918833289090400308) (lf 936853181466918934) (lf 319495)) (node (lf 102816082665643) (lf 98967321608244) (lf 102816082665643) (lf 102816082665643)) (node (lf 5704933443) (lf 981886981401952314) (lf 5704933443) (lf 5704933443)) (node (lf 1728691) (lf 1130517865612050452) (lf 1728691) (lf 1728691))) (node (node (lf 1187981) (lf 117656804687958) (lf 8191327260602071187536) (lf 1187981)) (node (lf 1387137825643986964) (lf 131952670654576) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622509781) (lf 963882477154910284) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293463) (lf 1103475378334548006) (lf 3293463) (lf 3293463))) (node (node (lf 119307280490633) (lf 810731503863889944) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565935583414) (lf 837768493448773684) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101305041) (lf 1035945570495938646) (lf 15101305041) (lf 15101305041)) (node (lf 3490133) (lf 1130517868967493702) (lf 3490133) (lf 3490133))) (node (node (lf 12013838499) (lf 92369446535196) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 837769594705231926) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 1130493675550572552) (lf 7181262891) (lf 7181262891)) (node (lf 864774700399067160) (lf 7674728314962298044424) (lf 864774700399067160) (lf 864774700399067160))))) (node (node (node (node (lf 548883) (lf 85770967646236) (lf 7010429357724455305228) (lf 548883)) (node (lf 99517413499013) (lf 954848889621086236) (lf 99517413499013) (lf 99517413499013)) (node (lf 5167996941) (lf 954863183674900534) (lf 5167996941) (lf 5167996941)) (node (lf 61030076833871) (lf 1130531058946473992) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1400971) (lf 963870384875814966) (lf 8191327230915257237530) (lf 1400971)) (node (lf 95119165653132) (lf 102265856704570) (lf 95119165653132) (lf 95119165653132)) (node (lf 9003002018649834406084) (lf 7896125303430559924288) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056411) (lf 138001997414422) (lf 2056411) (lf 2056411))) (node (node (lf 83417800140907063963435012) (lf 9329115236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691421721) (lf 864785693166534700) (lf 3691421721) (lf 3691421721)) (node (lf 9224371956933029675162) (lf 8265105231896812109908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244331) (lf 1130507971483648042) (lf 3244331) (lf 3244331))) (node (node (lf 8043618171440365453450) (lf 864774699795087384) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8338874188302428700867) (lf 7896161325630509187124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214755541699262988326) (lf 119855224012890) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457381) (lf 1103509466014089296) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597587) (lf 119858042855514) (lf 8560054939110678544396) (lf 1597587)) (node (lf 127005338443943) (lf 1080949679992897564) (lf 127005338443943) (lf 127005338443943)) (node (lf 990906280989720716) (lf 1080963973644058678) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7584211025) (lf 1130512367516958732) (lf 7584211025) (lf 7584211025))) (node (node (lf 112711552966797) (lf 102263642112058) (lf 7969930279830390702118) (lf 112711552966797)) (node (lf 12819226791) (lf 1008922876038611028) (lf 12819226791) (lf 12819226791)) (node (lf 135804250415303) (lf 963875881427320896) (lf 135804250415303) (lf 135804250415303)) (node (lf 3285391) (lf 1103489671180615706) (lf 3285391) (lf 3285391))) (node (node (lf 117110136283269) (lf 774711505085366296) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371814629402) (lf 981879284820557868) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701915) (lf 116556689080404) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440955) (lf 1130511271360757822) (lf 3440955) (lf 3440955))) (node (node (lf 4228112411) (lf 963853890255241240) (lf 4228112411) (lf 4228112411)) (node (lf 127008023044291) (lf 981883681927544884) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 1080990361923141732) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506547) (lf 6051162634893771505672) (lf 3506547) (lf 3506547)))) (node (node (node (lf 11074084997) (lf 94567060504620) (lf 7674728321559367811092) (lf 11074084997)) (node (lf 1044928033423917192) (lf 94569275097132) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 101553901350691461298487312) (lf 8855301948771138011194) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007267) (lf 1103472078591655956) (lf 2007267) (lf 2007267))) (node (node (lf 1187975) (lf 112159515148364) (lf 8560181070686570725444) (lf 1187975)) (node (lf 12550840499) (lf 123156577583200) (lf 12550840499) (lf 12550840499)) (node (lf 8120901719) (lf 8855473088855513284672) (lf 8120901719) (lf 8120901719)) (node (lf 3211535) (lf 1103490771363348516) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 774702705905336344) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576148511) (lf 7527091336166825705524) (lf 34638576148511) (lf 34638576148511)) (node (lf 15034212566) (lf 1008923971389489238) (lf 15034212566) (lf 15034212566)) (node (lf 3457353) (lf 1103496271069052996) (lf 3457353) (lf 3457353))) (node (node (lf 123155772539024) (lf 83571340247064) (lf 123155772539024) (lf 123155772539024)) (node (lf 7047094341) (lf 1080962874132480052) (lf 7047094341) (lf 7047094341)) (node (lf 8121032805) (lf 131949851967594) (lf 8121032805) (lf 8121032805)) (node (lf 3506559) (lf 6272586614173472079880) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1630343) (lf 981883683873701940) (lf 909834881834975254) (lf 1630343)) (node (lf 837765199746654370) (lf 98967321821236) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14698586323) (lf 1008908579568877626) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 1103509461987557396) (lf 2023543) (lf 2023543))) (node (node (lf 1712273) (lf 119855827943514) (lf 8781695132953935151192) (lf 1712273)) (node (lf 1098977826827436180) (lf 8486313016404165951532) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123159866687700) (lf 1008918473428697164) (lf 123159866687700) (lf 123159866687700)) (node (lf 3375389) (lf 1103489671985922086) (lf 3375389) (lf 3375389))) (node (node (lf 32437673631771) (lf 7896026202248525037592) (lf 32437673631771) (lf 32437673631771)) (node (lf 1581121) (lf 7896071253637961613364) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 1080981566367072342) (lf 7181492323) (lf 7181492323)) (node (lf 3424599) (lf 1130525565549002822) (lf 3424599) (lf 3424599))) (node (node (lf 15235080355) (lf 774704904525938716) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 8043645207327418089526) (lf 58829979639883) (lf 58829979639883)) (node (lf 876645) (lf 1130496974085505032) (lf 876645) (lf 876645)) (node (lf 981868290710913048) (lf 7969885227341442498568) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 1138821) (lf 94569274638347) (lf 7674512144379207122956) (lf 1138821)) (node (lf 810740302977712260) (lf 8265105201110486532124) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121510062301387) (lf 963870383869182006) (lf 121510062301387) (lf 121510062301387)) (node (lf 110621361578709332567638062) (lf 1130484879725854732) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 24740957888517) (lf 100064887078966) (lf 8560054952304818077732) (lf 24740957888517)) (node (lf 385063) (lf 981890283158061120) (lf 385063) (lf 385063)) (node (lf 9003002018649834291348) (lf 918839885153534016) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16779215068) (lf 134704670638102) (lf 16779215068) (lf 16779215068))) (node (node (lf 117108257235091) (lf 131950724382826) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120623129) (lf 7822338316140471222316) (lf 8120623129) (lf 8120623129)) (node (lf 15101305051) (lf 963886876543598676) (lf 15101305051) (lf 15101305051)) (node (lf 3211569) (lf 1130514568553513002) (lf 3211569) (lf 3211569))) (node (node (lf 156132597514260) (lf 918817894920978456) (lf 156132597514260) (lf 156132597514260)) (node (lf 6778691653) (lf 8855392017465150701620) (lf 6778691653) (lf 6778691653)) (node (lf 128108608643239) (lf 1035951066443448416) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424615) (lf 1103503968992739416) (lf 3424615) (lf 3424615)))) (node (node (node (lf 872488965) (lf 11275427946) (lf 8191327223218675843084) (lf 872488965)) (node (lf 127005875364007) (lf 1035913684658733084) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449747535) (lf 8855473083357955145782) (lf 7449747535) (lf 7449747535)) (node (lf 132507124957392) (lf 1130517865075179532) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 7527046286980976582794) (lf 981890281211904064) (lf 8560226092389193351210) (lf 7527046286980976582794)) (node (lf 7583834157) (lf 116559507865684) (lf 7583834157) (lf 7583834157)) (node (lf 1108007568621101266) (lf 8855419045659984740416) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3514795) (lf 1130517866014703642) (lf 3514795) (lf 3514795))) (node (node (lf 7822230218758660702340) (lf 918826693161484312) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015911276699) (lf 1035922479141126188) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451415) (lf 1035944470984310868) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162431) (lf 1103496270666399806) (lf 3162431) (lf 3162431))) (node (node (lf 6375858207) (lf 8265123213309972791320) (lf 6375858207) (lf 6375858207)) (node (lf 1035945575395639430) (lf 1008905279691817012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8781695141208057757862) (lf 8053932132) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424633) (lf 7674476113383164837896) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221601413) (lf 94567328989228) (lf 8191327227616722354196) (lf 13221601413)) (node (lf 1400875) (lf 94569275260972) (lf 1400875) (lf 1400875)) (node (lf 132506252353681) (lf 918836586618650682) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023651) (lf 1130496974890811412) (lf 2023651) (lf 2023651))) (node (node (lf 95667176423558) (lf 1035944471588290644) (lf 8560262135479863541828) (lf 95667176423558)) (node (lf 12282388643) (lf 11275272292) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 105561572851776) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326223) (lf 1103496268921569316) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346057) (lf 7084360455804573614104) (lf 48929945346057) (lf 48929945346057)) (node (lf 96114251527134608856825886) (lf 8264961099116549947444) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 193520556818520) (lf 1035945568885309526) (lf 193520556818520) (lf 193520556818520)) (node (lf 3293515) (lf 1103503967650562116) (lf 3293515) (lf 3293515))) (node (node (lf 1335331) (lf 83570937643032) (lf 1335331) (lf 1335331)) (node (lf 7046995977) (lf 98964503199796) (lf 7046995977) (lf 7046995977)) (node (lf 131957033582760) (lf 1130480481410842632) (lf 131957033582760) (lf 131957033582760)) (node (lf 702645114081869848) (lf 8191102041038283653128) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 92919001325701) (lf 1035926879670681652) (lf 972886377069330454) (lf 92919001325701)) (node (lf 837765199679471754) (lf 954863187835650102) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14430134467) (lf 102262635266106) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 137999044263958) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 119856096591962) (lf 1812127763) (lf 1812127763)) (node (lf 4228309015) (lf 7084369473998944649260) (lf 4228309015) (lf 4228309015)) (node (lf 123159866687640) (lf 112157300392012) (lf 123159866687640) (lf 123159866687640)) (node (lf 3522845) (lf 1103492970520854566) (lf 3522845) (lf 3522845))) (node (node (lf 50031738707987) (lf 819738703118647320) (lf 50031738707987) (lf 50031738707987)) (node (lf 4765294659) (lf 8486367063997741006900) (lf 4765294659) (lf 4765294659)) (node (lf 7047258211) (lf 8855446081551400173658) (lf 7047258211) (lf 7047258211)) (node (lf 3440987) (lf 1130534361642156102) (lf 3440987) (lf 3440987))) (node (node (lf 1351717) (lf 810733701947621404) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 864791191127326774) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 925773) (lf 1130511267736879112) (lf 925773) (lf 925773)) (node (lf 92369446821916) (lf 7969903241739952013320) (lf 92369446821916) (lf 92369446821916)))))) (node (node (node (node (node (lf 155653) (lf 954848891969896476) (lf 8781623031379431981064) (lf 155653)) (node (lf 10773348923200854310916) (lf 8486322014807327686684) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119860459298954) (lf 918834386253217846) (lf 119860459298954) (lf 119860459298954)) (node (lf 1957999) (lf 1103496267042521096) (lf 1957999) (lf 1957999))) (node (node (lf 756688309946753158) (lf 98965107228724) (lf 1044953867785797654) (lf 756688309946753158)) (node (lf 3020251173) (lf 1080963977402253366) (lf 3020251173) (lf 3020251173)) (node (lf 48933972254741) (lf 1035930177333149754) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 134701583253526) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 126452897726564) (lf 14161240211) (lf 14161240211)) (node (lf 104465887019174) (lf 819749698637578284) (lf 104465887019174) (lf 104465887019174)) (node (lf 1558297154224275482) (lf 1035940072535146572) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211559) (lf 1130522264866586662) (lf 3211559) (lf 3211559))) (node (node (lf 102814874558611) (lf 7527136356769936703512) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161584323) (lf 7822338320538517733428) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 119854821310554) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 1130525565817438282) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 100066832859147) (lf 882782497342144524) (lf 1204359)) (node (lf 10846928735012479320070) (lf 963856090620674076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724033677) (lf 981884782378696758) (lf 114912724033677) (lf 114912724033677)) (node (lf 16108085422) (lf 1103473177566429196) (lf 16108085422) (lf 16108085422))) (node (node (lf 81000834017453136398098442) (lf 100064618807350) (lf 7674701309857208188966) (lf 81000834017453136398098442)) (node (lf 7449468971) (lf 105564391538752) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 8855392024062220468288) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563509310) (lf 138004279394326) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117108525703317) (lf 9060728952) (lf 117108525703317) (lf 117108525703317)) (node (lf 1405158271735988248) (lf 954857685714108460) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 15101305037) (lf 8855446078252865290324) (lf 15101305037) (lf 15101305037)) (node (lf 3506485) (lf 1103503965905731626) (lf 3506485) (lf 3506485))) (node (node (lf 14832345243) (lf 954846691000483864) (lf 14832345243) (lf 14832345243)) (node (lf 954875284410613892) (lf 8486466143189543338036) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805324288167) (lf 8855473106447699329120) (lf 135805324288167) (lf 135805324288167)) (node (lf 3285391) (lf 1103509466953613406) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 837764098019508268) (lf 999880487445118996) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 1080949680932519964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 100064014712886) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 1103509461450686476) (lf 974931) (lf 974931))) (node (node (lf 253963) (lf 105562176831552) (lf 7969876249829001691198) (lf 253963)) (node (lf 1369155862459154448) (lf 117659019493462) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 53332287348821) (lf 1008911877701107776) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260681) (lf 1130531060154433562) (lf 3260681) (lf 3260681))) (node (node (lf 47832447000599) (lf 92369178148888) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004372998013082) (lf 8855473077860397006892) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 105784551419033653416149022) (lf 1080980467258097748) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3350935) (lf 1103509464806129726) (lf 3350935) (lf 3350935))) (node (node (lf 15100780689) (lf 1008889886529028120) (lf 15100780689) (lf 15100780689)) (node (lf 5973352519) (lf 1080962874132430900) (lf 5973352519) (lf 5973352519)) (node (lf 66527500755045) (lf 1080990361923174502) (lf 66527500755045) (lf 66527500755045)) (node (lf 3219847) (lf 7674512142180183867400) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 837768495797583924) (lf 972870983906312214) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 963869287578779700) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 8486484160886587736122) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 1130512368053829652) (lf 2056371) (lf 2056371))) (node (node (lf 5435957257) (lf 116557293273172) (lf 8560262136579375169606) (lf 5435957257)) (node (lf 3557187621) (lf 11275272298) (lf 3557187621) (lf 3557187621)) (node (lf 6510288921) (lf 8486457149184428113996) (lf 6510288921) (lf 6510288921)) (node (lf 3211543) (lf 1103509463061299236) (lf 3211543) (lf 3211543))) (node (node (lf 5972893705) (lf 8486313005409049673752) (lf 5972893705) (lf 5972893705)) (node (lf 106115691372719) (lf 819754096281436212) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321433) (lf 1035945569153761366) (lf 15101321433) (lf 15101321433)) (node (lf 3391829) (lf 1130534361507938372) (lf 3391829) (lf 3391829))) (node (node (lf 6644097059) (lf 837761900137103388) (lf 6644097059) (lf 6644097059)) (node (lf 12101532535098593296452) (lf 8486340043499488362550) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 7449960547) (lf 1103466580228128776) (lf 7449960547) (lf 7449960547)) (node (lf 819738704125280280) (lf 7969849198544423469064) (lf 819738704125280280) (lf 819738704125280280))))) (node (node (node (node (lf 155659) (lf 1035913685262712860) (lf 6051198665889813790732) (lf 155659)) (node (lf 99517413531813) (lf 8855301932278463594524) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388921925) (lf 7896161326730020814902) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574823) (lf 1103503963624030216) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 614411) (lf 864791193341919286) (lf 7969876230037792391194) (lf 614411)) (node (lf 95119165653132) (lf 102265856540730) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510599237781) (lf 1080966173606936634) (lf 121510599237781) (lf 121510599237781)) (node (lf 135805122822326) (lf 134703328296982) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 46731190542357) (lf 131950724382820) (lf 46731190542357) (lf 46731190542357)) (node (lf 135252682399910) (lf 837764095804915756) (lf 135252682399910) (lf 135252682399910)) (node (lf 121510733373595) (lf 1080976068808933452) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326247) (lf 1130531060959739942) (lf 3326247) (lf 3326247))) (node (node (lf 837755303000948874) (lf 864774698452910104) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 15235342531) (lf 8855355988668131672116) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 1035947769519194202) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490145) (lf 1130522267685158992) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335435) (lf 116559507939412) (lf 7969732107153134878732) (lf 1335435)) (node (lf 100616656707747) (lf 1008892086491807772) (lf 100616656707747) (lf 100616656707747)) (node (lf 936861435992506508) (lf 1008906380142968886) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584211049) (lf 1130507969470382092) (lf 7584211049) (lf 7584211049))) (node (node (lf 112711552868493) (lf 981886982677020730) (lf 8560172046994641551398) (lf 112711552868493)) (node (lf 11745452199) (lf 112161461141580) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748167) (lf 8486466149786613104704) (lf 119311441748167) (lf 119311441748167)) (node (lf 3219847) (lf 1130494776270176282) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626117) (lf 8855139800492854706200) (lf 99516339626117) (lf 99516339626117)) (node (lf 1531963) (lf 963864885371519020) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 116555346903124) (lf 14832738461) (lf 14832738461)) (node (lf 3309881) (lf 1103512761998884906) (lf 3309881) (lf 3309881))) (node (node (lf 14832345229) (lf 8043744270026546003992) (lf 14832345229) (lf 14832345229)) (node (lf 1630279) (lf 963869284760207412) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 1080987063925211232) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359091) (lf 1103512766159634536) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630814725) (lf 981879282806915079) (lf 8191102047635353419796) (lf 4630814725)) (node (lf 128104447385737) (lf 963864889532268588) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223437) (lf 8043645209526441345082) (lf 6510223437) (lf 6510223437)) (node (lf 1666396739890462770) (lf 134700106694676) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647215) (lf 112158239719431) (lf 8560262132181328658494) (lf 647215)) (node (lf 3959857203) (lf 119858042699866) (lf 3959857203) (lf 3959857203)) (node (lf 6510288983) (lf 105561170149440) (lf 6510288983) (lf 6510288983)) (node (lf 3244301) (lf 1130496975964553252) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546408279848181766) (lf 7527046284777389129752) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823350956091) (lf 1080958476622889004) (lf 69823350956091) (lf 69823350956091)) (node (lf 123160269373654) (lf 981902374564741206) (lf 123160269373654) (lf 123160269373654)) (node (lf 3293511) (lf 1103490773510832196) (lf 3293511) (lf 3293511))) (node (node (lf 15101075609) (lf 83569998069784) (lf 15101075609) (lf 15101075609)) (node (lf 5973270537) (lf 8855473082258443518004) (lf 5973270537) (lf 5973270537)) (node (lf 8121032807) (lf 1080990362862747750) (lf 8121032807) (lf 8121032807)) (node (lf 3408255) (lf 882780298318888968) (lf 3408255) (lf 3408255)))) (node (node (node (lf 581639) (lf 954862086109429812) (lf 972881979022753814) (lf 581639)) (node (lf 102815948431523) (lf 98967321657396) (lf 102815948431523) (lf 102815948431523)) (node (lf 5704933395) (lf 981886981804605498) (lf 5704933395) (lf 5704933395)) (node (lf 9224480056518695862450) (lf 1103500665894404116) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940557) (lf 1035945568885194763) (lf 8560262142076933308496) (lf 14026940557)) (node (lf 99517816152213) (lf 11275321464) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441764505) (lf 963882478497087564) (lf 119311441764505) (lf 119311441764505)) (node (lf 3195163) (lf 1130496976098770982) (lf 3195163) (lf 3195163))) (node (node (lf 14563877001) (lf 6863008534118911098904) (lf 14563877001) (lf 14563877001)) (node (lf 105565935583406) (lf 837768493851426868) (lf 105565935583406) (lf 105565935583406)) (node (lf 15101272273) (lf 1080981565830152278) (lf 15101272273) (lf 15101272273)) (node (lf 3539285) (lf 1103500669249847366) (lf 3539285) (lf 3539285))) (node (node (lf 15235063971) (lf 92369446584348) (lf 15235063971) (lf 15235063971)) (node (lf 50033081294923) (lf 7527136373262611120182) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076604459) (lf 1103473177297993736) (lf 61030076604459) (lf 61030076604459)) (node (lf 954846692946640920) (lf 7969876220142187741192) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 548899) (lf 85771236081692) (lf 7231790286609372577804) (lf 548899)) (node (lf 6641602578041397330052) (lf 954848890023739420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535388872717) (lf 954863184614424630) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324303) (lf 1103512759717183496) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1663115) (lf 981884783385329718) (lf 8560262112390119358490) (lf 1663115)) (node (lf 11611177100) (lf 918839888374759488) (lf 11611177100) (lf 11611177100)) (node (lf 9003002018649834406036) (lf 918839883811356736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056379) (lf 138002265882646) (lf 2056379) (lf 2056379))) (node (node (lf 83418980732527781374738436) (lf 126452897874022) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120623157) (lf 864785693569187884) (lf 8120623157) (lf 8120623157)) (node (lf 9224371956933029609626) (lf 963886875201421396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309867) (lf 1130511270018580522) (lf 3309867) (lf 3309867))) (node (node (lf 981886983751221386) (lf 918817893578801176) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1613893) (lf 8265096207105371308084) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118569510) (lf 1080983765390327898) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3506533) (lf 1130531063778312272) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597603) (lf 11275395172) (lf 7969876222341210996748) (lf 1597603)) (node (lf 127005875314855) (lf 85769960849436) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436465227) (lf 100063612010550) (lf 5436465227) (lf 5436465227)) (node (lf 925777) (lf 1103492968776024076) (lf 925777) (lf 925777))) (node (node (lf 6346382602072256233604) (lf 954868683179196480) (lf 8191327237512327004198) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 116559507652692) (lf 16040452263) (lf 16040452263)) (node (lf 135804653068487) (lf 963875881829974080) (lf 135804653068487) (lf 135804653068487)) (node (lf 3318163) (lf 1130511268944838682) (lf 3318163) (lf 3318163))) (node (node (lf 6641530511650192507012) (lf 810740302104395800) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1414164371814563866) (lf 1008900881242652716) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701911) (lf 1035944469642133588) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473723) (lf 1103490773108179006) (lf 3473723) (lf 3473723))) (node (node (lf 6375596059) (lf 8855401009271242670104) (lf 6375596059) (lf 6375596059)) (node (lf 117661100425350) (lf 981883682867068980) (lf 117661100425350) (lf 117661100425350)) (node (lf 135805189808295) (lf 126451891093604) (lf 135805189808295) (lf 135805189808295)) (node (lf 3252619) (lf 6272523563778688778248) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 94567328940076) (lf 8191237155624174780436) (lf 13221568645)) (node (lf 1044928033423917192) (lf 1035922483570327596) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132506252353741) (lf 864793391090106426) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007251) (lf 1130493676355878932) (lf 2007251) (lf 2007251))) (node (node (lf 1433745) (lf 963886877550231636) (lf 7969930296323065118788) (lf 1433745)) (node (lf 12148170915) (lf 126455112319076) (lf 12148170915) (lf 12148170915)) (node (lf 5973401625) (lf 1035933475465379904) (lf 5973401625) (lf 5973401625)) (node (lf 3244303) (lf 1130512369127571492) (lf 3244303) (lf 3244303))) (node (node (lf 1677910037) (lf 8855211858086892765208) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705591) (lf 7822239241346715402292) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967062742) (lf 8855446079352376918102) (lf 14967062742) (lf 14967062742)) (node (lf 3162443) (lf 1130517868833275972) (lf 3162443) (lf 3162443))) (node (node (lf 123158188490904) (lf 8855473066865280729112) (lf 123158188490904) (lf 123158188490904)) (node (lf 5436383241) (lf 98964100431924) (lf 5436383241) (lf 5436383241)) (node (lf 8121098345) (lf 8456700010) (lf 8121098345) (lf 8121098345)) (node (lf 3539327) (lf 6272631650169745866760) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1122313) (lf 98965107015732) (lf 936856480001851414) (lf 1122313)) (node (lf 783720904639398026) (lf 837769597523804214) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916739) (lf 1035930175722520634) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 1130531059751780372) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 119856096428122) (lf 1204243) (lf 1204243)) (node (lf 134152566636692) (lf 810742498040643628) (lf 134152566636692) (lf 134152566636692)) (node (lf 1008925627905638552) (lf 8855446073854818779212) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3391773) (lf 1130511269750145062) (lf 3391773) (lf 3391773))) (node (node (lf 50029859676187) (lf 8264961083723387158552) (lf 50029859676187) (lf 50029859676187)) (node (lf 532543) (lf 8043645206227906461748) (lf 532543) (lf 532543)) (node (lf 15504007363) (lf 1080981566769725526) (lf 15504007363) (lf 15504007363)) (node (lf 3490135) (lf 1103509465343000646) (lf 3490135) (lf 3490135))) (node (node (lf 12013887651) (lf 774704904928591900) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 8265006136212335362102) (lf 58829979607107) (lf 58829979607107)) (node (lf 876621) (lf 1103486371437723656) (lf 876621) (lf 876621)) (node (lf 83571944226840) (lf 8191246156226359771144) (lf 83571944226840) (lf 83571944226840))))) (node (node (node (node (lf 1204357) (lf 94569275416620) (lf 7969660049559096819724) (lf 1204357)) (node (lf 810742502000967812) (lf 963856088875843612) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724082829) (lf 981884781036519478) (lf 114912724082829) (lf 114912724082829)) (node (lf 110621361578709332299202606) (lf 134699569823756) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 42334217805837) (lf 1035927978913873974) (lf 7969849213937586257956) (lf 42334217805837)) (node (lf 516143) (lf 1008911880922333248) (lf 516143) (lf 516143)) (node (lf 1761367) (lf 7896161332227578953792) (lf 1761367) (lf 1761367)) (node (lf 69826975227999) (lf 138003205521430) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 99516339626131) (lf 9060679786) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362510361) (lf 918828888695078956) (lf 4362510361) (lf 4362510361)) (node (lf 14832853205) (lf 963886876946251860) (lf 14832853205) (lf 14832853205)) (node (lf 3244337) (lf 1103496269324222506) (lf 3244337) (lf 3244337))) (node (node (lf 156132597514252) (lf 918817895323631640) (lf 156132597514252) (lf 156132597514252)) (node (lf 55531042086981) (lf 954862085102796852) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726957799) (lf 123152416669792) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457383) (lf 1103509466550960216) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409359877) (lf 11275395192) (lf 8560262104693537964044) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 1080949679992946716) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5302214727) (lf 1035927977907241014) (lf 5302214727) (lf 5302214727)) (node (lf 16175186152) (lf 1103500665357533196) (lf 16175186152) (lf 16175186152))) (node (node (lf 139271) (lf 105562176782400) (lf 8191327239711350259754) (lf 139271)) (node (lf 7583670289) (lf 981902377785966678) (lf 7583670289) (lf 7583670289)) (node (lf 1108004270019068102) (lf 981890279936835648) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3383707) (lf 1103500666297057306) (lf 3383707) (lf 3383707))) (node (node (lf 7822230220957683957892) (lf 954855490180513816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911211163) (lf 94565114347564) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 1080980466318524500) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211583) (lf 1130517868430622782) (lf 3211583) (lf 3211583))) (node (node (lf 10537345169) (lf 981868288362102808) (lf 10537345169) (lf 10537345169)) (node (lf 5436399685) (lf 1008905280631341108) (lf 5436399685) (lf 5436399685)) (node (lf 9076843046387410583718) (lf 8456585316) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3449251) (lf 666607513118081032) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 94567060668460) (lf 8560262109091584475156) (lf 11074183301)) (node (lf 58827831877675) (lf 94569275310124) (lf 58827831877675) (lf 58827831877675)) (node (lf 131956429430988) (lf 954865382295502906) (lf 131956429430988) (lf 131956429430988)) (node (lf 2023635) (lf 1103486372243030036) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 1035944471856726100) (lf 8781623064364780814404) (lf 1187857)) (node (lf 12282388627) (lf 11275321444) (lf 12282388627) (lf 12282388627)) (node (lf 8120901717) (lf 1080969471739166784) (lf 8120901717) (lf 8120901717)) (node (lf 3178773) (lf 1130517866685792292) (lf 3178773) (lf 3178773))) (node (node (lf 5972893719) (lf 7527082313574408159256) (lf 5972893719) (lf 5972893719)) (node (lf 96114251527134608588390430) (lf 819754094939258932) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1585320401457315920) (lf 117654858530902) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342667) (lf 1130525565414785092) (lf 3342667) (lf 3342667))) (node (node (lf 2617548835) (lf 83571340296216) (lf 2617548835) (lf 2617548835)) (node (lf 7047159889) (lf 7084387493895012302902) (lf 7047159889) (lf 7047159889)) (node (lf 131957033582760) (lf 1103463281693196296) (lf 131957033582760) (lf 131957033582760)) (node (lf 92369178386456) (lf 7969759126551875895304) (lf 92369178386456) (lf 92369178386456)))) (node (node (node (lf 92919001391241) (lf 98965107064884) (lf 999907975236206614) (lf 92919001391241)) (node (lf 1417261) (lf 963870387090407478) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 102263037919290) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 134701180551190) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 123154362826848) (lf 10403094675) (lf 10403094675)) (node (lf 3691307031) (lf 8043600165833586163756) (lf 3691307031) (lf 3691307031)) (node (lf 123159866671256) (lf 1080976068271964236) (lf 123159866671256) (lf 123159866671256)) (node (lf 3178789) (lf 1130514568285077542) (lf 3178789) (lf 3178789))) (node (node (lf 85231410240267290920763402) (lf 819738703521300504) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 864790091615698996) (lf 5033730115) (lf 5033730115)) (node (lf 6778806341) (lf 1008926171352268890) (lf 6778806341) (lf 6778806341)) (node (lf 3473755) (lf 1103496271471706186) (lf 3473755) (lf 3473755))) (node (node (lf 55528894275619) (lf 8855247889082935050268) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291233317385788735498) (lf 8855301946572114755638) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 925741) (lf 1103490769484300296) (lf 925741) (lf 925741)) (node (lf 810733703893778460) (lf 7969930263337716285448) (lf 810733703893778460) (lf 810733703893778460)))))) (node (node (node (node (node (lf 286725) (lf 954848892238331932) (lf 8560289124092278980616) (lf 286725)) (node (lf 95119098552483) (lf 837755299309240348) (lf 95119098552483) (lf 95119098552483)) (node (lf 981896882577490058) (lf 918834386655871030) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129856929895) (lf 1130517864806744072) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 106507) (lf 837769595309211702) (lf 1071984262045827094) (lf 106507)) (node (lf 3020201997) (lf 100066833399862) (lf 3020201997) (lf 3020201997)) (node (lf 1531272257522516036) (lf 1080966172667363386) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577781975) (lf 138000118136854) (lf 16577781975) (lf 16577781975))) (node (node (lf 945853788618653843) (lf 9060565092) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1107989974220161190) (lf 7084387488397454164012) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1558297154224209946) (lf 1035940072937799756) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227943) (lf 1103503965637296166) (lf 3227943) (lf 3227943))) (node (node (lf 120407060603027) (lf 7822284261949826400280) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 7896125296833490157620) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616135) (lf 119855223963738) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375457) (lf 1130531063375659082) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335431) (lf 102265856778298) (lf 909804095509020684) (lf 1335431)) (node (lf 10847144907794593103878) (lf 981870487788011548) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510062301325) (lf 981884782781349942) (lf 121510062301325) (lf 121510062301325)) (node (lf 131957436235950) (lf 1130494775330652172) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 112709673787525) (lf 100064618856502) (lf 7969849215037097885734) (lf 112709673787525)) (node (lf 4228243495) (lf 105564391587904) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 954868682172563520) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884026638398) (lf 134706147213334) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 99516071190661) (lf 6715317487938654404632) (lf 99516071190661) (lf 99516071190661)) (node (lf 1405189058732671028) (lf 954857686116761644) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 15101304989) (lf 1008922872817385556) (lf 15101304989) (lf 15101304989)) (node (lf 3178809) (lf 1130525563669954602) (lf 3178809) (lf 3178809))) (node (node (lf 86322065875085) (lf 8855392002071987912728) (lf 86322065875085) (lf 86322065875085)) (node (lf 112163408068740) (lf 963869283418030132) (lf 112163408068740) (lf 112163408068740)) (node (lf 128108608413863) (lf 1035951067651424352) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309935) (lf 1130531064717836382) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630618117) (lf 864785690750451719) (lf 7305658332095684329492) (lf 4630618117)) (node (lf 92919941079177) (lf 819749701456150572) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449862223) (lf 1080963974181027894) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 1130531059214909452) (lf 974899) (lf 974899))) (node (node (lf 253959) (lf 105562445267008) (lf 7674737351848366751806) (lf 253959)) (node (lf 11216124835161132335120) (lf 1035947772337766490) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 5973401685) (lf 1035933474257403968) (lf 5973401685) (lf 5973401685)) (node (lf 3293449) (lf 1130534358689366042) (lf 3293449) (lf 3293449))) (node (node (lf 84022336846697872777953286) (lf 1080956279747117080) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1126002723126591642) (lf 1080958476085968940) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 105785658228184424664121374) (lf 116556689244244) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3547567) (lf 1130531062570352702) (lf 3547567) (lf 3547567))) (node (node (lf 15101075613) (lf 1008889887468552216) (lf 15101075613) (lf 15101075613)) (node (lf 7047094343) (lf 98964100382772) (lf 7047094343) (lf 7047094343)) (node (lf 7047274597) (lf 126451891126374) (lf 7047274597) (lf 7047274597)) (node (lf 3416479) (lf 7969660047360073564168) (lf 3416479) (lf 3416479)))) (node (node (node (lf 73735) (lf 864790093561856052) (lf 882809985133166614) (lf 73735)) (node (lf 90068884532267569981440010) (lf 981883686088294452) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 981886980462428218) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 1130514567077117972) (lf 1859795) (lf 1859795))) (node (node (lf 663569) (lf 981902375571374166) (lf 8560289158177139441734) (lf 663569)) (node (lf 3557187605) (lf 11275321450) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769369) (lf 8855392030659290234956) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227927) (lf 1103512761596231716) (lf 3227927) (lf 3227927))) (node (node (lf 10268876937) (lf 810731502924365848) (lf 10268876937) (lf 10268876937)) (node (lf 105015911309487) (lf 819754096684089396) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321425) (lf 8855473100950141190230) (lf 15101321425) (lf 15101321425)) (node (lf 3424597) (lf 1130514570432561222) (lf 3424597) (lf 3424597))) (node (node (lf 11208532131) (lf 864783497901375516) (lf 11208532131) (lf 11208532131)) (node (lf 12101532535097922191368) (lf 837769593363054646) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 7449960523) (lf 1130488177992351752) (lf 7449960523) (lf 7449960523)) (node (lf 819738698689216523) (lf 7305793433487435923464) (lf 819738698689216523) (lf 819738698689216523))))) (node (node (node (node (lf 286731) (lf 1035913685531148316) (lf 6124985642184786214924) (lf 286731)) (node (lf 95119098552453) (lf 864776898415689756) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535388921869) (lf 8265096208204882935862) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574799) (lf 1130525561388253192) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1155211) (lf 918834388602028086) (lf 8191246166121964421146) (lf 1155211)) (node (lf 11611226276) (lf 1080966176425508922) (lf 11611226276) (lf 11611226276)) (node (lf 119311307415701) (lf 102263038083130) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121032793) (lf 138001863180310) (lf 8121032793) (lf 8121032793))) (node (node (lf 46732801155093) (lf 9060679780) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220161190) (lf 837764097147093036) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245001371) (lf 1080976069211586636) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 1103512761730449446) (lf 3162411) (lf 3162411))) (node (node (lf 981870491076804746) (lf 8855301930079440338968) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161633475) (lf 918833288083767348) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 1080983764853407834) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3514795) (lf 1103503968455868496) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 117659019567190) (lf 8560027917512914272268) (lf 1597579)) (node (lf 127004935774371) (lf 1035913683048103964) (lf 127004935774371) (lf 127004935774371)) (node (lf 990906280989769868) (lf 1035927976699265078) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 925807) (lf 1103489670241091596) (lf 925807) (lf 925807))) (node (node (lf 95118293049477) (lf 102263910383674) (lf 7969885243834116915238) (lf 95118293049477)) (node (lf 12819226795) (lf 112161461190732) (lf 12819226795) (lf 12819226795)) (node (lf 122610110881991) (lf 963875880487796800) (lf 122610110881991) (lf 122610110881991)) (node (lf 3252619) (lf 1130496975293464602) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670533) (lf 702645112806801432) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 981879283478380588) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 1080980466318475348) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 1130534359763107882) (lf 3359035) (lf 3359035))) (node (node (lf 990878240020267148) (lf 8265105198911463276568) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6912925767) (lf 8265123228703135580212) (lf 6912925767) (lf 6912925767)) (node (lf 135805726941383) (lf 1080987064327864416) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391859) (lf 1130534363923857512) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9463472261) (lf 981879285827190828) (lf 7674701299961603538964) (lf 9463472261)) (node (lf 92919873962120) (lf 981879288041783340) (lf 92919873962120) (lf 92919873962120)) (node (lf 7583965261) (lf 864793389747929146) (lf 7583965261) (lf 7583965261)) (node (lf 2023669) (lf 137998641578004) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723245044590002182) (lf 112159246712908) (lf 7674737355146901635140) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 119858042749018) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 105561572802624) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293453) (lf 1130507971080994852) (lf 3293453) (lf 3293453))) (node (node (lf 84023517546408279781031942) (lf 7822194189957278826520) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956087) (lf 1080958477025542188) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160269373654) (lf 981902374967394390) (lf 123160269373654) (lf 123160269373654)) (node (lf 3342663) (lf 1130512371275055172) (lf 3342663) (lf 3342663))) (node (node (lf 15101075601) (lf 1080947480969642008) (lf 15101075601) (lf 15101075601)) (node (lf 7047012361) (lf 1035926878395613236) (lf 7047012361) (lf 7047012361)) (node (lf 66528037642341) (lf 126452293894246) (lf 66528037642341) (lf 66528037642341)) (node (lf 3441023) (lf 972852292208476168) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1122439) (lf 954862086377865268) (lf 1044939574134423574) (lf 1122439)) (node (lf 102816082649251) (lf 1080962877890625588) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107619411) (lf 1008908577824047162) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 1103503964429336596) (lf 2007253) (lf 2007253))) (node (node (lf 1187977) (lf 117656804851798) (lf 8781623070961850581072) (lf 1187977)) (node (lf 134152566751396) (lf 8043591158634331406380) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709622509721) (lf 981896877006602316) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244315) (lf 1103486373450989606) (lf 3244315) (lf 3244315))) (node (node (lf 118757524668552) (lf 7084369463003828371480) (lf 118757524668552) (lf 118757524668552)) (node (lf 105565935550638) (lf 7527136372163099492404) (lf 105565935550638) (lf 105565935550638)) (node (lf 1013431976714764496) (lf 117655798104150) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359063) (lf 1130522267014070342) (lf 3359063) (lf 3359063))) (node (node (lf 11476983971) (lf 92369446699036) (lf 11476983971) (lf 11476983971)) (node (lf 58829174317131) (lf 7822284278442500816950) (lf 58829174317131) (lf 58829174317131)) (node (lf 13355938164155175485482) (lf 1130494775062216712) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 954846693215076376) (lf 8560172030501967134728) (lf 954846693215076376) (lf 954846693215076376))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85770967695388) (lf 7305577262904345001996) (lf 77978150488493595035746308)) (node (lf 810742502202319010) (lf 8855392004271011168284) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5436448781) (lf 8265105215404137693238) (lf 5436448781) (lf 5436448781)) (node (lf 69826438291503) (lf 1130534357481406472) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155085) (lf 100064618643510) (lf 7231871364596804927524) (lf 1155085)) (node (lf 1433647) (lf 954868685393788992) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 918839884214009920) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056413) (lf 134704133701654) (lf 2056413) (lf 2056413))) (node (node (lf 86321931657363) (lf 126452897923174) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362526745) (lf 864785694508711980) (lf 4362526745) (lf 4362526745)) (node (lf 9224362949183415074970) (lf 8486466160781729382484) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326251) (lf 1103490771766001706) (lf 3326251) (lf 3326251))) (node (node (lf 1286173) (lf 918817893981454360) (lf 1286173) (lf 1286173)) (node (lf 5704884293) (lf 954862083760619572) (lf 5704884293) (lf 5704884293)) (node (lf 131407277777123) (lf 1080983765792981082) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359079) (lf 1103512764549021776) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7158066364012550996100) (lf 126455112589414) (lf 7969885229540465754124) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 85770363502620) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436465223) (lf 100064014663734) (lf 5436465223) (lf 5436465223)) (node (lf 7584161873) (lf 1130514566540247052) (lf 7584161873) (lf 7584161873))) (node (node (lf 7526974222789667537028) (lf 954868683447631936) (lf 8560262118987189125158) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 116559507701844) (lf 16040583343) (lf 16040583343)) (node (lf 9076798002144061571270) (lf 981890278594658368) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3350935) (lf 1130512368456482842) (lf 3350935) (lf 3350935))) (node (node (lf 7822122132367603810436) (lf 819747501359153176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1414162721943142426) (lf 1008900881645305900) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701855) (lf 8855473099850629562452) (lf 69825498701855) (lf 69825498701855)) (node (lf 3506491) (lf 1130512370872401982) (lf 3506491) (lf 3506491))) (node (node (lf 4228112407) (lf 963853891194765336) (lf 4228112407) (lf 4228112407)) (node (lf 126457193447558) (lf 981883683269722164) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870068535266394310) (lf 126452293746788) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375481) (lf 7231754255613330292744) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000375941) (lf 1035922481624170540) (lf 7674737328758622568468) (lf 10000375941)) (node (lf 127554691580040) (lf 94569275146284) (lf 127554691580040) (lf 127554691580040)) (node (lf 123709085556881) (lf 8043699252721969889338) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 1103473178103300116) (lf 2007219) (lf 2007219))) (node (node (lf 1433739) (lf 1008922873824018516) (lf 8560226106682844512324) (lf 1433739)) (node (lf 12148170899) (lf 11275157604) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882073) (lf 1080969471202246720) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260687) (lf 1103492970386636836) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346069) (lf 774702706844860440) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823216705567) (lf 7896026217641687826484) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 1008923972329013334) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 1103500669115629636) (lf 3195211) (lf 3195211))) (node (node (lf 123158188490896) (lf 1035911485635477528) (lf 123158188490896) (lf 123158188490896)) (node (lf 7047159877) (lf 98964503085108) (lf 7047159877) (lf 7047159877)) (node (lf 132506789404841) (lf 131949852033136) (lf 132506789404841) (lf 132506789404841)) (node (lf 116557292929035) (lf 7010510420318724866056) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 9739988966106397196292) (lf 98962757812235) (lf 1044942872669356054) (lf 9739988966106397196292)) (node (lf 837765199746654346) (lf 864791195288076342) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14295916691) (lf 102261695742010) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 1103512760522489876) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 119855828107354) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 810742498980167724) (lf 1499191) (lf 1499191)) (node (lf 1008925627905638552) (lf 1008918474770874444) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3440925) (lf 1103490771497566246) (lf 3440925) (lf 3440925))) (node (node (lf 50031738724379) (lf 819738701776470040) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581246) (lf 8265006135112823734324) (lf 1581246) (lf 1581246)) (node (lf 15504007331) (lf 117656200872022) (lf 15504007331) (lf 15504007331)) (node (lf 3359067) (lf 1130531063107223622) (lf 3359067) (lf 3359067))) (node (node (lf 15235113123) (lf 6715425576528734748700) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 864791190724673590) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 876589) (lf 1130507969201946632) (lf 876589) (lf 876589)) (node (lf 83571944390680) (lf 8560181037701221892104) (lf 83571944390680) (lf 83571944390680))))) (node (node (node (node (lf 1335429) (lf 98967321894964) (lf 8191020978444014092300) (lf 1335429)) (node (lf 810742502202318980) (lf 8486466129995403804700) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 112713566560397) (lf 8486484158687564480566) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 137998104707084) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 80999653353768227677749252) (lf 100064618692662) (lf 8560262117887677497380) (lf 80999653353768227677749252)) (node (lf 909359) (lf 105564391374912) (lf 909359) (lf 909359)) (node (lf 52232775720983) (lf 8265096213702441074752) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826438225983) (lf 134705073340438) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117108525670547) (lf 8053932043) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120705077) (lf 918828889097732140) (lf 8120705077) (lf 8120705077)) (node (lf 14832853197) (lf 981901274113589332) (lf 14832853197) (lf 14832853197)) (node (lf 3309873) (lf 1130517867088445482) (lf 3309873) (lf 3309873))) (node (node (lf 156132597465100) (lf 7896161310237346398232) (lf 156132597465100) (lf 156132597465100)) (node (lf 117111747289283) (lf 8043744285419708792884) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777095) (lf 1080987063388242016) (lf 131407277777095) (lf 131407277777095)) (node (lf 3441003) (lf 1130531064315183192) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483101701) (lf 11275395198) (lf 882786895388655636) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 85769960898588) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989323) (lf 1035927978309894198) (lf 6375989323) (lf 6375989323)) (node (lf 16175186128) (lf 1130522263121756172) (lf 16175186128) (lf 16175186128))) (node (node (lf 253969) (lf 105562445217856) (lf 8560262121186212380714) (lf 253969)) (node (lf 7583834129) (lf 1008923975550238806) (lf 7583834129) (lf 7583834129)) (node (lf 1108007568621101254) (lf 981890280339488832) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3178761) (lf 1130522264061280282) (lf 3178761) (lf 3178761))) (node (node (lf 7822230220957885309060) (lf 963862689435271192) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 102816351084699) (lf 1080958476085919788) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451359) (lf 116556286476372) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244351) (lf 1103500668712976446) (lf 3244351) (lf 3244351))) (node (node (lf 12953297049) (lf 981868288764755992) (lf 12953297049) (lf 12953297049)) (node (lf 5973270597) (lf 1008905281033994292) (lf 5973270597) (lf 5973270597)) (node (lf 9076870068535266164902) (lf 131949449314404) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473785) (lf 6124985639985762959368) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221666949) (lf 94567329153068) (lf 882795691481792534) (lf 13221666949)) (node (lf 58827831894059) (lf 819754099502661684) (lf 58827831894059) (lf 58827831894059)) (node (lf 123159329734800) (lf 954865382698156090) (lf 123159329734800) (lf 123159329734800)) (node (lf 2023603) (lf 1130507970007253012) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 116557293109332) (lf 7969930297422576746566) (lf 1140957193)) (node (lf 12550824099) (lf 1080990365681320038) (lf 12550824099) (lf 12550824099)) (node (lf 5973385241) (lf 1080969472141819968) (lf 5973385241) (lf 5973385241)) (node (lf 3195157) (lf 1103500666968145956) (lf 3195157) (lf 3195157))) (node (node (lf 1677893641) (lf 7822230218754297856024) (lf 1677893641) (lf 1677893641)) (node (lf 96114251522628260181950494) (lf 8486322028001467220020) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 193520556769360) (lf 1080981565830103126) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178833) (lf 1103509465208782916) (lf 3178833) (lf 3178833))) (node (node (lf 2885984291) (lf 1080947481506611224) (lf 2885984291) (lf 2885984291)) (node (lf 5973352457) (lf 7527109351664846848054) (lf 5973352457) (lf 5973352457)) (node (lf 15638249640) (lf 1130484879457419272) (lf 15638249640) (lf 15638249640)) (node (lf 774702707851493400) (lf 7231979435594699227144) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 6198790635083801870468) (lf 98965375500340) (lf 936859778536783894) (lf 6198790635083801870468)) (node (lf 3020251173) (lf 981884785599922230) (lf 3020251173) (lf 3020251173)) (node (lf 14698569923) (lf 1035930175990972474) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 137999715434518) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 123154362876000) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 819749696892747820) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 112158239916108) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 1103496269055787046) (lf 3195173) (lf 3195173))) (node (node (lf 85232590831888008332066826) (lf 7084387477402337886232) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 8855301945472603127860) (lf 5033746499) (lf 5033746499)) (node (lf 7047258181) (lf 1035947767908565082) (lf 7047258181) (lf 7047258181)) (node (lf 3490139) (lf 1130517869235929162) (lf 3490139) (lf 3490139))) (node (node (lf 55528894341157) (lf 810733702887145500) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 864791192066850870) (lf 120410282221763) (lf 120410282221763)) (node (lf 827469) (lf 1130512367248523272) (lf 827469) (lf 827469)) (node (lf 810733704162213916) (lf 8560226073697495678984) (lf 810733704162213916) (lf 810733704162213916)))))) (node (node (node (node (node (lf 548869) (lf 963856091224653852) (lf 666609712141336588) (lf 548869)) (node (lf 99517145063587) (lf 7896071240443822080028) (lf 99517145063587) (lf 99517145063587)) (node (lf 119860392116362) (lf 918834387595395126) (lf 119860392116362) (lf 119860392116362)) (node (lf 69826572574827) (lf 1103500665089097736) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 221195) (lf 864791193073483830) (lf 7969759136447480545306) (lf 221195)) (node (lf 368677) (lf 981886984623177786) (lf 368677) (lf 368677)) (node (lf 1531272257522515988) (lf 102262635315258) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577781943) (lf 134702925594646) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 9329000548) (lf 1220629) (lf 1220629)) (node (lf 135252682399922) (lf 7527109346167288709164) (lf 135252682399922) (lf 135252682399922)) (node (lf 1558295504352788506) (lf 1080976068272013388) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 1130525563401519142) (lf 3260711) (lf 3260711))) (node (node (lf 120409073885339) (lf 864774698050256920) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624729795) (lf 918833286741590068) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616103) (lf 1035947768177016922) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408225) (lf 1130534361910591562) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597575) (lf 105564391079947) (lf 936825693675896844) (lf 1597575)) (node (lf 10847144912193109417990) (lf 1008892085149630492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 121509793800333) (lf 1008906378800791606) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040902830) (lf 1130496974353940492) (lf 16040902830) (lf 16040902830))) (node (node (lf 95118293082253) (lf 864793387331960839) (lf 8560145025396877279270) (lf 95118293082253)) (node (lf 7449468967) (lf 954875282463555660) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 8265105220901695832128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 138004682096662) (lf 3187075) (lf 3187075))) (node (node (lf 117108257235077) (lf 702645111464624152) (lf 117108257235077) (lf 117108257235077)) (node (lf 1405189058732671000) (lf 954857687056285740) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 14832804045) (lf 1008922873220038740) (lf 14832804045) (lf 14832804045)) (node (lf 3227961) (lf 1103509463463952426) (lf 3227961) (lf 3227961))) (node (node (lf 10537312397) (lf 954846691940007960) (lf 10537312397) (lf 10537312397)) (node (lf 116561454579844) (lf 8855401024664405458996) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407143526599) (lf 1080987063388291168) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342703) (lf 1103512765488545886) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483200005) (lf 954857688062918700) (lf 7674593213570546450452) (lf 2483200005)) (node (lf 128104447402149) (lf 837764099965665324) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712209) (lf 1080963974583681078) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 1103512759985618956) (lf 811091) (lf 811091))) (node (node (lf 385055) (lf 105562176946240) (lf 7969885257028256448574) (lf 385055)) (node (lf 1369155863667130384) (lf 119858042585178) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 66526426882133) (lf 105560230625344) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 1103473179177041956) (lf 3178765) (lf 3178765))) (node (node (lf 84023517438318590189256710) (lf 92369178263576) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 94566053920812) (lf 1564735) (lf 1564735)) (node (lf 105785658223678075989245982) (lf 981902373222563926) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211591) (lf 1103512763341062206) (lf 3211591) (lf 3211591))) (node (node (lf 12953264273) (lf 1008889887871205400) (lf 12953264273) (lf 12953264273)) (node (lf 5436399625) (lf 98964503035956) (lf 5436399625) (lf 5436399625)) (node (lf 66528037642343) (lf 126452293779558) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359103) (lf 765686706262425608) (lf 3359103) (lf 3359103)))) (node (node (node (lf 188423) (lf 864790088797028363) (lf 891817184522125334) (lf 188423)) (node (lf 96218878664867) (lf 1008905283852566580) (lf 96218878664867) (lf 96218878664867)) (node (lf 6107603027) (lf 8855419042361449857082) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 1103496267847827476) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 1008923973335646294) (lf 8781695123058330501190) (lf 9731940489)) (node (lf 3557072917) (lf 131952670605424) (lf 3557072917) (lf 3557072917)) (node (lf 8120901657) (lf 954875279242330188) (lf 8120901657) (lf 8120901657)) (node (lf 3277079) (lf 1130534359360454692) (lf 3277079) (lf 3277079))) (node (node (lf 14563877013) (lf 8855247886883911794712) (lf 14563877013) (lf 14563877013)) (node (lf 864796144299327662) (lf 8043618184630142189620) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101305049) (lf 1035945570093285462) (lf 15101305049) (lf 15101305049)) (node (lf 3473749) (lf 1103496271203270726) (lf 3473749) (lf 3473749))) (node (node (lf 11476967587) (lf 963862689703706652) (lf 11476967587) (lf 11476967587)) (node (lf 12101532535098593296392) (lf 837769594302578742) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 7181459499) (lf 1103472077786349576) (lf 7181459499) (lf 7181459499)) (node (lf 837753102634795032) (lf 7453367386077380771848) (lf 837753102634795032) (lf 837753102634795032))))) (node (node (node (node (lf 286739) (lf 85770967531548) (lf 6272559594774731063308) (lf 286739)) (node (lf 99517145063557) (lf 918820093944234012) (lf 99517145063557) (lf 99517145063557)) (node (lf 42336231399437) (lf 954863183272247350) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 1103509461182251016) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1269899) (lf 954863185621057590) (lf 7969930273233320935450) (lf 1269899)) (node (lf 11611226252) (lf 102265856655418) (lf 11611226252) (lf 11611226252)) (node (lf 121510330671253) (lf 7822338327135587500096) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988264484952) (lf 134703462531094) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 46732801187861) (lf 8053882891) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362526773) (lf 8043645201829859950636) (lf 4362526773) (lf 4362526773)) (node (lf 9224371956933029675210) (lf 112158642733132) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195179) (lf 1130534359494672422) (lf 3195179) (lf 3195179))) (node (node (lf 981886983818403978) (lf 864774699392434200) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 15235375299) (lf 918833288486420532) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 119854821359706) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391845) (lf 1130525566220091472) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335443) (lf 119858042822746) (lf 7969759128750899150860) (lf 1335443)) (node (lf 100617059377319) (lf 85769021325340) (lf 100617059377319) (lf 100617059377319)) (node (lf 990904631520952460) (lf 100062672486454) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211049) (lf 1103490769752735756) (lf 7584211049) (lf 7584211049))) (node (node (lf 112711552835717) (lf 102263642062906) (lf 8191246172719034187814) (lf 112711552835717)) (node (lf 16040452267) (lf 963886879764824148) (lf 16040452267) (lf 16040452267)) (node (lf 135804653084887) (lf 8855401031261475225664) (lf 135804653084887) (lf 135804653084887)) (node (lf 3260675) (lf 1130507970409906202) (lf 3260675) (lf 3260675))) (node (node (lf 117110136348821) (lf 702645113209454616) (lf 117110136348821) (lf 117110136348821)) (node (lf 1414164371814629418) (lf 981879283881033772) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690034775) (lf 116556286427220) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391803) (lf 1103489673596534846) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 963853889852588056) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 981883681524891700) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 123153759010912) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424627) (lf 5460866824533992112136) (lf 3424627) (lf 3424627)))) (node (node (node (lf 10000343173) (lf 981879286095626284) (lf 7305793440084505690132) (lf 10000343173)) (node (lf 127554691580068) (lf 1008900885806055468) (lf 127554691580068) (lf 127554691580068)) (node (lf 7584096337) (lf 864793390150582330) (lf 7584096337) (lf 7584096337)) (node (lf 2056437) (lf 1130488178797658132) (lf 2056437) (lf 2056437))) (node (node (lf 1187979) (lf 112158239719435) (lf 7969885260326791331908) (lf 1187979)) (node (lf 12282405043) (lf 123156577468512) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348761) (lf 1035933474525855808) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162383) (lf 1103489671851704356) (lf 3162383) (lf 3162383))) (node (node (lf 1253401) (lf 774702705502683160) (lf 1253401) (lf 1253401)) (node (lf 69823350956063) (lf 7084369478396991160372) (lf 69823350956063) (lf 69823350956063)) (node (lf 15034212570) (lf 1008923970986836054) (lf 15034212570) (lf 15034212570)) (node (lf 3408201) (lf 1130514570298343492) (lf 3408201) (lf 3408201))) (node (node (lf 105563586494608) (lf 83570937593880) (lf 105563586494608) (lf 105563586494608)) (node (lf 5973352517) (lf 1035926878798266420) (lf 5973352517) (lf 5973352517)) (node (lf 7584161893) (lf 131949449314410) (lf 7584161893) (lf 7584161893)) (node (lf 3473791) (lf 999873890375352328) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1368199) (lf 963869285364187188) (lf 891820483057057814) (lf 1368199)) (node (lf 6862972516324592599178) (lf 98967321772084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430150867) (lf 1008908578226700346) (lf 14430150867) (lf 14430150867)) (node (lf 2007221) (lf 1130525562193559572) (lf 2007221) (lf 2007221))) (node (node (lf 14026940553) (lf 117656804900950) (lf 8560289168072744091736) (lf 14026940553)) (node (lf 134152566751380) (lf 810742497637990444) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709622493337) (lf 981896877409255500) (lf 123709622493337) (lf 123709622493337)) (node (lf 3277083) (lf 1130507971215212582) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 7822239225953552613400) (lf 1269787) (lf 1269787)) (node (lf 105015844192430) (lf 7822284277342989189172) (lf 105015844192430) (lf 105015844192430)) (node (lf 6913040483) (lf 117656200757334) (lf 6913040483) (lf 6913040483)) (node (lf 3408215) (lf 1103503967784779846) (lf 3408215) (lf 3408215))) (node (node (lf 12013854883) (lf 8043555121041219354652) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 7896071254737473241142) (lf 58829979623499) (lf 58829979623499)) (node (lf 925803) (lf 1103475376321282056) (lf 925803) (lf 925803)) (node (lf 963853892201398296) (lf 7674737322161552801800) (lf 963853892201398296) (lf 963853892201398296))))) (node (node (node (node (lf 1106053) (lf 94569274638343) (lf 7453151215494289850380) (lf 1106053)) (node (lf 774711505958748292) (lf 954848890963263516) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 114912724082885) (lf 963870382929657910) (lf 114912724082885) (lf 114912724082885)) (node (lf 110620845065368920025317422) (lf 1103463281961631756) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 24740957921293) (lf 100062269456395) (lf 7969759141945038684196) (lf 24740957921293)) (node (lf 385067) (lf 963875884648546368) (lf 385067) (lf 385067)) (node (lf 9003002017000365523092) (lf 8855355995265201438784) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 138002668584982) (lf 2007261) (lf 2007261))) (node (node (lf 99516071190675) (lf 131950455947370) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120705079) (lf 864785694911365164) (lf 8120705079) (lf 8120705079)) (node (lf 9224371956382669815962) (lf 963886875604074580) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178801) (lf 1130512369530224682) (lf 3178801) (lf 3178801))) (node (node (lf 15944730714125) (lf 8855355973274968883224) (lf 15944730714125) (lf 15944730714125)) (node (lf 6778626117) (lf 954862084163272756) (lf 6778626117) (lf 6778626117)) (node (lf 128108608643271) (lf 119855224127578) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408231) (lf 1130534362313244752) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1089541) (lf 11275395178) (lf 8560226075896518934540) (lf 1089541)) (node (lf 127005875298467) (lf 1035913683316555804) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 1035927976967716918) (lf 6376005711) (lf 6376005711)) (node (lf 132507192074449) (lf 1103496267310956556) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7527046280383705464964) (lf 963875882433953856) (lf 7969885246033140170794) (lf 7527046280383705464964)) (node (lf 1071961176664260774) (lf 116559507816532) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 999917878962176198) (lf 981890278997311552) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3449251) (lf 1130514567479771162) (lf 3449251) (lf 3449251))) (node (node (lf 7822230220957885309074) (lf 864783497632940056) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015911276715) (lf 1008900882584829996) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909938767) (lf 1035944470581657684) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522875) (lf 1130514569895690302) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 963853891597418520) (lf 6375596055) (lf 6375596055)) (node (lf 126458200121478) (lf 1008905279289163828) (lf 126458200121478) (lf 126458200121478)) (node (lf 9076870068535266394278) (lf 131948912394340) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408249) (lf 7453115184498247565320) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074117765) (lf 94567060553772) (lf 8191246162823429537812) (lf 11074117765)) (node (lf 127554691563656) (lf 1080958479844114476) (lf 127554691563656) (lf 127554691563656)) (node (lf 132505178579089) (lf 918836585679126586) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056439) (lf 1130494775867523092) (lf 2056439) (lf 2056439))) (node (node (lf 1433735) (lf 116557293060180) (lf 8191327254005001420868) (lf 1433735)) (node (lf 12550856883) (lf 131952670539876) (lf 12550856883) (lf 12550856883)) (node (lf 6510288981) (lf 105561170198592) (lf 6510288981) (lf 6510288981)) (node (lf 3293455) (lf 1130514568150859812) (lf 3293455) (lf 3293455))) (node (node (lf 1677910025) (lf 6715425574329711493144) (lf 1677910025) (lf 1677910025)) (node (lf 96111964126363120197550110) (lf 8043600170231632674868) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457315920) (lf 1008923972731666518) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244363) (lf 1130522266879852612) (lf 3244363) (lf 3244363))) (node (node (lf 123158188458128) (lf 1080947480969691160) (lf 123158188458128) (lf 123158188458128)) (node (lf 5973254153) (lf 1080962874669400116) (lf 5973254153) (lf 5973254153)) (node (lf 16108036326) (lf 1103458883646619656) (lf 16108036326) (lf 16108036326)) (node (lf 702645113813434392) (lf 7969741112153366380552) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 92918464454789) (lf 1035926879402246196) (lf 936857579513495574) (lf 92918464454789)) (node (lf 837764100167843978) (lf 918834390816620598) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698602707) (lf 1080966172667314234) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 1130534358286712852) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 119855828156506) (lf 1812111379) (lf 1812111379)) (node (lf 4228309031) (lf 6863008545114027376684) (lf 4228309031) (lf 4228309031)) (node (lf 119311374647448) (lf 1035940071327170636) (lf 119311374647448) (lf 119311374647448)) (node (lf 3490077) (lf 1130512369261789222) (lf 3490077) (lf 3490077))) (node (node (lf 50031738740763) (lf 819738702179123224) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 864790091213045812) (lf 1597507) (lf 1597507)) (node (lf 126459072495778) (lf 1008926170010091610) (lf 126459072495778) (lf 126459072495778)) (node (lf 3391835) (lf 1103512763877933126) (lf 3391835) (lf 3391835))) (node (node (lf 8338730055520019054755) (lf 810733701544968220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 8486367065097252634678) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 925797) (lf 1103489669972656136) (lf 925797) (lf 925797)) (node (lf 83571944439832) (lf 7674755336560062316552) (lf 83571944439832) (lf 83571944439832))))) (node (node (node (node (lf 1597573) (lf 98967321927732) (lf 8559955859918876213260) (lf 1597573)) (node (lf 1368103) (lf 963856089278496796) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 981884781439172662) (lf 121509793849485) (lf 121509793849485)) (node (lf 16108085478) (lf 1130488178260787212) (lf 16108085478) (lf 16108085478))) (node (node (lf 81000833945388945089052676) (lf 100064887128118) (lf 7231979452087373643814) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 105564391424064) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 954868680830386240) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884563640414) (lf 138003608223766) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 117110136283283) (lf 9329115242) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120606745) (lf 918828890439909420) (lf 8120606745) (lf 8120606745)) (node (lf 14832853149) (lf 1008922871475208276) (lf 14832853149) (lf 14832853149)) (node (lf 3326257) (lf 1103500667370799146) (lf 3326257) (lf 3326257))) (node (node (lf 10537361557) (lf 8265096191712208519192) (lf 10537361557) (lf 10537361557)) (node (lf 117111747289221) (lf 8265105214304626065460) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777063) (lf 123153356193888) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457387) (lf 1103512765085892696) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630585349) (lf 819749699241558060) (lf 891794094777614356) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 85770363551772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7449731147) (lf 1080963973644107830) (lf 7449731147) (lf 7449731147)) (node (lf 132507124957392) (lf 1103503963892465676) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 385041) (lf 1035933476472012864) (lf 7305793463174249873470) (lf 385041)) (node (lf 1369129474180087824) (lf 117659019280470) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 1108007568553951430) (lf 1008911876358930496) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3211529) (lf 1130525562596212762) (lf 3211529) (lf 3211529))) (node (node (lf 30238650343447) (lf 1008898685709058072) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126004372998078634) (lf 94566053871660) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825364418639) (lf 116556689129556) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277119) (lf 1130522266477199422) (lf 3277119) (lf 3277119))) (node (node (lf 15100780697) (lf 981868290106933272) (lf 15100780697) (lf 15100780697)) (node (lf 7047012421) (lf 1035926877187637300) (lf 7047012421) (lf 7047012421)) (node (lf 9076870067985174806694) (lf 131949851967588) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506553) (lf 7231790284410349322248) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221798021) (lf 819754097288069172) (lf 891803990382395414) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 864790095776448564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131955422757008) (lf 963872581550260282) (lf 131955422757008) (lf 131955422757008)) (node (lf 2056419) (lf 1103489670777962516) (lf 2056419) (lf 2056419))) (node (node (lf 139277) (lf 116557293224020) (lf 8560226107782356140102) (lf 139277)) (node (lf 12550824083) (lf 126455112466534) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 105561572966464) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227925) (lf 1103503965503078436) (lf 3227925) (lf 3227925))) (node (node (lf 48929945329673) (lf 7896017195049270280216) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691405495) (lf 819754095341912116) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025212113) (lf 117655798054998) (lf 123710025212113) (lf 123710025212113)) (node (lf 3342673) (lf 1130531062973005892) (lf 3342673) (lf 3342673))) (node (node (lf 2886000675) (lf 1080947481909264408) (lf 2886000675) (lf 2886000675)) (node (lf 7047094281) (lf 8043618185729653817398) (lf 7047094281) (lf 7047094281)) (node (lf 131957033582760) (lf 134699301388296) (lf 131957033582760) (lf 131957033582760)) (node (lf 810731504870522904) (lf 7305766411889671651336) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 684626317392527492) (lf 98965107179572) (lf 972891874627551254) (lf 684626317392527492)) (node (lf 3020251149) (lf 100066833236022) (lf 3020251149) (lf 3020251149)) (node (lf 14698569875) (lf 8855473085556978401338) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 134701314785302) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 123154362990688) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 819749697295401004) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 112158642569292) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227941) (lf 1130517866820010022) (lf 3227941) (lf 3227941))) (node (node (lf 85232590957989897477251082) (lf 837753100688637976) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13356277955) (lf 864790092555223092) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 119853881786458) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539291) (lf 1103500669518282826) (lf 3539291) (lf 3539291))) (node (node (lf 55528894275589) (lf 7896026204447548293148) (lf 55528894275589) (lf 55528894275589)) (node (lf 981896882577490058) (lf 864791192469504054) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 827437) (lf 1103492968507588616) (lf 827437) (lf 827437)) (node (lf 819740903148535836) (lf 8191327221019652587528) (lf 819740903148535836) (lf 819740903148535836)))))))
set_option maxRecDepth 524288 in
private def p37138 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c45a446fb8d26024440c42718836100a023c0c50d261a4475380471f5209c41b582ad0aa63cb424d91d50d7703cc07c91a684e3011c7d48ea700ce0314348837104e20a541568f2d011246fc192d11d1f2d09c61b880471f523a9c35d80c50d6e1a4c34886630cae0d1c1b782f5061201bc119822b04e23cb437d8ec501f24734192837715e23e1c8e7c093080d2bc61f9885915e10c9637186ab0d521b8435386c701f202240338325006e00540ee8ee700b6015c1228e771c92385406e8197013947360338691029a051424d815b239e1532192c37100ce1b8437186a70d561c9435491d704360c948e68ee703f600528ebc3710cc60b848ad8323048a055c70a51cd84360c940ff8ee695e33b1434983f3161605d44f98a4f83820362192c323064a2bc40ad85c323591bee03386930d22198c327808f0326006c07980fb1cee0bbc0a9821b028a3b9c37082e70d4e1c9419140479d4e019c06286930d22198c32791bb0a72473404584ff1d8a023c0c98a4f003600bc07980fb1e5a39dc8ea837123ae0dbc17a814d05de1b8410d86a71dce1bec0ee82e7008e08028ebc08f0d221a4c0c780c5052a471c06f81a11c914756033869306d20dac17a82950562053478786e903be474e11191d18d661c228e6c5390a5a1adc34886610cae3e1c8ae84bf0be22caa35dc6930cc6195c35d8369102f0dac15883088d771aec52a8693148e206c5278f2d04ba205a35dc81b0d26291c3488a4d13c2063c35d51cb8e12033435986d6949f1a4c40cc2ad04e9205e40b88190d22293452d80c506e2071452791bf0a623e5c10ed11d1f51031606291cd1d89085610a801d0439031606180bd0d261a44047818f033e06540d08e771c92010404e86c90d561c6406380bd0d2603141b58371057d27be0ef82228d63472c2a78fa8818b031c06286930d22035415882ad23963c3c7968fa903be154c2a7849b13de0da417a82230e0e1ac437391cd1d8a064c07980fb1d4e39dc0a48155239f158c7d051cd835e3a9a4f7c0c7018602f43488371239a0afc76287170d4e1c340e2825f02ee05c44f751cd8d261a440e2818ea39706dc75351c9837a01fa8e3c2bf238b03348e1c71723831f0436751bf8d22039415f87170d4e1b3c0668433086a46e28dec055016546ee3488441087a46e67bc915d1f0d46de34980d706dd46d634886610cae296c52689310a7214c45258a4f09da12e28d9c6932363034c1b751af80de0ac40f2823aa35b19cc3509101a2021a3a8d5c053223d469e76291a18d261a448c1c08f03251aee0ba8ec48d6f0d1c5a091a1167e19cc35087c70d761ed48c18fa10f321a3435b47998cc6195c18446b79f5a468459f8b41068e19cc35087c70d761ed48c187cd0d6e1e6410f91a7075616942c98b38a34f3a9c7d086610cae12ec7bc849f1651460e5a086730cbe195c260868f0b82460c2db823314a146868d091a7167d46863488b2d16822ccc29891a11f51469e3498369234e2bf28d4c69306dd469e18c81cb129d469634982b506d5460e5a08347167219ec59d860f0d421f1c35d87b50ec21a4459686630c9e1a3c2e085c7167a45bc5888321063a253c8c18aeea2df0d8c313863a83e3138422785d322dd07be0f781f10cd51ae635c87bea34719b434c51a1868e2ccc2968b3f168219cc8cc87c70d761e143da84e10d1e13842968557088e17042e986411679467e1678308a33b19d42e5868ea33705d40cc51998ce61a8a8bad1750e59465e09091938cde464a8cac681075a12928c9c2cf05dd46468c48558a31f1d94243518d8cfe1a8a8c5c55723131d8c3e28786a30f19b423784eb0a52048c24951858cda0b4409482eea3070bbc0838129164646062338486a2ff147434c47af8f5e192a37ac6f50ecb1eec3b2517d81e203628bdc77d0f1a1cd28bcc7610eeb1f243ba51778eea45d63e487b4a2e712943b0876d8f921db2137c2ad04dd45c61558272a2df1a3c8b6c55722d71ee43dd8788a2d313148b3c465090907a60f481e7068945961a0834522c702440f382ad04e5458629181d0a2bf0e1c1ff515d81260e1c203515b8cde0bb28acd1591ff60f147f85159a2a23ff41e48feea2af0b0c8aac70122a71f0438b43458d260d1239cc7c10e7145461ed83c31fe9453e03883b50d0a0eca8a6c06d01da059403f514b8f461b9a8a4c2d105d9451e0f481eb0cd512de34284b7228b01c41da514380e20eca8a0c06d01e244e289fc5230859416632c86650971410e82c9043093e415a89ec43308a144ee076806d227305ac03f513789fa4474892513582ce13ea899c523086144c606881d4a25f1594230512d8d263222895c06d04960202894c117041200d21ffc09307fd12f625e865b096d449e2b486988abf157c34c51259c0213fc7065123897212dc3429120a22f024c1c09116a24301c41bf83b4a23f01b40778080a23b15942a7511b80da0ed288cc06d01de01fa88bc41707fd44563308653222714ac34c5111855e09d2887c1ed04dd44363db878f8f8a1e3a885c6610ca644262918698a20f19a432d910584660c22881c5b121f544063da90ff8f921f1a87ec47308ea00d287dc1ed0556090a87cc52f08da1402879c4cb089643ca87bc4d109c2329a60ac4d109c2305287accb10996330a67ac44d089e33d2879c3ad07c5) (ReplayFast.packedGroup 6 0x892729c37d075d2d0e20480b684e30234348827093bf0df425183ae93a71a4c3318657237d217634986630cae476242ac2ad04f1206e0238693056247ec8ed881b1ca621741b5836f04660dc4151808900de274c13f885522fa18f44ef86310c5e3a5c7c981af048e3ae476d91b7032a48624efcb4324522d124e9c6911c3a06bc0db8e1f1c8246dc0cf911d037a386431e8e3902a618c44e989df0c1e275a42ec0471ca60a8c044881b23f6476c37d82b100de1a4c348836b06de0dc417a823310ba3874902827d1c4209146ec921d0872111471c911d1c81481670e80670546022442a920522fa38e242ec3710d2209fc0048439088a215406c80f1039a153c7c7485590ba21643078854a453183c5a6522780ce00e406e922582ae47028a6c04f22990026044827f01be0022911d15d1ee1394e40d91fb23b61bec0238e271ca6037c042829d05621a4c910836b06de0dc417a8e85001248741428df1048a3b2a729d1fb23b61bec15886930d220dac74291f5036e46dc7928a57838a153a40dd1fb23b61bec158806f008e1a4c331864f1036389c14e808501be0dac1b782f51d0a487c9108a5723ea46848db819f1ca6006c01782ef050a084c7654a5780ce48740668df10da603b43568a570dca0512910c6910872111478e911d1e49487e07980f923423ab252bc14f02a601f40278e589037011c151808923f6476c158806f0d260dac1b782f514ae387440d827d1c42487c31e8e390c622b8412d8a8ca43f1a4488e8e41088a06dc90e8dd900a2447a90ec06701c2055c06686cf0da61a9c35686bd0dca254e03a80030289206e0338371054602244a992051c7203c440d80d8a4370144895520581ca10e490249538d2206bc0db8e1f1c8246dc0cf911d037a386431e8e3902a618c44a94a5b80a2020252bc27f00de206c52a8a5b0c0e295c8be863c9ca70dc4331864f234246dc0cf801b005e06540de82ef0426486472981531261486606f8043242f027415f92158d92484e3e18718a423024c06c5209a4120332907c7b30dc9334666e8cd50c1e3342906c6e524171ecc36952098daa452c0a2520780de0362902c0cd0c621b5c16286b38d661c72901d2011d7e06dc73c5201835e06cc74f4009853a1a4415f91c70e2e0024033806b0d4e3a14748870d22ba09842f58e92a3ff021c0448eaca3fb03940708e04a3f70ac4046806f23ef03a406c51f59d5a06bc74251bd811a069c8de51f180ce0b9c0a98323028a1c948eec7c10dc1470603a80cd23821af2377c7a30ddd2a26349825b1522183c54446b18d2647c2023c693008e477404686b123d20ac414691f183da09e28f7c2f506e247928f5d155057d47a635880470d26198c32b828d23b30ab48dfc30906dd1aee14c80690d2603348e386d306e21ab41b4870505ea088a358d1dd008e0a247968297011209ec34991eb032a46dc76286b105620dac1b88ea723d2019c0d78e1501c2213a358d1dd008e1aec70a80e105123cb478781df00d247ac14b808923b209ec3498691237e1e641b4837103961ac442746b78d6e1c02427c691109d46fe0708195236e3b1414b80890d22073c8f783710d4e1c3412f8171109f46fc8e38f972376087235dd1dd008e0a247968f0f03be47ac0ca91b71d8a015c8ec829700da01fc034814f1d4e1aec17d81af109d47ae8fa814f23ba47cc76291f105ea47ac70a806523ee1a9c3708ea70d7647e60d78144a3ef47c48ee804723d6385407082891e5a0a5c13d86930cc6195c38b82bf06e2205a8fad1f105ea477402391eb1c2a01941448f2d052e476413d869323ea0dac1588f0f13de1c0435391eea3eb47748f8808d23b20d8c57d80d8a3e706848db51ef81c2019435e8717057e0dc40e781a723dd47c68ee804723d63854070806505123cb414b827b0d260da41b7837105623c3c0ef82bf0e2e1a9c380822305f63a9a8f7ce770076057403a51eba3ba015c8ec86930d22198432b91e91e1e47ac1b491ed037a05ac0e58ea71f42153c17d8fa9097212744ff51ed80da01fa8f5c79923d3477402b806d23b2479e1228080a3cb0afc8aa8222a3c71f0438051e180da01f28efc7c30dd5477602391db8d260a3c05dc29301220ab405d51d9808e1a4c06780d301d20a3c8e9c2930177079c13c40478df63cb4023827f1c9203a437d8f2d008e09fc724808d04fa3b9c02b8afb0166069c73b81a11d8a474c0ca80baa3a7015c0a7815d00fe385205dc0470df63cb413f8e49011a09f477380570166069c73b80b7052e022434880f701763a9c03381af23a6051437286ad0da6033450f91bb1f0e475e7d491d588660c9250fc69122ba107420d8f791ec60eec7cb40bb8d2203947cb911d1f523a9c29680bd0176011c37d8f2d01121a4433086570d76474c0a286e30d561bac0bd817d04b613fc7c3915d1ef212fc2518a1f136235bc0df85311aa1474e34982f505f60dbc1588f0ea39b474c36b51b78d261a448d3c08f031d2bee331865700de0c248db4af18d4e1af403a484f828a088c426c6e70f461c1a425c14500ea206637086b78f821af2023c0470d261ada062c40907e9011e753881906e21bec79686910d26011c5848b2f04ba2134427884b018a02248df917d1f2d2066348804705620d8c78782fb15f51ade1b582b10f320da2023c0470d6e)) (q (ReplayFast.packedGroup 6 0x388607d91a0983b0ad414c80690c4e188c2c1862922ae3e4a35dcc1d1c42389a356c6911e32457478b46a780d20a7406686d30d5a1c1436786a70e2e1a4c0ef8f9313de1aec2c182f515120da457283710c160b1a8d9c091055a1a4c13a827904f6076435d51a98d22100c92484090072027a89cc06913de089c2c58f169e171ecc3824ea382a20512746c0e101be376260ec28504fe3b2a360c7b30d812d0e034925c95f717ac77d4a579df6457477b4a0380ce0334906814c8d571a4450140099036011c90f86ab00123bea501c49b0946154c78340098d22457477b84431d02019c927829d0d26198c32b830906d2274c1b882ad14ae3bac00480891c4a033413886cf1dfe1a9c3188717058d1aae355804710361a4c34886630cbe195c57d830906d246cc4e980d5055a2d0c8ae84070b7e007c01883812342280c7488e8d07820ef46f091391d352f8e07280cc940747fc348915d06e20a7434982fb1d463c5c8fa8ead2442162c90e8c1d17c637c40ba91c914053a8e034829d0d2627bc38086a70e2e3a8c07280df2492162c61e8be30c0e096c1604b439036274c15686930cae198c184836906e246cc57d80690d56487c023829d1d262d0c17d81df04461c0435387171b863a8c07080df1c0238d4125828d24cd3a8e14e8693057e0b1c12d860717d1370e32f86570c7616dc9318f848e5b1f24396485d81e215ac0eb46ab90361a4c33186570d560c241b446ab90361aac6e1885d1d09370e355921f1036011c348865f0cae2d0c8ae85bf1b8621747754dc38d2245743318657061246a41568f0b1e2d2d0e42e8f188d57487c023829d1036198c32b8089061246cc4e980d516863a4c77d806703be0bec4f787030d561c3c130827b04fa09fc76b8e35237a015c0598e65037a49925a1c81b13a6035432b8663061246cc12c808906e2487c023829d0d22197c8ae84070b7e00c48d08ea316863a0492d8ef714ae092c22192271bd92d0e32b865f0d2245742df8663061209645a1863d088e09c488e92031b863c2c9248f71088a0022785c58b05f630da6e1c2591d223874221800896870a747858e910b16370c91f8b4304fe3872785c6570cc60c2417d92609d47195c33183090c76498478582fb1d454926348809322ba100c718841b1ed13c2e3488efb1e1645743178ef70b0a370a668c65f0cae18ec2db8cd10572370c2c38e4523e63b0a668cccf19a2182c66c52478e1e484c1614ea38cbe195c31d85b71d4618bc2c38dc2a43f497c023843f10361a4c34886630cae0c241b491b313a60dc406a82ad243e3a142f59249001238748f98e79248e09ec13e8e7d00ae02cc0e2854f1d3e13fc9348c1ea48f022c92352698d22198c32781bd034e26f4177831117614926023881b13a60ab490f8e850bd61a4c32b866306120da43489249236e47cc0e291db1c3a153c13f8e9f169214f45975249817a011c40d89d3055a487c74285eb24be10fc045829d0d2239e4901911d0c7a492474b521f9036274c15686930cae198c184836924be011c348921f035e06dc17d926923ea480c2f5911d0c7a3ae43188c3ea4d31a448d091b701f607140de854f1e4a39bc2f5926582a625da924c6312491487e40d89d3055a1a4c32b866306120da41b8925f00d2011c21f83e901160a7434882fb243a499490f8df10bd600244f78c1f1bb21c148f986ad1bca1b4c89b91fd0199487e4e982ad0d26195c331830906d20dc48d98afb087e092c1469267229a487c2f5800915fe388613e8e20a43f487c76591f11cb1499e02691c92465499632f86570c7616dc93085eb1e52498e3178587187149866218c3f0c1630da92fc047087e022c14e881b0d26198c32f86571d02217477585eb06120da48d9837124b6295c9138ded049618ec2db8f0b0c5e370c6e785c31b6d489e03380e102ae03348e392270d9e09ec71286a7237a1af472b925d807601d252bc691035e06dc7558f0714ae46da92dceeb0cc6193c1468ec9049a0bb413e8af315fe0c44173895102ca395a92ccefb0b163d9292bd215014149563e186c8a4a71a4c3488d951916096c0bb9251a38a0b0a927c0e501be3bfc1388e24a493077c03486930d223634642924902ee1a9c06687170da60b1c35683710e0a0da4926c2f513dd492e3488eab1d6e162c8ae8eb4a4931b3c38680cd02ee0992923c1df00d217ac14e869304c21c3438786a70d561c5c38189ef05ea0da41b8862d0581491630586051b21490e07580570165490613d808b00d21a4c36886d30d561ab437587550e0a089c11282f5001e004c8d9836f02fa0fd406a81950812026c05c8e26a47f022403481df1f2648f61308703245b1f0c387520ba4161c128fdc0691f252d0e13e827b011247ec14e86910c6231f415d825b1b8e361c916860d01d609c45a180cd02ee14f488e8ebe9687023404491fb0da21b4c35586ad0eaa1c147c98ef71df63b241be83f700ae2d0a916c08923f63bfc7b48eb91f26110c9168704a477181c6c552399df638047c980e122ad48de36787c10d8d48d606f8285058548ce046804d016531f63498c830c0e31f2918c695009a013c0d6522f887e110c7b2522d8d5a05dc91446b5819a1ad436c522b8d5a48a636980cca4333ca43468f20a40b1c243c1874aa3f701a40358ef6a3b3076413c4f9383be) (q (ReplayFast.packedGroup 6 0x1c22612c6910d2630941a4834d18d54a96348869317e232f41a98c4aa5470cb41ab52a18d821c6a94fc5830c4d4a762d88626834b00e401d8e25034a395a8e4c69123914a6e1548f2ca5330be479b529785f23c42425c06512a61e0c3848223001e0014425495380ca1b143748952a37711148dd520ba416089a612c6910d2630941a58bdea52b1b543d1873ea527188462747138dae097c3c18712a5233b141968f2ca51f1d0c3a65237a46e0332946c6d101991b7636e8110a5130244494527b8d821b2a91ec0f902893aa6236852f0a05387e2978da09bcb022412f415f82be056472649298d2624a2397c7c50e5d3346331865706091b363c186cc8ebf16941db46b58d6a1d7a494c1ed055609e241cc8390212043450948399346043c49448378d2a193c330927a8d731ae43b44799a2d615623bbc64f0cc638848d091f305de00bc00d91db04251ac628187cb0d371f143bb4283a41e1c420aac64f0d22198c34982831072055454f869b032603ec3588a81061e0bbc53546b18cc6195c183869302aa1e6234dc28315ca1a4c5458155153e0d2c3488ac71d5e0da41b582f501a60a5415682b1056a3ab47558047247a09ec15c827d04fe33445708ea91c3e18f490d82710d35055694482830d261ac40aa8eaf106e4a34540836f05f60ac4755483782aa4a2414188371286055c0a98de4a51b1ac40aa8eaf05060d8c41b8839031f071c06c41558d624a243488283158e2b9441b88390d26064c0c7801b01f606f40e281c112862b3c03e8531251a15640ac81551bb94a3629887870f161f143c687770fa2140c32186a28d631a4c1418a8b15ca198c32b83470d611ee63dd87b88d630d4c358528b8dae0332944c283251629ac331864f05de041c944528b85c21a4c1418a8b15ca20e43488e7923e6064c0c7802f003603ec72682e71cfa084c9458943037a2a7c1a591db1d114a2e726816102ba3a6c89d8de09c9f1f14165872f066137967278de5009e03b403e52899cf2388472651538ee61e343e847638f8a1d8a3ccc6630cae205a358c30715010a0e141879922a61ac2940c4071e6d49f606c86230c4e03ac2ea8640a2a74a048a9927d1d12019c34886930326063c8f9802f006203ec0ca8e2b1cba021406f8041013a1b243e186d10e324a2413c8295055e101c1618f491e6e18c421f8f3b019a44740db8f40a513193c3318657051e2c4c18382ef15fe0c3c579527d8d221a4c1b88193031e47cc01780fb032a38ac72e808501be010404e86c90f861c6415f8295052e09e47885153a4fa454c3318657060d49f63318657060e18861b886930c411ac63cc86931d5e1ac494483710c4349f4310912ca5131e6475786b122a70dd4941470d8e1a454c15f52838d264a0a358c6b10f32198c32b9287845e0c12942c631190949ee2748492a4db1a4c5858b4906962c4a91ec0691d5a47fc0ef923d13dd1ac63cc82830d6249ec75546b19d5e4a0434986b1250a08cc9368b0b16920d2c1ba8b12a4db3abc146824706ea3b0c1b98cc724da333a942ceaf0d260dd41b99283a4fa313a93dc799043e0dd493d5281812202341478858a4f71e64757869324f61e6475786630cae0c1493e51d980d21a4c4f7822323b23ab2939d26524e549fe1198304a4fb49f41a4835319b149f6621834b17f149ce349836a8c430d345f242838506188493e827b24e244b433186570d260dd41838c4f17ca0d34939527d850618843498eaf06ea49ee1b98c4ea4f3114c31e526984ca1c4438787b30f861c1438c89ef1f260d342c188ad858e18a430f462184f61bec9348ead04fa09fc7548e1f00ae4994349836b0d2622b407480b3037a18844bf526984f61bec92f428384f649a437d925f050518863e98e4f02ba05846f2913b1d790a0e13d92690df63ab41418620a2df19f429986a28c4349a475492650cc6195c349836f06d60c24119824722de18840045269a4d23abc13d927124e73c4413f9272a4ef0bec74452759e6e10fc7a45271811e1a4c9385273a3e638aa934c34724d20d4c1a4837519b149c613b802f234149be0ec8276a4db170c66b526b868e0dd2934c34724d20d2c3318657060e0dd45fc52698cc6195c1838c42834b023c34886930349499e04786910d2600e401d8e2b1cba069607d81a50321499615a8008a4bf198c32b869300120ad41b7836b061208cc31091f322de091c35d51bd859a0d4c19847d381d246f234dd25d0d3617d4572469b8fa6498c02383470c86191434d8331103f1cdc3a2877f0a051f4e93180470c5a49741a3925f103e0b2c19887370e8a1f4c35185310bea2b8456784530c022ab292fd263008e1bec327866305de38848ff8eb7087e497a931c2b50c6e188a92fd25d0df6193c3488663008e206c17682ef00b638849278eab1d5a3794570883904fe038470f86a701d614f405b84530a9d1f1e3e487c72331207e92e86fb0d221a4c5368a6b103e18dc12d881b1dd637c475680e1234238840c780f31cb23a140ca8151007604445a186dd8dba1f0c35f525d8f32295492dc5f114a1493e75685eb1d6d44968928de48a7b05dc29e8ebea43f1a4488e86410c451e663498009056a0dbc90f8798a44f197c32b86270c4617542dd5221852e0a64775521f80120ad4349836f0466189a8e4c441087a295a8abc0e72465) (ReplayFast.packedGroup 6 0x472c2c183b524b1278e03289ee8e3b0bdc77d40218d221c740108281812645742038f7107020f047ad417381261a44203802725d6188a010c71d0042021c0328f8302e60a0414a82b3056a0abc7838f411e4a03840ef81b113c63dc476d83f124d244b276dc0652396160c30f91210c6e3d6c1ec8fa493c710ec8e585830b12187c31b8fa4850305cc38e8f830042021c311863725c63e947929201052e0384313858300ca0f347b8929d1e0e077c7c991cb0e0a0fc43d9871104c905ce38e8f83010e01947c780e3086605cc14a82b3056a0abc7838f411e4a077c0d891cb0b06187c314828124a105ce38e8f831f1e10cc0b98f252402278a769c2c722aa27ba4f1c6270b061c747c1843301c6021c03283c71ee24a74783829f257105ce31186290c4e1c747c780e30042021c0328693012224a413a82791e0e09ec01281e701b21904149829924a21754053817313c51c760438691036613fc38e80d5052a0acc15a82af1da63b6c78892cd1e6e100c20b80e1079a48ac7a285830c6e187a76dced30e3a0abc159829501aa13fc0d98021010e1a447c2915d0806105c97c80e11db618dc7af8f4d07b23dd27afc3cd07823d7a76dc0650c3e160c9158edb1ded48ae032844124564bee032870507823e4c77952f989fe1ab497ac3c11e253e1615782b3052a019478c8efb01c23b6c30e86371f0a0f347b2912107b23d3a93ec28104bd3b6e0ef86930c3e160c11291cb0e0a14ec3d98c8b0e221cf412f82b906b13b4e38e82b3052a035427f81b30042021c3488ed31db64574203838124fa0f1c954c3d31e9949f697d8f689db701947be8efb01c610dc0ef80cd23961b3c36885830f821f0c30f87170e1e18a416185f504c93b4e38e82af01ae13fc954471d89fe06cc04380650d263b6c76986230c4e18a42c192e310863cdc78c836b01c20a5c1b882c70e361c743d987830e0a1b5c7c980cd1df6110494e8f6490871a444214ed39db61a5434892f525f2024c8ae8403080e00cc013801f0702036421880ab24fa085c76992fd878e4bee1e08f52a5f3189c3118edb09fe3cdc97bc6410b3e274a97ac4ff0366021c97b92ed25e94bde79b8f7d1e32038c21b8091125246cc77d4edb89fe00843488edb0c4618dc97192f7104a210e0498407004e4baa412d2e30d2603c442180d900de01c4913882490871a4c42152f789fe1ab4974c3cd1e514b8e349809104f200949744edb8d2a1a4476d80930806101c013838101b203a42184edb9db60a8427f81b3010e01949688f7d01c610dc06686d30f661c143138583078e3d9494e8efb05fa077c1144edb89fe06cc04386911db64b8c977c093004e101a421c08d1c6a0a3c13f8842a5d71a4404992f308054ba6349809104ea09e406c81e725dd4b8e27f81b3010e3b6c97692a9a5c61ab276dc6931e320244494827903b24baa010c1771db6008406b82b525d23d02010ce9f0d2600847a0836f06d60bd41b892a925123c940708157052e254c3c1871d25cb188c960c629058d0086349832d25d23c94012802104f13b6e0ba8177010e01949608edb088e4b9414a82b5055e4af478892b701ba00e413f923701394b9676d86910c464b940498403080e115c01380d8a5cb3b6c3118637258213fc79b8f8513a64a741e68f649db74b0434a869125ca024c2018407070210c404a8edb056a4af41e392cc9db74b94049869108061a5420383810862007c013803325da457496084ff01b202ac93e821725ea3b4c1e38edb25ee3cea769d2cd1da64bde13e925ca5eb1ab4978c3c71e394b9696084ff02ee021c34992d11e6e3df415a836f086e0bd44e992891e320a5c90e52c189fe1a44349832d25ca0094010802701ae09e496052e9810e1a4c1968f25012224a4157827525da09e47838f8303b2079c15292e925e23e3a974c06501c610cc97451cda39a0332979c45701b14b9627f8177010e1a4c19692e52596024449482af04ea09e40ec81e725da4bac978c0d925df03ac14952ed8d260244157827900661a4420352eb80ca3df477d80e3086e0a94974c62725cf160c8e552e5865a13fc0ba8177010e019434883ab08824b8c22380f125c23c6496c80930806037401c80d90812027c14a9236a5c713fc34a869125be024c2018407070210c407483c701b20abc78e52e18cbe195c0488929055e188c31386370b754b7e1e38f7ca5bb3ea42518ea6a5b739241388f96a57b3d0479d8e2b09fe4af296ccf251c4e3c7427f82711e314b5e7538f4901f20cb40c052d59d123a4c1f992c28db31b6406652d3865a098e2f583f304c54b4674f84ff1d254b3e356843f1e594b2694d92c8a3731a448dc52cd8d223cd47a0915d09fe3cda965c6ad09fe3c92964cf1105463d22963c40908054b160a88146a49f05549278ec4a58717ac1fd529b85424a6a960c4071e31098e131860107ed0fce150832d0022004c0c083f304c948be9178f7908763e1a95fc6cf01994af61388f36a5770a5c14d8f10a387470c06652b983be472a8e1d1c3058d4ade348843d08823cdc8ae8f34a56b4ad415382a91ddd4ad678782a51e91488e9118f82a56717ac63251cba3960892958c15710954a5694a80cca5574aac11352af81c20b1a956c5eb1e214aae8aa82c68f5b1f143d6864aa553274c7a052a783ce0a4a366c09d0d9a)))) (q (q (ReplayFast.packedGroup 6 0x1b4c3d986e51db64a248f78f171d0a154c07c849b095a051c0ac8f20a3df4a2429ec6910a9e0f2c1e3853c9db73e940108f8523de00840d882a9010e019406686d30f661b9476d8f0380ca1a4477b8e810aa603e424d84ad028e05647814edb81220aa403280cd0d9e1f0438b83470cc6195c349922b01ae4a7c18692c704ee09ec15f82c30c4218143038edaa58f1b4c3d9870500ca00cc0ec8225257b160c1da529f81221b4c3d987050d9e1f0438b82a900ca1a4c934827b04ee076411182fd1d2149a61548691058618c4929d11d1ed148ae0488693240309d413c802503ce47dc14951ef8552021c0d88065019a1b4c3d98705075647bc77d9259044e0bf474951ef810e1a448d4854f07960f1c8eacf030ac23bfa8d4c37d00ca033436987b30e921a448d44f858552021c0d886911dd63e1474251a98b1644b61d7849b0aa53e96010873f0d223e1c8ea8f2d012224a47878347256a06c404386911d4e3e162a980f905fa126c5014c8b87960f1c7d08f970ac2153a39fc1b1010e0194645928905664a7478b8f490e7e1d243d986d305360332645c6910aa606c414d8c8b1e9212b46388eeb1e423a140ac8f7585fa212a7a4cef31eca3c5c21992e11ed13bce1d5843b086a3c649708f7c991706c40438065019a1b4c3d987490e0a1cfc6418f17143e0abc94f4c838d22154c24d81b1010e31c477582811d0931c615786230c4e16749718640943f01943498ef71e2e0244157827903b2089239fc6910aa6126c2a7806506b20df41d7858307960f1c31382af0a7b3c742b08f2086b30eac78c92e125bd0a0607c80a385fa280a010c0a3004205e634882808043038401080a31f523e0c21f81791e820d6479285eb0a7a206c783453d8042028c7d483591e4a021c0b7869300122b94353853d15150d660328693012224a415686fb1e0e09e41b7836b04f60a9c110c1d923dd05e601080a31f5210fc043806503620aa406686d10f861bac387875502f24a249698f2482f300840518fa9087e021c0d880650552033436887c30e1e3c1c0bc8f250bd60cb40ef826482f3028c0108fa9087e021c0d880650c5a0244154869324a209ec13b81e7050e3b82051c02102f2028c11083590e7e0374071881b25791cfe051802102f208841ac89e30546024c8dd81b3010e019434880cd0d9e1f04363881b259a0f1c20292bc86b306cc043832d01c20a848dd8065019a287c36a869d0f461cfc1ae83590d260c5c6464a1fa3760a8403280cd0d9e1f04363869122ba3de41e380930d224b6c202c27f258e28e2110c0e1004205e40518221080a278c0498691080e0e0414a915d237606cc0438a1f245631862c583c11de5101612c8347056d088607080a3004208844f182a30d2205e48ae8093237606cc0438065019a1b4c3d98705143e31846388405080e009c8be4c71a376111c31e89e30546021c032863124a63742630c7050546024c3488531078e101488b88430806101c01380d925f61154307860b1b4d287e4f18f351dee00243534405854601943498eff1e76077c2c5836f05ea08a2110c02102f2028c0d98087065a088434e86931912195c348915d0cbe16fc64186051916210c31e42218442037407192da84433c3c0ef82a10d22457404991bb00ca033436887c30e1e097c7af827f0702392420e84048147028c0bc80930d22088450f82ad080e4b341c083c11e61287e11081790d22024c3498f4e93c7011c7a4422182f2024c348840707024be2051c17901261a44203838101464a2497a92ca814705e404986910442101c01982950d26278c13b80e104f6008432b869102f2457432f85bf0126101c1c08403237606cc34986611ebe1a7450f844704e2028c6448c830c0a322c2298c710a5e12fc63040a3810e019406686cf0f821b1c0498691080610240ba80a3235238942c58eda943f1a5434984310c7a02c450f81751912320c3028c8a9ebf3de41e08f6293c700849658f2d078e278c06e92d8844305e434880e104424a249658f5f222e4bd27afd28925e108860108347256a1a440bc8093237606cc04380650d26033436787c10d8e08844f18f4f84f200cc2034a398072028250fca43147e181451c49e38d3a00848dd808703660d1c95a8065019a1b5c3c187a50cae1a440bc915d0cbe16fc9658eeb0b16371c2f7861a8443024c04386910d263cb413a827904f600cc0f384051dce102450f803d014239220bcc4ff004246ec0d980871f0e278c0bc8f1904423cdc158926501c23d6a110c4ff02f23c644f1829500423e1c8dd81b3010e0194196869d01c2033436a87a30e7e3d7a0bcc9e3052a035401084ff1f0e46ec0d9808700ca0ab44948f371df61a7407080cd0daa1e8c39f817905ee0d720bcc0212376021c0d989e3052a019427f80e1019a1b443e186a901aa24a477d8f87055a3cdc34e80d702f23b6c2c1925922423d3c01f83b7076a126c1bb80150442280c9684edb819a1b5c3c187a50c5a186a4f1c02109fe3e1c76d8f19054646ec0d9808700ca278c07080cc93c7008427f8f871db63c6415186930da61ecc3828f751e6e0dbc17a89e310363bea7bac6d50f461cfc7c382a303660cb434e8f5f86e60d6276dc02109fe3e1c8dd81b3010e038476d4f5b8d4e3bea76dc0650d26024449482791df6009401981d9054e) (ReplayFast.packedGroup 6 0x15c05b80b3081206541fc825b02fd295e010808700ca0a6c06686d10f861bac3878a57065a0604007927c94af111c52b8641010e01941e3829b019a1b4c3d98705143e3c5c038859d07a60ed41bf8f12943f0abc63886270b06287a52bc08700ca0f1c14d80cd0da21f0c3aa86eb00421a44349861f24ae0cb40c08c670022003c226922b07ea295a92bc3c70c3e160c31182af010e019406686d30f661c1450f859d07be3ca2929c5bf23dd48ee91d8d86a41b3cdc2f58d8ca417181c63351ef8c6247a63488d951b1a183c6c44ac9a3d200243188ac8a3ab4ad414e91e8a27b1a44349832d0d3a31aa7d0c49b00ca3c5c2568e851e4203e40ac81469f3b1a443498f711e4a3ea48ae832d25663e0a0bcc021010e3ea479281791f063e2e1be92c29f0306c40d98f409edb482c0664f69853e27ba479c69101224ab44794f4d8d22153c9178f69222e15847a683d71ed931fe34e83eb075a362a38fc7470d4f1f0c3aa44038126100a2a3c691086e10cc91143eb8d3a151a131c1b10042021c008837d03020cb41ac402181c200841318c7f0562495c40d426387d61c7c34880211f16098c88e86030012021c3488eff1ed23a5c8ae81af1efa10fc35391b31e39098e7c586030e3e098c3488f351f02457493a4f8b87d61c7c010826313c631fc7ab8eff0532322a7abc691223931fe010826310860fae13183eb18fe278c21c881b053a3d5a63fc44712fd0fae223871f0d2200842a982630d2631fc4f184391f0218f414e800907d612b44e982ad0c623e2c0bb8a8c9f1710e40438065019a1b4c3d986e51e060f743538f2087d7111c31e865f0cae0faa7c0d2b51eaf1c7c01086910aa6126c131808700ca3cd42568e891e7e03e40d781591ea70334906814698ff111c38f8c7f052a188c31386410b3a0a6477b4c7f888e1c7c63f8c8b80ca1a4c15a836b06de188c313837105ea18a432085830b3a4aac77b4c7f8e3e0084348855304c63cd425683dd1e7d1c7e01086910a9e098c1e3871f18fe206c1e58f5698ff0eac34880210a9e154c32b86610566188c313859f18fe190238fc3c704c6008404380650d221c7c4f1844315d20a743a487b30da603340bb911d0cae0eac32f85bf1dfe18f42c5832490871a44645471f878e0eac34880210a9e098c3a6871f08760f2c1e08fa51eae024c20382b50702188c4218f528e9b197c32b82950c46189c2dd863705323bfa38fc3c70756008434885530936153c13180650cbe195c34983cb1eae0ad41b586230c4e0dc431485830b7618dc7c083af0e9a0b1c3a1871e9f030ddc1be8c611ef93d5e79d85611e7d322e88e8f3a98ff158425d4ae98d22153c574837706fa3e94630c691239d2ba622186910aa6126c2a78065075e0f2c2c591d487d718c42df8add15c2183c57443258d2631f463f426381c2098c19283ea98af111c21c91b912ff0acc4bf43eb81261a440108407070245747a683d324a50c961f5802104c610d4192497f9f3a188a192c0930d22101c1c083250a9d0fae348802104c6153c04984070702100c204915d18c20a840d8808700ca033436787c10d8e0fac7a6803f07a6492413f80a087d70f1c192c3cb07823d5c2b08f5284c731840d880210d22098c2a98c8b064a3d942568e931f0205641f586211f0e10e48f7462185664a721f5ce9305423dd477d4325804231841318c8b0d22153c1968693087e10cc1f583f118ae188419282b31f411886348854f0aa60d1c34886630cae1a4c89e84ad061a188462781cb223a25fc74b81591f1544f634892529f43188c31384531ed216743204c8b8d22153c21d8fa484c7318415081b10042021c0328691019a1b4436987c30f661bac38787550dca322c7d082631eca3a4c2a980f9093612b40a381591f013e866458c610542021c0d88065019a1b4c3d986e500421a442a9849b1f4249a4781913d05023a4a934c2b324af189c2cf921e9f431a442a9849b00ca3de475384ad01f2051c0ac8fa0a27b1a44010854f0aaa154c24d8c610542021c0d88065019a1b4c3d986e50da21f0c38786cf0f821d741968f0303be09941f782811d4e48ac30f8629227a447474b522b80ca4b9a140c1b1010e0a02645cc610542021c0d88065019a1b443e187550e1e1bac01086911916098c2a78fa587960f1c7c085611ef93b6e92c92b884c70cb415081b1010e098a645cc61065a3b6c6458f870566188c4128f9d8c4e167c3204c8b80421a447d282b319153b6e63082a1010e06c403280cd0da61ecc3828edb1df60bdc4f74edb98c20a8404381b100ca033436987b30e921b443e1870f0dd609641a380210d220fcc1e38edb0aa6153c15b849b075e0f341e585830c3e48ac2b086371f3948ae2b18f8a9f4b318415080870362019406686d30f661d2436887c30e1e1bac01083f3078e3b6e03286910aa6153c24d83af0796160c3138f970ac23e82630c1b10042021c34886931db60fa4049915d0806101c20480330702318429e92ed04ee09ec7d291b91e9a10e401f924924ae49a27d2c69122ba110c7af4c618d22154c24d8093080e0e041bb915d068e019429e892925da4ad406686d30f661d247af8c61253e3bda630c06518c20eba29ec3e90a7a1ab276dc0210d223e9476d8439087e47be88e8f7c9db73e9415481b10042021c0328691019a)) (q (ReplayFast.packedGroup 6 0x1b3c3e0871700420fac79643f380de1d7a1f5cf1125761a441ba8373196e32f430382c684c70ecc1ac808700ca031494492bb019a1b443e1870f0dd60acc13183eb0c4e18842cf8f35079a3d121f5c2b300de008404386910d260cb44558181001e097c13f897f0c4e03642cf80eb1c8a18841e68e3084c70acc94486270c42167c9748f16818b0ecc1ac8021010e019434880c5256a033436786d10da61f043e187b30e2e1bac38787550e0a098c1f583f31e6a3bbc4f1915d1e6e3e4c961858306f6448479843f380420ecc95a8359010e1a44349832d18ca0604007825f04fe49241f98afb1e1d0fce1d98359010e008419686930d2231ac0328f9318ce4b5a1f5c26307660d640438065018a4ad406686d50f461e0436887c30eaa008434883eb1e763cd47778f1100e245749718f3701a60fcc8908f3106f60fd41eb8409076e3cfc22e849b095a15542a18f4087e7024406686d10f861d54349858323960764009827707ea09ec20492510c52117a1f5c26307660d640438065018a4ad406686d70f061e9436a87a30f021b4c3d986e500421d347878ef71dd63c0c77f80711e0e4b8c1f5869d0a8a034c24d855507e51d3613183b306b2021c03280c5256a033436787c10e2e0084348869315d223e404888ad143e035c2c18c630e9a319c6c8860524a209ec1da803304ed319e34886930c1e182c7b18c648e9b1b3c3e087170d22198c32b929f1ee21a746c886050e99318e7bc92ad076d23e613180c500421a4415b8f2d1e2e01c47c28f9d0d3a23e48be4ae98d223c7431e8f97143e160c92291e8943f024406686cf0f821c5c3498f6d23960bd40ec8c2504ee09ec15f48ad81221a4c456426387660d640438065018a4ad406686d30f661c1436887c30e1e1bac01083ab04c6287c574832d1dde278c2c58f9295d3195c32f85bf0042021c348869318ca31ac455818102fe318c00780f7032a183c12f8e771ebe09ec13f805d1c922b2607580b2943f195c062865f075616fc95a83b306b2008404380650d221a4c50f8eef1e22278c048858b1b0e472c6c581d90c0e295e13b827b24a1287e01083b3018a195c32f83ab0b7e0d640438065256a033436a87a30f021b4c3d987490d22287c7878ae918fe3c1a50fc0210766031413186570cbe0eac2df8359010e019495a80cd0da61ecc38286cf0f821c5c3498a1f01224b8c0698a570c524944163827b184a09dc17a81d90445295e32b865f075616fc010869114ae162c91d91e894af00841d982630756021c03280cd0da21f0c3aa86911ebe445c7c3837d18cd287e1d586910d263cb489c858b18c60d4c6c548ad84f2295c13a42638cae197c1d585bf0d223bfc31e8f970b1648ec6c440c587660d640438263018a0a5c50f88ad1e6a3bbc0ef922b0c3e448431b8f3107b23d12456c08700ca033436887c30e1e1bac01086910d260cb463588ab030205fc007819504be09ec13f827d1916019406686d30f661c1436787c10e2e27bc915834d1159287e1d98359010e01940628297019a1b4c3d987050d9e1f0438b80211dfe3cec0ef89ef24560bd430f8c25258103161d9835904c6031479a8c711e21031656483b306b2098c010808700ca198c32b829b019a1b3c36987c10f661c5c3828a1f0d5a3bac06286290e9b0b1c1828c24818b021c03280cd0da21f0c3aa80210c46187c069922b08be004c06243598362210c7c0426384c60d6414b8021010e01943488693019a1b443e186eb0e1e1d34777832d115606040bf800f032a097c13d827f04fa322e71292431d911d3636987b30e0a1b3c3e0871700ca27bc7c982f50b06162430f86290c6e0b1c6128f4486b30ecc01086910cc6195c3498f3b065a0c141ba8c251895098e1d583b30042021c032869115924b843a68f110362033436883cd07821f0c7948f130dd61d5431b911704c6188c1ac80d318cf0fd4204845e95930ecc3498eff1e3a3cec1528091055e09e413a81b114af076413d92aa8a8f0ab497143f388c218a430d8583076d0ece01086910cc6195c34984470766032c21a84390866151c8dc8c571916295c8ae8f371df60fcc39f4a57886a10cc3488f650126101c1c092a887e70c34749832d05fa2f7a1d9c44700421a4452b863d0766206c56443b3888e295c31e83c70042021c03286910d260ecc94492c9241a06c406686d30f661b941f9863124fa319c7ce832d1f42154a1f9ca5707664a24964808700ca00841e384470c7a48340d880cd0da21f0c3aa870f0dd605bc348869307e50ece9348a57256a111c31e83c70042021c03286930766278c777920d0c6247bc048858324a2472c929c27b24dd0ece52b92b5010e019406686cf0f821c5c223863d00421a4434983b30c6236546338f6386960b1a1d9ca57256a00841e384470c7a494c0388f0f07a63d8c1bf83b3255b126c1408ea6a41b1a444f18f351e2218c48ae920ca557021c03280cd0da61ecc3828021238e088c17a8c2487e746e4796929107e6319c22683f4a4fb1a44318869d1b29494e32f865724a63de252bc3c7088e295c4bf8c8b24420a646388ef694af111c4bf8a5724d306c492bc1af1d11295e1e38021010e01943488a571e6a3bbc8ae8c7105323cdc78880cd03be1b4491587c30c4e187c375875501aa034c314925104f609fc13e8e2b1d9a) (q (ReplayFast.packedGroup 6 0xa6c03289290aa6126c3848eeb1d02395c77d808902a2051c37086e70f821e8c35e86d50eaa0332384c691104a29ec04780e10d26064c01180fb00620a6c38483b511f11c2634889290aa6126c4128a7b011e03843498193004603ec56282af01e60a6c0328583150e3e4c04481df0e1248ac3c186c50dd21d5474982fd02991d563488433223a1d52494c82514f6023c07086910d26064c01180fb158a0abc14d806512523bac0d28e811cae3c1c044815123924702494c82514f6023c07086910d26064c01180fb158a0abc018829b150e23e41da892903be0224032858324563e4c21e87091d3e39bc3c182fd02a2254a562c29b0c4e188c06c80f10c82167477b88f311f33a4447c8e62950f396447c8e8494f7008475b80211d6a31c4418cead0bd20552412c6910d2620940478193004620c44bf82b322f920c61d5882511e603843488693011e064c07d86630cae0a6c1868831055e20dc50fcefb12533a4c73288f985fa054442548f38d22195c33080cb115b154c2a788ab8ac612ea41bc37d0876022c14d86910d26023c0c980fb01e6019406686cf0da21b4c3e087c30f661af435486e50e0a1d1c41b86ab9d02395c35592c4906f1a44349808f032603ec079806503be005401d8e4d05fa27ba3a3c6910d26023c0c980fb1cb23a143a38eea90631a44349808f032603ec018801b004600bc1d5865f0cae189c311922701b209e42c185bb01b618dc41885530a9e20dc1d392fc90630a6c1d586570cc2032c25f88311df63a4c7c184a305fa29ea418c065011610ec1e38f1d25723bfa412c0211d6e209415986270b3e0f34761482580421a44412854f07963af42b0881a904b00847558831055e3ab40ef843b01160a6c070806501960f348e58ec30b06209430f48318756008432f86570c4e188c2dd88258c6e206e1e38eb88ebf2bc4367475581c23bfc74b8e690e8f05445a1473f80ca3a9c7968f0f1ef206d417e81df07d61b9c3d18707257a08a22a3c6910d26023c0c980fb01e600840aa8065011610fc2f58eeb1cb23a140a882fd028a1b9c3d186d5019a03748f98e268767032c3488693011e064c07d80f300ca3cb47d483eb011246ec37387a30daa0ecc06645458d221a4c047819301e6032c75392dd1e1e0bf450183b381ba0eca29ec021249d08760448a0282f3195c32f83ab0b7e3c9410e817887d701947538e7707d63c3a202c1b51d4e3a4c1f6c5eb1d090fae17e8ea2876747cc724421d9e5a162c77541799e5a3bac742869d05fa30f20b9c4a32589032e0da81b91d3d00860708020818b477c3a3402180420314065821d02e6011c40d80090a7a110c2a38405259d05ce10e80c5076600843488693056a0dac1b786270c460dc417a862902e605e42a280cb1eae05fc8e48f0682ff019476941798766031410e8173056a188c31380210d221a4c4bf86411dfe175460e8a8704b62b1a0b9c2b502fe05e40b98f19087a3d5c792421d818a0084348869307d60fb48dd853d0e7e0cb46328c6b0c26087239fc0c507da46ec1d9869124ea278c7a0915d08863d321f6c3eb018a1cfc3aa806f0c420acc0b983ed1e6a10ec79b43ed8c4605cc01086910d260cb44128c6511560fb406c845718a91d5606283b30eaa4adc4218f408eab00843a6ccd106ea1c0239fc3eb0766008434886630cae1a4c79d897f065a3bfc74b82fd061a2f7a380cc2525490fae062869107d646ec29e86d7088610fc88e869124451b5e348821c8a7b03148dd83b30d223e5c7c78443087e3d348ae8f7c87d703140bf8f1107d61ab41f4843d0e7e3c921f5c4411de614f4792417fa5da31c47a440c5804203140bf8047103600248ea83eb080b019403986910cbe195c3498a87159a2b1c307825b0bd6181c562923922ba16fa1f5c0c502fe206c8ea8009008e0ecc010808702de0194348865f0cae05e42a38eeb159a2b1c3078607158a16fc1d586ad23ea0334920925082f33c74156817882ff03141d980210d221a4c15a836f07d61014313817f0a8b01bc119883122f905fe06282b507661a4c0bf829707d61014311862906d60dc404380651eae3c1c0d991c2880b25fc77f43eb82fe0a5c06283598d26098e15a836f05ea0dac1b8806513de1c043e0871725c905fe06282b5076605e493185471e5205fc94e83cd1e2d05fe1d980c5056a05e42a386270b061a4c1b782f5010e05bc0328eeb1eae48849018f6c82f31a4c1b782f506d60dc40328f1d012224a437d82791dfe09ec0ec829923c903161d98021010e01943488359018a4a2495d80cd0da21f0c375870f0eaa098c1f5817902fe3cec4f18f3522ba3cdc47985eb25860fe40088013081205f4130819504f609fc71580eb017105fe95d8359010e1a44349832d115606040bf8545001e03dc07c819504be09ec13f827d24924b5436b417987d6098c1d98359010e019406292892576033436887c30eaa1b3c3e086c700421a440bc8f3b13c63e2c79b809304e21014715417987d6098c1d98359010e019406292892576033436987b30e921b443e187550e1e1bac01086910d260cb46328c6b115606040bf8011001e03dc0ca825f04f609fc13e85450dae44f4307912d02f11b5e73b8e491dce016c56445458d261a446358c650c7a482c7cb43eb84c60ecc1ac808700ca031494492bb019a) (ReplayFast.packedGroup 6 0x101619684048d570a6c7138f1d1e42037c308c43319060f0c78b435980d20a6c0d883590a8a0cb40ef84071f1e10cc076808701ca033436887c30dd61c3c12f860984f648cc3e981951cde151e07b817a8a8b101c79243598d2a1a44349828f085a0d64196853d080a3e3c13f84ff161114f6720840789fe1d32202c69307db103413f8b0686b31a4433186570d26389c7928f1d09fe103462a8cef06a60c14600432588662f8a138c29b0362021c0108ded1c0a37c403480e508660cb40ef80cd0da21f0c375870f04be09ec13f827d1bb237a404680570fa603a46ee80b301ee06540bd42638bd64a4a110c6910d262f945ef83ef17b9084e91b80a082f30bdc0bc41a589fe4b4417e8f0682f30be4740417390623ada0afc2f71e1d011e12f800f03be060477d84ff1e0d00860b9815f00424a2402391f323b6497492f87770d75011e0109289034a1a4490183ed0a79008634886930426024c0bc82130126057c01086910d26011c75682ad1e9d011e0108eab0d22084c8ae8eb507d2057c0aa865f0cae088402380090b7e492c5448a5323b609c440d4221834a02f4063835902bd084e0af86910d2608840478193005e215434886930442023c0c9801b005e057c010815504c6011c00491f323b6497435d821305c20c942f5827f1c690c963488693011e064c07991b7032a38840d280bd1cb21d1c742803b02a21b72131c15f056a274a110c1a5017a031c0af802100ca1a4c755826301221bec156827904f60dac110836e84c700840d280bd018e057c349853d04c63ab20d2c17302be069434982b106d64a240378325080a008414b8eac864b057c0d2869305620dac0378325080b023c52791b6864b057c0d2869305620dbc17a928900423adc29e91ff1cf2487421d86211d690696070815f0cc6195c34981a5052a46fa0d2c15f0d221a4c0d2808f032600bc42a832502be00840aa806500e61a4c20280470012110c21f86110c12184c3568a9104b648e2202c6910d26069404781930046057c15a86270c46036407892f6864b057c19282ad080a02240458f18880b00840aa815f034a0c9415682b5008e499403280cd0d9e1f0435e87470bd63d6a192c9d302bd06960108eb71d56069421e84331d7e3d5c75c41a580423adc045815f00ca1a4c06691b30da614f475687b3056a1c14926836e82bf0084348869302be3abc047819300624a04010815f1d123abc3488693011e064c07d8e5d02a2038493381550116069477792891e224aec2f589e3064a0fac0db8f4107db44744bf43eb80ca4702192c43b0c423cd20d2c08b0042057c7448eaf0d221a4c047819301f639740a891b7032a03849338b430d7e1f0c36481a5036e3d0442191f31c56103404f41a582be00847448eaf0d221a4c047819301f639740a880e116861af43e086e10d9e0a6404580f300ca03340a3843d0936154c7a0415f82e6057a0bcc1930062101a0b9c69122ba008463080310702468475983c11d69057e01081550e12057c94484050e12057c944853d0d221a4c047819301f6038494d817300ca05e47498e651e3200ec0a88089034a033462b91bb1efa44747c141a580ca1d7a0bcc70902be4a2429e86910d26023c0c980fb01c24a6c032808b02f2033421e843f23ad05e6010815525120ecc03286cf0f821af40d285eb02f239620d2c6cf0f821af40328e7702f300ec2a2415f82e61c2434a86910d264ad40bc808f236e064c07d81a5036a032c7538e911d26154c2a7911d23e612b40df863d1d2e10b470e8e9b0c6210340af8996834b1c2495a81790d221a4c047819301f6038450f8709256a05cc0bc86630cae0c3419281a5087a10fc21986d71f2d0696938808b0d221a4c047819301f603cc0708065019a1b3c36987c10f661af437283eb07da06947408e570a8b054403a43ed8116019406686d30f661c1436787c10e2e1b1c13d802102aa0b0c8e38605184a472c11383ef000a076c17e80a11cfa0a2470e43258d221a4c047819301f603cc01880230a8e1cfa0bcc0211d8a14f475b8eab011610fc0bc81d9836a39e20bcc0e1012200840aa80650d26033436987b30e0a39e417e8f6d044618140ec8a5682e71c24010815502f24a240708405253605cc34883ab0cae198445641738a7a1a44349808f032603ec07983ab245e00840aa8065064a022c06686d30f661b941d981730bd64b749628e7682e7019472c81731e490ece1f68ea6864b019478c8e931cca3e0c044815109463d4a0bcc3ab11e61c2495a86910cae03841d5922f0cc205e42a9854f097615841e38fa51f2e3bfc04591a882f31c2495a8325011e03843488693032603cc07d83ab245e01942a280cd0da61ecc37286ab0e124ad419285450cc6195c18680e1075648bc0bc927104f60eca2a2c6610cae0eac25f865f0b7e022c7c38e931f06496425188ea87670eac32b865f0b7e01942a291c724a2162c63e83491ed905e619280e1075648bc032883702f20ecc0448eda864b0eac32b865f0b7e48bc01086911d8a3adc755858b104a032c88e863d1d720c9431883551b9520962c5808b01c2019417b8f6c8e130084412870900de25fc15986211d6a1d56047917c8e131a4438481b5019623cc2a984ad223a3a6c1ee8e968e13209453d808f01c21a443498193004603ec56282af01e6))))) (q (q (q (ReplayFast.packedGroup 6 0xaf471e42ed9d360af61b98c1521e9098e17d8a7484bf1a5488f842c8443022c8db819f032a47cc01086911bc23a346ec8ddd0536019c0da80410442027436487c30da20c940668e05087a44747064221804209ec13f92711be10696944806b11823a4431083b282fb00c400d83a682bf057c380417381ea47c2040c06d0101057e1f7822117d501f603380691d01011e023928902e6011c94480210c9e1a44331817d1bea3cdc788807d049209141ba8ecd051a0bb413e81a509fe3d0429e89e30bd6057a0d2caed16620c74587407d82fa011c9448f111e6e198c32b830700fa278c2f581a51d9a0a340ecc27d14a906960108df501da01bc52d407d804237d407692891e2201bc159823b048200740f2859f00fa3b34146921f029e09f48da8f4082fb011c94486630cae076419681a504c609241228375051a0af40be853d060e097c1ac453d8566487a15ec693057a3b5a0bec6630c9e0bb4196817d0d263b8415ec37304fa2c120bec4ff02f906960ec832d008e198c32b869306ea0c1c0d2835904be0af474943598d263a9c1b982f917b50696159806f0cc6195c18387010482167c90f81a4857b4a641ac41a58d260694539426383b20cb402392890d221a4c1318375057a0dcc62542bd804244dc4bf4263804238043488e150bca447431e860883b3011c94492bb036247fc010864f0cc637c478c81d9049209141ba828d1d960bb41b98263009a1f4c72c82e716fe44ec90c42638d22389c35d80df24da2c3c42283f1238d076602392890cc6195c1ba83731d0a0c1c94b8a74834b0be4968417d8d221a4c6258c69063a2d9a0afc9e325123c440108df50492091431d8f451d9a0a34317827d168901fe0f28216808f1a443318657008e3abc75b815f223a01fc762863d060a0dd42a3407f8d22447475c8eab00d2022c757829b06ea01fc0ec832480ff1b4c3d9870500fd057e0238eab1d6e022c75786630cae3afc0af8ec50d3a0dd418283730a89057e75f8eab1d5e198c32b866102be0dd4182874d06e60bdc5ff85390a622fbc5f9856b0971057e75f8eaf01963aac034829b1d72069436987b30e0a0dd403fceab00d23abc3318657060a0dcc17b888b23b227bc1578eac808f008404380471bea3cdc77780690532057c4219257064a1b4c1ba87b30dca01fc0a78e8905f648f20afc15f004237d40768eef0c9e1a4433186571e8213fc35683052436453476682ed1cba0b9c93b8b5682bf3bbc14c8069010e05f41ba92570d22153c2aa884301ca10cc0108df501da0c9436786d30f821ecc3ae874902be01fc9288451037e09ec206826282fb00846fa80ed00da3bbc3498f811e8213fc1ba817d057a3c4404882af25c209e4313859d003a079c29e42bd8cc6195c18284ff087a3bbc0108df5010e1a440ef82bd0d56037c715804d22823cfc36e86371e8a1a3493b8c228dbb308465c83171b251aae27f843d053201a4043864f0d22198c06686ab24a21b4c13d827f0f6638ac38287d313de0bbc187831717650af6777829900d21a44314861f0b06472c15e927717e105f67a08f81004237d4076829900d2021c79d81a50da21b4c3e187b30dd61b9474480f905f605f40a28195029e073a36bc05322311ab64f1865f0cae18ec2db8f450c5e47a2355c0870d221a4c21e84ff238e22e46258cb704f6096c8888f10880f0abc3134263a46638aa0afc4330d2218a431a861f1e8a160c2ce85531e6a126c7294047810e008434881b10536011c203911d02be380477d8f871efa01a421c80e5019a1b4c3d986e506ea01fc0a78e930e3a48f203fc0ed00da073c918807e82bf011c3488407223a098c0af454786e61aac31885471dfd1aae3498c5119ba0d4c5fd4547a506181c2a2c2f717fd098e1ba86630cae1512110c2210696302212fc693065a098a0afc29b0362021c3498f0f1f2e01a421980e5019a1b4436987c30f661bac387870504be02440af8373109e494c111425f8042385407681b1010e3cb494881df04be09ec13f8e4924661f4c0ca85471ced184661c860f24c1182601086931be2381419685eb2509101e02386630cae0dd42038f871f061a74182871d06e62ffa203c375008e198c32b84070a8b0c142a245e5804237c4892913d1c1915161b985e52505101e2038fa884eb024434991d304e9011e349804701220abc900453d849e0202202c04d07db175404040478cc6195c34980471e320cb418283750e3a0d661b98bda84e303b48f641a581ca10dc06640478d2209c488e835907da10143a6832d01e21a4488e829b036213fc02387c30e760dcc348911d036206949514047810e1bac3878609008d1016348911d004244943a643ed865a0a6c0d880870d221a4c147853d04fe037c5848841161613fc1f88f07019a077c38943598d2244742a242818daa0332138c29b0362021c348869304e20a0477f8eeb0866039419683590a9e0fb4355827b06ea0dcc45391c687db3bac77f86950d260a3c21683ed1c490d662038f06850309c434883590a9e158c14084050c221aae02680ed00da48cc0df807e8c23077c19680690536021c13d825f0e221ecc17b870513dd101614d8f1d1e42039430842818d22154c24d854f0ac60a6c34a8693051e10b4355832d050238e413f8b0b16120fbc58342818866101407282811c39) (ReplayFast.packedGroup 6 0x2b163c385588a0f119c2834a91811610fc3a34a89811a47da543c51d0a2929ee02c80b494e7100c8e783812265229e07888a694b7013405a4a5781a6188a529c10105a2062a527c4770a3215242874a3981f6067c0c54a1f842a085c16982ee93df062c8d381030a1d1ec613e81dd0f611f0e02e87c28363021c03482a5036247322d6c6550d31169e2d385ad0cd5278e337869893bf149c8d1497f8a521a62494c38b071219aa47cc1a90d3123ce291842891d70bf407a86e5109a0512141c28304c92306167915a91730bec37248ad8a4a1a62453c56503a9222e19681b102f502de88980b690ab04d409e80fd22b5213e0288080908b0e0c1d3430b8d660c2a36fc37f2285044604e81110dbe1b2a421c2fb0dc22134113484186c603623d9c7b30dc920de17d86e090630b2c1974015a2960052412c37f095a450a40dc03307491f26251814c8f8b0dfc12d47c3891a0e9a3e0c49b0b06096a3ddd14704351ece38386fd06451ec614b924704c11ebe15a836c8f571b9442686e08f53477437047a781ce02023d2c37f074d0ece044827d03ba0eca3d1c15d00e91e8602882708f3f03c40e843858a4607521c1c385070619aa3cdc07510321b82212c4250d311e563a085568f070a6406f8043050a1e0a3c8c0f108b91e3602891ec86170b1c2fd82be86070c0c32e830a8f171a3419342bd83720af2065c06901950ece14b83b2864b007c1924783810a485a109c08504251e0603491ca8efb01a47b6417f853205fa25bc4b709711dde09291288ee7022c7c54771887a277a3b4c5c122b11d7e29591608ebb1a4c8b2440580da10121f6c06d07d91d6e0428a388ea70a7c91f4021804244923a8c3dd22a101d6032807482f7021c0bd422380d2088a050c0850141098604482608303021c0c0409d810a02721fbc08b07ed0ebe03583ae845301a4114422580d20892113c069044d0536033814c828f019c0a3414980ce05220a5c06702950516033814487eb022c1fa43f981160fe204fc085013d0996044826487f7022c1fd474d8f761eba3a4c7bb0ee11bce3e286f28e4f1ecc39346ff8f661bfa36fc7b30dbd1d1e3e092be8e8b1f043d047438f821d4a39bc7450e6d1be63a286f88e831e343c5473f8f1a1df239dc78d0ee51cae3c687688def1e3437b47298f521e7a38ec7a90f351c4e3d487508e231ea43c846af8f921aba387c7c90f291c363a187a68e131e0c3d247058f061caa380c7a30f011bf63d187288d531f0c35446eb8f861bf2325c7b10c951abe3d5864a802b1abc00a46a98d520052373c32d03620a841ab46e580d23da2370c0f900ce47e236ec0e7009a478236bc09122e109be048826e8dab017c89546d381de1182368c0f1225d02de04680b685e319bc17846cf80de440a11dc06f047510060498400848701bc121423f80de08fa11ec06f04790906037824084f3024413c4273812209ca366c091221d09de048827686831a4c1a044938cda124a288c6910a21144e34885128a2b1a4428a450f8d22143a041c06d010502d604680b48167023405940b9811a02e224cc66d093112563368494892319b424844978cda125a177c66f05dd0bce33782f286871a4c1a1433f8d260cfa0c6c08f0319062e047818a8323023c0c845178d22145a1dbc071076d1b2633791488d770e1c8a146ad81de486a355c0532275197e03790fa8c430084704461180423812304c0211bf917960108df88a8f00846f84545804237b229ec0211bb114ee0108df48a6f008470843b9809a039c8f643b5856a03621d9c70d04c10d660708b4286ab484c38743258066086a176c02300620ed215ec2bd1406053429d86e9034a0d7215ec5390a6e4a541ae42758ad61182131c56303a1097e2b181d284b701c41dc42218a9e154423b8514834b1e0c3a0419381c24ac20bcc1af02bf0bec425407d8e861d6a023c0210cc6195c349804702de0dd4183815500fa380479b8e93253201b41b98bdb02f24a2478c825b02be0a3c146804d01ce479a0bcc6630cae011c18383750d2601f474992991e6e0dcc5ed81b500ce0a6c0108e0102de055404786911df6098c8f991b7032638d40cf80f301be399406591f11e323b5c13a824b055e370c7c340cb93de096c8f5407d808e05bc0aa808f00421a443498193004601f46fa80ed01964a2478885eb13c6033615980d88197011c8f9807d1c5646dc0cf8e5d00823a2403380211bea1a44349808f032600bc0ca808b0cc6195c183865f1dde0bec06580cd1e2249c413c8293055e092c4f1863b0b6e3d143178611188d033614c80df13de09fc36640cb80fa011c0b78e8905f600846fa86910d26023c0c9801b23e6198c32b830702aa097c53e83ef14ed01f602391b7033e47cc0b786630cae0c1c0aa837504421c041f883ef00fa4a2495d828f0196033412286bb05f2057e3498af915ee0d2c58140cd808e0dd48f991b7033e05bc3318657060e055438083f107de01f494492bb019608843488693011e064c00d825f05f2057a065d289051e022c3498e4d1c3a3a141b9804101be09fc0d28b17160a0d54109407d808e05bc3318657060e05541ba870107e208843488693011e064c079801b236e47cc04586950cc201f40bc829b02be10b4217911d22821b5c06584b9029e06fc17681450dce1e8c36a80cd01be)) (q (ReplayFast.packedGroup 6 0x334287cc689061143d62e98ad8813b00e404e50e583b60a941114a5b81ce296a84ac1e7042d417628c904f88e21442820c66b0706409e2ba8034a04719cc880869ea00b0d141b74ff78b3a451236bc1ed0dad027606e809d00e93fd607680829f8b14342a74fc18076038403a4fbf83ca090a7dcc05901653ea67e281572081132626484cf09aa3492473c05323d9235647388d5099a234a473c4d9098e239a769c58b1da53e9629384969f43194c32684be9f3b068405a4f9788ce12127c9c7030449376617a8dd88ff320ac3fc810f10393e3e03884bd18ae153a7c5ceaf03153e1e7c383d307b2437a7c3d0cd07be43422dec1b50b790e16068852b07093e161ec8f4a9f07147421646a98112077c3544f818a5230227bec4fb09f23de6293846f092d3dd6038806f0d0a16ea35ac023002e04ec277813281430a1405044518d6a114235cc6b90d1d3dc6334865d097d3db607082990e8e37c435e800300e93da61e483d51fc93d967b290cf07c243427b2c3d707b2438a7b1c3c1079a0f2c86c4f5f9ece0f4c7a54f5b87960f1c1e690ea9eaf077c3c04f53853e47ea722c6891c893d3e37587189e9b0a149284f499fea0ef47f6401180220eba7a2c027002e3d0633683a6881f3fdc2078fb883c7078c1ee83df21c5078e86e83e121bd07860f181e10d5d3cfe332865909753cee33791128b7b0a947ba45b98b7a19642dc4f378a4e302279ac6730d3d3cc605884308e3f0df4718871f07e93cb61be83f49c5706bc7154f2985ce1602792c46523293c8628e89e29e3b01c478e83c707a6413a78ec07100da3f041dd8fbe9e33149c4f14f17804e005c1d34f1380e201b478990e507be3fca789c3c7078a4012788c07100da3fcc0ab907a9e1f05b409091309dff01c42a88eff0a9d3c1e038846f09753c0e038806d1ffe3f3c24f8ff29dff11dc25d4efb845221340a64ee78d220344773448b89161a62759c07100de41ec17d90ae8f2b1a8c3ca87d08faf3acc3eb4ef785ae0c32779c51b0d313bbe29581349dd701bc8cf4ee7a2fe1172770c2990f01057e0ab815e9db7199433481f69daf076c769c2a704493b3606986269d9707bc11d475987ee185c38487589d930dcc16340b7816e02ca27fc4ff030103e60d780f902993b1603381b725153b0e07481a101653afe23c838f0cd53af614f82289d7306d40a642bb811617ac0ef8781044a1d4c38582bb0e1a185a75bc31b14dd33ee2f985f119f53ad66f280d89a0334042fe8db0924f3ad475b8927021a284275bc109021e268275ac96113ee042c5ca47d78fae1fac08787de9d673acc3fd810d10053ace085810910d53abe34986989d5b19d43474eab8d1219aa753c6891d4711dc2878c65097d3a7e339868e9d371a2425a45018a62140274bc0b1051d3a4e2778c569d2305941794e8d9102043c4094e89a0ba0bec84a4e858a3a2012740ce81204e102c8114e81881a103c83947ed8a461fb273ed0ff0d412016049808d005a00644024e798c961cac24243ef87de43e2737c52b085921b630186a0900b0e9c21747fd8a4213a460447ed81260234229842c8fc3024c047851b1cdd1f663ec87fd0fc2043c3f647fd8216042443647d98fb21ff408688049cef190c2434e6f88e21452734c03900e924662ca866a920f0234048828e90a70234048828f10a621642ff890690a717c42fa88529217242c2fb85f11231242e48385ef1215399610582909cc711842164e5d80520064337866d0275396629885029caf024c04784770a29394e35c84869c9b1d343e64e49855607b411e4aa795660e5c5534e4588de124489084ba83e707cc0fa866a9c8343e4266852f158b1a6c5624e3d81120a5c9454e3983ca091c11e43fb88760df41d7871f07f538d62b185509c6310fc1be858b075d38ae07c8df09c4f10048e7851d18fd389609282f29c430cec0c54e1d806237a487e81349c2b03b402891e08f8f1f1c3da4bdd88ee2f72708cdf501b2023c1a24e0d8ade15c46174e09a03605648034e0580e212f2700c0f101d240626fec05b027137e62d88242813b49ec04e46198bd618626fac091055a03626f8c0671ea537b602f80349bd315cc343866a9bcb02ac1474355852e0afc1aa8de484c30a5c0ee827d04c1378631882c69bbb12b41db4dd986760ab41b34dc386be0b5c19f4d938b9a29a26c8c4650986121a668c46519a1362e23284c30a6646442434d898986361e299916f19df156466ec7410fa13346261916f090e1d943e64cbd82420bba65cc12905dd322e2908698990714842484c7f88ee144209ec0fb031504de09e801b026d31f6379878698e31a44635c51f0d3131a6156836c98cf11c42484c65870e45121d4c05d07490e861d0801f07510e8e20e83810745318e298855898af146c238849298ab0b441a245098a721422628c471092d312e1a58332988f1a4434c4b0b81622c2a61ec2d105dd30e6301869e984b1a2425f4c21859e300260ec46f09293026237849298031a241834be58a5a1442398c7650e612f8e28f8bdc97bf1a2427584b897bb061c28845058a6214125edc46716cf463c3bc4b43855a0daa598c20b11812c3e26c848507262c2e21884470ab92c26238850e960f070c06c4afb825e0bc2578c12309252bb639686f095d30b4419f4acd85960cd2564c1e704e5) (q (ReplayFast.packedGroup 6 0x14062338500a2ef119c28084d922ee3a7a252c485094a0eec2ab522f806a0b7c3a8c47b0cd5078e0f18750a2f3119c8bc8506a45743fc8b7522797622ee45e98bd508ce13642809179a2f21212911c60f2359486602f83a691fb48646d440bb84d601148e7801f004e024c05d88fd0431487e278816c91fb23f422b863d0c82175420352198a62363a05dc045239e009c134809301760a4a90bd1770a01484e18e8ae2a41b0c7465052018be2327a8ffc5f1197d47a61cc8f54a36b114c539438f8be22eda133c2690d26024c8e78027071a0e3c1c082671e5e1a5c20c863d0c820dd419b866b0b36101a797d2f30861099e04980bb81560362022c09307fa147402280b11e5e47fc05d8267030a46d49004b07855a2c1a8dad1b5012602c414981e723d20834570cae10bee2b52905cc850bee31d2901c4d90911099e0d6851108fe099a900cf2f1ec502ee8ff80b101760dd28e6c02501ae09e2133d20104ce47348f45201a54e09e28fdc31d23c30c3c451512ba25621928e6c05b05253cbe05883fd012647fc8e681851e5e4a9c8f48293041a2ad42f88ab2a39b14748fd4f2f81260ff48ff80b10a3a1a4412c816f030a4a9c13c91e9055a0a4c106805f1e62114c1ba86991e5e47849004f2fa39a44bc5ea8b6b1e5e2f028f0c5f124162b3439a874124064782905cc4d063a31e28e6ca8b23ce2b348e6920389ae2c2a900c5f114d147fe28e818723f74454288474d8e9a17b269cc6051a7144e689c8d2ea3f30eb42c645ed8ae2183c2f648d78be2235a8fbc5330ab147d61a58c788bc7178c34f51f39d3e1a3c33b8baaa3970e648b44045808a472a8f8c72b0f7e3a7a8f7d1430b7d47ae223863ca3d309e406b8034988f147462351cb8a3a14448dbc653188d46d619e831d22a317c48e551478be217bc6ae5139863a327a7a2cccb061e30ca73ac31d228d39b618e8ca8921324246664e5b863a32b2710c30906d91ad618b8b5a808b1ad4022491b863a36f2484c31d1b81203e18e891a8d6b47ac35a91b723521a4428e91bb23de024c8da8e2122721a6432a864d061a203a461ca41021e3502407c80f0be2395446b88c3021e458246bc5ef1b7d203e8e4879d101e230c0879150918739b472d869d1ce9203e6428c3f1a760d4c0878e5a8f3b36ec2fb8dd08d6b0ff404986b5121209ac0c4851d1e891ad6348851d0d3209ac0c491eb07fa024c229856d0d6a034405591e900691ad6260816f012623f403680710d6a235c40788c3021e39841e08dda8e9b1d343ce51eba3d63d8c8f7c453031600bc13c82af0c7947ae28e83fd012606241358e851e8b23f401a845501563d128f4c4571e89479e6d491e5863a33028f0cd9f23b30c7465f51d79b3617dc6d351d58626309a8e9c589204547363968784a39717bc6de433d8be20cf28e4ca2f0bee28ea8e1c31f1269230e08784890dea0662407c8090be2203a45dc8bb0be2230a8c7cc9f0be23282022c045231d46fe1898bf4a31f46d48c74f2f86960e6479751bb83da0aac13c51b99caa17dc51751b78036062a8dac0d304f200bc0c551a981f604ea8d0c31716bd2d865be8b61062e2f5a19ec5ef199101168d0851d07fa1a44049827b03120cf419d826b0d32011447e803501e23d16218805f052539562f78e298be228c2022c64d0812005c037813b061a3d1420b8e85235201c4037806d00c638a4022810f10220c4c3ff40459cda396c72f8e551cc2376c0dc8045054a110406e82129c5301bc7148e171c36388c08782fd0ffd3d167a28430a367043c8d4c8df0626223a8d0c0ab231d467e2f785f11b39463e049918ea323347c2f88d20a31f07547108374a2e32edc2f88bb891fb09a406c48fb91f617c447e5165804a0362710c2ad1c42008c06c51618bde17c469651599a7645462fb8d2a91bb2e542f88b9691af23742f888d692b325a44ac831712ad452618e890ca28f0c4c5fc513d863a331a48bcdcf0bee36e2484c9170bde17c44844917920a17dc48b5139855e188a625cb6b18962f5289bcbc50be22f4a897cb7b0be22dda896c86510fe44ae18b885e96cb0c5c5b2512986ea07527b1cf631ecb2f042f78bc29ec717dc2f88bd09d0b21cc2f8887a8eb310fc3ac40b78d2602da3f0c7e11d093b2614d8ec89bc303946f04e4589d63912475c1b511d5064e14c819282ff03840bf4769888e1da23d1c03b0f45028602180a08d5301a435444ff9ec63d920d9c1b309fd3ade1908eb68a1311b4284477388761dca3b8c06b0ee13fd60b58ff49f1f1ff47c74f318a563cc26fcc52310092f761598df8880b147c5ee40e781ce10123adc0dd0eb51e9e06b80270d22473c03789d3008d013602687a68d9b0aac366512580be0e9288fc5d5228944460c385110cd20d1275ec2af01b108fe0f2823e91a30bec4684d078606228a05ec2fb02ae03d401d8d07028a031c05e82270d6e01d2683c03b0dd2452c8e886c3044e02fc3d14cfb8cd20c22488c2d1068123460ed82229103077c75e4813902622042fc85f719f122064098db70bfa341a409c5ef19f50e6e440891110262344087839b1cbd443e2908492a2071a0433b867d1b993eee0b08fbaa20327344cb839b13493e1e2e790f49eb7173c2e485d31b651da61e38f8683c7078c3b4475183c63ff43a8900083c73d6c0f150fb821e) (ReplayFast.packedGroup 6 0x388265fcc6f1d6932262f88b9498df0ad431e4c5ba2620114049841b1d6a2dd606981d48837147434980930d32379432a828d051e0cfc20d80af06c218f432080d90c4e00942ea821896d3172c5694b0b8d0a16fa512c5270cda3aba4edc09321fa12442498381023a00d246ecbf11e89235e9098cd6901f15648b5868e8f3b316c66b477b8a66351a3bac31318611cde27084d11aa114168d08b7a866b44b48fd8333918e0c4c44340bb9d0a22ec40785f122910116022915d066614ac05880bb066a1cdc8c181ad0eea06fc0b384bd0a0a45841f48d211a3a345c7208d3c8a0b4574058852b0e6e460c0d6877502ce12f40df81bd1ec61414058852b0e6e460c0d6810711ae17bc2f8833d233e451c63b834b19a11dd66fe82928e6f00c48e745058162245c2828c6f07d2322491f4505838a02c41f485050ef61dd40588737063e06f44ed477b9ba21cdc6d347758bee366a394c031003e04e219ac04501760ccc3ba83350a1323745128b0f1a790cd60228333016202ec8da87750e520cd43bd80b107d22da45ba85088ef70fa405891b50e5228dc2f88d9f161637021c7c60f1af90cd605891b50e520fa43bd8335246e1cdc1c7477b816246d439485f117891ca6394877501620fa43ce877b19130c7466c873719811dee977877a8f3b1dd466b8d8f04b20fa43ce8dd298db007c10c479d990e36a41a5850122f620c2394c0b107d246d43944775816214ac14991cf006206f46fe8507a30606b205dc333008a02ec283462b863a0c7c4c245ed863a0c4c5f645078bda1e7431587750a0d2fc618e91be940b0c4c5f845ed8f3a18ac134916125de281405883e90bda17c42f78d9d0e6e36fa3ced1510c57141c48b862b241a141c48b862b01620fa4636879d23ca31be18f81bf063a262a3cec7370f3931b648b8507247e18ae13492ef140a18ac69d8d1d1a7e490c690462b81624bbc50283e90a0a18ac62ec31f037a270a315c46709b21cdc3158dd11b7648cc2e68dc70d1e19c433c8c4315ca0b5c1af927e98b70c6c4ec4c4b88f200d23bfc2690efd2dd639b85f1063e0c7465f81bf130d2da62f88b57863a3332587c5f11a5d2c2e29885010d361e1c26b855891e317c46e045098be223c42844a378be2360a512c31d231d284e22a80d894230c5c5bc4a058126073406c49e996de0c5c5a946b58d6a2dda4deca2516e920e618b8b568eff024c8e7802707024bcc7984735837604e2394cbb10e522e5a315c52b0f6e1efc3b18741161d141e13480b111ba3a1419a85070be23d8c5e38bc50ce61cd4315474d8642258239bc4670a5614043bc869b0eca1e1c587473587d2180c8da8bb70a0214c439f87d10d3d141e74282691782141c3158f628e670c844b2472997a62f542958bb9244e136428083930d361e1c585462b816214ac049863d082e3cba283c0b107d2188c8da8399244d0cd691c8bb086670114315825907d20ccc19a85070e5217b225ac68509691ca62f885ef1a5a28c44de8c768bdb17c42f78d808a0f01143158333066a17b48e4833504b20fa49058175159a1cd439f850722b117b6022862b06660cd4282d23d1b190cd619a91bb22ba09641f485050be21cdc3a68c5b1a6228440ba8acd0e661ca42f68d290b721754559474d8a0a0fa412c85f10e6e0cd48dd915d08ce1dfc51a8a0505961d3451685b90baa27a23a6c5710cf61d323bfc3e904b217c408789bd066a0fa463d8c7916ce49e46364737a39a360c284c31d063e32d439b89ba8a0b09641f4877f146e317469f8a1302ea2b3439a86f70e7e14242828d171a42148c229856d09da20e40cc4a378efe0cd48dd915d04b20fa45b48a2f147a28fc62585c10b8616e451b4c4b8c7a114c8bb8a2896d30fa408789bd191231d431e8453082e473c6378031003e14c41cc813b20a526f60ba850722f62b323bfd1cd1b1e1dee18e831f196e26f439bc375038e37d219ac2af24890cce3158045237609641f488dd189617c45b48baf13ee2f1c0ba85070ef61dfc39487370bda0ccc19a91bd177e0d1c1648b5b0d0e0c12625cb6b176227e492381750efe1cdc625833324d644ba923cb6b176227e40ba8506a48b09e401991cea48719cc29881f0a47f0c7465b52338b8e3ab290bc5c11d3d475e30585c7235946e61878c449c5303c42304a25862e2d62315c0bb04d201148ae83e90c4618aa3bac31d067918ae51285230d26442c34c86550c9a19447b1862b0bde45448b082591caa043c2f887751b7e360423384870ece1cac39487bf0bda3a7c6d885c10b691dd626084c7096a451a315d159221638a448b91b92216043c91e879d0ce6119c2fb91d7090e1d8439590ff0eea1efc2838e9f02de18ac1a083470d41475e26084c7096a356a714cd8d2466373c2338e29090e1d843ba850702de0c74189834119aa0d7c61f4e298982131c25a8d6a944b3d8c5129161233e17bc714810f22a217c426c8dbf247e3602512d15923ae490c9228a25147e28f490b8a2ea48b043c2fb89171afe2d9c6dd52439ba236349198dcf16cf140423384d916cd485e33984d90b9a485a920c31d199148fe5ed8500a47b17dc6bf523b8cf6182c34f52398be22eba91bc5f1178d34ce69d860b1a6548ce51d810f1a7548c6303860f1a6924be087810d125d2f2e303860f1795485e3478467242d)))) (q (q (ReplayFast.packedGroup 6 0x4b56299923a835b01640d64c69868a31a41a051698cee1ae48b452d3872a45a2658c30f196139662338e58a5a3137495f52cf94ba0c5c52f4d2789c2349a615c4d7185529e61898a78a59b138464e4b9397262eec26b8b9a9727138426d8b92981b136c60652cb950a0c3c5514a75863a0c4c53a4937863a24da95fc9c509ae269a4acc97912b1398e0468093019e398a95ed2bf09ae138495e52c9804a07dc13680d8a58f0c4c3f144c9a57e135c27089a70992346295fd2c709b64afa963cd1109a23492962d1430b714b0e036816ca583023c0158b80a57f13146aa52bd8996346295dc35f06054ae6036806f04a94ade4b48b63062a2dfa934c49124d2125a5dac12f05dd2e765ce8bb50a5e2eaa5cec5330a622e726c9cd9314d94ad6303902286870d041a1809125514ace047809106854ac606781d6a55b060c5c052ab89ce13444d652a985ba0b7c01a52a5811e02340d64979a54a0dc4644830f063625e2952cc8917fa0c444c752a3a39e10ba94fc31311494a76451929b86221fd294cc313063e25da94bc3810801266e18f899aa52b4a242fa85ef169549fe343927e9def0d7c77b52938a723cd25f9d17706260c745f95291a28616ea92bc2d724ad48fe1af8dc30d1248fa944cdcf0bf62d1a5a2c5d30ba236da59dcb450bf617dc59d52858ce619e46214b459b6e17fc5a25283833e063293ec31f13151dee298877aa27319b489c5269824613e292bd23f067d472634385750cd545de8e48cc2997714e42988d549847308c65d51398a523aba3a6c74d16ed258e190896298b70b5c62d80fb06892e061a28341055a09ca5b2cb6517012c965929139008945b618f8974a27328942014d1d862629fa644c31d06260c7c4b649f3863a27ca5a7c3db07aa0f248664b358a72353a592c0450cda146c75743a98a3611c41d44b01861e2c024f9c31f130d1dfe342866a8753124462b838107511cfe18c8b4e84cf146c238805f00b6125a022c04504ce34ac93e85ff1649099e4f9804524d21cfc5878d1d04ce01143bf91cf006600c459a8361055e0cfc1a1865505ca063259ac2731b862cd23bfcd1d25de024c31e8457083f03641b0837484cf1dfc133841e966b0c4c2f88c0e93e717c44f94a2fa2da3a7a4f9c04522721cfe0228c888c730c644b04557862630d205bc9f30bfe28ba022c0451a3a49f493b80b68a0306fc3998b7a808b011468e927d07d22d2494192570a02366c2ff8b348a0319cc280853109b245dc39f869b0b821f443c3869f0c72155a941cb2f0bfe35fa89ed13d17812c1e26b8399090927c62f889f085cb1a4c88940459a3a0b9493b8045016d106e2f88b3e816f4bbc04991cf14e6007c07480b71d8602cc32a8345160e0d02022c2e51a3a100c229804508363cc4058838124320a425b3c60f0cf61a7a172cd1d24fa49b4909924f07d217c494182e50bc717d459942e588ce19cc280853116ce1cfc17287d10bc6192a941c5f516594a061af8cf9846633e2588c5f1162149f668e927d08051dfe3bf8e96a4fb106c0228e96a4ef114c2015275863a17fc5894b499b7617fc5a452718bfe2bca937c5fd1781309e26c8c26a4db17c42fa8b40a4d703a40594c5b85ae316a934cd1d0805499e18e8a9ca4cb193432885b4a487148c92144b5898212d2931c7bd0e3a1632930c5710c1e47e2924d2490bea17fc695524996461cee2f88b24894b1d0439d872b0cfa119429984a4a47b0b5c906c68706113a6e23b8e9a93e317d44f8473581521cd40d64d1da41a34749239249247a495e6dc85ff168d48f692b923d244f17fc913523da4ae147418e85ff247a2c4a92fc6890971495e92b9259862630ba92bc51d063a48f4663525387321222924cd1d2492493e2f8924d8bea2cfa924cd1d248e49242f885f524970c4c57e52498be2347490692470a3a48f418e8b118bea2c42923d21315e649162ff8bc0a487114c2b6523f8dae3bda91ecdc306be3abc36b864d1ded484e2f892128c73111c3018638a4730c5c5bb52378c0618f2919c31d1411489e1898afea42717d4577486d8b8221b431c520d9a3a2c7658d8b1ca4170b5c1af834099f31a1c77b4b1d99f217fc2fe8b1c99f32cec3008cf8a3f72c6c5a386011a112c6e2f985f10bea2c6a8f2c0570169473618e8b8299a317b45cd89e999a232922f6c5ed13d147261878c2aa37f170c75651b5863a2b428cfc095051d463e8888db8a28f451c663517b8be617c467e4f2f81d602d275ac5f11e5d39d633b8cb28a0b39d42824c07861e301a6a3c31d153d34768bd8d1d1d6a351c2f885fd1a1245ac1898c04a2f73ad46a3917b22d630bc1898db8a2f73ad46a38d1d0be633f48b58313180545ae1af8374a2c32e1c2f98bc0a2b30c7464a5149863a3312896c31d19253ad66a38d1d1d6a17c489691478bfa3252896c5f1063a44462fe8d089d6b351c68e8eb5198e414e18e8db89d6b3ad4797c5f319253ad618e85f319f93a162e88bc09c431a4c16b8de89a8f34746a34dfd8be22dea6a3cd471b8f2f042fe8b889aa30e1c2004d478be617c45c34d3b8ca63aba68ec51d008a444420d4cd1861e304a611c30f184532fe339867b1b65106e022841b083f1a4c147841f0d32473c32a803118b706341a2441b8126011428e841b18b6114c75786550c9a0cfc65f806f01ae) (q (ReplayFast.packedGroup 6 0x88428946fb8df6497413f8546a677079c13b4fa99f5205740a98fcc94e30e0401a4949929229c299cc0f5028d4cde15a836e92930c7c4a45335855a09e2630cc61008d0ffe1c683fea667125c998c66905dd30362708c0ca47f440c91f532fa1f23004996c2b10479297e49b8a5ea6570ad431350bb894638aa646cc8d06923122755c2cf1d5505fe7ff90bb02fe42ca994c6211e754c9e1908948a64b055c0bc5323877e3fc2990c47b0209047608e818302094c7e22e8640a63b2adc26b8ad098a71a1c984866a97cf2f9c629531b86fe4c52955c4e125554c663448750a62f046c01a531585a60b5401a530985b24c22989c06f01ae4b5a988cecd0c792cde59b84d7164d4c3e34492e0a61b0b2c73c530b88ee4b62978d2f123294c2616d8034a60f189c31f51a5a34a011a982d0bd21960cb484942bb854e0aea7b6c0691ed94c0e18e8a6298a7314c1a98bfca5a3112c2ae4d4b8a66352a95fd2d1257e138c69251b5a36a299a480c90111ee14bc477530191c6130c47752ff88da14e48ca4d278a5243f401a811d0925330e5c9831d198526b64d684db1a4d497e92f84bd08f24512737c0b11cdd4b3609082f29d6f19a41824d45984a13c2615cb9319860c741878c139856304a661c9b9194a135c66149b989b64b324d6cd4509ae36ba4c0c349130126ae4d589b90a7226b24dfc9bf0a5e26da551caa31d6e251a97eceb712654bee5518a85062a251a5f3c34d06962f9a07ec0fd01fe19aa974c1bb01b14b6e295842ea5b3147c2874937863e24da8dad1b5153534366d68d431a1a4b3e22592cea5af0dac18152cb88fe14426b4c6751ad129d653a92caa59f0e5426b90d2a5974b2c5374a7594ea4b3a839d29f11052ffe1b080d893632ffc8ad49a39362268a837d07309ba41ba960ca73227d253626d84e71299267626d84e713392fc60148bf0a56f17c4956c4db09a2345a93ac4d1193526c626e84c5136149c634285b69347345c26989a2a0e7346426989a6a0df13144da4fcba0e63f2c1e3906e9ceb0c444a34c899d3e1a3c18e8e7492b319cc33b8d728e7f32244ac83210e7d492e0c38514a47f19ec6b348d791ae2f4a913c1fd14b1484e2f085b4a3f31164708516d84aa1e3412751658b8a3722436c6730f6e1f2c436868ea27b1a4c4f14dc3a5f2456a695c5251d5d2fc600c813925492ed630291f896972d2c0fe8bd696372c6c43f41c3a58200940c38b810386459258dd1e1118d1cee2ff885a83eb270426a8d4e804b1cec2f191390e7607d46dc8d2b1b762ed458d8c2f0d1200946bf876517820c7492b835f198d009616b92db00492c6e39d81f51b7236ec6958dc30e7607d46dc92db16352ed639d81f51b7236ec6958bb51afe1d945e0831f063a2fc44e54bb5976a0b5c0fa873b1b72061c96c920b22792ed639d81f51b7236ec6958c2f176a370e6bf876516352fc60de8cc6976b07d439d8c2f1b724ba433492d916370c4c5e041f583ea195458d41f5a27207d239ac4cd24e107d65da8735247e489c39d81f5242518e631c916d16b518e6189863883eb2ed40fa8bf08e6b2ed46e1873b244e1cd4909c5f52496484a926c313175d1cd639a8bf18e76489c65e927517e2493418c876513412fc618c89d0976b489c39d8bf1176a489c39d8b110bea0c844a7831d232e484a938c4e5135d2ed6913873b0d6a2ed439d92270d6a1cec91392d924e20c5c93acc0f18361d9461a5271993e33343b28cb497e30b5c16886b597e21ad2926cc1b063226ea913d24d0e771cec16b92c90be2489c39d85f105a249c2813c313063e25ba62ec6850cd6270e2b990268e77270c39d92c90be231744e1873b0be2479a4e1d2c90e7617c45dc92751b8632f46148319138549d639d85f117724b24660832125ad454e2688b9e9a770e7424b4b4980be0e94597c033042d129e8a984a68c931924281473b8e764b242f892750bfe0c7c0de89508e771cec2f892708e6b147c69d92e8804b4ab40c384770a3e0d045c0851506ca0074012803308021cd4708497992f24ada0fad2c1030e1d745c083450dae07d239dcbb525922d24597873aa5f3081c1078034965f4b643b28b2e95332a6418b8a7c97ff1d740cf82ee969317c45a44b6596ca0c4c18e8bfea5932d1c59f52bb8c0616e20fac187068a07d40e092c8a3b32f6466f830f1891301e6038c98a37311e46f44dc39b861b5c95d5177a3b22eda5cac31d17292cfe59f85f51b712c568bb8bba940b19e442f4839940a0c7441c4a05940a2dca580cb1516022bd2611d1b917ad301e6038b8c9767308c5d946c78e861b1a97bc0e50c620a7492852f58be230a2597c5ff0be22cba5a3c5ff0be22d1a589c5ff16222c4a979c3a708511cee2ff873aa5e31db43da45e38bc6366a358c67d08da14e435886a2a55b00bc9564b1b85ca2c6a977caef0bea2f02976c51f1d5d4bae2968b3d99de1a8a59dcb3b0bde17d42f88b3c9a9314c42998d48935714c429989aaa5d315445f152e785ca2c7296cc18725b14b961c183a4a5c724a412d52e18a9e12e296fc2b31d954b6e0c392daa5af32f44e14e7d9cfa1d823bcc4790cd51d96298846705a213643b287790f9a39648cc816f068e24423b2c76525ad4b768c58d08a5af4b5c24352db85a24b663ae86c8a5af041c177518b872a112c26b918b1f2d) (ReplayFast.packedGroup 6 0xccc47d849b15990cce19787e710ca1a2c47d8333116e14cc46443338d120cca3f3c31d0d1623ec197912b0d123ef4437468b865e01bc3f3831d062e217c343830310ee1a2c44147e780de219418988870d0e0c0c45f88c90d170d1c2e587c6895f0c7c3f7432fa4061f9c257904b1f9e0cbc7ec891506261a2a48ac8f7253e11b4343891525e24672345c55111f63c4c727868a9e2719c485083470f8e170478987949fb301bc03688ef062620b47ec8890a40723ec270832e95e314a4578505fa536417a3f3d2031f9e0cbc3f392c7063e1fda963d29b253d1f9e2578fcf065e1f9c34583131c9f2084037806d04aa175444a85f711411f9e901816f20963f3c197867100de4a6c181834706be1a8c18f87cb1c9e1f9a94dc02321420d7c0de818aa40712bc2a8865b004e144428b851d0801474e2e0880ea14301bc1814ea982ea3aa27c5d19d1f15412e257904b095e24042968fcf065e196c47d806f099a14cc189831f114a3acc3438303122a0d1c1af88b1211a0b2c85084f0a2eb23ec27a88e31b22043c0de8814a14314b428d851102de46748ba8330a11b01b401180172119412e480852d1f9e0cbc32d88fb00de01b401180170626224418f83031d660d7c825908d82da06f451c813b20c3146c288504b8c9a196c038904b1a89417e1898890a097146c4904fcf865e23ec257886f099a154444185331f9e01bc03890af00da41ec17d885f103a3f66181834726be1f1a7e7c8fb095e21bc44185330aa20cbc266806f00da3f3c7ec83cd0f8e411e1a386a10606217a822c1570fbd3f3e338806d207e21dc343885f094e12847e783cd10be1a843e3503f8b16474a253c6a123320bec253432f865e21fa7dec53311053c4617c90a0865f23ec1978923095e2b342a888ed11fe01c40378f1119df42cc84090e119de19c4351869f05fa162c451868712253c4619784af09e1240647d89010a6614c44724eb38fee14cc3f7432f895e0cba566c9230a6623b2370c5331e2214cc1b8807100de3acc83d90af11460c0c193834706be1c948b788af23ba478c3e586e10dca1cbc56649218f4e1a62197c64d11f61e9c2a8897f065d1eae448853311490cbe038806f0046248c47685331242228c343830312260d1c1af83ad22de22bc0c5907b1e2242bc84687cb05961eac397832e924323b426589230a6619c417a868b10761a843ca844f1e26175449046a180de0be417b9060895f19343d38689095e1a8443f88a306221fd42758e051de6153a350c4af0d0a1a2435088fb06260c7c44d8fbd0fc51a8647d88770d423ef62758e050a5a3b9e270879923391a8642f83190fbd12be47d806d0046005c25786a110fe21ac26c8ee70fbe04e47d44ee780da1f46011801726d11a8625786a10fa23b9a7c5c31311353b9e344806d0046005c9b492c690d304ec0b647d1863e1a86257868911461a84961929a8d43008c00b813b037a04e2257c6850d1219c432688fb098212bc434892310fe228c48988df06221fd435087d102ce0c443fa88fb00de01b40de8811021e412c7de8531078e23d477390468fa3237c451887f1246035c038806f0046005c82f8eb305f214c485088f506de1014408813b021e4112350c87f11460c443fa88df1246035c0388023002e0bec17b86a120f6419c298836f11ea1014408813b021e40fa350c8df10fe248c2c586a10f961f443b18741037a157440883bb18ff043c2444869895e1a14344864d2406217c47d887711061304011919d0f7e1d049b5855925a214c443488710a3a3e2c63f536b863206f43ef520391f61304342868906260c7c44d87e3233a1edc3df87630e8206f44478023002e04ec3ff810f240615741c98f1ca6d305b40de813aa6cf1a24775536580e2199c79f816705dd4d8e03793618cce1964184535f8b8209529aec1a913c54d6e2328e539ca61a3a9acc0b505254d5e3438eea91ff126c46a88df098623fa96dd1930431378614e8de083270bec0c952cb81624b6a925c51f2495028606f80a08df7146437d52098a3e4b2a633c51b18cd38760198e1c857b019c15e425d80ce4822065c25d01954d5617b90e4a6a70a6c94586b31d9148162c58e31240a089a9a8c7070d8601d400282249c57021c715534f8416095a9a6c20b22b54d2e6028bf98bfa30ba4bbcbf9064225da9a4c4ef221d4d1e10586c88deb119c08584870dea466a956d2ad0a924d1626d84e11a411f1e3e38e9e927724ec18f8a60a31b14c48c65343811a024c2175341811e024c28a532389fe3fac9919000a633451425d52b1a6124c620c1c65b0cba041208ad2a9006a04540c19320937b1a1c1199290866b4c4c19a497997e626f239fc73f12f148fe339923e8b5f16bc3354c1382d209524b5c34b12d50476954811c981b30346094d7b83824c7a6a5c529254a048c958411da1fa047401a4cdfa37616dc30e8278997732ec6a58d7a991b323466f52fd81a211726b4c47907212a8e16b90f88ef31a243bc4a5fa20635a249bcaa314be24dc97e533f83ca43e293ac2cf1bd1436e26d92748df7152463f453d8df614f2861c6450d451d463428750a12f023c0488344a05f436c8614a71812629c2815d02b04fa0a14817502ba05609fc84b4af7869a0d2c57b533d86960cc286dd0d70d3a436a965c18525954b1693892c4a4bb))) (q (ReplayFast.packedGroup 6 0x19bc3468ba91a32043408789b5144219b40df92bc9437043c50d49b3935e17344d94a199432136c50c866f14de043c4f6810d128e135c0df8ad09e9f04344ee4d158c76344630e917c943b187431d4a198cda2acc2e88ab6940f19b43378a1d1746043c68a49c78cda19bc50c8b9f021e3442437c66d0cde234c403810f10dd26fe336866f19362dc40878a06935726ac4df89c6944f03945134f358bc249c24bfc66d12fd3c862df8bb505fe19aa765c4ad0d752ed61588eca9037007440d45c9a56200d2100c5c917690776070829703ba00f413e82bf1e9e0802566cacd17d5063e1b1880d1016063a789c46f1e231a2425d4ef38cda1a447794f038a623cd277bcc610702011a5efc46f17bd3ade3fe852109d201742484eb3a2ce11948b94e4f81f603fc2884e4d8a52125a479c45311e5390632d8eb69b0f0ac411d4d07855e09e2677c233049d2b4e5698c3a98fb2b6456ed22714dd2b4e56e8ad70b8e2b4a56ec5c30b9a2b7261dcad90b9e2b9a5f5c03d00e92d4615a8622963700b41d24af18a42468a566d2a1057d28a61668330944f0a748e28de08d530a7c3544915a0160ecc8074901852e0b1a47fc2fb1e2107b60f682ab047523de6cc8d2909b236ca477c21500fe1e06167805b05dd004e00987808d531aa47c948e58772093246ac8d517d60c745a848d5862e0c4c5b648c982520bca463c2b31f7d22fe459930921f122de98a8035022e0bba459c573076216ea458c465098e47c424348a9859e4cfc9974887825e464a43bce4d0d4521c6334865d09712196337927490c70d8c1ba483784660c0a3f8c7bd237d1fa651385f114511f9e02c82928f9f1c743e747c98566093a3d5c65f049d1b863488f208db7017c53846a1a2f6463a34fcc3b19a60c3c5e6468b8b4a4482257c06d01b1129e04882ab01b112860db87c8890303bc2b0845c86670c24451432f8a36413a0f0c6811cf106c606b806f065d044e0f081b1022613042a8803b11f6035c0378481063a0c4c199867711f613043d3806f00da128418183090caa129c41e82550b821a3c3db87bf0ec61d0434c91750ab2146c48044a7868e23ec2608d8689430c4c038806f0f5622942ac87890f0a1ee487f868f1f161a7c2e092ba890301bc03688830a6612043e385c104aa2072240c06f208d0cce443832f833e4b5a0f0c1b1022600ec43788ef09821544037806d09e213e418e8313116e20b4448830306124a6c1a3866904aa17043e39061120106c647681130982154447d806f12462b342ac878521fe45bc1a386a11a0d067e16b83088227154447d806d022605b40cf88ed0fea133c7d4419f80da05b40cf87ef09ca3ea20cfc06d02da01c403784cd1f521fdc7598f0321c242cc8409043207e02f2089c11311de23ec0cf84cd1245067e0cf811311de220c2a8803b11f601bc0d88f032166420449181e105f60c743fb88a51192048c1848ef725362054334908d116242440ba88f6836323ec0d88eb3063e248a0d8c9010a361544238851111f6034403780230246062c0ea8ef712460c4c3d5419f822623bc44181070aa200ec47d806f0046005c98088e3027604e46c887630f0e06f40cf81a9119215644808511061e19a418487aa8227154447d8023002e044c09d8139036214cc78188ff210201bc859814f05f6067c0d390912072037401c879a8363008c00b8113027204ec43788ed063a06f445b41138076044c48081b110de23b4472810700de0c74189831f116e22443f783031dee048c1a388a9100e46648cd86f30f9506c608989010aa200ec47d80d100de008c781832f036223d40f087f5024620440c681d50dc20ccc24f90b321220bec0ba88a31dee22ba199c4cb210107862678157210106c647d84cd00de42cc840832f1e06008c0d8818d212206bc0c941b1824619f447d84cd00de42cc840807121c212842538f03033e069c848903901ba06c418f87f08363133433e8e410ab210ec3c290ff03c206c4351432f9e0619f447d806f10fe21c4266846d21664204253885f065e1fec0919044865f21c40118195031a42440ba8863241644c2089c55102260cbc238851b0a2223ec1998481033e2042240c8fb0046005c0ca8133099601bc859908101a20bec451929b03a90cce33e84710a3614440b7810700e201bc26690e12166420425084a70666066463e8558866701bc859807121c240fc238851b0a22008c1998af10316202c91e87fe8667008c00b819f02650cbe238886f11da0cbc4038af1095d0cbe238886f0a3614440118017032a0cbc099411388e2154428d851111f6008c00b853310de044c0ca813311da0cbe18e905f116d044e2388533100e2bc4759831f159900ee197913111f600ec08984e509b20cbc32d8335066622cc8c387e8866b23ec27284cd0982235457887ee866723ec01d811309ca13643448317111e461c3f14113865e44c401d865b0fce130447d88ff099e2bc43fa403b90ca126c199868b10ee13c4240806f0d1601c4432849b0aa222fc857907b00da3fcc197833310ee248c32d80d103ae07540b3814f032a415c58d8335007603d4089830317c61b6c1a388f523ba20dc35848bf865e0ccc4328b1b0d0e0eb448948778936154449188fb00e201bc677486586661f9a345c3330d161f9e19788c710fe23b434491e08d17) (q (ReplayFast.packedGroup 6 0x5c6301863d02f23e2475d8f1f1e0210e40728631010e077c03492f706aa05c452141798c7a053c328864d02d612b42df85d71f223a847078f091d8203940bc40cb82a60dd41a381610caa19bc8d690730196023c04880d52009032e0b08375038e0dc42e6816b01b237d45ff82b1056a3cac7868e131d4a3e5417d80e317d2032c62145cd9f260ed47cf45c38b7e175a0a9c375068e05842e68f890b8617040a9863d0c0646b42f681bd0cda19bc5d58d1b021e288a2f6c66f17560c7c4db41538b9a193432a85e10bae17b488281610cde3a640a9881712bd17b6336866f039606f44e385ed12e2113c5d345ed8c9a195488245c38b9a058432085c31f35173633684f7039613c22e1c64d0caa19b42e6831f0fd226cc0de8971220a281c2e385c30bd917363378ba10b9a2e9a29ac535144d2e4e6f38ed91cf6038c5b1c7a301ea20640a44a979f223b8c53cce0f14c70f1c1e98cd11ee529861e38f72942f19bc2e885cb177d27fe5eb89ff142e3e441cc844f1eba2eec35584ed1c1e05744b44a178cde173c5e249ff8cde2f142e78f9a93eb03d40db814693cf042c4fa47e9942e1fa44df810f127a06f44f349bf95820c7454b497186260c746058bef021e06f44ff4817862625c23f4ca170cde043453141b183623bb417d8e86866b19bc32a8b6283630be417b8e7e82c306c40b089bf066a1fa440b49a78cda2adc3368a790cda19bc53047e9820e130472b8f8b038e3ef4336866f17261fa44d34fbd8c9a194c34b865518020d8c06c934125c13e2e0ea8f2781da05b272bc6970c9a195433792a5037a06ec53a8c01061221be15880d8902f26fc0b081b10cde285c40b81bd236a136456048178362285c4df8816866b26fc26086531f2621bc19a88ec902f271c26c88169a3314342a549bf82c207240e581b10982195433789bf16c729d47938c00937f05840df81cb036219bc40b9303137d285e3368aae934f30341898ab68d1b19bc028821903ce0854026828e82c3058434688da908317dc4e7468d836219b433784db127506c634681b11082043426d88db939e17c44ec484189b6285a346c1b10cda19bc34681610362210433684e1134d210626088db036219b44208161133d236e3368f9311a521060d8866d11b6058442089a691b706c433688db036219b48134b0f856a45f2420c7d90cda0c744c28375039a2102346c16112b9120e3368b0e8363120c0d8868d0caa19b43378b631cae01ec0e58b93257a34642eb85a5243643e460682e71d8e0bec73d4d199cae072c03c8fd91eba1b4c1e78f9099a33d74611c05f1fb12c3e5878d3c96c7120c260864d0cda194c509c1cb09764af2241ce5700f2120c7ec8a131cae01e42418fd909821934336865309764af40df881694271304326865309763462241ce5700f601b40d8868d0d2e193432a866d0cde2d8c7ae8483079e33447c883090da6117c117934314252d8e72b807b243609245b1864d0caa19b43378ecf09060c246684b6396c60b9c6114b638caa19b433790f916c6120c6684b638cda19bc77882e719a2136c5b182fb1d153d161eb83dd1ea13d0e0ed8299044934d605582929a4b16941264c238cde34645d44a2188460e8250dc66f184527a63378f451789205e3378d348bdb19bc50d8ba0836334940e58f8b098228847c9885301b234940d88817037e17b47a1866f226e19b408789e88bdb136c336866f0bd93d0e51985f114792886692866f1a322ea40df8a209a3319b486d866f063a136c5c848178c9a195494341b19a32193432a81b1102e3e2c32a909706ca0362793c64d0caa3e4c18482b11c2338441b54d198cda19bc68c84db0bd9346669284c10cde06fc68c8d3594422ea268cc64d0ca60db415a8d350c7928863368d19021e2882692c68d1f161304326866d0ca64af47c98f270baa214c25c84bb228a3194018837f01b21a5c32782211a4a06f41ba83610315349633686970c9a195433781d5034210bc22e863d05660ad41828c2a8fd319bc3368b93021e135c3f44b0f8cda2c3a515ca2b021e3492793c66d257a3e2c260814f1f7a3f3c31d82af05660ad47508f271e1223ac7a14fcf9f2603627decd1f0c813e2e03d8e578982041c0b64d158cde19b45c98b3703fa286669784d71b3d268626d8d148d1b28647c5868d1341347e34b866d003200b404680cf1cae0e9c951845c9a2b138468f49a1934213047c985c10cda23841e483db07c20f5481f8fbd257e116422983a11e9637dc8f6801f1a2a45127dec4c11f7a3f3c7f9503f8cda3d447018f672073014c3d24ff391c219bc33684c11f26193432a863b076a0c1c1ba8c2a9fb319b43d24fcf8cda01ec6fb8e0308ae0e827dec6410c9a194c69ac5650971268669a8e8d134219bc26b8fbd178a367c08781bf14653ef6746866f0b9e2f5c6d5810f037e2902746c66d1d1934d633684db0ba2174c69649a19a6a136c33684e70ba2268269ac66d13ba34d4746cd2f0b9e350269ac10d142d27764e785cf13b9285e33784dd12d1236e0b089a690f319b43378b9b134e042450b47d9820e1a5c336866f254a1f62406c1070d2e4a94336866f11b6203408788788b8f19b469a85c70b9a34a269ac66d1a5a170c69a48e1820e1a5c336866f254a3a344704f938c9a194c03884ba979b043c5e64f8b8cda) (ReplayFast.packedGroup 6 0x5e6326865502f24ba4037833282f3195415990f9188105c60348d5f0be235b2065c0690c82032c6b885f71abd054e336866f17ae3d3c6a040cb8c8201a40b080cb05ce054c0b88f9b02d62a5a0b8c6410196054c173864d0ca63a340b8816b1f1212ec76e863500a236f47ec91e882e30b9c320817107be3b641ec83df079a3d446118f6682e33a347018de70c6a36f41cc83c51bee308c6fd415385ce054c4ee810d1d19054e7c88ee30f4229e2065c66d0cde2f144ff8b9a80d3032c03481530cde44ba0a9c0cb0cde0c5c0b8862902a602e42fb8b5a82a705c418b80cb02a6193432a866f031e4c0c0bc8b54831f0584337818f0442174c7cd8f9109da113c5ac42218c9a19540bcc1790611063e314866f1b263e6c7c8844f09da299a0bcc1610466285c0bc41718196054c0b0866f02e219045e18a6d0ba205e67cd816b152e07e412b4171862e032c337817116b617c45af417180d2054c0b883170196053c3268655061201bc117824704922a240c78de701c205e20c7c2930cde063c07a81490dc6452c92a86c31f82375c14280a10bfa2bba0c7c2930cde3a546ef8e1b01ca1e8c14286bf15de495470d85fd014105e66f38b631cf505c632686550cde29d42ee85e10612167c31e40cb831e0c7403480cb0b8219042e88cc88197063c18e831305ce054c0a780690c9a1954336817119362a545f688b519460c2460086410562091c12480cb1bce39ec06d8b6282e305c40c7831d05ce01a40b08221089226fc65786410c7a17543018cab196615bc0bc4221863a0c4c3378a7517f60e6432085d504422fda29ad10d0b0111260838069063a043c29a8171031e0b9c0a9864d0caa0c2460082b10892032a29ac697254a2002224c1bb01da282c4f28a97073217541238ecf1bce3b648908355878e3b420b8c31d0626054c034864d0caa19b40b8418f863a0c4c0a980690c9a195433685f702e332a45fa88bd193e0c24600810f056228240dd80ca8173193432a80b90611054e03481610cde05c40a9831f064237f20bcc6750c9a195474f91ad0f7a0d1c38e8305043e163a0a9c1530cde05e40b8415382a605c433789370cda0b9c18e89850732063c4c686410baa2624110c56f0b021c443f8418f8bee05c63378171130e0c744b041718cde0c7c1908b7682a719b433785c10ba2174c3208d2d139a04345e1406982c219bc03481530c721744337863902e20c6418981798be225920b8c375068e0dc43368179031e06540e284fb02e23e6c04183b90f1a092471d8edd0f063c020c7c66d0cde063c18f89e716a5063e336866f12ae25bc087892482e319b427d8f891c0e01940ae897b0fca25cc8d687c7089214d20a9c0690fb2054c1ba81610cda0bd41b1817102f2063c0e284fb1f9d063e0b0806905ea0dd40b8817906c61f64336866f0fae03620bcc375068e0dc433680db039a03b40e084fb1f12381c0ae87a30d861b1437e86b3064637848d6892f135105c6336866f02f207040b8417986ea0d8c3ec80ca82e31744493406982a60dd41b8864d0caa053c0e581c7037a01a4184836300de3ef40b581710b8219042e5822102f2285c2e3810f031d08862e086410b960bd4337802b01220064046880d051e08cc10d8d9305ce2e4a0b8c64d0caa0c240b086970c9e19b432980cb011e00b404982211a8a45142d885a506aa3eaa065c64d0caa481c1844069838e072c0a7815306ea0dc40b0864d0ca6214c0b880cb0c0618f41aa85e10bae160c2f6816b049212e425d8e991e020a7403488431f8a3aea2f6c37502a6071c42981710196180c31e816106e20d542eb814f0b060d1c14e85ed1c0603843d186c50d6618b416345ed853a058407284390c62378438d87170d82483c3a287a30c36377c4fa87c686ab3e6c7c8816b01ca383c3d192a11bc105c62e08179142e0c4c0b841798ca23dd406c86510c9a0ac415a85b682e3172c2e88c2c8173178411985d680d3071c0e5837500e212b47bf8fbd1bea214c78f83b50b9a2ffc2f5863d168a06f40e38375068e0dc434b835502e20dbc14a82b100d202e4059801b003e01640c58e27085101a6301863d02f21f1c2f6864d0ca612e40b580691d42383c78481b7032501a607284450c0618f42eb85831bc201a43598ee91cfe022476241798c0618f40bc841d0c0618f431885ed9f123e4477e816b0bae160c034441d9b7e17c46e841798c0618f47c68f231c7e18c413f8b4c82e30d5430181bd038e072c1ba83470d2e193c337852d0f8e10740b885ed0ed2086c017803302f11da61ba836f0cda0e84301863d03960dd415887e902d612b412685e11f221da470747e98cda0e84301863d1f1218c468645ed837a072c34b864f0036007c0bcc18b080208820b8c603037a072c1ba83710d2e19b4216843107020dbc1d38fc5052a0ac402f817102f240aa20ec63d22ae02cc00d805706de062c14a82b102f209342f08f9a86ab0dd41b781c7037a0a3c1468057016a09ec0e58375068e0dc434b864d0ca60a541588355083a144425f869722ba3f64214441d8d2e193432989ef234e12e420e8ea302d6160c2f680691bd63bf41e98ef080d3111403487e91bbe380c6f781b70112289a3f4c0e10f4602f435e8e8323c63d4a2f6ce0b1d3a02f478243558d2e19b429687c702e2062c7e2803125e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d5438386fd22960dcc17b90070106406c808815b036a0c9c268814a80230904008900c8a8712bc114900c896f0f2480d44af80da03b4429886e810706d414d837301063ebc070815f02ae40344a981a50d660d6c1ab82bf058e0cac13d86290d9a403c044921d0c1a408415985b10c49020e0da80ed02d612043c691ed0106407400c801f096e1cf425744b7a41e12dc24d9142896f01c40da80f902963ae4804814f02ae000c0078faf09021aac076901d0f1a020c80584b70e7a1bfc78590e5201a092480f8483040609f4253900e896f055c7d780ed029e020c8f6801f0f1a023c0da84af80e20a6c1b9835b0d3a40848a28ff701b208c412742c181223af2130c27b05810046076921b20164d54785871b0e0648b41b982a500224084130900f070f0abc04880ed095d0986076921b201609f413085ef058108a6076806d0452405400889b320410a7e42980d8845301b40768df5201e486c805829f03b6087c11482230e0648b413087070e02286c81085eb202e1aec1c3915d0c2612dc355805318ae0e9a25bc6bb22ba11dc27e849b18ca160c6a883871ef2401c42690091352407425b81b702d613ec2aa854294370ad47fb802d01b108a680682fb200d00360da806705fa00349148a031e16003c114400d8016003477d49dd8c62039414a82b1055a403480789dd20163d4c8aa82c4935b02240ef8ee0909b08a442680f88c2740842218445087e405480e9017095a406c2568d5122ba3cdc2a489ad0c264ab46d484d71a790aee21f82ba942f3b341da4a0da3ba283417a900702ae052a506c6cf0cbe40542cf8a0b879a407a503c33b237527fe0af900c93fb0a9c17d822693eb16948a242a181120a849144985870637b2473c06f1c32385c5f58075201600dc0f2803f006a0e0c80944818d56404c0b5856311ce405424083bb203112067be848091cf12b427c474b8e2a3802120c011204203b403682b30b3e0924724823d048238e47fa900f00560b64805828b203609f4803849f14960ed46004011930a401c3a5814f00224034124874b02d6406c0768801077a404a008c29d0886162c17d82270e0e1c2c8a5928f002205223a5c74b22321c5480c474b81da239c809898500a2402c3a5900d0492020a3a5c9830b161d2c8e88ed6930b401c24d80ed093e128c80d901d02d61aac2b182630a9613cc2948c508e2b26141a7c3c71f5d0b1613e82c2854717ac14b808904c209f438a922d0e1a1c6494682a3069e0b124f4c3bf2025106620c869893cf02247ab49e59bea403a4eec3c5203e0f1c7d789c781da486a4dfc417252d26de13e87529367214c1da49a98a1a45724cfd01d036e401a4c7c07110a6263c06c80ed1f5e16c480689918326401a4c7c59d203e16c48068583056a0abc30e9011201e3d4c785871b0da2406431a8ec8930b0eec1e190130d56406a4c1c58b06f2110c1d748ab915612fa48cc59b123126064c08feb078e434a4c0c3bb07823fea4bdd2bf09b6139c270899e92e7456c8c9897180b604d2492c92512e20c7c18d8c9892e32db41908b8c92df253c4b6c601132525ae2ff896a921324245e3496b8bfa2c7a4a5c5fd1295257e8fa8cca92b730d4666834918f512c62588bf506a63132258c34d06962f82255c4b1095619aa4abc95715f22c141a98b1692af2bdc5818349161924be3ec898113211f663ec897a925b2f9c64649259332256c18e8982923f499c53448e19f563dcc2c58f08916b015409d43a380b219b41d148798cda2882420c05d0275205e32686550611203640685870b123dda406cf0d0b0a3bd2400c05301011fc609d8dda8fd301647ec461987020e9a151c2a30c311f962b487908fb325ac4b64783987218ea3b8c54f0bda03623b4c10103151d6e1e890dc8e8b00cc1d3464f88ca131c243461b88ce042c2434291811a024414845ed8d22024c047925c8b9b197433385b48b8f08cc12a4221844209fc13e8fb08a2f17c448f4483a01615fc809434385ae425a19ac46f09d212ea199c091011e3152062c771018a06ca110cfb3050a3f4a0ddc4770a2d063e11985d5049d05e610592cc82e300c423e818b150d05760588185006a4a9c74b4153806a06241a140cb84160a3205cce0f14c23e42034c66d0cde01a40658179031e054c0b88bc5173625a40ae810b13fa02e470180ed11ce0e647a840b98cde02e42278bba817319bc0e280b90e7d05c60348179031e05c40b0822102a6238433681bb06ea07140e084fb0665088643c810d021e24b20ddc153037619b44c7810d194906ee18d8840831f05e406580690cda063c0dd8d41021e29040de8cdb0172286a0ddc069019605c40bc818f05ce06ec0b584ed0172175c2f0858304420cd40de844f17e50cd6336844f145508867018ed91d2a091c05e8efc8377058403480cb02e205e40c782e711c219547c48f931dba18c47cf822103760ed41ba8c011e7a0cd45fe82f7048e3c020ddc66d0376071c652810f141908860b88f9302c201a4470810704423c9c1da4449a4f61d6a199cf890c6217320c7c66f178a17dc5eb417980d205e40c7422186e63cf20c7c66f226d05e603484830c7a05c4034864d0caa04340878179121a273c51981bb037a27a41848c01056638420bcc10d00d217c44ec810f02e201a44708a3d0c7a06f40bc830f19ad) (ReplayFast.packedGroup 6 0x161c0a682fd070e40420c1c701200e03e480682fb029b030480a8443200e06bc062808701f240342c5877c81f3161c0b780f9029a401c0c182ab0562403c80882f90365060e0439007035e0314033816f01f20534140914b01824054079802f048608f417a82db069e280c25081052032126c24f901d08fe406c2b0854a829b030480a802f08861104810901d0566090c16d810508fe040623d855281f305bc0609015005e040415880f904760bd416d810508fe11ec0a384410dd5051e80381af010e031490e854281f305bc2c39007035e021c060901500ce03140a3902101f2004422182471f5e1d1c80586bd02ae2faa0a3c14702020ac40609015004600a42cf814d203d051e060834f202904062c39011028e407c2cf90210106030480a84430366403c080817b818240548038087035e03cc0628a03093e406c251901d04ba053c033928b034a4a348ef8357030605ea0d9c0c1202a401c04381af01e60314501849f2036128c80e825d029e019c94581a5251a477c44586e7030706541b8825e828f40440b780c1202a008c01485c101f20acc0a38435029b0aa406c4147818205bc2e080f905661c0480381af010e405403380c501e60a048a580830b51040619591ba81f3060c2e685b50cca0412060c14d0182020c80840c1a00e019c0608e171c320bb40a3900d020240240d780c5010e1bb494691df01f208c42d985ab029a0bd407980310036008c014802f06de0cac954922f0d3a11fc8ae855303651bb607c82ed028e4034118870082030404081869c81f3053480380f905050e1e156900f0b0e279a07cc0c105da053417a900700ce00bc2d885a503da08ec810901f201e0ac43178587202206d407c8e3d06921acc4804147a00e0bec0a640c18a86401c0ab80c101920bb42c19007018a03cc01891430936051c8a59351201a16c42d29021203e0e1c3c5461393ca4042141c2fb201905362a18031228611ec24d9145200e03cc14184ad203a06dc0a6914b02ae161c2c19007018a386470b9351201a1a742d88101204240242228e2a8507161c01891450b06450c23d914f018a406c25c8e090506452c9a8900d0b4a0f8480f43f1a03a12b41aec3dd20350aee345901e8507401c079849b095a38240a440f9a00e06d40448067018a03cc01880f920120aec80b835d201a0bf4141873d24520d5c219843d06e2406480e88a7030a44721aece171c3203e4804810102061a7417642bb81f2402408181010062386470b82bb201a0af634e9144857703e48049007036a022403380c501e600c417e82830e7a48a41ae89a90dca4074383853f22963ae2141d20f1e1605343e0888081f3401c0da80f30c26060427e86ff01e6401c0da86130302031404484fd0dda403417e82bd203a077c01882bb04b6126c50180f907e20a0a15dc5830576263c81046ed8112031480381b500ce05bc3768281229638f43848031005e1bbc810886f0b0616948ae901f202e18bc2f5861690df401c0da80c501e600c412d849b05f2280a377c2b30b6221ba376c031005e1bb45ee85b105b64c8412d46eda04210fc37f4613a00e06d40448067018a1bb4377920f0502213480689e9056600c4309914293d3401c0188023005200bc06c886f0b62408421c8e0090df090c12d82f5093603e2426c6ed1e16077c111c2fd04451e2e1f0901a8e73060421d84fd239e405a200d1cf080214742884701804600a406d80d88dff457480b434f84060d3a34ec5ab0b6619aa2d7c32b04f116a6250814d203a126c24f85510ac6406a154d01901de0f347d740c5818a0a7481041b3a03a06cc80b40c5852a00bc062827905510316014829500461a74018801b1c32385c95480c50c4e16a42d740c580620cac34e829501e611fc081847b200e473c80490170c4e160c2d89015018a1bae2a9901c8d3b0a64806460d83e609e22c3c0e10a8700447d744b780664512257c0e117d5120e8099121202912061db9014870f110c222843f202a4074765901686b71b7c80943278b62096a154c297201d08a61e39014840709240a5c3c5203d020e17c90068023020c80a8011203e0c9c35584b68107080c25790110022407c8038083203a120480d814b05f20dcc1c3414b840601b4076885301b20acc8108481203612bc80887270e361c948ee81b505f20dcc0ad8de10296406424d85650aa1020e10184af2022401c0da822920420aa434e80830e4a0be41b9873906b50906120911a8107080c25790110022407c17c83730106406c1c3c15b0f1508a6101885301da01b406642038022407c076900d0a8608a480d816b0d56161c80a838722761e34807801f006e402c24181df228a160c7a987030dd609f410145878022407c114901b0d5627a2114c011203e08a41ea901284e3455437242298a8609c480683870452403a2a1d00d0022407c429806d1c32385c8108587064e1aac029901b04e2053c80382fb13fa0f2438390152296448436f837f0d0a4b1424d86650cce0524079904084e3014c13843278022407c809832707aa406a193d0130022407c076816b07a240642b58f7d08b908a60ef82990022407c42980ed00da053c80382fb0446036438382b50dfa40441b9878a802308a480a854300224042114c0ed0452403412489f50483007c040422981da486c80582292022)) (q (ReplayFast.packedGroup 6 0x3ebc003874b018105060a2881917d504fe0038e0100220f4c7d740f99c02001a060d01507be0aea051c21f0605020e26684d91935001e05180832032001c80a80111f5e0f4c1ad40a38182020c80c8007202a00447d79007036e0fc2041c141000e405403881a5201a0a640088faf0b0e028c07c885301b20abc807808313ce160c1ec814c8107028c003901500e2214c06c82b50105028e003901500e200447d781a5201a161c0bd80831bea403c05185832242404c01f81470eae1b047858075027e1b920a3c007202a028c2c1914506ee051c80b902100e205ec0418df5201e17ac0a08e191c2e0fdc204912708b9028e0a390172042001c80a807102f6020c6fa900f0bd6069480681df02820a640098f530e061c2c91686a70e1a099430b832b0c52117c20483f909fa05dc051417b828e405c0458007202a050403881a5201a0a642c3817b13ce060c309417b834a403414c8587028e405c04580111f5e01940a086d900fa40845488717000e40542c19121228a05ec8098377203600fc10191c0830705040d2900d0532161c0c1877c8107020c8084147800e40546328583034a001c80a81472022050480682990b0e1aec24d800d200d051e0039015028201c40088faf034a40342c38df5201e31942c189bf135a404c1eb901b1d96267a003c007028303240604007a00e001c0d28282827f04fc803400781821c5480c80111f5e06948068299079a03e481083c12026001c0a0920503b105060a09006800f06948068715203207bc0088faf0532089c8f186bd0e164a3c06085870796406c03a8007075e126c80381b7028d07be2c5858901f24082060c1a5201a004406041a580223ebc0d290190452069480c80111f5e07bc34583d3202507be0d29019002207bc7d741a5843a0aac80782b32042161c0088faf034a407c317823520161ec42f5823f202d08d60d28235203d08fe4df83d9202508d60f280111f5e087406a806f00260f64809805f006a0dfc1e69014834b0874155900f01120ac480882b320420a540088faf034a40542d28c65202e10fc2f58235048e08fc17a9007036a487211ad00f0b0e402c1b983b2834b08d40d281d9937e405a0d2c21d05624044155900f056640842c385eb034a091c1b98914834b0874155900f0566408411a81d908860ac4808858700223ebc032825f20160a8c31481a484bf079402f92db047d08d6008825f1f5d076610e82b305560ac4808829501aa01bc0088faf0b4608c411c823503b2405c4df825f8782404a0ecd0210886403c04480111f5e17ac54083c12026097c805828b03b1097e2c380111f5e01940098e191c2e017c4c28219042e0b4413d8a8b06e60d448e3421d80de0a7a101c14f053a15ac42e8371058e18a4302845b08120fda0f7c3df203d06ce14b82c4834b00447d783cb08c215ac80d418583de08f20c1c2fd200d06066ee835c82f70f2c1eb8482829b4484809414b8b3a175a062c0f1018903e680f84471c0203e2081c30b0d8903e6062901b00223ebc1eb83cb20264054079c37f1fed031631b8274818326447d740a3a3064022041c1b5200d004e01880c1202a004c8048083088210ec081901c8107008c014808301b2380406087152029020e0a580f9201a030480a9007018a020c2c380a32042162c0069011055a403c4ee8f5320321c2c9478e311306405c88b90128147052c07c900d200e031407982b5055e404480781b505fa0872041c14b01f24034041901d0026402480380c501e6143480b808b0b0e053481082b5202206d4051414d8b0e004c8048083203a143480b84fd029603e480680c1202a401c062858b001a0fec80885eb055a403a0a5c0c1202a401c24f901b0936020c0a3ce352039040e80b81018a1a473a07cc0f90556403c04480c50b0e401c03382b1202206d436c807d05664084041901d0026402406090150202126c24f901b0ac634642a5901709fa1dca080c0111f5e03e42c39007056240440da82ab201e02240698083203a004c80480c1202a03140798df1029e382413183c7030a447480c40f981f2051c7d780132012040c06090150062006c0118029005e386470b8203047608f40808c52828f030480a83c701f104062cc814a81f3008c014917d2031020e00990090106040417a802f01f24034158823b01824054011834f0eaa4062080c0f9201a020c80381b701824054251801320120314079858714060224503900e8107161c80880c1202a03cc80380830942483c07c900d036e128c03380c514060a8480782ab00264024018802f0112022c8078101202d03e62a1858701f1040613c8189239d03e680380c5036e057a009c0c1202a401c03380c5010e06bc07c900d029a161c2c18101203a128c22086d9251e004c1d741018052060c01180d9018240540808105886a3802080c17b202200a40c180230b0e401c0d7808702de019c06280f30062006c94691df028e0bd41b7832b2552060408284fd020105ee07c900d200e0bf40bd414da00e03e480682fb02f640440a69021004600a450b417b8306161c01781a5036605ec2d7900e834b030480a8023005210d470080d88307161c0a6902101f2403480381af0182405406280f300620ad41579011201e0bf4196884d0e7206ca0a6c0f9201a401c0d780c1202a03142c584430306) (q (ReplayFast.packedGroup 6 0x2f4c5ea8673008a2ee443d887d0b821a3c3df874106ea15740e38447076a18f2085cbd317aa01145dc815d02aa27e44b284070baa2f242fe8ee7171214c45d88ef30a3a2e5c09b84fb0d32042c735440790f621f41a7c63b069e19020aec0451772101c0ae8ba50a662f520aec4070a5a01145dc887b10fa0fe45ea8531176211dc985851f0a2210145e0924515e63bcc5cb85fd171202c474b83fd02ba0a4c00e805f1a0e09e41cc82ad037a13ec817440787f22f4c5ea8045177219cc8e9840687f301145dc84e117a506662968bd50ce601145dc8bd309c20fe40cc804517722f54203c5590f0a43fc3c143f983322f4c2e0804517722f5427090230c0647ac5174199978217dc5e840459ec6371c5e983f9248613040cc850103322dec1fc84071712490c0228ba509da1cca203c9f917aa10e40cc8b7b07f210d45b5834b080e2e5c2068bb102ea1ac45d284e908de10468918490881b417409e8e930e65101e206843513f210241fc8395080e2ec49698489174a042c52789651aa213b425e440d97aa1cac3df840d1d3d101e1ca819916f62f545b5834b13f2102427e832102ea3e5c8d389650d6245e43b18ba5082221b4276840708b229ec84544398a46371a0ccc40d17aa0fe40cc926f24862e220ccc4c11d3e1edc3798763038a27e49378b89008a2e940e584e912ca2e5c085918103322ec40b786fa886b1a4c21a8af1172d10d61fc8b2517aa0fe42068e9f0f6e1d8c21a8b890a46114c214910b0726143c7cb8bb0886b0e548b38f97174a293c5d8440d90f621f42e086410c7611642e580d90c3a2f22022cbd507f2148c229840d172e10d402284290726459c39587bf242e190221ac9f917aa10345cb845316d6190431e85c10c0622c48d6810b069625940e58b7a881b0554336910882ab27e4349869102aa2dac0ba8bb087f30fe42298dc6880f2ec44fc8b6b234e05d481443f98c7a2f4c296860307f213045ea902307f7170432043f98c062f4c29686410b820fe45d283fb17aa2e5c26d902287f319042e0860317a614b41fc902317a90fee29086410cda11bc248863d07f61a142ce88aa87f74cac77b869887f313445e943f18ade17142c6408b811643721d9c30b0cbe0cfa1d7c05f0e8a086a1c7c3a1074e016489f438791ae351c535437396c20dcc5fd831d18890dce187831319b50d761ae8dc90c1e373a1aec6070c1637121adcb6523b10d5e6e68dd50c0a374a1a8c8b7024a464a1a7cb0f06e90d36268899c8663149c248432d8ad61e42174c2cb05d10616183830905620612195c24d06170ac412141df83be1aa2180c17514510bfe1af82d718010bf616687ac85db22a446042c5a3262304092807e85770d2c8b742ab87320e5c67242a988ca19dc72942a3a3320a863e5872f0d361924198429f80e24c6a141cfe9081a3f9a13ece8120e1098e131827d15550a0600e802f026909f61ca8aa684cb04ac08d89c284c70e64553425f819e075212ec0ff189508fe1178363060508d626883ad24c64672114c5210252124c334847308ea4be41784223880e4cac19f421d81f60632101c0e903df015405a41d98d0a08cc18486690cc6195433384bb0762314c03c8103049906964bc8b14830714c45628502830332ec6d741779eb605dc2e885cb1b6105de7ad81771b7905ee32686570d3105de7ad9164829b00bc00d8216828f36141c78d7e828b08341494141873e3e9209fc78111810436167812505e1041627680eb046608dc460810508f20ec425d410581f2040e02d805102d903e601a811725b503ae16790f8819b00c400f813281930324085810d13f5032650a81091731030e049806f01990016002902d04fa40c2060c52f1ae5028e6bc8d491b29022e4c083d31fe102262758c0880cb14a49344037842204c4178401381d602ca008c0fb2505003e33386590609002e7d4815b02c63eea003c7d9125e0d341a9897c800b0a1413f90988003001c70080111f5e08a4000829b20220a5c807829d20420a6480680c7200e001c06d80cf00223ebc0098e191c2e16c436782ff06024b8c0ab849b11ce283435e4001a00e001c06d80111f5e00040648e0113fe001480a80111f5e10dc21c901d204216c40c04005820a001a000d00700223ebc0ab80a3001600048068005200e001c06d80111f5e01948e08037000600fc01e825d2026402c17a8140800b004c70c8e170112022c043900f202e402419d91830a161a62000c0111f5e401c0ab800701b6003c1b88103000e036c0088faf00ea028c0008004801f002c00780050147001c8038e01036e40740088faf07a6404c38a83dd202a209480d4005a00e001c06d80111f5e019491491c11eda3c2c002849b044a0eb42c18480801f401c00380db00223ebc04480870186403c8048dd91095002e00380db00223ebc0329007202206d400592291e16483c09f90130146403417e877d044603e42c1800f078e3ae480a849b0f89028e05180111f5e04fc80980c1006e00f4805814183ca001c06980d1019e00447d78013047600d41bf824714164052060d007202206d40088faf00ca001c06d92250017001c06880130112022c80790170016402c0f386db027e404a005d01100223ebc803815700223ebc0059007036a001c06d82f90281028e00380a3201a04fc8098e010022) (ReplayFast.packedGroup 6 0x75c03184db09a2234a031c06f02ba1e9c9b1848300c620b459888490bfe23a2031c1071dd619c40378303068e4d5c038806d00c60c54471882b11b21f5459885cb075a211c3e987c7235a3fc481a8099012e150429f861523810c56037806d0c9e1cac3df919d0d1e4d7c41a41d780e2009c00b88031016201c26d83ad074e20241cc90ce813722ec04d80bf817e0c5c19087e2817f228c18a87f48137075c05d88bb01ae01b4011816d037e041c094809b1c0a14b42a4818d06da244405f881111ea248c37888ae817f0c5c3ff8893114a1bc4442409b817622ec05f809b062e20849a6889504a717fc41f409b817e041c0eb80bb0cde1e9c476881111be1194262883b090e4d343b5885b0df2067404d9109119902fe08380bb1176035c038806f00da0b4452982eb06ce094c45188ed11be22bc26283492112426c4258fe3214a41ac01e80be84a701bc036831712022244447882109a2094c32785c10d71075e05d806d1e1e03440eb49658ec243fc3518541032523fe038806f11fd256e17d909e913b22542f8889c91ff23fc833492f80de01b47ea82fb1f9124ae068827486bb01bc1ae90a6920b13ac1d3485781a232f40ea41ad80ba06b2428c4972586072c2758112892f32e4179885304820b5424b885125f11cee39d890c90a3215c42885f51209215e2f885ff10ad240633b86791121125e1208cb90cd2161c58e4389871232e4334812905e624ac480849692570e242938b1c92372b642e28ade9203017c50f48d58a66203a1c4c85319720b5433488d502520bcc8c28211006a161c48083890a520dd417981c723ca235c14749018cda32e433486630cba199c429812905e60904480891b05aa2354108863b0cd200d42c38812923704a417982410cda32e433486630cba199c429890105aa235410880350b0e0dd4587864110252456333865d0cc619a42dd92df0b9924062ee8375038e0ed479048e7848e170a46bc2ad0c2d23561698cb8916714a424c488ba3760a32440c313178521f65a28db90b9e373a047c08f01b120665ce8819175921ee61d85d121ea2b5a437cd830a62367a436cdab09b6348a3adc3bf0eb521a686c90e3077643aa122c2450f05219652d828e8d6305d4358477986660daa220c68909763cfc33086690881172687e849688831de42e44087810e110242ec5ef1b7111fe348866b08fb11fc23e8034909f29fc56c831715390e361c6886484fb3a0413e9025082641f2426c4c709b22af2425c3ad098a431a372c6e5131a0c7c5be46e5863a1b9241cc4590c79207e6ce8d5d0a6636fa3b4c31f1785090610582f2847b09244fa85a500660904069823c86730ce43b44819977a14e45cf47d9966a36822a1cb250a850d7617d906c84ff11dc25c4197819224ac0878966822342e413f903681ef18bc87640418082037c13f80f7032e04421abc35d06ad1f0632e86670b6d1ec62168fb908511eb62ea863a8e671ccc3db479b8142485491a479988de022427585530b460dfc248478b89b246023c1c0ed109d1e0600c8b1a8efb395451d42a38a620a8a38bcc6f06d51bc61a5817523361bc487f872d0e2d1dd6018801f02751dce00b802300da21a23aac17508ce207c51442a382ea0a8a1ffd15f07fe12ea3a6c05f0f491d2e102820d00691d1e06a836a81bb03747344739a23a1ce239ec46f19051ce6237912319051cce3b191808e2f430c99e47158bee2e2a386d12d170d1c2e2ac8cdd16cd1c2622986408e0f0c7464b46598bee17bc32c4701986217c461f46ef8dde27342f889d68dff0c8466246ef8bee17bc4e5428ba3760a2a376c9930bee265a375c8d5180d1b9e01d8f068dcb0c844b346cf9992246c5e1431b86361aa64f9874c896312c44ad468b80763bfa32cccc720a60112324cbc30eea36f218dcccb139e0c6c5e246178cba195433186690c19184e3ba8bc283e7199c32e86630cd207cc8dd8d070b6d18160c585148b6728dc6c745af8cc6277a2d4ccbb1b2d168e08c81270069129626284a482e30ff40b8458d88763cb22c4c52302f5161e2938d3a8a7b476c29e455389d63c4a2a5c6851165129e03784a68a87146c5844203834e080a285c46f1d6d140e07887a7136514060168e1c873719bc1cd4441888242ea153c2a72409128616889b0893f14a44ed44838cde3aaa240c67314bd117e1a6906e88730b648e444358ba22da205ed04d017a41a21c4c37f0712125a05ec0bd214510560748a7a881b20e45d9440781d23e720ddc133026e017463340bf82ae0bec3cd80bf1085066e03381b52515066606f8f4c82bb196c67d408b811626041e583c3077a3fa2045c08b02ba0f5c1e78fee82bb43341ee8fe48117022c867410b82520222022cbd31d0a2f4c0228bb902162e942668bd50a661032085cbd5080e2f445e980451772042c5bd8199086a3a7c20687b70f7e14c43798741176211dc0ae834b16d62c945f1850f037627e428e816f0aba2e2420a819a82bb01145dc810b16f62f4c21a8199081a14c45d8831716be3a7c3df8741080e2f448d68603070e1574223863f02ba1754753443597a606640858b7b008a2ee426c84e5172e25945ef91a0881b2f4c0228bb90f323a7a203c6291ec50fe6299879482173d8c0858bc082bb14746e3415582ea3962085c3f914d621ec43e834f0216)))) (q (q (ReplayFast.packedGroup 6 0x41207cc01701f1097600b825c8ee3005c4e1473b802e3172132c01704c9076600b81d88e63005c45f46e7802e484236dc01713091a9600b86da8d17005c6294153802e054a321c0170ee1186e00b8d10883f005c20f457d802e22da08ac0170229047600b811c8af7005c5384579802e2ffa29fc0171a4d144e00b93148a03005c8fc449f802e4c22241c01725f1118e00b849e876b005c2804385802e37d21b3c01715110d7600b917c85fb005c1da42cd802e1dda06cc01701b100d600b80348507005c87e420193de144a095c67708ca0b3409585790afa39e2095c67708ca1a3c3db876305fa15ec8b3411382ea186c3988a2881a30bf42bd8f96817f082c179914d04ad02f618e80448177045c04cc0171b85025e1ce833080e3005c095931680df2b6418f8a6880db0a0c7da40638ace1a6201dc5710401009e29089e280470e647444017804e02ec00b8023257220ec031803b06ba23ec260881d088e1e9c0b3855d0f0e1d8c04b882b0ff20c4c3c58821105e4bf4241917e80c70d74031806d00e21f42011c017017601bc03682550045005e0138063002e026405e81c506ce13ea05ec027002e0264068856b03a1026601380170982170405d844700c600ec0e5892b11f6044c05e855d0f0e1e243b187b9013220ec3fc882b1cee1a3a04cc7870ec617042ea8385102221fc46f890d021e494a038c0bd022500ee0de8062804700ec41d4017802e02ec01380630f4e071408992fd1f26444a00bc0bb00da008c00b8071013204cc00587f4813302ec3b9835d0dce044a038c0bb0046005c04c80bf02663e3c0388112817f0264013835d06cd026605d8027002e008c09d87a70ee61f5c04c8f931c0a157c34540998f4e044c04c8e6b224d02ee01380bf004e02ec1b3c7a713be4bf205dc3670176009c39d92b911f6170422380d108c21754270855d070b1e243dc87870ec63ab4347890311b2190c5834367804e111c3d3883b06ce23ec97e84e113be1b84415882f08ce15743c38763160e20ca1b3c027017f19bc3d391268137148c4f14027817e009c038c5210cda2482013c0bf004e02f43d380d112fe074201dc81d063e1f6a013c03b017e01c40368027002e025c27c811305de19a404584930a4e0e9204bc7a7012e20cc2fe89df1051025e4288062807702fc068806f00da00ec41d824d03f2025c23180bd0f860d9a04bc1070136044c094935709f2025a04dc06300de0c0c1af88af12460d1c9b1807101364d9c296887f05d21c8487f86a30d4a19ec3018384807723ec05f807100de01b429f80bd08de13843ea803b097e14b43ee87df063e207442f8255060617041a387c711051f7e037806d0fb61f8c12a83030b820d1c3e387f68fbb0c6418987de8fab02f406887c3825e074229fc0bf08c70344089812f0252074205fc0bf00c6008c00b8463038a0d7409a446380e201b43f59135017f1fbc03687dd02da13c426088fb0faa01bc23180bf0606026c41e83470a5a19cc59e40bf80da05b426088210626207417793650a7e14b43f98ee70b8202fa231c7ef00c601b40de87dd02da13c426088fb0faa01bc12a85c11e2e1f0c231919305de14fc3f9c52d101e19e444e446380de01b412a85c111f61f5401d84630a5a1fcc18183470f8e220c471810f10291fce3f991b3140a203a3f9c7ff06261fea231c06f00da09542e087d500e2026c25f84630fe60c4c8d987fe8fe721ac42f86790d1e1edc3b18b0710e51fbe3ee807100da13ec3f547dd80e201b43ee87eb9e2e022a3eec35d00c607143ee87d71e2e1f0a3eec06300e20bbc334865d039622ac27b47d580c6237c78b87dd038a20443ea80630046005c0e581348fbb01c40368f170116018c27d87dd037a20423eec8df00e201b478b808b226a1f5641d87c3021e21fc05d873a8f8701c40368f1d20aa41441e08fc2817b13ac05e8f8e8de304bc57d8669092514fe0388f70890701bc40b43859616244a05dc06f00da02ea1b3d29d10fd0d760e58062813302643f784c70fd50d26334910e862b146c62842538a923a8a0ebc12f1165035e0588292817f3dd441a40bd82521b9a05dc20b0499026e038806f02ba309204cc4df09aa234a032c12f26623932031c0631176026c18b8099112a0e4c1cc8065111d018e45d809901360c5c05d8063098202fc410889500da02f4032888f01ae17f444681d7020e122439585ff0bee1efc41f88a1233a4d3c2ea889a83af034400b824103aa0e14059856b0861035e0bc825280cb22ec04c80bf00c602ec06884ef09d6215c334806503a902f645d809b062e026405d80631042225401387c30482094a04dc8bb013202fc03180bb01ae009c00b88a31076026c1b388af069223fc49783cd07820f1c1ae81d7017a0eb448288ec817b01bc01389130baa1f0c49580bc83af01bc4ad906481370b449a6873a8133018c05d87a701a201bc0ae936309064c4c61e809909ee04bc0e740998176018c98981671879018e05d88bb0f4e01bc04d815d26c6120c9ab931300c6025c19087db16621f742ff87f2812f01c403687f511da244c26983ad1fe2055c83c4063987a041c775867100de0c0c1a3935702ba1e9c9b1848300e201b40a79197230a018c47689131246237c1d68465098a3fc4856907912ca121a031d35700de05743d393630906) (ReplayFast.packedGroup 6 0xa4a44ec20b051a46ec44e45af833209442d7934c84a309442ea8812913b4d34105824d077247b473280d30c2d09460cc820b04a21f5e1dc8292806f19bc01b92e48943198c9a641998fea2cec0cc88d910a60dd444885d51139066659d88d9033212843eb88af8baa0744078864083330dd42ea88ae810b02140cc478b8aea22da3bcc33305a230f408f878a81ab03543bc426586660992488c461085524360949331269124163ff848305e5050616987ff0282144a481d0bd0f6642d2480c3170632262a47fc51311fd08b6239809881ef18d407b41f7845a07da39acca90c9e327a0fac73503e923fe2be802f013123ee9a78b3a91ef2a0c18c8944817702ec61e48f5841e38920fbc26b03ed23b6087864e8fb346043278d4c8ef71dec3ec4145815a0512128c88b04a123a600e820526b1238e32a891491bf237c1898a1091bf2fdc18e8b5c91b31eac18b880a9167095c12a8fbf05620dd219cc339114304f4177485f8a2601c4177485b863a2fba405c80b15fa17c457f480b8bea17fc617436d86da0b443648ac9067d1eae589880a8ba3456c177814d829a25c205bc9f1016d0bc616982f0817f02fc2e881768c37032c10587aa8ba3172c2e880bf06a2214c2e08c2d062e0d3c42f45498a9210422e9c85b0519145628a8c56817f174430d85d306a230c4459861b0ba617441a88c31017e22841c486128f1719b43c548cd89d611bc29380970b460222446c88d06260c6449948bf8a2622de3ff82ee911b470c52e461b90a6170431d861b0c8122065728acf151627ac1508ac6817f0d442e0888d10f617442e988b7186202fc44048b7911a2cea452c4d109b6344a44ac3170632261a446c88d0ba220fc1a885c1112a233445d489586a2170445b8bf5063a22fc5ad488d8ba2223444a83171015226e33188ac911b226c1a885c111b222341ba88a506de12843ea48d991b20d442e0889d913a0dd244dc5d111364bba46cc85311220dd2469c3b904ad233642788bf8cde082c9a380cb03e6456a45dc313247122de1a88a7e91670c5c66448af86de2296069823122d9228e5fa832112e9228618c89cc913b28741b7489586a2225244dc3510626225657e85f5185d224e3b885b69123071c2bc488d911a1744447c319128122361a885d114fd03f607e8134909b11ec435482d909a20b2436c4e110d9220e52b84608c5718ac44148858b464d22441c95d06422dba43fc6870c3a08e42db40838106329c2638c9c90e717cc022486b8d124c6242dd1e5051d211e3b983749077115c06c47dd93120c7c5bc43fb8d26026a1a8c5cb07f6211c2e8885f0fba0d4441d85c1063a2efc5988b390e12216a42fc5cb19891d961a58b3c86a3172c1a846ff984203ac117836a86a30d442e883fb10be31cc42386ff230a1dfa1a8c5d107f6217c63982d70d2636d43398d99108e20ec4298d2911ee45245df86c9187a083c10381070eca35f423e86ff06a2362c6ac43518d1219bc1a88c2112520d1c9758c2490bf17441fd8847198a0c844e4885f0a0e1dfa42fc5d107f6211c6628db51b320c844e4834b0ce620ec69488f722922efc5989197167228b41518b3d1b1235f42968d591d4e147442dc60119ed215e18e896290a30c745d1484b8066007c10b4849979e0c7c4ea48478fba20fe42985c1069d20f656a85f514a11f663ec8d7690770fec21a451588e2146c30280fb0a290fee3ee83fb10a6170430d863a87f70fec3ee4835850619aa40cc9ab063e2062037c06f128120ce336869108e219aa417c50f0d2e19aa416caaf099a2ac2415c26b051920a61b280d8876b007c1da47ff82621ffa410c61d01b120762938817092612441ce85a2902f149c23982830b460e7c24c48158aea19942b985a309251e661468799051d1cf628583a50e7920461b180d88b7316dc2dc85732285099e238826690172c44663480980f60362403d27318c1200e0e482fc85030a0422047ff823e00d23fdc2db06111da63b489cc8ff349045e147f786422a723fac2cf0fc51eee4d7831f1741099e336869104ce1eea3f9ce6d17411fbe91989f68fd70b5c3f1c68722091f7e5ab8bc68fbb21ec0bb82330d0e1f7433383088fbb21ec0bb82330d0e17042db8b51106d1bfe37f89c88fb714cc59e410d841e0432166c2cf23260b348ad477f998a0c745df4265987a0b448ad8207041e4d1c337869304ba1dfc39d8265023e045c3ea477f84ba1dfa23cc4790e751f5e19981cd083d1f56168915b041e1d7461e80fb02690a861a9918d0a6205d415047d186ea46c40e8422989de08a23e1c6910a32278a208c46f0a4210423dcc4e90e791046274841081a3119c068427f8a9209fa3d3c66113c509f64728292835b06b4058827c8f33015c10c42b7845e0ada24bc05f050502f62f880bc871304a424b83888f1711bc39d41bb9c9e06ea283c1292325104e0a08034881f23241778211041219a42c3857c84fb14a462b849308ea141a036c27d02ae01b4207840b08263eda0d6c52918ae124c24c847508e6460c0d645c9a002055c84141ad835a0e92178c28105e1005e00b85c88583005c160408f802e023a220c017088111fe00b847e88fb005c23e4389802e0e223bbc0170f311d2e00b874a8b47005c2d14773802e2c3a1a8c01706a10d3e00b834e8453005c1144105802e)) (q (ReplayFast.packedGroup 6 0x13c485a8783041607b4865914d05ee30f499d890283db42d48b18571120507760818e91138e040e08182f904ae0b8420d80bf0206230436482f305f206be1b881cb02ce28e495e90932106400484e81af03ba064c85e81ed21690be6263841a84770c8c3d987251f8e1ea47e84103829e106c05f837105c2131c0e381cb257a13c40638199041e081c10580b311321b0c37e832305ea420c17d82f9216a0c2c86540c7839613c495e9001029e0dc417080c70206420c03f90951141031e07081cb029e0dc4170827b0412031c11d90b505320afc38d8727064615c617d9082847746bc0f68895047615c415993051c52030454640c781c20dc417082f506461c9c38290830e36254c06382be8b5f14dc38744c78bae06642f0441b8836227c17985af10aa13dc22f804f098e172443d88d9252916be44f82f302ca16ba45dd083114342d417d89028b5f227c20d82570b5d227e2d7820b2529226680080dd207516be2f88ad88837106c2f080552529106e2f0889905e61b240e592bd09e2059412691bb0b5e106c3e9902a913317841058b3a90570b3c906478ba29a0bca3b0c5a112511cd617786630d311c3e04d88128de717f44e6440f8bde103a213c3a113c6109c14746af9fb6400c2f58ff88d47095418583748cf30bcc02788548c23055c7e583d3078241da195c32b06e9182629e83748c0f017402f82f28bcb00fc819400181ba1e8c000453989fe3d220a1c94715ce2b045428aeb0286181c84244e38c2217941dd860889a71e348f6813105e50506246839d120103de07b84e3099626d207bc9c509a6355204cc1410131030607b90f10c6243aa051c0c10145141633385730f15131e2f889ce89631c3c3b0444b8896342a051cd531b5a14e405140c19a920304051440f8be22b5a19ec5ab06110b2644e85e084ff244c179405584824d1c105805510a908d634484ed04fd065e22992c082df31ec62f926118e504866f487710d15042e33a86771955034633b823481070344041833d021604ac0cb8a810942202a085c0831016020c0688c29032e04ac207833d0216304426c889f017e2a041208199268e4d340928c370592144c33a8ead1c1a05c43da86af08ce307a085cc29017e042c0b78c170cee0482207c0d101064d2a095c12b037e065a095c08301a230a4095840f180a03440418197230e304426c80bf185e0e646218e9f0f6e1e3c3b185ff160e2bfc32380d703f21602207c08301a22fe219ec0d10a0904ae0688083182e30a42668677017e048646a8c4281a304ac0908083032e034440581bf098e24820b7c10b18290486041880b032e020c068812b02de17c444c884f024209040bc9347269a1edc083812514022f84379919b0a2605c460d416f8256020c0cb882b101504ae2f886b48243020c05f884f024206647568c2c8243309c60740d1810617c42f98c0281070c5c3d5831701060484068833d0e6a065a068c317010604842588679032e02fc6638cc11142313c2078ca109b204ac3478cad0f6e1ed439790ff01a232dc28e847719b20d4c8de816f17ca1a8a068c76301a1103e4628129081d22860418121268e2a7a258c31709611cd62508a9e8c2f17dc66a44b18106451a19ec31706790fbe26c855c867b020c0cb812102f22a7a090c50501070c5c3d58197096204841f78083098e0cf22b8ca531141131e3f684530942072432080d924f218742ee4083832e020c258812107de042c33c8197017e48044dc868f0be21edc45e884f0ec609049a38107024a460447f81711969042e293810a87df05e41f744b1862e3ad2041c3170105128625084b08603136c2688b90846b15c411a40838be2048445d8c9f19521cd40418300896319bc120934704164d348848125016b0a4c30b80b48603131c33c80bf0d1e1edc3978a090f8632d475a83fb09620c0462648bb82421cd448681968e6b19e409088bb017e0fbc3d590f70d1e1edc3b18241020e17c439a48bb8242065c3d5882b825209041f7c5f1109d0696019874b1055020e0cb81bf010504862f888ba810719e40cb80bf07de020c090868f0f6e1d8c48d88e48243065c0d28a9b024209043d548e58be22394588491b820e04841898b6f1b222dc21f7d0f723fe02fc33c868f0f6e1ef4389869b032e048c1f782190be222f445d890182820bba1f7c313032e048c4808393062a01945b986eb07de2dc2480c0bf0be232a445d884f192606648798cc491cb22ec120884e91470eb42c84895a35e07b4574457b9e6215ec737461781a6185c1464197832e25dc0cb85f11145065e44a89008193065c06489a4912b17c444a48d7889e33c2398c28304d63b6a378c28d0526197c47241418cd2050205dc2d1017510d621a891a83e719540f945878a521bc219bc33711ad08662398586820b1a1408240f981f208622e5c6890e6108d62e5823492570b3c4b9439b8666107a152ce5d07350036152800c92470f7c5314153a566054a48ac0e11599237e0788fce8d3f237c34f4681922a2cda01dc6810075248638085f70bde30ba48ac4db09c22c82489c05d10a923669a382410416015442a889d848204c49a3889c84a304bc7c04199833209442d7c241268e082c14691bb02ca0932128c19904161b24128405580aa013c145824c84a3066412885af0416090406b8855015e) (q (ReplayFast.packedGroup 6 0x3041ba820f00da073405981ae818301b4060804102420a0c02f8b49143e1f4c0cb4283824201b4020852126661f4c1ba81af8a7a2bc20cbcef3032d050e33189e2824304848ad86630082277c0368b1c826319bc245412180820484060838906ea13e407b862113be1e44457932b0c790486020838909f203dc31089df00da2d240908041071213e407b806d10961a72090c041071213e407b862113be01b442591250bba01b4020838909f2319c195813105d601fc415837503ba00443ae836e81832cec036c1af00820e2444e806d018217740f640c1808203040368389113a19bc2ed8435024103060368041071203040e880f1262103060368211041201041c4889d0bb6173406087c503c6050c22d40c1871203020a1c527073a398c45f40c181ee15c2036c04100da024c06081431de60dd493b81cd05fa18f20a1c66f07122274164887b024314dc64540c180da01041048211012622fc1c082830b9a319c198840280db08441048041071219bc036890706ea0a0c0f680c10a422bc475781cd0cc64cd42e982ef024223ca060c1dd03a20d9c078828f23b618f419b891880db01b410480410cde030464583750cc6476c177808d082a04861ce87fe818308441048041071222742e685e1018204848c98c3d05de07cc471828f011a0a7a090c211041204841d2837f03c50486247839d1cc61ffa060c45b0dbe1084441842680db0824020866f00da148464583751d5e19848ed80e9266a320c2e9856b085101b61088209008238a42e6832b00da02341418331040501b61c4889d0bc221ec29b832b05d6047c10882090cde0bc414780910ffe141414181210722169c03681432556030447b45cd808212561c484f8884f0e7473185cd116d03de95580f686574cc424a42f18a4e10ba0a6c14d216109de2eb8256829b41fc84782991085021e67a8d0b1a824b3c6d54041829a1e2c043814d05e22304020827704ae175419542f9a1b2434c1ef8fea84ef05343648087029a0be422f842705e209dc46082f30fa640ac52c8a45063224c22e4c05d074d166e92d8678884f05340d7c28d06ea0cdc8ad414d810e1e840d7814d0c8201020d7c08705f2117c310866f0735053617c8087008206bc22f86210cde0e6c0a685d5041e01041ba80870faa18f415a83b7084e464c1b74427826a00c41d3808a829b19bc020808705f206bc22f862106ea0e6c31e82b5029a464c212cc3d06dd06be17c8087008219bc10582090422117c2ee862113c6109431e859b0b2a03f41ba8c3d035d109689380f10ebe11721cdd1270f3d0be604384f6835f19bc99a8427051e06bc154c08b0b3a18f20d7c4251e5d021e0208087035e08ee0b28375232630f4429823b266e18fa11dc7730c7506be043823b04ae071c8ad82a911821b24429865d0cc619a433782e1035e10d41ba8bb505fa1f0211dc087055208ec1ba82550562071c42980d88553072c90f423b86ea010404381670396016c083814f05c207b48b192bd06e201fc45d80bf15a22adc5608d8b15d507b6483834e810f021c4e38e90810f01040f681cb0baa13c40b68087118205fe8ad82d30655021e0e3837505f201040f682eb11ea071c10580b306ea458c12381cb09e24af42ea814f0c520dc4170875d055218f41db82b50b92022c1d383a102e240142a782f502fe08ec07087b30532418c85b8087210d0aa6310814f06e219bc34c85e508420e820f6c5c103da456c1798107024a072c1ba92bd09e2071c19b828d016640ac52c8a4b055229220f6c1cb09e205b41ba81c703da0be61cd833883db016c02081cb09e24af4310866f06ea071c0f686fd05f2458c3e982eb029e0dc42f2c6210c5219bc17082f7076e1d848a142f785ee17947e682fb0475179614c80c70072179237ec1c706ea19bc13f41ed83ca46bc158932d06be09e42cf81ed042d19e64408a8085ef0bdc7eb45c99fae42b41e390b084ff241c1c282fd03db0a3c2e984250c79031e07082c7254201d2020c0c700821e8433c4041818e3a4402080c704fe16bc10581ed251116be3c1878a84ff031c13f824b1d2109fe063878b0f06031e13f88fb018d09fe02084c7122d031e02080c7134609fc2f0887d0b92250a063c04105c2031c46082f30d92178443e81ae818f010443e85e1018d106e4e585fd132901b64a1806d15590c8e51e8d3d190e1d546c742f9965e0e9a13fc27f09e2178405f85ae84ff010448b41918862100a081d1af06e90106337810300821e848ad82f30cc61974333804f01f9010620d810308be13dc05f82e105f20c8c0cc85c90dfa1f14303827f040e082c1d083a70faa05c4018827703c604d40c890bd0846416c849804120751bf622f84f70ae30edc99143238646040c27b845f0c4215c404d83a08ae3106c08184f7017e117c17c90d90646400431093232106450c018801f026a416c04d81510bde4402191c41b0206117c05f84f705f20c8c13f85708d8700c400f81348d3b450c991432388360be4081845f09ee02fc191805f0ae3400486c83d31c5243aa191c41b020615c44958031074e040c495803105f2117c27b832304b64c8a2b8c5ef11ed0c8e22f84f70c4219bc8c982cf125620ac07f869d26450bde85483c12159077606981d08207106c08181dd1d2207b60a780bf06e20b8412281cb257a) (ReplayFast.packedGroup 6 0x1a24167866f01362cc401b892b08f622ac19e8184806f00dc3dc40cf800a23040208689059e004418481cb0cde23bc11980cf125600c423d806310d5033e33787b9066a0e0c8a240058022072c0e6800510a60dd4337839b0af20be41ba40058022010400280cf0136082c08185e110f6072c0bf83a104c642ac83a8fed05f6055c49a417f89d2152439c811303c5033e00280110082214c1ba80cf05de19a432e866705aa0b4c455817f0206212c8a281cd05fa3cd20bfc04109060ec419540cf8022072c429800500820bac02d80cf0cde178410b85d103d611bc27484110a921ce433584b303c5033e02d8041040e09741958685019d001600882f3000a026c1018292822713a43dc837f0e7900160bf915b05a6197433482f30d920044020885303960dd41a3833904de1f4c37d88ab053e1ee42f0887b000a06bc089417f80220104429915b0cba19a4179817f019f103c4554011819e0044098890706ea476c07488108263198c09882ee83231a5434880471dee0642067c0110cc60bbc34886570cc201040678389226a4b82098c7d30c1103e62f082f0819f004434987d080ff00b41d380ce802304c402080111182464c09f807f166208240d1890703da277c07c85dc83470044460807f041204c459880410d120b3c09f91930cde0e9442280cf04ba061407cc2cf0cde46e434480f9067a0a0203fc04100221a24167813f23262304098866f034601fc4ef9135108a0af4184802d048e451416440cf811a024c067891080ff01fc07541d78baa171a0d1c011059e04fc46087f500fe4832008c1310cde0bdc0eb81a306ea0044632826504fe075c429834f002217740eb813105ee00441ba86e107560e9445982110b8230f40f4426588ae03a421541e9868e4cac31e844704ca07a2194c5f5268907a60f48323a49e0c8a108c3a503ae0044459817f0416170417b8c6502620dd43708853068e068c31483ab06e219bc17091350fa610ac223845710760e6c31b8579070a0a540a7821104cb099450c85f10645099626d9248842307a419487270e360c8c95786ae83d307a493691ad0be217d43078b388023010409881d70dc2214c17b83b104ca00441798c3d05de144c10883308647374c1918c4083d34a1434792490f7a1efc389874107c615741cc8d9a8023010409881d7074a44d41c582eb00b61b8400882650cde153c82c8283041207a4198432391fa0c8a1c5c6e122b6153c43843318cf217d42cd41d785ee0e94098885303ae3194714833105e630f4177829f0856015c289817107220f52198c3310bbe100402d87a50715100619885df10a6456c14f8e29071744d40cb41d78262214c17b80410762075c1798c3d05de19a416a829f0a26120c02b85e11c520ec42158197095a062c20041d780820bdc1d2840f03ae016c3d28e2905d6016c207866f0bc21054104838b032d10562f0821703d612ac0cb41d780820ec471481d6881f19bc1ed805b05d6081c14185970b5609521edcd2504ad075e8ad829f0a2604942f081d687ab103c33c436f881e2b82198c36f0662456a1b7c2d306550bde1d281310dc201042a782f684cb0dd413285d504aa0ac41b743a59e3204c219ec2cf0cde0cf407e41318262204a1c5c66f09f612ac1c5857c87230bcc198c2070657175c35142818cde13ec14042f785ee3dc417742f7a26a12f214fc607053d04c6020866f0262071c17b88c1232604fc16780eb02ce0af448388ef048e4c7a17bc13105ee0dd43c882f998de0dba17bc37506662242098c2f909f60bdc098919285f3074406780410cde0bdc4609193027e0b3c15ec68906120794220825d12520af217bc37503ba0dbc3c882f7268e2c7217bc6c9187a016c020866f0c8218f42ee85950d0a1de407e42f190f614da128c25112f618820ebc4fb032f075c0cb83e107aa0f6c7f442c9a64613fc7b48538855328cc6c18c790dea34ba036c2a900da0f041e990c4855343047ee83c7217d0a0e3a884790069044e4988a4d149227845228113148d075e0cb81d707ae0f3c7fe41d79fda0f7486a41af929a2c9c26e89548347278c210864101e618f20a6c9ed150a2b445658a8f05422baa032c7a10f1501060a6806500820bcc0de87a0829b4534032c0650082071424a84f080cb01040a68065008206bc1d08781103604bc2c38497092505360de81c501ee4ca2032c0650082075c0de845f26510196337804103ae06f422f86210d3201040eb81bd08be0194292845b029a065e17c819707a20f4c80041979ff60f64875414d80ca0104292845b03ae06f422f808b0bae16942c184c70352068c043800b0299019602081bd00ca01040e284f880cb019402082a9050604bc2c3819709250a0e02081bd05050aa60328041035f14a429583a080cb01940d78041037a010427b812f0f4e3932141c45f050501960d78041037a01940e284c9050718844f141af808206f4294852509e60104292852b1af606bc02085290a4a06f4264862906e20b8414183750baa091c1058207035206ac0d18c3d04de002c1db82f68507010429585dd0fca0aa210ec279051d06be02081a905e5065e330847300be050e4ef83a4824308745c040c1a21223cc22986bb09c501b67ef83bb1fc10106020838900da03b4269406d80820484290806d0286456a036c1210082))))) (q (q (q (ReplayFast.packedGroup 6 0x19d4428810a8223136c088425189da05b2120caa309da09240b6420f89c2083a11dc283006a19a41d884be845b391428d81dd88de13ac98740c183ba1e4406040cd8ffa11bc27480cd10d508a61af9334844344847884217a3764cd418242118a32094a107c4d11aad082e74f8ead1091081e49d84df09b224fa0f9ca83062629b20f7c99b171d07ae270915283d3112406e41e3a1b60c7418041ab800e4c9c5524181899e47da08dc181165101c608d82cf0cde082403886db071a4b2a0d4c00705d9022e16486370115068e36e828e833313ac60e404f809e17e4678409da002027481d4197862e29da0c8c88f14fd06362fe8aac830b17c457141818bfe1804674416f82de1394266893c82df2af426a893e82d3020c97d4157a2a2245a012c47d07fa154496c4007800e2cc40124121907618f2012c025259104362f88d3c81f7113446b40cb8bfa343a05dc95f1b8102ce6b38d3709863692031c5c51b49009601280051662020a027cd9d0bfa33ca012c199167619bc03182cf009e1a4c19986c9187a1d74103820f01f600d405986891d7e495c36d8365004a048458e851d107610a2012c68924ae0d9416786c9004a14041848247260d02ce03182cf009e1b241038c3d0eba03ec199820f006a19bc58e83fb25ce048428e83fd08fa02ea027c04f02d2018a027cb3b163a018c0278887000a02cc3f6822902ae073a059c063009e221c00281d300c6141c027cb3b163a018c02792bd0a460d340df81c9021a02cc065404f96762c7403182cf000a05bc22986410e2e013c8ad416f80c60d4400287ab249206043db87bd0f6a1d8c38e90ff030a12040c685f502de2ccc5a082bb165106366dd8d5b1b360aec63a41858be217fc8e58b2a83031a3c756867702ff358c2f88d5882f349cc023413592d604d20b4c0050dfd058e1d4851482b745ec6dc41579d9a20e209fd17b222104d667f8601168104be273812e825715d40fb40cb88a644cc30c87b08183189c31e4007800a032c003812b04160302065c0070196456c337889a8197001c06582d1269a0092065c135027e4d3406581f30c3504fe0028157000d04d609f8005000e04d40abc12b018105062f88dc4826b175409a4111822248c4699413f800e204c59d820b01ad009e013811f1b7904d610581790de103065a380c08263034c31240b58116092c05a412593422862088cd431a7234fa05dc5510a1d01b62628d2e800f001c098806d066602ec01882d1000a19bc34986990a32044205ac125169e02d486a83c321a104960928868826301b4002934716ea0db207ec0fd0bfa17fc58c41258eb6434c1e290ce816b0f3c1de90de80db02d403684a1000d047e2fb85fd1a1502d60368241000e082c464934d05a61974334800506d223d405a8125019604c404191bb023e09340b492e082630014041892c823f13c495e854d006e432205ac00700da082c9a688f50169040e081811f1a5d01b659d806d000a0da43378b1d2212114c3488047010629cc49691570a7503f6591860119c103060418b3e80db03f41078207000a01b40038063125a0304191812581da05c4014857c823f0e541cc8cfc82070e5c1cc8ce681fb456c169800705e6049408b800500da018c49680c101da0c8a060c06323f501b6002800702522324177820705aa018c12f8905043247ea031c005010501562ff896c804f17e42fb8cfc800f019400382d1187a1b241078005004e04d407d8c68804f001c0bf85212279001e429802700aa00140038063001604fa003c0270d86172400280270d860da40bf866f000e15a46308698800f009c3618063032e022c88f800506d21f4c0c8866f0bae165c2d08007041e03f2031c17f0cde01b49a6866300c5026637685f90de501b60bf866f0ace1cd40bf866f0ace15ac0364027813205fc9a68663004d02660bf80c101320d241774099818205fc2908005023e04c4248809901060da4081892d028241ac0ab8fe28283056c0b18fc8826319a41164099873a0262060c17f0a4203049998141163901b63e9800506d204c2003c36904ae09342eb86cd0b4a01b400389570c220882060c48d02fe13a459d817f0cde030458e417f800a074a09fc08312aa17d44ec413183221a62097c9cf09c22702088c18d18d1040e4ec85f3133103e66d485331ad903b60b8851d0bda00d2067ce1f1b09021e4788dd2809f091c18140418aa2144201bccbb030216a42978d74800b00dc00281cd03961e348f6804f05e500de0208037037a03e2020c005229a03b403282f3243608ea01bc005006e16bc002914d048100de00280370f06001401b824500a2214c8ab804106e20b841258207019e30f417786690cba144c2a5817701f2053c1c4837504de040c369829f18ca10ac89d88bb0d020ca40438110820744ec25d40f980ca0012067d14d000900de3c58005800a07140208037000a221c8cb80cf000a00dc33788f9232500de00281c50082001401b8663197a0bbc09780cf89f6094201bc005006e278c1ba81a903560a3c1568424806f00140de80410cde00dc17786690cba033c27d8c6b25c1033e4ef8b1c806f4d740024011889e156a002c0050cc6456c17786570cc201040088037041603e41ba81ed23b6073445585dd0b3a49e40f74037826200160088041000a464c09f81cb019e) (ReplayFast.packedGroup 6 0x242a3850323fa488413882c283df18f430191ad0bfa07ba0f1c37506c6241c17841d5838e06f4474836c821701fc00580070bae08cc08581d512f613ec04c801904fa092c31082050bae4a041198689106e48349b0865505b6078a0eac00b00fe042c2eb821d0476149c73181d4847701fc005810b06910876119827c83ab175c1198689106e48349b0836305b60752085c5d7250208cc344823f060643e43fd910726c2198c32a82d9014e042c00c81e30c1a0a320f1c5d7041a1d2c11d83b105aa153c17e81c102e1042e48585d7014e0e8408541d58bae1d2c1d8862305a9042e11993610d121fec11f80bd0e960ec40e386e71ad1029e11f8bdf03ba071c28d864280ff01fc05382471a6a035c0ea40b5a46e46b2053c00b00fe2a8c05382650519029e87c86550cc62a8c8898247069d01fe05a807f05de17540d6810b05260a340538385094e0c0a085c00719860d4434787b70ec61e3c0fc85fd02161604323856f090a338a0d6c6730cea0aea085c25f0732473205ac07f0016001c8c3833c80ff002c05e8205048e2a8c5ba83670439002e05a800b038a001c03f8280801702d400580b102160a4c74b8205034f45ac1984123a5024cd441b410b80fe4aac05a800b024613e4310800706a225fc3158399034e1754085826f01ae1a3c2b781f90a69069e00382bc801702d400581c503c5002e03f80b5000e078c0d38099028a07042a891ed0baa001c1d084f9255617c400580312412096c40c8fff21c20f0486b400b8272002c20d41a783c601fc27c80b522d60dd40d6897f034e476a0f1c07f023b001c19e407f816a06f403f80b5023a001c0f181bf0507047409180b10812053c13d84f10c42444c71d81e91c0d048e12580d6823b06fc0918d4b0432051406b8e97040a091c08e826596860c0a03fc0b5037a01fa12fc399072e323a0f5c66324e649fa076c6630caa22b203fc07f016a06fc0768247045e08ac146913904f103b600385f106a207ac141825f0f6902d6003826501da02d415181970dde0c7c7b143058a4e08cc13e819709f2398c04b8233041a127c90642a38bae241c1ba8363107618f44838ecd05f902d60768265000e02d40cb8098816b02f4125820501da09948b5837506c60a8c05a81cd04f2174a05ac3a109ee02f41db879101690a8e1ba80bd040a001c77982a3039a0c12151d2ab09f2154440c83b70f2243847ff83c721d103b613281cb07060e44343819704664a043fd82a301da08cc1468303066e4832076d2bd06a2081410680ed0be217dc4ac80a3101e369a151c26507060e4434382330ff6072c0cb85271cc64a041b48303068e17c42fb877d190a363420e82a31b4d0e562f887368723072c00383510bae12048b58375120e0d1c1b1883b0c7a180c1c4838b257a46b434787b70ec617c40228d6f1a7e0e364768a3e8717274c4ef4389848e222a1c1c265017a08141b6d16b06ea071c182d3350ba509960038265050317c41404283991247ca03fc0070505006600c807e833f16240cf852308a61c5c18286630b59097e12f804485070d442fe828284cb001c13285d5066507de27780970a4e08cc34387fb0cda20543a5836d056a0dac34982d703ee205c33542b5856a47ba1b6c23324fe390416c888486d31a44336847102e210e42d18412869b001c199c333063a3d8a199c5f10c2d0bbe003833284cb175c13282ef0fda49e4401827f0c4d0bbe1a682ee85170a2c05581d4869b001c085835103d61a3c3de871d063a0da410f85f1069901860578127073e01821b4c00703d6042c1a8868f0f6a17c412fd0ff063a33648f3825f06cb45bc1a38302869f0c0c5ba836a869b097c667856f1145099600385f10bfa09921a4c00701310af62fb86e48133026415e433d8bfa249219cc2d904560c2219ac5810ade17dc68043338bee17f438382bc86634cd41ba413182621182164c2c91ed50cae0198c6c857717f4682429f817e020c002829f057617c462142bb8106001415d85f1008a0c4c4908c2909c20caa15dc00505750cae74f87bf0e820dd41a391ad0c0618f4223855d25e90aee2f8804503964a6214fc3130575065e2ea81ec817b02f40cb829f000e2aaa14fc29f017a065c386432391622aca0cbc197017a0a7c1914197832e0c744394329845643e2191c0071182213a0cbc29f017a17cc66340bd832e02f2190ca93064224e205ec0bd053e17f42f88c9485070c8c18e8c8f05063242191cb8305062e1217cc7331d3d065e46081968227044c2a94197853e0be42fe819715250c06180831310b50c065b8831716a90be614f80070bfa1baa0c6c5f103190bde577831f129d0bce11f82f1838e036214fc29f16390bbe00382bb8be2011204cc31f01310a7e14982bb05190a0e1cc828280ab0a7c18f805485db3474534412b840a04aa0d2c02b034907de2ba81f685d700c442642dd800e22a204bc473012d0b5647385e083ef0b740fb42d38d2220ba145c24705150b4633e83f88377146c0dd8c5685930f047aa42bd8bfa1c5215dc37501d20e120c0c993030233a214fcaef0c022e1a02ac96f00aa252a141c4db22d10a06022831d24fa011201dc03b008909fe117830284df215c3ee41eba1ee0c740f54265a2b20112131c5211c8a033212fce5b0089094e8fb8d2084231a24108410b8cee)) (q (ReplayFast.packedGroup 6 0x1d2c03d8219263d018607c800b023e149c10c808900c2035209ec20504561cc405e40d58c3e05dc2eb83571f5a277a030c5270cda1a1c11987fb0e963abc03080d50ee207ac345411f8016047a094c13d0aa20cba08bc05b0aa60ec42d1411588de13ac110819881ab11cc06a4113837a03fc082c5290cda1a640bd810524e60c1a07fc00b0d4103e60058b4681ab19a4332865b046649fc15a836a817b08ac76d8b431c81009607c8dd28017002c01285f10bfe2162012c025000a002c923800b017a17fc2f8831f12a1032606c863d06c60acc18140bd801602f42ff85f114a902f6179802481370c0c11780d881331a1c11985d5112501fe00382c480cb1e3c3b184850912191c794405b85b20ca2023c04700e2233416c823721f1011e2838689022602f413381dc804b009400585f10bfe001c52a40298cda13bc04b8807221100960058b13002f0c74923400f97960112005c907002e003c460800700160d4401280290136385429b4029801e001407f802586a2002c00791931182082404c8025002e041c00387c302dd009600b800f0cde002c1a8890d00ca14dc884800f002e243400280c8802f003c0028017001e23048c9805b0cde0094014809301aa011c08a86990a4e3bba012c00f002e06ac33988c10412464c02d82cf000e19bc0058351022e221c42f81150a5600943448f3b1d5e14dc10b81a2804b041c264802500fd045e00b81d2822b005c07fc00f0193001c1294017801e464c09488c10412041c003800b06a2241c04c80170dc2092a04cc11700b60b3c33782dd01d6097439d82450a6d005e00780070319003e005800f03da005c07f800b002e02642e387a119dd026604c800f038a005c1a8800b022a04dc1ba8145039a07b4114861f0ba6002429186991ce217dc064411586ea19b464585370772476a04cc00f002e002c0f680ff01320a4c00b800b11a5026600b800f001607b407f8115001e081404c81a71d2d0456005800f03da005c07f809906ea08141af81d1266a379204cc0170016003c0f68098802f003c0e580168033025c29386870229005e00b800f001607b41b740178016003c0f68351028a005c119928106060d8c00c81ad21f2188c3e041ad8b0609ec95e84f1216a09e485e85f10ea50066007800b002e08cc181834703da0d4405385f712b20e5434785f10f6a35ac6d3922b1ba1005e005800f0bee005c14882f2802f005c0f6835103f206b400c82f2835b21b40d682ab0d1e443419a4017828a07b411681cf0a4e398c40e801702d6095a00bc35103da12040a2881d09821a3c3db878f0bee1efc3a0852703f208340ec856f0b020e4c0b3801683b3372c6d191f71ac9073e0f68812828b08ac102824e801f0a0400781ce822b205494882371039003e08a800b0466093c106800f120e172a007c00b022a08cc1a6863b0c3a05140168343001e26f20a2c115069a002c11982550c761874404400f86d6003a09dc3ff24be469417e855f0caa300208ac1cf00160ccc31d8627265609fa085ce97021608bc15683028217035c10281450216045441d80310af5042e1b58c01020b198c32a911280e3149c722406180f20182005c1d9000a04ec08281d90d0e042c03882cf00160c242cf927904a50766082800b126e0764038410580e2081c0f788c105ba308408281cb01a9081e03881ef0f86464c094810700160d440b7d2b702de19cc03fc5f10d7201fa0b7c21d0d7219dc2f88d6e80ff08ec55a4071840e00140b7868904a2081c167915b2326002c12d813b12f613ec03285fd00fe1884190852b100a01c212dc88703a505be103800504a2002c103890702de13d426482cf22b6464c09d868700fe0194310807104a717f4190416f840e0b3c8ad919300b6082445f888704a219bc005816f02760ed427c80650c41094610382cf22b608248c9805b0cde094416e8c0101d608e400280d5059a0974710836a84a3241c1039193022e04a4167915b0412016c083866f00160d4409d86870ee211fc125c24b0ce619dc561424b905a1a3c2f887b70f7e1d8c3a0821d0476094c68b423ba302193c55d421d8fb22ae2103c10b00160d4448381ef126e0dd41b18347129208ec125893b040e17f474f91ad0f7e180c3a0863d088e20ec10e424b868e0d8c1a8846f1de61774125863d01e220ec22e424b8c0616742a784b5235908ee4a4893706ea0d1c483816f1d3e1f1c8d687bf1032180c3a08ef30c7a24ec223883b0bfa08761f78aa883df002c48381cf03c70dd41b182f0839f17c41c3413b8016177208ec1c70ba5042e00585e081ff17dc4a2831f14d901fe167866f0d0e24ac90680ff0b320914310866a8017002c03f810b0baa241c09d811d02f307344088374823b04740bc8d3501ae073a0bcc00704de19d42b7835103f205e431584db073214d43474179841a081400380cd09d225fc23181788277175400384ed05d607240df826301da02f414682c124f103b6003820d048e092c87c825101da04ea085c07f021607660e6837506c6241c06c410b8bae01fc0058007057a030611984ed06062a8c3a381d880ff01fc08580c106ea0d8c483883b0c7a175499540c1821601fc0f180c106a225ec1ba8347000e1e440f740c1817a01fc08581e306ea17548b5862904f60bd410282470496030499a897f0a8a) (q (ReplayFast.packedGroup 6 0x175405d403b8ce6046c18f803b177d046e4e59261139103f6964800b0ed2002c2fd82f681db11943e587cd0ec61d242438f25179901de00580768033072c00c40bb90c6029a03bc34719f202ea012c0250016178a012c02500ed02de07681dc801f0c7c0074025a592009400b408f996a0c745d740518fde3a7c3df8741016e011e18e810f05f232d2012c0251676011c2ea8233031e075c02885ca808f009496484e106a2002c023808f037a082c08c84fb06ea1ed43df834721fe1d046319199235a14b40948146811f2c740058b3b004a023c5a085f51b75023e8b592c909c20d44339808f08ee05c48a28c250a5a203a047c3511d3e1ed487f800b047e20ec31e86031e062cb42fa8d7e808f009496484e1008e002c08c835104161efc3a08ef3011e0c7c05bcc63175d023e63189ba804b009403bc00b1079009608f92c9011e005c11985d50d0e063c01281d722da0ce403b821a811f4b2427083510016120434787bf02aa04fc04787df024e12943f9408f86a2138434787bf0016023c07e8135094a046a047c08f00160d4434787b70ec6492492380b711da2ca42fa8d5a823304645e3408f8a3a070488a83750aa214441b1808e827f0d4427084810016052409f41559de6055200bc0170f550556964835109c212040058155027f04fc3ef4155a5921204270814986a2002c8b58133037a206440741338d1e1edc34d8133027f1dec40741339ac228d463d8ea91b09047e08f800b15ae4b2408f8133027708cc1a884e112b21a3c3da90ff001636fc1b28d5c8267047c964835109c2256434787bd0e3a002c6df8db11aba49846db412d8cfa2d9c3e7926081db1a44336851b01d904ae0878bdb02a903b60768e4482533a6c632930a824f2e5464f401189c23a7c3df87410021047e3148b3a8233274418f8dc08053135c29980290e921e242ac4117907610c200aca35178e043c698400b802a002c0c2410d947a043c69e4109821e2ada07fc10901c503e628e820081db11bc21c877681c7038c17481f905260a3404a8259033a2bb441840e38e421c8c39686f71062067412c919e813325ec27d8098802b005407c837506c60d9c066409792f613ec04b40cd851e0a4c0f38228819705dc2eb84f901ee43ba032c23326c21a1c2df86bb0aa205742874019800e01943fe850b003204ca05ec4f90aa206ea04cc1770bae43c204bc1770bae416a044c5d702ee13e407b845b00c243aa032c1c5019900d604b853f073e04b424c4015802a001c00585f10f3a011200cc2db0fc500560058517002a072c00580150032019401a82d7027e088c93c40658fd6006601a801500ca0064005810d0112170432087090c76116430180990d1213b411a813a8133171404c4089806a019407c80150032022407f80b389da0bac02d92790e12341c076828c8113002c00c801500ca00d40868007011249e4301819f043e0e642f880990ade02cc322858f0f2e1e3c3b1858123960b8c5d440b39ada131405e409999a6359c6e68c810696440c73e91ca81130e6406585fd247e33ac6818b8d18b21194262856f2619019604c803480c71754384401583c60052012c0070d0e065c119818f0baa075c3fd8024802b002c2f88da90be2001c02280e3001600d4031808901f200641cc856f0b8a17c426b8dd30cf617f405980150216019463f8a3c80cb1d9c388858103f20b9c06b8293091202543b586f9033a28f200ac0650f0e126c0a7800b05ea0e8446788cb002a16043c9872b1f2e31fc6768a0f0a3e3a9c08ac52d0ab100560fc82e7002a0a4c101903c81c7002c01a8141016708cc2ea923d06064d8443f836a815f08cc2ea85cb041a093a031c0630732022600c800b0219018e0058019006a043495e8099000e02cc2b780891776018c6aa8daf00ca119488183ad0e9e1dbc3cb8eb307ca0f8c25483f10b221504071861502bd02260058019006a043495e80990166001c2f88d6d0b8a15bc232910322ce02bc3b3872b01122f62059d2bd1b4a359c8b387630f0e02ca04cc687046617542e387fb00f201ec4108098822714ac05882830136438a009c057002502ce6b380b323ee373206ac74b049d02f623281e0815f135c33d83ad0a663aca044c7110111026e35d86df085d02262c082e30c9500560ff81fb05c639e4234846b002a0522014c4d708ca14cc8ca40198032072c00c802901fd00660058019006a45ac09f808906ea07b44ef83630712274a044c089014e0d8c04d40a790764c4406c409b838e026a044c0070d0e08cc0c785d5014e1fec12a802580f2086c3b880331379006601a8025003203fc0388527022619b4003800b01123abc06a4089800e04a42a8854280c333d42258daa80330094119811700c200d42ea8c130031018607c8025024e04643b8806104661a1c089811f0baa051466f886504a90186343866d0d260b5c0958834806b002c0ab402581f203fc2938219004a0c547d292a308ea02bc3a5803500c202f2012c0ff0a4e19b4757802480c3069401a40258016018407f80f9011204540898007004a03562f8804523ce374c51e8d6d1b1e0354643402584320e7c24f80f90226001c0058c57098205bc0a28577106619c42f88025008a479c6e98cd70eca321a0b7c28b069d0356265846d02ea060a044c687046617543fd824f0b8e) (ReplayFast.packedGroup 6 0xa140f440999ce639c434c409790763e0a047c00b053e0bb2044c15103d101fe4618bd680ef05046d940718016213a037c00b032101b6341867b189100d6003803480cb002c31c406380161ad2030c00b06022ea46588c1880b71b1c04f405597ba00cc193405180161922027c00b0485011e14f8adc80832a1473a8a6e8077002c53a40378d5a18f201ac00b02d100a6005829e801f00dc14f800f0ef63582013c00b0e7d0096005869e803319541a24017988217c461940118b3a0eda007c77b019d002e429800f0022005c0058693000a3084075823906d5002e008800f059e19bc00b91b9001603ac166807e802f00440d4800e8017003c003800b000a005a008c00f000e002c0089193020e2b641a88abf15b60c8c56c4011801e0b3c0088cb9000e002c00bcad90fee2502008c005001f003c00580110016003c1ba836305e201ba008c91f15b1003e0058027001e07140df831a801f005c0128027001e002c00c8351006a0c6c3f782350182098c00887df09b600a40239160806b05e40134019804a009c00b800f0016006418d80c104c6056c014c1c9046a1c2493c80b304820b0462d40198016072c0cb916b0032273c1088d2f09ba0aa2013c029004e0d44012800f002e002c01a831b22ee02bc08584e10efe1c3475687bf0e824b4201ac02906ea070440840298052009c0058017004a003c057877f22ee0d442708ead0f7e1d0401a92d10e1900d600580250052009c1a88017001e0c6c057877f22ee138475687bf0e821a2403887df0022014428e81151d4500a60138351002e0094005837506c600a40ea81c710760322014c375068e04640e8812f01e202d2013c027004a003c00b800b00520c6c08586a08053002c1ba80cd0162056a013c00b1466009c350800b004a005c007831b015e36cc6cf8bc500e200440928909021e00546c1851d1d4e36e4296870a802b00546314027802e003c005837522d60d1c63c8bc51466009c05b8d2f021e038a013ca33068e03fc4e740259026055c00580250cb21fe2012c00f00b6005c17f823f04f2379406c4015a3124602007c00f002a00d41a8800b004a009c01d89090e1a13443548e9f0f6e1ed43b190ff0eda4b4c093866d0a4213bc0df8eaf02c6023c94992ff0c061eb4014403b806a002c0078025004e0054268867706a2018c93c80290c060eb44848e9f0f7a1c742c9821f033d00960bc8015806a002c012802706a200544848677099a2352012c035001e005c005819706ea12041a3803b03aa009407b81190fb61eea01dc00f002e0dd41b1834703da065c01a848100160d4441d863d0c0600ec95e868f235a1edc08c8d61178e36d46988763037a03441c6403b86c645ac1c4838a806b003c0058bc500820c6c00b80351abe24246dc804f002200ec35084650cfa002c0df80630e1228cc6d985c1021e49842588486809f002c027801d0456081409e824d02ca4d22027c66d0a4213bc0df8eaf103a28cc4af8c7902c61ac46c14041802e00d40058bc5039607141ba916b139e28cc1a380ff18f100d6005800f1abe005c6cf80411212003c00580171b3e357c020867d0a66013c03b8034809f002c6af8db30016367c29984cb0016367c2ac878521fe2d9c6dc40418016065c1ba8dc122060d1c299803589962cf2008c1271a5d003e4098035001e06fc00840358016003c00881cb004e00d4484815706a21fbc09388b1021e3d8a01dc8a500d900d600780170022072c0fb800f002213bc40e822b0016072c01386cf12120c0c1a381570efe13448eb40118016005c0078011037a14ac058809b002a009c2658283020a13c401a8687046616ec3fd857301a900d60058027002a132c0bb8113075a00a63bf8db28023002c00886590d9d009e3f98d5e802b45dc6cf40118016009c95e8015250200a401a80111b0236746968bc3146204ac63b4029a5021a1c11987fb031614748838040802b00546ce8d5d1a5a36fc0148db0802b05dc95e803b1b82358400a8d3109024d6a01dc177257a13c42eb804f0076182c31990f1026243aa027d2bd1b3e357c6978a331b6614cc07692d4804f005c007800b004e1a1c11992810ff60da401a8157002204ec6ce4035801637046d0820f1ac20d4433b81328023002c3bd815706a200d40088d4e806b1dec33981f109a24ad46cd40278016175c0bb8145103a009c40f8d5d1b7e36c40968db6804f009c42e84c10c3e05dc2eb8cbf0d1e1ed487f803b076e00d201dcd991ab214cc00840358c1648ec8739085094617bc6ad40278bde36ea007c00b063605e40074025976e270418f8d9e801f009400580f70232003c0138837068e00d41a891ad0f8e180c40c851f00c900d66cf8d5f00c20b42013c45b01ee13e42eb8177011243ac07d8768801f002c00b831b023203dc27c8025032a09ec058852b1d2e035c0f380350246187c3d085d702ee026404e800f06ad0096012800b06350096012800b0232009c00583510ed207d474f87bf0e82013c2fc8180804b009400b827b099204dc27a837100160bd449380970b0608cc8248299044e3c2c38d82bf01b60742012c017060a002c01283510ed24aac3dd820b02321ef438e803a804b005c18280bd0a9a00dc0654017a592005c01281cb2592002c354800b00de4b2405d800b00a902ee01280fd0e12)))) (q (q (ReplayFast.packedGroup 6 0x10e02185c1018a095c43d413d81e20e12099cee30cde0a4c08b40438086031409f81430bae17842c181331c0e04f46fb83bd07b637ea09ecde71c0e1a5c33683a10846102440282931bae04bc05084550d963c2c06c8f4302770ac46f54133818a04fc0a185e10bae0f6c336866f026604ec09e41439c1e3b8c7cd805d027505062d884b717b9010e021813f81e209d204cc66d09f613dc2b08fa080870264062866d0cde04cc0218e07027b3dac1e08f550742108c2048e3b050a005c0f44043818a19b409d8df31bf60a6c03583bd1bee0e8420b8423081237fc6eb843b0086037c142821303721b44705413b8cda0f5c1e58f4b0742108c20482931c5e0a140f4814f035d04ce6f38ed107963b7204cc133018a02641ed85e0825f19b40828d148133383c7cd805d8d2e04bc36f8fd9093601740b08098826738a42eb8e0f0ad63e6c1e5812f22423dca025c1fd16fd00f601e8df70096379a098c80d11c104663cc8214818b19bc09d811f023237dc0628137016e018c2e78f5d0262052c7b041318cde04ae31680b6818b1944326802f1e960b541e580c51ea90466336866f00be3f6408c8dfb027a0c9413d83a10cde005c204842302610466095813f00be3f6434b86510c9a19b433783a1100a04cc16a8847023104ce3378e0f24ca211c099413f8bae05dc707412b8cda0e84337813d064a09ec02f8fd9002e19443268409084607a41e5812b1c76031416a413d80be3d0209dc66d0cde032c08f8137839638a209ac66d0cde032a099c0b70b9e018a098c1e91c5d00be039812d005d04be1f083d71eb900f601f803d1d9d04b60968f851bf504b61df83cd1bed04ae7218e2f079a375a094c3d907a2380a093cc7d1db9048e337808e824324b47a3411f8cde032600b80c911b5046e3378b008233018c2fb80b6822f023c63e41159bd637ec2c58e12822719b41e983c71e9601a41c085c91cc1042e298846710ed041626d8104821314940df8bf08167486405940eb836e03aa083c4190c79041627091908203068445340ff8ca2170a013c027033503f601383ea81f7009c9a940f7804e3db2076c02708a103ae0138df081c7009c36c40db804e494206bc00b029903566e08a331b3e0a8463c40d3800a023a068c00b062629f2067c10914dd032e03183990a1102f67358ddb02b2392a013c00b019602f4013831d10c2001c41140cb804e0c5c05ec0bd000a002c013829f112e0c4c43a40bd817a219c0038826817b009c0058313111102ee0038016813b002c32f4027921e17c448e4017802e0c4418c8026802f027418f8016813b053c064802680c7018c04e8bc481671f9c1d340a7801630ca010c40300410106020800b15422a0c18b8ae6814b002c1ad409d8016237204bc0f10139024e05d8bd68123002c4d3408780161032036c00b1855011e00586128083001405e8ae6805f3dcc1e08f5c8037002c620401980360064009851d0d22061c017401380321a4428e89e300360c940658013020200be34c86550eb9004e00d80190d2214744f1832513be004c90c842880274864009842e8033147401780190d22278c59283fd0202010200cc7e1003220ec01780470d2214744f1806d06c200ea00cc51d085a10a4017801b00321ec431e8641010e167c2c180f301b6455c34886290d3202440498f7b1e363bf42f489b68127024c77a83c71bd5024e0ed8299044a3c2c38d81b31bde0f1c78a40919db20d546f3406d8d32195419f40478a3a011c38485ed0c7619043e4883a808f00bc28e85d5008e289475788050caa0cfc1b080a6808f00bc0238091010601b2048c5d50036006428e808708a6115c31b85ed10520adc41d4087a6221ec200cc18700324b9a036c01b2591011e01786910a3a278c592850d0083006434c402f8d22277c28e802f0036010434c8655170209b40e183fd0caa2e0400e826d012220ec1d3926b08610106348850d0d3219bc592402f8a3a1a4434c80910036147427e84090ca619bc3368a872496143c0c4833b005e3e0c217845308ae20ec42084a705820a5431d85510936010431485d52242011c77c8e231dea3b1c2c686c70141011e023806d0f3638ba036c1db00da1c0c38c8ed3246a391a036c6a724aa16340508e32808f3b9476a8ed108861c7a020c49b0ca2193432a866f0bba2c2c256830d008239440b08edc808331f402382ec805f194c543833b249600bc2298457225100be329924b003614743d8842901a60294336874504e5006e483801b05260a3405582690582048200dc01b0a3a1a4434c86e1120e277c065802f04d20a2404b402f8caa241c296828f067e02ac1a382fd0c7a18ec2238453105215e401785d514e900be615808300ee01b404387951629006e065851d0d22143400d86990caa0d041a283850156115c020401b81960ff428680930a3a00bc00d82df02a60d141c2826901560a4c08b801b0d2202ca065c0cb0a3a46dc28740cb8dc22c92020c28f052610c413586a4802f002c00b4027829e009c0658040819b053c0138041800a0102065c007226d01be14f806f0193002c14f8638818317c462040418016223402040358016361c1ba4027806a009a05ec00b03e502ee0148bc2816f002c1b940b5801625a414f896080df001c03740b382864862057c33b266902762b2845c8137) (q (ReplayFast.packedGroup 6 0x59c000405b8812000c02086970ca63e242298417084603847bf8e3b0072153c27e80190c0a16340ca805a80bf162c03b403185920f5c1e58f4a803f19b4337808f13da4c740678e6a801f3d5472f84c502c1000e018801f008218a4326866f0ca6003c25c8003007e005c08f84ed1a3e04d41b881c701b20a540634055850a0222001c041003e00c43268653001e12e47d080550936000c336805f0741000e070866f002e002c74581b703263bc40a08f61053a1114075800301f9017e020801f08ae003c326865309723e8408f84ed1a3e1a5c336866f22420dfc90c841707b6143c01d808f037a107c06b40558cda19bc00b832d081201547ac87e906fe486471f809b1dbd0156337801701c218a4336803f07b201d47d186c50c6e1acc7d3829d058e0dc4065400f8062007c020800f00aa3e6402f8f6f0cda13c41e0845307423d6202fc11f001619b436f84f11eb2114c0e5808302050156007803107963dbc36f83d71eb1003e018800f00aa017c1e58e8e80bf1b7c1eb8e8a80ab003c00f807f1d31003e018801f008206dc007849d0946002c03f8f6b03263c0402a83f30c75003e02f86970cda19bc329811f0016018442981c706ea003c278851102da15e451c405f80be072c08f405f8cde0182018c64d0cda19bc3298e0b1bbe017c70384b9093a00c404992bc80bf007c02f807f8cda15ac278405f9c16007c7d0805f09da047a02fc49b1bbe06dc336866f09f6347c0a781670f22376c20493390dc61ba492a91d100be37dc06580f106ea04f406c8def056222e46f5405f8cda1fa41bf92191bae02846f340318cda117a00fc01f1bbe0104320863d003e00c474a8fa101e60f4c7454031803e010431e86410022377c74a83c71d1d007e020807f0c8218f400f8011006201f402f866d0cde047c0458e0b1c0e030c6fd408b823e190431e80110baa19b4337808b078e3e247c680c389e2128c049c1cb00c1022e08f800b0cda3dbc7b581b709e2064c0e48ef50566090c0618033071d01f67a58f51078e37da018c0410c8218f400f80110cda19bc1c9808b09ee13c40e580ca803f024c00f81b71f1a0f4c705401f8d2e010403f86410baa3e84632863d01e610a40498ff706ee007c01880330936019c31480f71c06382c6ff80e5081601f414a8299009e37aa03ec43701b6038c076807d07ea17fc2988cfe81ef19b433783d31f1a3dec21e80b91dfa03dc0a781510272399a049c04100fe18f43208fa11fee007c018803301e6126c2ea8f511bee3d6421b81b7012603dc77880b98566013a049c66d0cde053c0a881391cbd01fe337807f011e2b6203fc1230309017e34b864d0cda194c260856d09724af2021c66d02c2126c95e40418082024c126866d00fe02e46fb817d0742010c70186970cde486402f803306fe0e041928dfb085a15ec1e188b51c0e376c034849b09e2158c6ef84a31c1502e6021807f1c0619b433783bb07a237ec70785d70b3a384c318800b00a20e6414f8d4080ff024c021807f1dfa0a6405c8f5102523e442eb85831ea200fc070866f002e01d435e91e3044e0bec74a40b98086024c03f8efd01c21a5c336866f074205f408b8f67079a3e442eb85830172486402f803307020c94216857b0512210478d8e671ea61adc3d141178cda024c020837f2432093203fc0930cda0f4c1e383df00fe3c247788ef507421fa43a680f30812388c7638f0d053a18c43cd407f878e0f741e980430cda19bc05c89230bae160c08b8f5f1eaa002c08f859d1ec218c405b8051037a072c14f913500fe397a08bc6970cda19bc1d0817d2432017c3a6803307020c94216857b0512005c3ba8f151cc23d4c35b835881730104049824c8083010402180b9022e04647c385e11f2104662f08922822f010402181168173010402180b9022f380c31a85e11c1d02e602080431f0e050c2f08f9102660f4c3f48f5c812719bc04980b90bb22b4c72481191dc60a3408b41198cde079408c40b98172024c13b404b80960ae405b40c5837a49aa025c66f0096332a05cc00b03ca091c0498655118e0c2c1d986a301060d5c0904093808619b433780c5027e051405c8e0f1c0616942cf82471bf6384c1498de7077618c408f8df7012602dc0be805905ce06f43f840b9828a09ec09f80430cde02e42d2859f048e05240a38f95053a005c48a83710255051e33783c71eee0a743188017122a0dc405b40b9808603147c881471f5616c405c41478ca21934301814b0b6905160628043028e05142d285b11f223eac0a5c14b12463b8a0a5c631053a19b41e98f5d07421fa4204879b1c8505160218147027e031405c859f048e05240a28f77078e3e520a4c3551db10516336866f028a3d9c22183c1002e3d4425783a10d7a1afc204874324aa028471b83a31ef61b5c1be83f70bd63c6a0a2c66f0289051e09f80c5008619bc7078e030b3e091c7098de7028b18c402880291695050e02185e1017104fe0a180c5008616942d88f91027e3eaa0a1c0c50086050c2cf80b8828719443269212827f18c402040c5808604fc062862f0c6a3e542d883cd1ecd031609f80430cda04a41e683df1ece3d443d285b107421fa402f8f95081238dc0628ed8827f010c3368e030c6a04a41e28df71bf60e843f487a50b6210246eb805f1c26379c062c29d0f35) (ReplayFast.packedGroup 6 0x5c07786ad003a01e4014802722823b72014c1650001009e000801701de1ab400e80790492009c43c816b1d323e647aa8e6b1e020bec0db813506e205ca013c0170002450400b800101de1ab400e80270bae18a40068f9f1d323e6471d829d088a019c0db8084803b0004026808110020074011c2930cde002c047803b01222a1456c8c7d006a008a013c001002e0034328864d0caa09243f185d50b7e047c1d58003026e000403985c1002e111c1f387130f7a19bc09a8063014a17c47788e8b1d3e0bec62040178002005c0b5811e802f005c006863d0c9a1a5c32886550ca63e7c25c856d1f323e247b5863101461aec1694017801a0eac7d0801724ca009c7cf8e991f323e6c251858502fd009e1d58fa1000219b40b584f6802f0eac006863d0023000432685e1049203fa006c66f0016047c00681cb00c60a7c000811f001a19bc33681cb0a12004401d807b00c6002c17e80d9056606c4060400f800244ec8a6800e802319b43378df902121e04152400d823e00040b5811f000219b4337800d00f6004400b806c8023047c000800d00f619bc008802900c6005e42980268023047c000800d00f601e40058017011a009c015801102360a1c76e402b8002047c00680790cda19bc09a80631eaa17dc1d083a70fd202dc05884231ed61dd43208e6b01ce01a41d68076802f047c000800d00f601e4328864d0cda19bc71d80170526486c1228f9b005604d40318f550b8a1e942dd80768057241c08f8001001a01ec013c2fd06e9005e000866f00223b741428af505ce45347354011800219b4337921b064a086c7cd83a700563d541e88135108e3e22006c0010cda19bc026868d011e0a4c98e81268007000433690388003000c0088001001a0f2c1eb83dd008200bc2298f6680070044000800d000601042b286410c7a03cc7a2401180021304336897b02da000400683e10c9a130433692bd0ca612ec02e810512f60104337806d263a06f43ba911e801b377c00680010082190431e8e0307860f3c6fd80f31bed003600084c10016000c34b866d0cde159404b92bd00da303440288df06ea0bec09d40018006010433680011c0e00446fd800d1bee04b41dd83791c1e380c2b0863709e2347c6ef813506ea44d41ae813d1bb60ac46f7804901ea37ac08a81de801b00046ef866d074200040208031007e00342118059074618f470183a701ca005c0138299052e37ac04e8dee804f379c6ff8433008218a401c804f1bde06cc99586b3004e37ca027c033055e09ca01ccd3505820a3200bc66d00b20e9c02083a1084618f401c8697100a05f43378325048e02ac05882891bd6005c17e88411bde37cc4758dda801b00fc0008031007219b41d084091c0e00446fd80410c5219bc6eb80df001a18f47099279082e026414e844309e237fc0a7879b0936379c7159219064a091c6f18033051e37ac05781b1054d00366eb866d0742102402086290d2e18dc2168381243202cc0068de6807f000433686970742201470380111bf601ac02086290c8218ec20b842308ae37fc6eb82fd0876037c6f981b501f500e621a85dd1c1d00c6018866d07420104211863d0c3a0d9a018c66d0d2e0e84204800100060104337803124320cac1c085d5085a18ec38484570c3a190a018cdd7008218a46f38293001b1e6c14c82971bd61b5c6f740018cda000400680111eaa0e843f4837f081238ec2e492191d3239ac02a8edc8023000c02084ad007a158432080110c79003600083d300720f64001804101c200c4229803d1f3618dc7cf829d1d3200346328fc50b4a3aec9928f00801b000c00083d3007201040188453007a0f647cd804f1d32126c31b8f9f053a115c20480e1007e18a4336866f1efe0dec09a8371001a4514063814f02a21ca405e400d887e010431485830b4a1d6478085eb001a3c7c1c28f3c809f010400184530aa100f633684ad09e100e600180410c8218f47c484ad002100c604b80028003000c000802f07a60f0404b8f66805f19b41d08003012e01f2000c0030cda0004018803907a60f047b3856109f60f04020802f07a63d9c31b8f77053a053c314803f018e0dc409a4039806200bc3368003008201f47a5856101c218dc27884fb1ec2126c0a7829d08863a2c7158eb1008218dc7b0829d029e10240018629007200f476780c70f360dc40808e2c8073010431b8f61053a053c07080030c5219b433780391c5a015c027827b01620b0c8d4871b1cbe1b047e0404f80ae3b0a01cc697012a3f1421740018812000c336866f00023dac01c8561084613ec717814f03d209ec14283af1da100e6070866d0d2e201402086410c7a00e427d814f1d1e016c2168059074e00cc0278ef50b7a3ccc07482fc809f0acc2cf804e80b719b4278849b02263d9a01cc56300050006336817d00060f1c02d85630cda05f41e3805b081213c427d814f00023a5401c8f7b07020e8c90c8e3701363b6201cc3c7008218f4336817d0d2e20141f4842d00b20e9c019803901c2053c32a80b91dfa43e42de8f390f5e071c17e40398006010434b86530c3a153c06c801901521812000c66d02fa0f1c02d80030082000400c854e8003000c88e842301c2105c33684fb029e05f434b84090ca613f43028195000238cc01c809f0d961b0406e400181c2053c2c687570d82))) (q (ReplayFast.packedGroup 5 0x2894350402986e201c4003806280030004638402780024bb2012c001188d008e0009112803f0004695401d8002442200bc0010d31004605d80cc801f020c008800f0626202a008c017002201bc009c11d06ea071c1c240118002005c008800f053e034c00e81050aae19cc00f8023107e0dd41a38b3d235a14b4298860300060024083801301f1008e002800f053e011c2f79258803f0a7c8ea401d853e004400791d5053e0014270801d0ce63bcc001853103e2014441f880e803b0a7c2ab800e802f001414f81bd00c90046002829f0021003e14f80051eca001414f800f25dd00460e58064801f0014069800f053e2f1c05f804506ea065c1a39223177d003e27384e1016a072c8b840038b66002c001800f053e306a007c00f000e002c14f924c801f03440028a64801b00041724003810e000c0038aca8007001400580071531000600b800d000219b4001863d003a003c02987a5002249940bb8f7307863e4200ec003023e005c00083cf026a072c8a680431ccd003e00680030c7a047c3378f511ec2008c31881cb016d000e08f80010cda19bc00e8003003e04d401d850900f2003a00fc01d000203bc08f801709820034326866d0ca6214c1ba81bd039604dc8a68579003e4af422e863b223e05c4970401d823e005c260864d0cda194c00e8025142604d200ec00101de005c00686510c9a19b400e82450daa16dc31d813102ee01dc0888faa803b00048d5866d0742014c077801d002e0034000866d1dca3b441e48ee3002209241f692791d8e041402f4025823e005c00680010cde3d2c1e48f5d0022008c0e5803b0492175477880250b163d82011c11f002e000402181651cbd0076005811f002e0034336866f074221e4149812f039649e4041804b0235005e00680010ca2193433780171f3e00740118f9b02ee18bc2da85b7000609147aa8edd0afe0142011c01d002e3a640068f9f000219542f080110bae09243f180031e023d5408f82fb026a04dc38086311f11007600680171f3e0a7474c80010c5218ec31e803701de3b7400e82491e02047c46880791e161c6c91a8e3b10f23d5409a837104c2031200bc017001a000401180270c7600a400692650c7600040bb8f911ee60eec3558f5c805303bc2b08460804f008c0068001002218f40b58098802300340084023802e003400086970c9a1954336866f007a20946ee8ecb095a1584214914309ee18f4019802d0396008c11e83090106040c7a88f610c6202da011c00d000219342dc8245004e01340114027800201ec11880d8802f047c00680270c76005c000866f02d63e7c7cd862f026e02da013c11f0002) (q (ReplayFast.packedGroup 4 0x1c0224001801e0002006c00f19ad00260078c40800b003c5714003801e003464380170006374c0028da90022003c6e98017000a23f46d48003003200244bf802325ba34f2002c00503960322006c00f002e000c6e98013038a36a447e800d1a12462c89c8d3c801b0034009c00f0d26005c0018dd3003e00746d48013003634f426b80148027003c00980450036043200fc00f0d41006e007802a802f003c3488001002e14748884019801e4b22009c00f000e2b8a008ca3d0542006a007c00b001d00260de80090fae0042004c1bd0022241c70a837503820bf400440118d22000c0e283750a7a02b405884070a9e0082000c0010052332c00c81cb0059000600c82e10192000400180110052332c0058c33037a0352000c0131abe367c00c801118f237040008a331de634bc87d8353014d004e008800b1866007c06a8003004a002c00f80291996004c8fd401f802231e46e08c3306a619fc6cf8019059600048c380031a5e042c8c687cb0e5e20c42f38db8803300c45e240118032004401880291996072c5e2801f1466000c6e08d9f005634bc08781250029007e00f800d004d0066350801902ad004600888da804f37046cf802f0d2633f4013800312fe462c6974031800e2b62017c5550a5a14cc43784051abd00b617080c88057) (ReplayFast.packedGroup 0 0x30be20002001c00b0012000c006830f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37138 : (runProg 6 (evenMask 217) (s37138,get4 s37138 0) p37138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h36 h46 h54 h64 h75 h79 h80 h88 h94 h100 h103 h114 h117 h124 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s37138 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4072,Z6879,(R u1 Z4 1)⟩,⟨(R Z885 u20 20),(R Z4960 u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1920 u103 103) u117 117),Z5456,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6008,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4308 u124 124),(R Z7287 u75 75),(R Z190 u100 100)⟩,⟨(R u54 (R u24 Z1080 24) 54),(R (R Z5098 u20 20) u117 117),(R u54 (R u24 Z1080 24) 54),(R u54 (R u24 Z1080 24) 54)⟩,⟨Z2136,(R Z5579 u124 124),Z2136,Z2136⟩,⟨(R u57 Z3032 57),(R Z6184 u75 75),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4670 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,(R Z5220 u124 124),Z1385,Z1385⟩,⟨(R (R Z2316 u46 46) u61 61),Z5744,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3498,Z6434,Z3498,Z3498⟩⟩,⟨⟨Z625,(R Z4825 u127 127),Z625,Z625⟩,⟨(R u65 Z1692 65),(R Z5351 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2584 u58 58),(R Z5825 u114 114),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3754,Z6660,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4130 u20 20),Z6900,(R u65 Z24 65)⟩,⟨Z932,(R Z5027 u124 124),Z932,Z932⟩,⟨Z1961,Z5485,Z1961,Z1961⟩,⟨(R (R Z2873 u117 117) u127 127),Z6048,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z270,Z4358,Z7598,Z270⟩,⟨(R u7 Z1143 7),(R Z5124 u20 20),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2204,(R Z5613 u117 117),Z2204,Z2204⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6226 u75 75),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z478,(R Z4722 u124 124),Z478,Z478⟩,⟨(R u28 Z1413 28),Z5270,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u126 Z2386 126),(R Z5770 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3563,Z6480,Z3563,Z3563⟩⟩,⟨⟨(R u80 Z680 80),(R Z4862 u114 114),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5384 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2647,(R (R Z5842 u114 114) u127 127),Z2647,Z2647⟩,⟨Z3818,Z6700,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4197,(R Z7049 u75 75),(R u1 Z40 1)⟩,⟨Z968,(R Z5054 u124 124),Z968,Z968⟩,⟨(R u7 Z1995 7),(R (R Z5504 u117 117) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2930 u88 88) u118 118) u128 128),Z6092,(R (R (R Z2930 u88 88) u118 118) u128 128),(R (R (R Z2930 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4453 u117 117),Z7771,(R u7 Z306 7)⟩,⟨(R u24 (R Z1204 u20 20) 24),(R (R Z5163 u20 20) u124 124),(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨Z2242,(R Z5634 u117 117),Z2242,Z2242⟩,⟨Z3353,Z6286,Z3353,Z3353⟩⟩,⟨⟨Z500,(R (R Z4762 u20 20) u114 114),Z500,Z500⟩,⟨(R Z1496 u94 94),(R (R Z5302 u114 114) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2420,(R Z5786 u124 124),Z2420,Z2420⟩,⟨Z3611,Z6592,Z3611,Z3611⟩⟩,⟨⟨(R u80 Z798 80),(R Z4883 u114 114),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u36 Z1822 36),(R (R Z5404 u114 114) u117 117),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2666,(R (R (R Z5862 u114 114) u124 124) u127 127),Z2666,Z2666⟩,⟨Z3866,Z6741,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z87,Z4255,(R Z7224 u75 75),Z87⟩,⟨Z1046,(R Z5078 u20 20),Z1046,Z1046⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5558 u127 127),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u121 Z2959 121),Z6142,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R Z4584 u124 124),Z7827,(R u24 (R u7 Z340 7) 24)⟩,⟨Z1288,(R (R Z5187 u20 20) u117 117),Z1288,Z1288⟩,⟨(R u36 Z2259 36),(R Z5711 u114 114),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3422,Z6392,Z3422,Z3422⟩⟩,⟨⟨(R u28 Z562 28),(R Z4793 u114 114),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1581,Z5324,Z1581,Z1581⟩,⟨Z2485,(R (R Z5806 u114 114) u127 127),Z2485,Z2485⟩,⟨Z3707,Z6626,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z825 1),(R Z4904 u20 20),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1838 36),(R Z5425 u114 114),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z5964 u75 75),(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩,⟨Z3988,Z6851,Z3988,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4098 u114 114),Z6885,(R u1 Z10 1)⟩,⟨Z895,(R Z4985 u114 114),Z895,Z895⟩,⟨Z1924,(R Z5463 u127 127),Z1924,Z1924⟩,⟨Z2828,Z6016,Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4319,Z7366,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5110 u20 20),Z1108,Z1108⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5583 u117 117) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),(R Z6200 u75 75),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z452,(R Z4682 u114 114),Z452,Z452⟩,⟨(R (R Z1391 u75 75) u92 92),Z5227,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R Z2321 u61 61),(R (R Z5748 u117 117) u124 124),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3505,Z6442,Z3505,Z3505⟩⟩,⟨⟨Z644,Z4833,Z644,Z644⟩,⟨(R u65 Z1700 65),(R Z5369 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z5829,Z2623,Z2623⟩,⟨Z3760,Z6674,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4146 u20 20),Z6928,(R u65 Z28 65)⟩,⟨Z943,(R Z5038 u117 117),Z943,Z943⟩,⟨(R Z1971 u118 118),(R Z5490 u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2878,Z6066,Z2878,Z2878⟩⟩,⟨⟨Z288,Z4386,Z7608,Z288⟩,⟨(R u7 Z1149 7),(R Z5141 u20 20),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2213,(R Z5619 u114 114),Z2213,Z2213⟩,⟨Z3319,Z6240,Z3319,Z3319⟩⟩,⟨⟨Z482,(R Z4747 u117 117),Z482,Z482⟩,⟨(R u28 (R Z1420 u20 20) 28),(R Z5279 u114 114),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R u126 Z2393 126),(R Z5774 u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3585,Z6488,Z3585,Z3585⟩⟩,⟨⟨(R u80 Z691 80),(R Z4867 u127 127),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5388 u124 124),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2652,(R (R Z5848 u117 117) u124 124),Z2652,Z2652⟩,⟨Z3830,Z6708,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4218,Z7103,(R u1 Z44 1)⟩,⟨Z1006,(R Z5063 u20 20),Z1006,Z1006⟩,⟨(R u36 Z2035 36),(R (R Z5508 u124 124) u127 127),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z2947 57),Z6100,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4466 u127 127),Z7791,(R u7 Z315 7)⟩,⟨Z1235,(R Z5169 u20 20),Z1235,Z1235⟩,⟨Z2246,(R Z5640 u114 114),Z2246,Z2246⟩,⟨Z3373,Z6352,Z3373,Z3373⟩⟩,⟨⟨Z517,(R (R Z4767 u20 20) u127 127),Z517,Z517⟩,⟨Z1554,(R (R Z5309 u117 117) u127 127),Z1554,Z1554⟩,⟨Z2428,Z5793,Z2428,Z2428⟩,⟨Z3645,Z6600,Z3645,Z3645⟩⟩,⟨⟨(R u80 Z802 80),(R Z4889 u114 114),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u36 Z1826 36),(R Z5408 u117 117),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2672 36),(R Z5866 u124 124),(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3881,(R Z6755 u75 75),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4270,(R Z7260 u75 75),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R (R Z5082 u20 20) u114 114),Z1051,Z1051⟩,⟨(R u57 Z2091 57),(R Z5564 u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2963 121),Z6152,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4598 u114 114),Z7843,(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5191 u20 20) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2269,(R Z5719 u114 114),Z2269,Z2269⟩,⟨Z3428,Z6402,Z3428,Z3428⟩⟩,⟨⟨Z587,(R Z4797 u124 124),Z587,Z587⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5334 u114 114),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u80 Z2495 80),(R Z5810 u127 127),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3713,Z6636,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4915 u20 20) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R Z5430 u127 127),Z1871,Z1871⟩,⟨(R u54 Z2729 54),Z5976,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3998,Z6858,Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4114 u124 124),Z6892,(R u1 Z16 1)⟩,⟨Z907,(R Z5015 u114 114),Z907,Z907⟩,⟨(R u54 Z1934 54),(R Z5469 u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2837,Z6024,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4334,Z7392,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5114 u20 20) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2183,Z5599,Z2183,Z2183⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6208 u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z461,(R (R Z4688 u114 114) u124 124),Z461,Z461⟩,⟨(R u28 Z1397 28),(R Z5241 u114 114),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2344,Z5754,Z2344,Z2344⟩,⟨Z3521,Z6460,Z3521,Z3521⟩⟩,⟨⟨Z650,(R Z4837 u127 127),Z650,Z650⟩,⟨Z1706,Z5373,Z1706,Z1706⟩,⟨Z2637,(R (R Z5834 u117 117) u127 127),Z2637,Z2637⟩,⟨Z3780,Z6682,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4160 u20 20),Z6980,(R u65 Z32 65)⟩,⟨Z950,(R Z5044 u114 114),Z950,Z950⟩,⟨(R Z1976 u118 118),(R Z5496 u114 114),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u24 Z2888 24),Z6076,(R u24 Z2888 24),(R u24 Z2888 24)⟩⟩,⟨⟨Z293,(R Z4418 u127 127),Z7623,Z293⟩,⟨(R u71 Z1172 71),(R Z5150 u20 20),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2223,(R Z5623 u124 124),Z2223,Z2223⟩,⟨Z3324,Z6262,Z3324,Z3324⟩⟩,⟨⟨Z486,(R Z4751 u20 20),Z486,Z486⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5290 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2404,(R (R Z5778 u114 114) u127 127),Z2404,Z2404⟩,⟨Z3593,Z6572,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z719 7),(R Z4872 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1805,(R Z5393 u117 117),Z1805,Z1805⟩,⟨Z2658,(R Z5854 u114 114),Z2658,Z2658⟩,⟨Z3840,Z6717,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4230 u114 114),Z7147,(R u65 Z64 65)⟩,⟨(R Z1019 u88 88),(R (R Z5067 u20 20) u114 114),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2054,Z5518,Z2054,Z2054⟩,⟨(R u121 Z2951 121),Z6114,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4548 u124 124),Z7801,(R u71 Z319 71)⟩,⟨(R u121 Z1268 121),(R (R Z5176 u20 20) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z2250 36),Z5644,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3384,Z6374,Z3384,Z3384⟩⟩,⟨⟨Z548,(R Z4780 u117 117),Z548,Z548⟩,⟨Z1565,Z5316,Z1565,Z1565⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z5798 u117 117),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3656,Z6610,Z3656,Z3656⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R (R Z4893 u114 114) u127 127),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R u36 Z1830 36),(R Z5412 u117 117),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2680 36),(R (R Z5870 u117 117) u127 127),(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3885,Z6767,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4282,(R Z7266 u75 75),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1071 u117 117),(R (R Z5087 u20 20) u127 127),(R Z1071 u117 117),(R Z1071 u117 117)⟩,⟨(R u121 Z2115 121),(R Z5571 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z6162,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4626 u114 114),Z7851,(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1339 u94 94),Z5203,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5732 u114 114),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3451,Z6418,Z3451,Z3451⟩⟩,⟨⟨Z602,Z4804,Z602,Z602⟩,⟨Z1606,Z5343,Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R Z5814 u124 124),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3719,Z6644,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z853 65),(R Z4931 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,Z5435,Z1885,Z1885⟩,⟨(R u62 (R u54 Z2777 54) 62),Z5984,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z4018,Z6865,Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4123 u20 20),Z6896,(R u65 Z20 65)⟩,⟨(R Z914 u114 114),Z5022,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1952,(R Z5479 u124 124),Z1952,Z1952⟩,⟨Z2849,Z6032,Z2849,Z2849⟩⟩,⟨⟨Z264,(R Z4348 u114 114),Z7510,Z264⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z5119 u20 20),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨Z2188,(R Z5606 u124 124),Z2188,Z2188⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z6218 u75 75),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨Z470,(R Z4712 u117 117),Z470,Z470⟩,⟨(R u28 Z1404 28),Z5258,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u126 Z2377 126),(R Z5759 u124 124),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3546,Z6472,Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4857 u124 124),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u36 Z1726 36),Z5379,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2643,(R Z5838 u114 114),Z2643,Z2643⟩,⟨Z3787,Z6690,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4176 u20 20) u117 117),Z7031,(R u1 Z36 1)⟩,⟨Z961,(R Z5050 u127 127),Z961,Z961⟩,⟨(R u7 Z1987 7),Z5500,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6084,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z297,Z4440,Z7680,Z297⟩,⟨(R u24 Z1197 24),(R (R Z5156 u20 20) u127 127),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2238 u75 75),Z5629,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3337,Z6276,Z3337,Z3337⟩⟩,⟨⟨Z490,(R Z4757 u20 20),Z490,Z490⟩,⟨Z1485,(R Z5298 u114 114),Z1485,Z1485⟩,⟨Z2413,(R Z5782 u127 127),Z2413,Z2413⟩,⟨Z3606,Z6582,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z725 7),Z4876,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1817 u103 103),(R Z5399 u117 117),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2662,(R (R (R Z5858 u114 114) u117 117) u124 124),Z2662,Z2662⟩,⟨Z3860,Z6726,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4240 u117 117),Z7167,(R u65 Z68 65)⟩,⟨Z1023,(R (R Z5071 u20 20) u124 124),Z1023,Z1023⟩,⟨Z2076,(R Z5540 u124 124),Z2076,Z2076⟩,⟨(R u121 Z2955 121),Z6124,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z4570,Z7813,(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u121 Z1276 121),(R (R (R Z5181 u20 20) u114 114) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,(R (R Z5649 u117 117) u127 127),Z2254,Z2254⟩,⟨Z3390,Z6382,Z3390,Z3390⟩⟩,⟨⟨Z555,Z4786,Z555,Z555⟩,⟨Z1577,Z5320,Z1577,Z1577⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5802 u114 114),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3668,Z6618,Z3668,Z3668⟩⟩,⟨⟨Z811,(R (R Z4899 u117 117) u124 124),Z811,Z811⟩,⟨(R u36 Z1834 36),(R (R Z5417 u124 124) u127 127),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2714 u114 114) u124 124),Z5956,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3976,Z6815,Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z181,Z4296,(R Z7274 u75 75),Z181⟩,⟨(R Z1075 u117 117),(R Z5092 u20 20),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2123 121),(R (R Z5575 u114 114) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),(R Z6172 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4648 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1347 28),Z5209,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z5739 u114 114) u117 117),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3458,Z6426,Z3458,Z3458⟩⟩,⟨⟨Z618,(R Z4811 u124 124),Z618,Z618⟩,⟨(R u1 Z1663 1),Z5347,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u54 Z2561 54),Z5820,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3737,Z6652,Z3737,Z3737⟩⟩,⟨⟨Z864,(R Z4948 u117 117),Z864,Z864⟩,⟨Z1895,(R Z5439 u117 117),Z1895,Z1895⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6000,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨(R Z4050 u20 20),Z6870,(R Z4050 u20 20),(R Z4050 u20 20)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4082,Z6880,(R u1 Z5 1)⟩,⟨(R Z887 u20 20),Z4961,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5458 u114 114),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨Z2825,Z6010,Z2825,Z2825⟩⟩,⟨⟨(R Z192 u100 100),(R Z4310 u127 127),(R Z7288 u75 75),(R Z192 u100 100)⟩,⟨(R u54 Z1083 54),(R Z5099 u20 20),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2151,(R Z5580 u127 127),Z2151,Z2151⟩,⟨(R u57 Z3033 57),(R Z6186 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4674 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5221 u127 127),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5745 u124 124),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3500,Z6436,Z3500,Z3500⟩⟩,⟨⟨Z631,Z4827,Z631,Z631⟩,⟨(R u65 Z1694 65),Z5363,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R (R Z5826 u114 114) u124 124),Z2613,Z2613⟩,⟨Z3756,Z6664,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4131 u20 20),(R Z6909 u75 75),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),(R Z5028 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1963,(R Z5486 u124 124),Z1963,Z1963⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6050,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z271,(R Z4362 u124 124),Z7600,Z271⟩,⟨(R u7 Z1145 7),(R (R Z5125 u20 20) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z5614,Z2207,Z2207⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6228 u75 75),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z479,(R (R Z4730 u124 124) u127 127),Z479,Z479⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z5271 u114 114),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R u126 Z2388 126),Z5771,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3569,Z6482,Z3569,Z3569⟩⟩,⟨⟨(R u80 Z682 80),(R Z4864 u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1760 u100 100),Z5385,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2648,Z5844,Z2648,Z2648⟩,⟨Z3823,Z6702,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4200,(R Z7050 u75 75),(R u1 Z41 1)⟩,⟨Z969,(R Z5055 u127 127),Z969,Z969⟩,⟨(R u7 Z1996 7),(R (R Z5505 u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z6094,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4454 u117 117),Z7772,(R u7 Z308 7)⟩,⟨(R u24 (R Z1205 u20 20) 24),(R (R Z5164 u20 20) u127 127),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2243,(R Z5636 u124 124),Z2243,Z2243⟩,⟨Z3355,Z6288,Z3355,Z3355⟩⟩,⟨⟨Z503,(R (R Z4764 u20 20) u117 117),Z503,Z503⟩,⟨(R Z1497 u94 94),Z5304,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2423,(R Z5787 u127 127),Z2423,Z2423⟩,⟨Z3613,Z6594,Z3613,Z3613⟩⟩,⟨⟨(R u80 Z799 80),(R Z4885 u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u36 Z1823 36),(R Z5405 u114 114),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2668,(R Z5863 u117 117),Z2668,Z2668⟩,⟨Z3868,Z6743,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z88,Z4258,(R Z7234 u75 75),Z88⟩,⟨Z1047,(R Z5079 u20 20),Z1047,Z1047⟩,⟨Z2083,Z5561,Z2083,Z2083⟩,⟨(R u121 Z2960 121),Z6144,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4586 u127 127),Z7828,(R u7 Z341 7)⟩,⟨(R u28 Z1290 28),(R (R (R Z5188 u20 20) u117 117) u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u36 Z2260 36),Z5712,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3424,Z6394,Z3424,Z3424⟩⟩,⟨⟨(R u28 Z566 28),Z4794,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1584,(R Z5325 u124 124),Z1584,Z1584⟩,⟨(R u80 Z2487 80),(R Z5807 u117 117),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3708,Z6628,Z3708,Z3708⟩⟩,⟨⟨(R u1 Z827 1),(R Z4907 u20 20),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1839 36),Z5426,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u54 Z2720 54),Z5966,(R u54 Z2720 54),(R u54 Z2720 54)⟩,⟨Z3990,Z6852,Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4102,Z6887,(R u1 Z12 1)⟩,⟨Z901,Z4988,Z901,Z901⟩,⟨Z1925,Z5464,Z1925,Z1925⟩,⟨Z2830,Z6018,Z2830,Z2830⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4320,Z7373,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5111 u20 20) u117 117),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2175,(R Z5585 u127 127),Z2175,Z2175⟩,⟨(R (R Z3069 u124 124) u127 127),(R Z6202 u75 75),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z453,(R Z4684 u114 114),Z453,Z453⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z5231 u117 117),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2330,(R Z5750 u124 124),Z2330,Z2330⟩,⟨Z3506,Z6444,Z3506,Z3506⟩⟩,⟨⟨(R Z646 u79 79),(R Z4834 u117 117),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u65 Z1701 65),Z5370,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,(R Z5831 u127 127),Z2632,Z2632⟩,⟨Z3762,Z6676,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4150 u20 20),Z6955,(R u65 Z29 65)⟩,⟨Z945,(R Z5040 u124 124),Z945,Z945⟩,⟨(R Z1973 u118 118),(R Z5492 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u54 Z2879 54),Z6068,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨Z289,Z4392,Z7610,Z289⟩,⟨(R u71 Z1167 71),(R (R Z5142 u20 20) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2217,Z5620,Z2217,Z2217⟩,⟨Z3320,Z6244,Z3320,Z3320⟩⟩,⟨⟨Z483,Z4748,Z483,Z483⟩,⟨Z1447,(R Z5281 u117 117),Z1447,Z1447⟩,⟨(R u126 Z2394 126),(R (R Z5775 u114 114) u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3586,Z6490,Z3586,Z3586⟩⟩,⟨⟨(R u80 Z693 80),Z4868,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1765,(R Z5389 u127 127),Z1765,Z1765⟩,⟨Z2655,(R Z5850 u124 124),Z2655,Z2655⟩,⟨Z3833,Z6710,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4221,Z7104,(R u1 Z45 1)⟩,⟨Z1012,(R Z5064 u20 20),Z1012,Z1012⟩,⟨(R u36 Z2041 36),Z5513,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6102 u75 75),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4545 u124 124),Z7792,(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),(R (R Z5170 u20 20) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2247 36),(R (R Z5641 u114 114) u124 124),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3375,Z6356,Z3375,Z3375⟩⟩,⟨⟨Z518,Z4773,Z518,Z518⟩,⟨Z1557,(R Z5310 u124 124),Z1557,Z1557⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z5794 u124 124),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3649,Z6602,Z3649,Z3649⟩⟩,⟨⟨(R u80 Z803 80),(R (R Z4890 u114 114) u117 117),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u36 Z1827 36),Z5409,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2674 36),(R Z5867 u127 127),(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3882,(R Z6756 u75 75),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4274,(R Z7261 u75 75),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R (R Z5084 u20 20) u117 117),Z1054,Z1054⟩,⟨(R u57 Z2093 57),(R Z5565 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2964 121),Z6154,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4603,Z7844,(R u71 Z364 71)⟩,⟨Z1322,(R (R (R Z5192 u20 20) u124 124) u127 127),Z1322,Z1322⟩,⟨Z2272,(R Z5723 u124 124),Z2272,Z2272⟩,⟨Z3443,Z6404,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z590 80),Z4799,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5336 u117 117),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u80 Z2498 80),(R Z5811 u117 117),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3715,Z6638,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4917 u20 20) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1873,Z5432,Z1873,Z1873⟩,⟨Z2735,Z5978,Z2735,Z2735⟩,⟨Z4010,Z6859,Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4116 u124 124),Z6893,(R u1 Z17 1)⟩,⟨Z911,(R Z5017 u117 117),Z911,Z911⟩,⟨Z1937,(R Z5471 u124 124),Z1937,Z1937⟩,⟨Z2839,Z6026,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4338,Z7393,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z5116 u20 20),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2185,(R Z5602 u114 114),Z2185,Z2185⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6212 u75 75),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z462,(R Z4702 u124 124),Z462,Z462⟩,⟨(R u28 Z1398 28),(R Z5243 u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2345,(R Z5755 u114 114),Z2345,Z2345⟩,⟨Z3524,Z6464,Z3524,Z3524⟩⟩,⟨⟨(R Z651 u79 79),(R Z4853 u114 114),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1712,Z5375,Z1712,Z1712⟩,⟨Z2638,(R Z5835 u124 124),Z2638,Z2638⟩,⟨Z3782,Z6684,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4166 u20 20) u114 114),Z7012,(R u65 Z33 65)⟩,⟨Z952,(R (R Z5045 u114 114) u124 124),Z952,Z952⟩,⟨(R u7 Z1981 7),(R (R Z5497 u114 114) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u54 (R u24 Z2894 24) 54),Z6078,(R u54 (R u24 Z2894 24) 54),(R u54 (R u24 Z2894 24) 54)⟩⟩,⟨⟨Z294,Z4430,Z7627,Z294⟩,⟨(R u71 Z1174 71),(R (R Z5151 u20 20) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2232,(R Z5624 u127 127),Z2232,Z2232⟩,⟨Z3326,Z6264,Z3326,Z3326⟩⟩,⟨⟨Z487,(R Z4752 u20 20),Z487,Z487⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5292 u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2407,(R Z5779 u117 117),Z2407,Z2407⟩,⟨Z3594,Z6574,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z720 7),Z4873,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5395 u124 124),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2659,(R (R Z5855 u114 114) u124 124),Z2659,Z2659⟩,⟨Z3854,Z6719,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4232 u114 114),Z7149,(R u65 Z65 65)⟩,⟨(R Z1020 u92 92),(R Z5068 u20 20),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2070,(R Z5519 u124 124),Z2070,Z2070⟩,⟨(R u121 Z2952 121),Z6116,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4554,Z7808,(R u71 Z321 71)⟩,⟨(R u121 Z1270 121),(R (R Z5178 u20 20) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2251 36),(R Z5645 u124 124),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3385,Z6376,Z3385,Z3385⟩⟩,⟨⟨(R u28 Z549 28),Z4781,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1566,Z5317,Z1566,Z1566⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z5799,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3661,Z6612,Z3661,Z3661⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z4895,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R u36 Z1831 36),(R (R Z5413 u117 117) u124 124),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2683 36),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3886,Z6794,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z141,(R Z4290 u114 114),(R Z7267 u75 75),Z141⟩,⟨(R Z1072 u117 117),(R Z5088 u20 20),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2117 121),(R Z5572 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z6164,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z387,(R Z4636 u117 117),Z387,Z387⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5204 u117 117),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2290 u100 100),Z5735,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3452,Z6420,Z3452,Z3452⟩⟩,⟨⟨Z603,Z4806,Z603,Z603⟩,⟨(R u28 (R u24 Z1611 24) 28),Z5344,(R u28 (R u24 Z1611 24) 28),(R u28 (R u24 Z1611 24) 28)⟩,⟨(R u121 Z2547 121),(R Z5815 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3722,Z6646,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z854 65),(R Z4933 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,Z5436,Z1888,Z1888⟩,⟨(R u62 (R u54 Z2780 54) 62),Z5994,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R Z4026 u114 114),Z6866,(R Z4026 u114 114),(R Z4026 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4124 u20 20),Z6897,(R u65 Z21 65)⟩,⟨(R Z915 u114 114),(R Z5023 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1954,(R Z5482 u114 114),Z1954,Z1954⟩,⟨Z2850,(R Z6034 u75 75),Z2850,Z2850⟩⟩,⟨⟨Z267,Z4350,Z7535,Z267⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z5120 u20 20),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z2189,Z5608,Z2189,Z2189⟩,⟨Z3228,(R Z6220 u75 75),Z3228,Z3228⟩⟩,⟨⟨Z472,(R (R Z4714 u117 117) u124 124),Z472,Z472⟩,⟨(R u28 Z1406 28),(R Z5262 u114 114),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u126 Z2380 126),(R Z5760 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3547,Z6474,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4858 u127 127),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1729,(R Z5380 u124 124),Z1729,Z1729⟩,⟨Z2644,(R (R Z5839 u114 114) u117 117),Z2644,Z2644⟩,⟨Z3789,Z6694,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4182 u20 20) u124 124),Z7032,(R u1 Z37 1)⟩,⟨Z964,(R Z5051 u117 117),Z964,Z964⟩,⟨(R u7 Z1990 7),(R Z5501 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2926 u88 88) u118 118) u128 128),Z6086,(R (R (R Z2926 u88 88) u118 118) u128 128),(R (R (R Z2926 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4446 u114 114),Z7682,(R u7 Z303 7)⟩,⟨(R u24 Z1198 24),(R Z5157 u20 20),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2239 u75 75),(R Z5630 u124 124),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3341,Z6278,Z3341,Z3341⟩⟩,⟨⟨Z491,(R Z4758 u20 20),Z491,Z491⟩,⟨Z1487,(R (R Z5299 u114 114) u117 117),Z1487,Z1487⟩,⟨Z2415,(R Z5783 u117 117),Z2415,Z2415⟩,⟨Z3608,Z6584,Z3608,Z3608⟩⟩,⟨⟨(R u80 Z795 80),(R Z4877 u114 114),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u36 Z1819 36),(R Z5401 u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2663,(R (R (R Z5859 u114 114) u117 117) u127 127),Z2663,Z2663⟩,⟨Z3861,(R Z6731 u75 75),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4246 u124 124),Z7168,(R u65 Z69 65)⟩,⟨Z1032,(R (R Z5072 u20 20) u127 127),Z1032,Z1032⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5545 u114 114),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2956 121),Z6134,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,Z4572,Z7814,Z334⟩,⟨(R u121 Z1277 121),(R (R (R Z5182 u20 20) u114 114) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2256 36),(R Z5650 u124 124),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3412,Z6384,Z3412,Z3412⟩⟩,⟨⟨(R u28 Z556 28),Z4788,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1578,(R Z5321 u114 114),Z1578,Z1578⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z5803 u114 114) u117 117),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3670,Z6620,Z3670,Z3670⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4900 u117 117) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1835 36),Z5418,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2715 u100 100) u114 114),Z5958,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨(R Z3978 u20 20),Z6825,(R Z3978 u20 20),(R Z3978 u20 20)⟩⟩⟩,⟨⟨⟨Z184,(R Z4298 u117 117),(R Z7275 u75 75),Z184⟩,⟨Z1076,(R Z5093 u20 20),Z1076,Z1076⟩,⟨(R u121 Z2125 121),(R (R Z5576 u114 114) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3029 57),(R Z6178 u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4650 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1349 28),Z5214,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5740 u114 114),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3488,Z6428,Z3488,Z3488⟩⟩,⟨⟨Z620,(R Z4812 u127 127),Z620,Z620⟩,⟨(R u1 Z1666 1),(R Z5348 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2566 54),(R Z5821 u124 124),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3738,Z6654,Z3738,Z3738⟩⟩,⟨⟨Z873,Z4949,Z873,Z873⟩,⟨Z1897,Z5440,Z1897,Z1897⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6002,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨Z4058,Z6874,Z4058,Z4058⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4084,Z6881,(R u1 Z6 1)⟩,⟨Z891,(R Z4973 u114 114),Z891,Z891⟩,⟨(R Z1922 u117 117),(R Z5460 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2826,Z6012,Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4314,(R Z7292 u75 75),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u24 Z1088 24),(R (R Z5100 u20 20) u124 124),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5581 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),(R Z6188 u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4678 u114 114) u117 117),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1389 u92 92),Z5222,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5746 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3501,Z6438,Z3501,Z3501⟩⟩,⟨⟨Z632,Z4828,Z632,Z632⟩,⟨(R u65 Z1695 65),Z5364,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2619,(R (R Z5827 u114 114) u127 127),Z2619,Z2619⟩,⟨Z3758,Z6668,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4134 u20 20),(R Z6911 u75 75),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R Z5032 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1965,(R Z5487 u127 127),Z1965,Z1965⟩,⟨(R (R Z2876 u103 103) u127 127),Z6052,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨Z286,(R Z4366 u127 127),Z7601,Z286⟩,⟨(R u7 Z1146 7),(R (R Z5126 u20 20) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,(R Z5615 u124 124),Z2210,Z2210⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6230 u75 75),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z480,Z4736,Z480,Z480⟩,⟨(R u28 (R Z1416 u20 20) 28),(R Z5273 u117 117),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨(R u126 Z2390 126),(R Z5772 u124 124),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3581,Z6484,Z3581,Z3581⟩⟩,⟨⟨Z683,Z4865,Z683,Z683⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5386 u117 117),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2649,(R Z5845 u124 124),Z2649,Z2649⟩,⟨Z3824,Z6704,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4201,Z7100,(R u1 Z42 1)⟩,⟨Z999,(R Z5058 u20 20),Z999,Z999⟩,⟨(R u7 Z1997 7),(R Z5506 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z6096,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4456 u117 117),Z7777,(R u7 Z311 7)⟩,⟨(R u24 Z1206 24),(R Z5167 u20 20),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u36 Z2244 36),(R Z5638 u114 114),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3357,Z6292,Z3357,Z3357⟩⟩,⟨⟨Z514,(R Z4765 u20 20),Z514,Z514⟩,⟨(R Z1498 u94 94),(R Z5307 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2425,(R (R Z5788 u124 124) u127 127),Z2425,Z2425⟩,⟨Z3620,Z6596,Z3620,Z3620⟩⟩,⟨⟨(R u80 Z800 80),(R Z4887 u124 124),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u36 Z1824 36),(R (R Z5406 u114 114) u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2669 36),(R (R Z5864 u117 117) u124 124),(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3875,Z6744,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4262,(R Z7257 u75 75),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R Z5080 u20 20),Z1049,Z1049⟩,⟨(R u57 Z2086 57),(R Z5562 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),Z6148,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),Z4590,Z7830,(R u24 (R u7 Z344 7) 24)⟩,⟨(R u28 Z1291 28),(R (R (R Z5189 u20 20) u117 117) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2261,Z5714,Z2261,Z2261⟩,⟨Z3425,Z6398,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z583 80),(R Z4795 u117 117),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1590,(R Z5326 u127 127),Z1590,Z1590⟩,⟨(R u80 Z2489 80),Z5808,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3710,Z6632,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z840 65),(R Z4908 u20 20),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1842 36),(R Z5427 u117 117),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u54 Z2722 54),Z5968,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3991,Z6856,Z3991,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4104,Z6888,(R u1 Z13 1)⟩,⟨Z902,(R Z4989 u124 124),Z902,Z902⟩,⟨Z1928,Z5466,Z1928,Z1928⟩,⟨Z2833,Z6020,Z2833,Z2833⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4326,Z7380,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z5112 u20 20),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2177,(R (R Z5586 u124 124) u127 127),Z2177,Z2177⟩,⟨(R u28 Z3091 28),(R Z6204 u75 75),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z456,(R (R Z4686 u114 114) u124 124),Z456,Z456⟩,⟨(R Z1393 u75 75),(R Z5234 u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2336,(R Z5751 u127 127),Z2336,Z2336⟩,⟨Z3517,Z6446,Z3517,Z3517⟩⟩,⟨⟨(R Z647 u79 79),Z4835,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u65 Z1703 65),(R Z5371 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,(R Z5832 u117 117),Z2634,Z2634⟩,⟨Z3763,Z6678,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4154 u20 20),Z6957,(R u65 Z30 65)⟩,⟨Z947,(R Z5042 u114 114),Z947,Z947⟩,⟨(R Z1974 u118 118),(R Z5494 u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u54 (R u24 Z2882 24) 54),Z6070,(R u54 (R u24 Z2882 24) 54),(R u54 (R u24 Z2882 24) 54)⟩⟩,⟨⟨Z290,(R Z4408 u117 117),Z7614,Z290⟩,⟨(R u71 Z1169 71),(R (R Z5144 u20 20) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2220,(R Z5621 u117 117),Z2220,Z2220⟩,⟨Z3322,Z6248,Z3322,Z3322⟩⟩,⟨⟨Z484,(R Z4749 u124 124),Z484,Z484⟩,⟨Z1461,(R Z5286 u114 114),Z1461,Z1461⟩,⟨Z2401,(R Z5776 u114 114),Z2401,Z2401⟩,⟨Z3589,Z6492,Z3589,Z3589⟩⟩,⟨⟨(R Z703 u94 94),Z4869,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1773 36),Z5390,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2656,(R Z5851 u127 127),Z2656,Z2656⟩,⟨Z3835,Z6712,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4222,Z7140,(R u65 Z62 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z5065 u20 20),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u36 Z2042 36),(R Z5515 u114 114),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2949 121),(R Z6104 u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4546 u124 124),Z7798,(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R (R Z5171 u20 20) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,(R (R Z5642 u114 114) u127 127),Z2248,Z2248⟩,⟨Z3378,Z6368,Z3378,Z3378⟩⟩,⟨⟨Z519,Z4774,Z519,Z519⟩,⟨Z1560,(R Z5311 u127 127),Z1560,Z1560⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5795 u127 127),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3651,Z6604,Z3651,Z3651⟩⟩,⟨⟨(R u80 Z804 80),(R Z4891 u114 114),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u36 Z1828 36),(R Z5410 u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2677,(R (R Z5868 u124 124) u127 127),Z2677,Z2677⟩,⟨Z3883,(R Z6760 u75 75),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4276,(R Z7263 u75 75),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1060,(R Z5085 u20 20),Z1060,Z1060⟩,⟨(R u57 Z2095 57),(R Z5566 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6158,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4614 u124 124),Z7845,(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5200,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2275,(R Z5730 u124 124),Z2275,Z2275⟩,⟨Z3445,Z6414,Z3445,Z3445⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z4800,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5341,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R Z2501 u128 128),(R (R Z5812 u117 117) u124 124),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3716,Z6640,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4919 u20 20) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1874,Z5433,Z1874,Z1874⟩,⟨(R Z2745 u61 61),Z5980,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z4012,Z6861,Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4118 u127 127),Z6894,(R u1 Z18 1)⟩,⟨(R Z912 u114 114),Z5018,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u54 Z1940 54),Z5474,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2843,Z6028,Z2843,Z2843⟩⟩,⟨⟨Z247,(R Z4346 u114 114),Z7493,Z247⟩,⟨Z1129,(R Z5117 u20 20),Z1129,Z1129⟩,⟨Z2186,(R Z5604 u117 117),Z2186,Z2186⟩,⟨(R u126 Z3198 126),(R Z6214 u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z467,(R Z4706 u127 127),Z467,Z467⟩,⟨(R u28 Z1400 28),(R Z5245 u124 124),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2346,Z5756,Z2346,Z2346⟩,⟨Z3525,Z6466,Z3525,Z3525⟩⟩,⟨⟨Z652,(R Z4855 u117 117),Z652,Z652⟩,⟨(R u36 Z1723 36),(R Z5376 u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2640,(R Z5836 u127 127),Z2640,Z2640⟩,⟨Z3784,Z6686,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4170 u20 20),Z7018,(R u65 Z34 65)⟩,⟨Z956,(R (R Z5046 u114 114) u127 127),Z956,Z956⟩,⟨(R u7 Z1984 7),(R (R Z5498 u114 114) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u24 Z2897 24),Z6080,(R u24 Z2897 24),(R u24 Z2897 24)⟩⟩,⟨⟨Z295,Z4432,Z7628,Z295⟩,⟨(R u71 Z1175 71),(R (R Z5153 u20 20) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2236,(R Z5626 u114 114),Z2236,Z2236⟩,⟨Z3328,Z6268,Z3328,Z3328⟩⟩,⟨⟨Z488,(R Z4753 u20 20),Z488,Z488⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5294 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2411,Z5780,Z2411,Z2411⟩,⟨Z3595,Z6576,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z722 7),(R Z4874 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5396 u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2660,(R (R Z5856 u114 114) u127 127),Z2660,Z2660⟩,⟨Z3858,Z6723,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4236,Z7153,(R u65 Z66 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z5069 u20 20) u117 117),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2071,Z5534,Z2071,Z2071⟩,⟨(R u121 Z2953 121),Z6118,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4562,Z7810,(R u71 Z325 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5179 u20 20) u114 114) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2252,(R Z5647 u117 117),Z2252,Z2252⟩,⟨Z3386,Z6378,Z3386,Z3386⟩⟩,⟨⟨Z550,(R Z4782 u124 124),Z550,Z550⟩,⟨Z1569,Z5318,Z1569,Z1569⟩,⟨Z2454,(R Z5800 u124 124),Z2454,Z2454⟩,⟨Z3663,Z6614,Z3663,Z3663⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z4897 u127 127),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R u36 Z1832 36),(R (R Z5414 u117 117) u127 127),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2699,(R (R Z5872 u124 124) u127 127),Z2699,Z2699⟩,⟨Z3935,Z6809,Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4291 u114 114),(R Z7270 u75 75),(R Z162 u20 20)⟩,⟨(R Z1073 u117 117),(R Z5089 u20 20),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2119 121),(R (R Z5573 u114 114) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6166,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4642 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R Z5206 u124 124),Z1341,Z1341⟩,⟨(R Z2291 u124 124),(R Z5736 u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3454,Z6422,Z3454,Z3454⟩⟩,⟨⟨Z609,(R Z4807 u114 114),Z609,Z609⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),Z5345,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),(R (R Z5816 u124 124) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3733,Z6648,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z856 65),Z4937,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z5437 u114 114),Z1893,Z1893⟩,⟨(R u62 (R u54 Z2781 54) 62),Z5996,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨(R Z4042 u124 124),Z6867,(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4126 u20 20),Z6898,(R u65 Z22 65)⟩,⟨(R Z916 u114 114),Z5024,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1957,Z5483,Z1957,Z1957⟩,⟨Z2858,(R Z6036 u75 75),Z2858,Z2858⟩⟩,⟨⟨Z268,(R Z4354 u117 117),Z7562,Z268⟩,⟨(R u24 (R u7 Z1139 7) 24),(R (R Z5121 u20 20) u114 114),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2196,Z5610,Z2196,Z2196⟩,⟨Z3231,(R Z6222 u75 75),Z3231,Z3231⟩⟩,⟨⟨Z473,(R (R Z4715 u117 117) u124 124),Z473,Z473⟩,⟨(R u28 Z1407 28),(R Z5264 u117 117),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2382 126),(R Z5764 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3550,Z6476,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4859,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1743,Z5382,Z1743,Z1743⟩,⟨Z2645,(R Z5840 u114 114),Z2645,Z2645⟩,⟨Z3805,Z6696,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4186 u20 20) u127 127),(R Z7045 u75 75),(R u1 Z38 1)⟩,⟨Z966,(R (R Z5052 u117 117) u124 124),Z966,Z966⟩,⟨(R u7 Z1992 7),(R Z5502 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2928 u88 88) u118 118) u128 128),Z6088,(R (R (R Z2928 u88 88) u118 118) u128 128),(R (R (R Z2928 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4448 u114 114),Z7683,(R u7 Z304 7)⟩,⟨(R u24 Z1202 24),(R Z5158 u20 20),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2240 u75 75),(R Z5631 u127 127),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3351,Z6280,Z3351,Z3351⟩⟩,⟨⟨Z492,(R Z4759 u20 20),Z492,Z492⟩,⟨Z1490,(R Z5300 u114 114),Z1490,Z1490⟩,⟨Z2417,(R (R Z5784 u117 117) u124 124),Z2417,Z2417⟩,⟨Z3609,Z6586,Z3609,Z3609⟩⟩,⟨⟨(R u80 Z796 80),(R Z4879 u117 117),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u36 Z1820 36),(R Z5402 u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2664,(R (R Z5860 u114 114) u124 124),Z2664,Z2664⟩,⟨Z3862,Z6735,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4252 u127 127),(R Z7207 u75 75),(R u65 Z70 65)⟩,⟨Z1038,(R Z5073 u20 20),Z1038,Z1038⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5547 u117 117),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u121 Z2957 121),Z6136,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4574 u117 117),Z7823,(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R Z5184 u20 20),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z2257 36),(R Z5651 u127 127),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3413,Z6386,Z3413,Z3413⟩⟩,⟨⟨(R u28 Z560 28),Z4789,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1579,Z5322,Z1579,Z1579⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5804 u114 114),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3689,Z6622,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z817 1),(R Z4901 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1836 36),Z5420,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z5960,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩,⟨Z3982,Z6848,Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z188,(R Z4300 u117 117),(R Z7278 u75 75),Z188⟩,⟨(R u24 Z1077 24),(R Z5094 u20 20),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u121 Z2126 121),(R Z5577 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),(R Z6180 u75 75),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4658 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5216 u114 114),Z1358,Z1358⟩,⟨Z2295,(R (R Z5741 u114 114) u124 124),Z2295,Z2295⟩,⟨Z3489,Z6430,Z3489,Z3489⟩⟩,⟨⟨Z621,Z4813,Z621,Z621⟩,⟨(R u1 Z1672 1),Z5349,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2572 54),(R Z5823 u114 114),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3739,Z6656,Z3739,Z3739⟩⟩,⟨⟨Z882,(R Z4950 u124 124),Z882,Z882⟩,⟨Z1902,(R Z5441 u124 124),Z1902,Z1902⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6004,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z4060,Z6876,Z4060,Z4060⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4086,(R Z6884 u75 75),(R u1 Z7 1)⟩,⟨Z892,Z4982,Z892,Z892⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5462 u124 124),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z2827,Z6014,Z2827,Z2827⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4318,Z7339,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 (R u24 Z1089 24) 54),(R Z5107 u20 20),(R u54 (R u24 Z1089 24) 54),(R u54 (R u24 Z1089 24) 54)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5582 u117 117) u124 124),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),(R Z6198 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,(R (R Z4680 u114 114) u117 117),Z440,Z440⟩,⟨(R (R Z1390 u75 75) u92 92),Z5224,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5747 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3503,Z6440,Z3503,Z3503⟩⟩,⟨⟨Z635,(R Z4832 u114 114),Z635,Z635⟩,⟨(R u65 Z1698 65),(R Z5367 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2620,(R Z5828 u117 117),Z2620,Z2620⟩,⟨Z3759,Z6672,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4139 u20 20),(R Z6912 u75 75),(R u65 Z27 65)⟩,⟨(R Z942 u20 20),(R Z5036 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1968,(R Z5488 u114 114),Z1968,Z1968⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6056,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z287,Z4369,Z7603,Z287⟩,⟨(R u7 Z1148 7),(R Z5138 u20 20),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z5618,Z2212,Z2212⟩,⟨Z3318,(R Z6232 u75 75),Z3318,Z3318⟩⟩,⟨⟨Z481,(R Z4745 u114 114),Z481,Z481⟩,⟨(R u28 (R Z1419 u20 20) 28),(R Z5275 u124 124),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R u126 Z2391 126),(R Z5773 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3583,Z6486,Z3583,Z3583⟩⟩,⟨⟨(R u80 Z689 80),(R Z4866 u124 124),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5387,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2651,(R Z5847 u117 117),Z2651,Z2651⟩,⟨Z3825,Z6706,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4214,Z7102,(R u1 Z43 1)⟩,⟨Z1000,(R Z5059 u20 20),Z1000,Z1000⟩,⟨Z2030,(R Z5507 u127 127),Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z6098,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4462 u124 124),Z7778,(R u7 Z314 7)⟩,⟨(R u24 (R Z1207 u20 20) 24),(R (R Z5168 u20 20) u117 117),(R u24 (R Z1207 u20 20) 24),(R u24 (R Z1207 u20 20) 24)⟩,⟨Z2245,(R (R Z5639 u114 114) u117 117),Z2245,Z2245⟩,⟨Z3372,Z6350,Z3372,Z3372⟩⟩,⟨⟨Z515,(R (R Z4766 u20 20) u124 124),Z515,Z515⟩,⟨Z1553,(R (R Z5308 u117 117) u124 124),Z1553,Z1553⟩,⟨Z2427,(R Z5790 u114 114),Z2427,Z2427⟩,⟨Z3644,Z6598,Z3644,Z3644⟩⟩,⟨⟨(R u80 Z801 80),(R Z4888 u127 127),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u36 Z1825 36),(R (R Z5407 u114 114) u127 127),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2671,(R (R Z5865 u117 117) u127 127),Z2671,Z2671⟩,⟨Z3880,(R Z6752 u75 75),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4263,(R Z7258 u75 75),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1050,(R Z5081 u20 20),Z1050,Z1050⟩,⟨(R u57 Z2089 57),Z5563,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),Z6150,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4594,Z7832,(R u71 Z361 71)⟩,⟨(R u28 Z1302 28),(R (R Z5190 u20 20) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 Z2262 36),(R Z5715 u124 124),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3427,Z6400,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z585 80),Z4796,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R Z1600 u79 79),Z5332,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u80 Z2493 80),(R Z5809 u124 124),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3712,Z6634,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z843 65),(R Z4912 u20 20),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1843 36),(R Z5429 u124 124),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u54 Z2726 54),Z5974,(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3994,Z6857,Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4106 u117 117),Z6889,(R u1 Z15 1)⟩,⟨Z904,(R Z5010 u124 124),Z904,Z904⟩,⟨Z1931,(R Z5467 u114 114),Z1931,Z1931⟩,⟨Z2836,Z6022,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4330,Z7388,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R Z5113 u20 20) u124 124),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2180,Z5598,Z2180,Z2180⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6206 u75 75),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4687 u114 114) u124 124),Z459,Z459⟩,⟨(R u28 Z1395 28),Z5239,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2342,(R (R Z5752 u124 124) u127 127),Z2342,Z2342⟩,⟨Z3519,Z6448,Z3519,Z3519⟩⟩,⟨⟨(R Z649 u79 79),(R Z4836 u124 124),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u65 Z1704 65),(R Z5372 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,(R (R Z5833 u117 117) u124 124),Z2635,Z2635⟩,⟨Z3776,Z6680,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4158 u20 20),Z6978,(R u65 Z31 65)⟩,⟨Z948,(R (R Z5043 u114 114) u117 117),Z948,Z948⟩,⟨(R Z1975 u118 118),(R (R Z5495 u114 114) u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u24 Z2885 24),Z6074,(R u24 Z2885 24),(R u24 Z2885 24)⟩⟩,⟨⟨Z292,(R Z4414 u124 124),Z7615,Z292⟩,⟨(R u71 Z1171 71),(R Z5148 u20 20),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2221,Z5622,Z2221,Z2221⟩,⟨Z3323,Z6260,Z3323,Z3323⟩⟩,⟨⟨Z485,(R Z4750 u127 127),Z485,Z485⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5288 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2402,(R (R Z5777 u114 114) u124 124),Z2402,Z2402⟩,⟨Z3591,Z6570,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),(R Z4870 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,(R Z5391 u114 114),Z1791,Z1791⟩,⟨Z2657,(R (R Z5852 u124 124) u127 127),Z2657,Z2657⟩,⟨Z3837,Z6713,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4224,Z7145,(R u65 Z63 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z5066 u20 20),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u36 Z2047 36),(R Z5517 u117 117),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2950 121),Z6108,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4547 u124 124),Z7799,(R u71 Z318 71)⟩,⟨(R u121 Z1265 121),(R (R Z5174 u20 20) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2249,(R Z5643 u117 117),Z2249,Z2249⟩,⟨Z3382,Z6370,Z3382,Z3382⟩⟩,⟨⟨Z546,(R Z4778 u114 114),Z546,Z546⟩,⟨Z1563,Z5314,Z1563,Z1563⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z5796 u114 114),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3653,Z6608,Z3653,Z3653⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R (R Z4892 u114 114) u124 124),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R u36 Z1829 36),(R Z5411 u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u36 Z2678 36),(R (R Z5869 u117 117) u124 124),(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3884,(R Z6761 u75 75),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4278,(R Z7265 u75 75),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R (R Z5086 u20 20) u124 124),Z1070,Z1070⟩,⟨(R u121 Z2112 121),(R Z5568 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6160,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4618 u127 127),Z7849,(R u71 Z367 71)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5202 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2281,(R Z5731 u127 127),Z2281,Z2281⟩,⟨Z3446,Z6416,Z3446,Z3446⟩⟩,⟨⟨Z599,Z4803,Z599,Z599⟩,⟨(R (R Z1605 u79 79) u127 127),Z5342,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u57 Z2509 57),(R (R Z5813 u117 117) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3718,Z6642,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z851 65),Z4929,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z5434,Z1879,Z1879⟩,⟨(R u62 (R u54 Z2774 54) 62),Z5982,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨Z4014,Z6864,Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4121 u20 20),Z6895,(R u65 Z19 65)⟩,⟨(R Z913 u114 114),(R Z5019 u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1951,(R Z5477 u117 117),Z1951,Z1951⟩,⟨Z2848,Z6030,Z2848,Z2848⟩⟩,⟨⟨Z261,(R Z4347 u114 114),Z7508,Z261⟩,⟨(R u24 (R u7 Z1132 7) 24),(R Z5118 u20 20),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨Z2187,Z5605,Z2187,Z2187⟩,⟨(R u126 Z3205 126),(R Z6216 u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z469,(R Z4710 u117 117),Z469,Z469⟩,⟨(R u28 Z1401 28),(R Z5246 u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2347,(R Z5757 u117 117),Z2347,Z2347⟩,⟨Z3545,Z6468,Z3545,Z3545⟩⟩,⟨⟨Z657,Z4856,Z657,Z657⟩,⟨(R u36 Z1724 36),(R Z5378 u117 117),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2642,(R (R Z5837 u124 124) u127 127),Z2642,Z2642⟩,⟨Z3786,Z6688,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4174 u20 20) u117 117),Z7029,Z35⟩,⟨Z958,(R Z5047 u117 117),Z958,Z958⟩,⟨(R u7 Z1986 7),(R Z5499 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2910,Z6082,Z2910,Z2910⟩⟩,⟨⟨Z296,Z4434,Z7669,Z296⟩,⟨(R Z1177 u88 88),(R (R Z5155 u20 20) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2237 u75 75),(R Z5628 u117 117),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3333,Z6272,Z3333,Z3333⟩⟩,⟨⟨Z489,(R Z4755 u20 20),Z489,Z489⟩,⟨Z1484,(R Z5296 u124 124),Z1484,Z1484⟩,⟨Z2412,(R Z5781 u124 124),Z2412,Z2412⟩,⟨Z3596,Z6580,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R Z4875 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5397 u114 114),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2661,(R (R Z5857 u114 114) u117 117),Z2661,Z2661⟩,⟨Z3859,Z6725,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4238 u117 117),Z7155,(R u65 Z67 65)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5070 u20 20),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2072,(R Z5538 u117 117),Z2072,Z2072⟩,⟨(R u121 Z2954 121),Z6120,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4566 u114 114),Z7812,(R u71 Z328 71)⟩,⟨(R u121 Z1274 121),(R (R Z5180 u20 20) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u36 Z2253 36),(R (R Z5648 u117 117) u124 124),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3388,Z6380,Z3388,Z3388⟩⟩,⟨⟨(R u28 Z554 28),Z4784,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1574,Z5319,Z1574,Z1574⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5801 u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3665,Z6616,Z3665,Z3665⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z4898 u117 117),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R u36 Z1833 36),(R Z5415 u124 124),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z5954,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩,⟨Z3974,Z6814,Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z179,Z4294,(R Z7273 u75 75),Z179⟩,⟨(R Z1074 u117 117),(R Z5091 u20 20),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2121 121),(R Z5574 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3021 57),Z6168,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4646 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1346 28),Z5208,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5738 u114 114),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3456,Z6424,Z3456,Z3456⟩⟩,⟨⟨Z615,(R Z4809 u117 117),Z615,Z615⟩,⟨Z1659,(R Z5346 u114 114),Z1659,Z1659⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z5817 u114 114),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3735,Z6650,Z3735,Z3735⟩⟩,⟨⟨Z859,(R Z4946 u114 114),Z859,Z859⟩,⟨Z1894,Z5438,Z1894,Z1894⟩,⟨(R u62 (R u54 Z2783 54) 62),Z5998,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨(R Z4046 u127 127),Z6869,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4128 u20 20),Z6899,(R u65 Z23 65)⟩,⟨Z917,(R Z5025 u117 117),Z917,Z917⟩,⟨Z1959,(R Z5484 u117 117),Z1959,Z1959⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6040,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z269,(R Z4356 u117 117),Z7597,Z269⟩,⟨(R u7 Z1141 7),(R (R Z5123 u20 20) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,(R Z5611 u114 114),Z2198,Z2198⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6224 u75 75),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z476,(R (R Z4716 u117 117) u124 124),Z476,Z476⟩,⟨(R u28 Z1410 28),(R Z5267 u127 127),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2384 126),(R Z5768 u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3551,Z6478,Z3551,Z3551⟩⟩,⟨⟨(R u80 Z679 80),Z4861,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1756,Z5383,Z1756,Z1756⟩,⟨Z2646,(R (R Z5841 u114 114) u124 124),Z2646,Z2646⟩,⟨Z3806,Z6698,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4194,(R Z7046 u75 75),(R u1 Z39 1)⟩,⟨Z967,(R (R Z5053 u117 117) u127 127),Z967,Z967⟩,⟨(R u7 Z1993 7),(R Z5503 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2929 u88 88) u128 128),Z6090,(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4450,Z7769,(R u7 Z305 7)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R (R Z5159 u20 20) u114 114),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨(R Z2241 u75 75),(R Z5632 u114 114),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3352,Z6284,Z3352,Z3352⟩⟩,⟨⟨Z499,(R Z4761 u20 20),Z499,Z499⟩,⟨(R Z1495 u94 94),(R (R Z5301 u114 114) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2418,(R (R Z5785 u117 117) u127 127),Z2418,Z2418⟩,⟨Z3610,Z6588,Z3610,Z3610⟩⟩,⟨⟨(R u80 Z797 80),(R Z4882 u127 127),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u36 Z1821 36),(R Z5403 u114 114),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2665,(R (R Z5861 u114 114) u127 127),Z2665,Z2665⟩,⟨Z3863,Z6740,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4254,(R Z7220 u75 75),(R u65 Z71 65)⟩,⟨Z1044,(R Z5075 u20 20),Z1044,Z1044⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5553 u114 114),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u121 Z2958 121),Z6138,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z4582 u124 124),Z7825,(R u24 (R u7 Z337 7) 24)⟩,⟨(R u121 Z1280 121),(R (R Z5185 u20 20) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,(R (R Z5652 u124 124) u127 127),Z2258,Z2258⟩,⟨Z3415,Z6390,Z3415,Z3415⟩⟩,⟨⟨Z561,Z4790,Z561,Z561⟩,⟨Z1580,(R Z5323 u117 117),Z1580,Z1580⟩,⟨Z2482,(R (R Z5805 u114 114) u124 124),Z2482,Z2482⟩,⟨Z3696,Z6624,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z823 1),(R Z4902 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1837 36),Z5423,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2717 u100 100) u124 124),(R Z5962 u75 75),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,⟨Z3986,Z6849,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4306 u124 124),(R Z7283 u75 75),(R Z189 u100 100)⟩,⟨(R u24 Z1079 24),(R (R Z5096 u20 20) u114 114),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u121 Z2128 121),Z5578,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),(R Z6182 u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4666 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,(R Z5218 u117 117),Z1378,Z1378⟩,⟨Z2310,(R (R Z5742 u114 114) u127 127),Z2310,Z2310⟩,⟨Z3491,Z6432,Z3491,Z3491⟩⟩,⟨⟨Z623,(R Z4822 u117 117),Z623,Z623⟩,⟨(R u65 Z1689 65),(R Z5350 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R (R Z5824 u114 114) u117 117),Z2576,Z2576⟩,⟨Z3741,Z6658,Z3741,Z3741⟩⟩,⟨⟨Z884,Z4957,Z884,Z884⟩,⟨(R Z1919 u103 103),(R Z5442 u127 127),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6006,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z4062,Z6878,Z4062,Z4062⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37138 ok37138)
