import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s17160 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 917610) (lf 90117) (lf 90117)) (node (lf 11745452199) (lf 1071961172301299734) (lf 11745452199) (lf 11745452199)) (lf 6510338139) (lf 3441023)) (node (node (lf 385041) (lf 1035927976698921014) (lf 385041) (lf 385041)) (node (lf 4362575931) (lf 999903577189777470) (lf 4362575931) (lf 4362575931)) (lf 61030076801067) (lf 136348770959472)) (node (node (lf 7822230218758660702340) (lf 1117015860944175200) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 5436399625) (lf 13872496543863466164312) (lf 954846691000483864)) (node (node (lf 35736342700049) (lf 666609712141336588) (lf 35736342700049) (lf 35736342700049)) (lf 119311307530389) (lf 3350935) (lf 12080218164))) (node (node (node (lf 1204363) (lf 7114014764) (lf 1204363) (lf 1204363)) (node (lf 3959857203) (lf 972874282441244704) (lf 3959857203) (lf 3959857203)) (lf 1585320401457315920) (lf 475147)) (node (node (lf 1433735) (lf 963870381855916086) (lf 1433735) (lf 1433735)) (node (lf 106115691372719) (lf 8191327255104513048646) (lf 106115691372719) (lf 106115691372719)) (lf 16040706222) (lf 117657945423896)) (node (node (lf 5972893719) (lf 7453115184498247565320) (lf 5972893719) (lf 5972893719)) (lf 58829979639883) (lf 3514795) (lf 105563585773596)) (node (node (lf 12013887651) (lf 76967961608204) (lf 12013887651) (lf 12013887651)) (lf 122610110881991) (lf 3490133) (lf 126456051843126))) (node (node (node (lf 13221601413) (lf 819754095744565300) (lf 13221601413) (lf 13221601413)) (node (lf 3691405351) (lf 7305766428382346068006) (lf 3691405351) (lf 3691405351)) (lf 1908901) (lf 1106032)) (node (node (lf 11879456909) (lf 8486457142587358347328) (lf 11879456909) (lf 11879456909)) (lf 1581246) (lf 811091) (lf 810731500911099928)) (node (node (lf 711654513434574986) (lf 855758700152094728) (lf 711654513434574986) (lf 711654513434574986)) (lf 6375989319) (lf 3277083) (lf 7084360458003596869660)) (node (node (lf 819750800901554310) (lf 765688907835981836) (lf 819750800901554310) (lf 819750800901554310)) (lf 8120901719) (lf 3359079) (lf 12885770304))) (node (node (node (lf 83572078723204) (lf 8486457135990288580660) (lf 83572078723204) (lf 83572078723204)) (node (lf 8120623157) (lf 1044928579018293290) (lf 8120623157) (lf 8120623157)) (lf 127008828350631) (lf 7114162187)) (node (node (lf 46732801187861) (lf 1008922872280514644) (lf 46732801187861) (lf 46732801187861)) (lf 6912925767) (lf 8121147447) (lf 9150404799263056248856)) (node (node (lf 1302559) (lf 7305793433487435923464) (lf 1302559) (lf 1302559)) (lf 101553901350691461298487312) (lf 3244331) (lf 9150539909450900865052)) (node (node (lf 11068316686594672508940) (lf 855765297221861396) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 136903762043033) (lf 3424633) (lf 123159664394326)))) (node (node (node (node (lf 286731) (lf 98959939239980) (lf 286731) (lf 286731)) (node (lf 16040452263) (lf 108857020432406) (lf 16040452263) (lf 16040452263)) (lf 123710025162959) (lf 10201686040)) (node (node (lf 647199) (lf 7822284278442500816950) (lf 647199) (lf 647199)) (node (lf 4362575925) (lf 891820483728162884) (lf 4362575925) (lf 4362575925)) (lf 1630363545428901930) (lf 7822122132363240767512)) (node (node (lf 84022336846697872777953286) (lf 104461456883734) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 5973352517) (lf 136905708339416) (lf 8486466127796380549144)) (node (node (lf 87046201075363972919787536) (lf 6124985642184786214924) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 118761551708308) (lf 3260743) (lf 123157382692916))) (node (node (node (lf 1597587) (lf 1008911876090232876) (lf 1597587) (lf 1597587)) (node (lf 12148170899) (lf 972881979022753824) (lf 12148170899) (lf 12148170899)) (lf 15101313240) (lf 12886040640)) (node (node (lf 1695919) (lf 9150593966940080570422) (lf 1695919) (lf 1695919)) (node (lf 105565935550622) (lf 1044946171204337738) (lf 105565935550622) (lf 105565935550622)) (lf 62129856913457) (lf 10201415704)) (node (node (lf 2214797321) (lf 666607517010395144) (lf 2214797321) (lf 2214797321)) (lf 42336231399437) (lf 3293449) (lf 123155772080156)) (node (node (lf 1315079680977813508) (lf 76971182833676) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 135804653068487) (lf 3490135) (lf 12885426234))) (node (node (node (lf 73735) (lf 98963563167796) (lf 73735) (lf 73735)) (node (lf 3691307031) (lf 7305793449980110340134) (lf 3691307031) (lf 3691307031)) (lf 1892455) (lf 16643981323)) (node (node (lf 1543675923) (lf 9150593972437638709312) (lf 1543675923) (lf 1543675923)) (lf 13624713411) (lf 2023603) (lf 810731503327019032)) (node (node (lf 18143888236565) (lf 972852292208558088) (lf 18143888236565) (lf 18143888236565)) (lf 14966972619) (lf 3522845) (lf 810733701947621404)) (node (node (lf 8486322024707295297670) (lf 7969849200743446724620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 66526963769429) (lf 3506539) (lf 737356))) (node (node (node (lf 352267) (lf 963869282344288308) (lf 352267) (lf 352267)) (node (lf 4362510361) (lf 7969849220534656024624) (lf 4362510361) (lf 4362510361)) (lf 135805189808295) (lf 1117009265149542484)) (node (node (lf 117110136283283) (lf 116555749605460) (lf 117110136283283) (lf 117110136283283)) (lf 127008023109831) (lf 7986798679) (lf 9150449835259330035736)) (node (node (lf 6375612447) (lf 8560172030501967134728) (lf 6375612447) (lf 6375612447)) (lf 6107619411) (lf 3244337) (lf 475180)) (node (node (lf 4228259887) (lf 84664543035414) (lf 4228259887) (lf 4228259887)) (lf 136904298930329) (lf 3187075) (lf 15033172058)))) (node (node (node (node (lf 548899) (lf 1116991671687872556) (lf 548899) (lf 548899)) (node (lf 11215908654132681342992) (lf 1044953867785797654) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 123160269275294) (lf 1008892087766876188)) (node (node (lf 1187975) (lf 864791191529979958) (lf 1187975) (lf 1187975)) (node (lf 4094074909) (lf 8560199085085080240196) (lf 4094074909) (lf 4094074909)) (lf 7584211047) (lf 9150287705672744402968)) (node (node (lf 1253401) (lf 855780694075883568) (lf 1253401) (lf 1253401)) (lf 5973254153) (lf 210014640652382) (lf 83569997987864)) (node (node (lf 2886000675) (lf 7231790286609372577804) (lf 2886000675) (lf 2886000675)) (lf 1761367) (lf 3391821) (lf 136351522422836))) (node (node (node (lf 2483101701) (lf 116555346772012) (lf 2483101701) (lf 2483101701)) (node (lf 93091568025196665124454420) (lf 122052099571744) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 7181492323) (lf 14362435670)) (node (node (lf 2214731789) (lf 963875879145439290) (lf 2214731789) (lf 2214731789)) (node (lf 1581121) (lf 1071975465952673872) (lf 1581121) (lf 1581121)) (lf 1657386792662138928) (lf 83567984345112)) (node (node (lf 10268868744) (lf 855758700152012808) (lf 10268868744) (lf 10268868744)) (lf 1695823) (lf 3293455) (lf 819740897712635932)) (node (node (lf 56628540203047) (lf 738667307118886924) (lf 56628540203047) (lf 56628540203047)) (lf 1777753) (lf 3490139) (lf 917562))) (node (node (node (lf 1122439) (lf 8486367063997741006900) (lf 1122439) (lf 1122439)) (node (lf 104465887019174) (lf 8781559997477323096102) (lf 104465887019174) (lf 104465887019174)) (lf 61029808136231) (lf 98961147199499)) (node (node (lf 14161191059) (lf 136347495825484) (lf 14161191059) (lf 14161191059)) (lf 14161600707) (lf 135255098540210) (lf 819738700165857304)) (node (node (lf 10478020867438799962124) (lf 747672310303211528) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 16040845519) (lf 3293473) (lf 8264961085922410414108)) (node (node (lf 90068884532267569981440010) (lf 972854491232206860) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 8120967257) (lf 3408241) (lf 16643981388))) (node (node (node (lf 1400971) (lf 98963563429940) (lf 1400971) (lf 1400971)) (node (lf 1405158271735988248) (lf 8781695110963702595632) (lf 1405158271735988248) (lf 1405158271735988248)) (lf 9076870067985174806694) (lf 123154631229530)) (node (node (lf 117110136316053) (lf 1117010363385856086) (lf 117110136316053) (lf 117110136316053)) (lf 1035945575865442438) (lf 16712130775) (lf 1008889885857775640)) (node (node (lf 6375596055) (lf 909801896888844296) (lf 6375596055) (lf 6375596055)) (lf 14430134467) (lf 3211577) (lf 737324)) (node (node (lf 7449468971) (lf 118753161642006) (lf 7449468971) (lf 7449468971)) (lf 1117015867454570648) (lf 3416479) (lf 16643981402)))) (node (node (node (node (lf 1597573) (lf 100062672109612) (lf 1597573) (lf 1597573)) (node (lf 11879694480) (lf 7969849208440028119066) (lf 11879694480) (lf 11879694480)) (lf 53332690018385) (lf 12080734260)) (node (node (lf 1302667) (lf 100063074943030) (lf 1302667) (lf 1302667)) (node (lf 4362592315) (lf 8781695121958818873412) (lf 4362592315) (lf 4362592315)) (lf 110620845065368920025317422) (lf 10201022488)) (node (node (lf 2214797335) (lf 5682227753418909384712) (lf 2214797335) (lf 2214797335)) (lf 7047094281) (lf 3252619) (lf 10469343260)) (node (node (lf 15235063971) (lf 7969660049559096819724) (lf 15235063971) (lf 15235063971)) (lf 103367511432038939215151174) (lf 3342673) (lf 116560447045686))) (node (node (node (lf 11074084997) (lf 819754092120686644) (lf 11074084997) (lf 11074084997)) (node (lf 99517749035156) (lf 7969849213937586257956) (lf 99517749035156) (lf 99517749035156)) (lf 15504007363) (lf 15436144742)) (node (node (lf 3288604689) (lf 136347495776314) (lf 3288604689) (lf 3288604689)) (node (lf 35738356162593) (lf 8781695132953935151192) (lf 35738356162593) (lf 35738356162593)) (lf 958547) (lf 1008889885857513496)) (node (node (lf 118757524668552) (lf 972852292208476168) (lf 118757524668552) (lf 118757524668552)) (lf 7449747535) (lf 3277079) (lf 1008892084880769052)) (node (node (lf 10847144912193109417990) (lf 6125057699778824273932) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 48934106603545) (lf 3408225) (lf 117660629778496))) (node (node (node (lf 9739988966106397196292) (lf 98963563315252) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 135252682399910) (lf 7969786166841337839658) (lf 135252682399910) (lf 135252682399910)) (lf 131407277777063) (lf 123154631229498)) (node (node (lf 1220629) (lf 9150548947436481200212) (lf 1220629) (lf 1220629)) (lf 14295802051) (lf 2023543) (lf 8264961083723387158552)) (node (node (lf 10537353364) (lf 855758701360300040) (lf 10537353364) (lf 10537353364)) (lf 62128917192781) (lf 3227943) (lf 85769423634460)) (node (node (lf 26941055131685) (lf 81369229344788) (lf 26941055131685) (lf 26941055131685)) (lf 136903762043093) (lf 3359091) (lf 126458065109076))) (node (node (node (lf 702640716170477700) (lf 864791188308705334) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 34638576050203) (lf 891817185193279550) (lf 34638576050203) (lf 34638576050203)) (lf 8121098345) (lf 123152416636939)) (node (node (lf 117110136283269) (lf 123152819290202) (lf 117110136283269) (lf 117110136283269)) (lf 7047012421) (lf 16577650871) (lf 7896161310237346398232)) (node (node (lf 14966841503) (lf 1044909887320621064) (lf 14966841503) (lf 14966841503)) (lf 12544308436063486623812) (lf 3522875) (lf 16643981356)) (node (node (lf 11879702699) (lf 999890383049900054) (lf 11879702699) (lf 11879702699)) (lf 1558297154224275482) (lf 3539325) (lf 136354475212896))))) (node (node (node (node (node (lf 155653) (lf 16643981418) (lf 155653) (lf 155653)) (node (lf 12819226795) (lf 891820483057057814) (lf 12819226795) (lf 12819226795)) (lf 6510338135) (lf 3473791)) (node (node (lf 647185) (lf 100063074795574) (lf 647185) (lf 647185)) (node (lf 4094124085) (lf 1044939574134571070) (lf 4094124085) (lf 4094124085)) (lf 61030076604459) (lf 85772107743256)) (node (node (lf 7822230220957683957892) (lf 1117019159479009382) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7047159879) (lf 136905775456473) (lf 9150539907251877609496)) (node (node (lf 53330676293657) (lf 5682263784414951669772) (lf 53330676293657) (lf 53330676293657)) (lf 117112149942421) (lf 3547567) (lf 116560312827956))) (node (node (node (lf 1335435) (lf 7516667948) (lf 1335435) (lf 1335435)) (node (lf 3959873587) (lf 882809985133166624) (lf 3959873587) (lf 3959873587)) (lf 1585320401457315872) (lf 1138746)) (node (node (lf 1695879) (lf 9150548930943806783542) (lf 1695879) (lf 1695879)) (node (lf 106115691372703) (lf 8560262136579375169606) (lf 106115691372703) (lf 106115691372703)) (lf 131407076245678) (lf 10201284632)) (node (node (lf 2214797333) (lf 630578719991365640) (lf 2214797333) (lf 2214797333)) (lf 113263322349706) (lf 3178761) (lf 116558702215196)) (node (node (lf 15235113123) (lf 738667307118805004) (lf 15235113123) (lf 15235113123)) (lf 135804653084887) (lf 3359063) (lf 12214681654))) (node (node (node (lf 11074183301) (lf 9150404814656219037748) (lf 11074183301) (lf 11074183301)) (node (lf 3691405335) (lf 7969849215037097885734) (lf 3691405335) (lf 3691405335)) (lf 15637979301) (lf 917515)) (node (node (lf 11879456905) (lf 9150539929242110165056) (lf 11879456905) (lf 11879456905)) (lf 12953567408) (lf 13651122103079349665842) (lf 7822230218754297856024)) (node (node (lf 85772310036618) (lf 882780298318970888) (lf 85772310036618) (lf 85772310036618)) (lf 7449731143) (lf 3375389) (lf 810733700873879580)) (node (node (lf 1035923583015338118) (lf 7969759128750899150860) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5973401625) (lf 3359083) (lf 12885819456))) (node (node (node (lf 83572548509830) (lf 954862084163272756) (lf 83572548509830) (lf 83572548509830)) (node (lf 4362526745) (lf 1071950177185169450) (lf 4362526745) (lf 4362526745)) (lf 135805726941383) (lf 9329000524)) (node (node (lf 99516071190675) (lf 9150593983432754987092) (lf 99516071190675) (lf 99516071190675)) (lf 98531217821735768159698950) (lf 974951) (lf 864774695634288664)) (node (node (lf 2214846491) (lf 7453367386077380771848) (lf 2214846491) (lf 2214846491)) (lf 1728595) (lf 3309867) (lf 1116978477548781596)) (node (node (lf 1433647) (lf 81369229426708) (lf 1433647) (lf 1433647)) (lf 136904298930389) (lf 3449251) (lf 126458199326806)))) (node (node (node (node (lf 548875) (lf 1008905279020367916) (lf 548875) (lf 548875)) (node (lf 16040583343) (lf 111056043720726) (lf 16040583343) (lf 16040583343)) (lf 123160269340878) (lf 1008889888743620632)) (node (node (lf 647215) (lf 7896071254737473241142) (lf 647215) (lf 647215)) (node (lf 4362575917) (lf 7969885260326791331908) (lf 4362575917) (lf 4362575917)) (lf 1630361895557480490) (lf 7895909108658213191704)) (node (node (lf 84023517438318590189256710) (lf 7852392480) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7047094341) (lf 16712007896) (lf 963853890255241240)) (node (node (lf 1335331) (lf 6272559594774731063308) (lf 1335331) (lf 1335331)) (lf 972894631594852500) (lf 3293511) (lf 126455917625396))) (node (node (node (lf 1597603) (lf 1035933474257109036) (lf 1597603) (lf 1597603)) (node (lf 12282388643) (lf 999903577189629984) (lf 12282388643) (lf 12282388643)) (lf 1843422) (lf 622603)) (node (node (lf 7600842271574581133446) (lf 100063075188790) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105565935485086) (lf 8560262138778398425162) (lf 105565935485086) (lf 105565935485086)) (lf 62129856716849) (lf 10201464856)) (node (node (lf 5972959257) (lf 7969660047360073564168) (lf 5972959257) (lf 5972959257)) (lf 44535388872717) (lf 3162383) (lf 10469851164)) (node (node (lf 12148056227) (lf 6051225687487578062860) (lf 12148056227) (lf 12148056227)) (lf 1108007568621101266) (lf 3359067) (lf 14227767354))) (node (node (node (lf 188423) (lf 1116991671687921716) (lf 188423) (lf 188423)) (node (lf 7986405399) (lf 882796791798988838) (lf 7986405399) (lf 7986405399)) (lf 61029942616135) (lf 16644137080)) (node (node (lf 1812127763) (lf 1116998268758081600) (lf 1812127763) (lf 1812127763)) (lf 14161584323) (lf 1859795) (lf 9150395792063801491480)) (node (node (lf 18143888236557) (lf 999873890375434248) (lf 18143888236557) (lf 18143888236557)) (lf 16040714443) (lf 3178785) (lf 810733702350274588)) (node (node (lf 58827831877675) (lf 882782498147827724) (lf 58827831877675) (lf 58827831877675)) (lf 8120901717) (lf 3285391) (lf 15033172044))) (node (node (node (lf 614411) (lf 8486466143189543338036) (lf 614411) (lf 614411)) (node (lf 8120705077) (lf 972874282441506864) (lf 8120705077) (lf 8120705077)) (lf 9076870068535266394310) (lf 1035945571368353878)) (node (node (lf 99516339658901) (lf 1117009263874359380) (lf 99516339658901) (lf 99516339658901)) (lf 963883583311200390) (lf 7986798647) (lf 954846689524023320)) (node (node (lf 2080595991) (lf 891787498379329544) (lf 2080595991) (lf 2080595991)) (lf 14430150867) (lf 3309873) (lf 12885426220)) (node (node (lf 7449485359) (lf 855768595756695574) (lf 7449485359) (lf 7449485359)) (lf 1117015867454570708) (lf 3219847) (lf 15435874394)))) (node (node (node (node (lf 1138821) (lf 100059450884140) (lf 1138821) (lf 1138821)) (node (lf 11216124826914795126800) (lf 1071984262045827094) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1008928926440472734) (lf 1116978478823964700)) (node (node (lf 1302673) (lf 9150449851752004452406) (lf 1302673) (lf 1302673)) (node (lf 4094009373) (lf 972885277557784644) (lf 4094009373) (lf 4094009373)) (lf 7449960551) (lf 10200907800)) (node (node (lf 18143619768341) (lf 96764875636784) (lf 18143619768341) (lf 18143619768341)) (lf 7046995977) (lf 210014640652350) (lf 83570400641048)) (node (node (lf 11208532131) (lf 7305577262904345001996) (lf 11208532131) (lf 11208532131)) (lf 52232775720983) (lf 3440973) (lf 12214288438))) (node (node (node (lf 4630585349) (lf 117653784674348) (lf 4630585349) (lf 4630585349)) (node (lf 99517816152213) (lf 1044953867785797664) (lf 99517816152213) (lf 99517816152213)) (lf 1892579) (lf 1138778)) (node (node (lf 2214731785) (lf 1035933474257109050) (lf 2214731785) (lf 2214731785)) (node (lf 4362592317) (lf 1044957166320730192) (lf 4362592317) (lf 4362592317)) (lf 1657386792661942320) (lf 954846689523761176)) (node (node (lf 14496768148) (lf 882780298318888968) (lf 14496768148) (lf 14496768148)) (lf 5436465227) (lf 3326223) (lf 85765799641116)) (node (node (lf 10846928735012479320070) (lf 747674506507845644) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 53332287348821) (lf 3318163) (lf 16643981370))) (node (node (node (lf 1368199) (lf 864790092018352180) (lf 1368199) (lf 1368199)) (node (lf 1107989974220161190) (lf 972868784883367974) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 108203214782563847118798918) (lf 98963160465419)) (node (node (lf 12013756563) (lf 963886874530332756) (lf 12013756563) (lf 12013756563)) (lf 15235342531) (lf 991349) (lf 7822239225953552613400)) (node (node (lf 10478020865789331144716) (lf 8560054936911655288840) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 6510223439) (lf 3195173) (lf 819740901605031964)) (node (node (lf 95668988559498) (lf 1044912086343876620) (lf 95668988559498) (lf 95668988559498)) (lf 6510288921) (lf 3457393) (lf 117661971955796))) (node (node (node (lf 1663115) (lf 9150593965840568942644) (lf 1663115) (lf 1663115)) (node (lf 1405189058061565976) (lf 7305793463174249873470) (lf 1405189058061565976) (lf 1405189058061565976)) (lf 1908841) (lf 7114276875)) (node (node (lf 99516339626117) (lf 8486511197877514797142) (lf 99516339626117) (lf 99516339626117)) (lf 8486466157489704943750) (lf 16712130743) (lf 1035911484024651800)) (node (node (lf 6375858207) (lf 8560199052099731406856) (lf 6375858207) (lf 6375858207)) (lf 14430134419) (lf 3227961) (lf 15033172012)) (node (node (lf 4228243495) (lf 122052099178518) (lf 4228243495) (lf 4228243495)) (lf 1117015867454554264) (lf 3441021) (lf 126458870415456)))) (node (node (node (node (lf 1138823) (lf 100063074762796) (lf 1138823) (lf 1138823)) (node (lf 12886352016) (lf 1044919782925271066) (lf 12886352016) (lf 12886352016)) (lf 53332690018337) (lf 12214919222)) (node (node (lf 1433739) (lf 954863182601158710) (lf 1433739) (lf 1433739)) (node (lf 4362592311) (lf 8781560015069509140550) (lf 4362592311) (lf 4362592311)) (lf 16040902862) (lf 105563317338136)) (node (node (lf 48930482233367) (lf 6124949611188743929864) (lf 48930482233367) (lf 48930482233367)) (lf 7047159817) (lf 3318163) (lf 98966515908636)) (node (node (lf 11476983971) (lf 8191020978444014092300) (lf 11476983971) (lf 11476983971)) (lf 103367511432038939215151126) (lf 3375445) (lf 117659958689846))) (node (node (node (lf 13221568645) (lf 7084369478396991160372) (lf 13221568645) (lf 13221568645)) (node (lf 12148048020) (lf 999889283538616356) (lf 12148048020) (lf 12148048020)) (lf 15504007331) (lf 15436177510)) (node (node (lf 5436088337) (lf 136347495825466) (lf 5436088337) (lf 5436088337)) (lf 4362477601) (lf 974947) (lf 1035911484024389656)) (node (node (lf 1269787) (lf 999873890375352328) (lf 1269787) (lf 1269787)) (lf 5302214727) (lf 3293463) (lf 85769020866588)) (node (node (lf 88859811120685952352403462) (lf 6272631652368769122316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6510288983) (lf 3440993) (lf 12885639232))) (node (node (node (lf 684626317392527492) (lf 7896161325630509187124) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1107989974220161190) (lf 7969849217236121141290) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 135805324288199) (lf 136348770959418)) (node (node (lf 29139004497941) (lf 1035944469373599828) (lf 29139004497941) (lf 29139004497941)) (lf 14295801989) (lf 991351) (lf 8486322012608304431128)) (node (node (lf 10537353356) (lf 7969849198544423469064) (lf 10537353356) (lf 10537353356)) (lf 7584096337) (lf 3260711) (lf 7822284264148849655836)) (node (node (lf 26941055131661) (lf 7010456383720266088468) (lf 26941055131661) (lf 26941055131661)) (lf 119311441764505) (lf 3252619) (lf 14227996756))) (node (node (node (lf 79174300680324) (lf 954863182198292534) (lf 79174300680324) (lf 79174300680324)) (node (lf 11584834534455804051498) (lf 7969885257028256448574) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 16712016103) (lf 1117015862219309152)) (node (node (lf 6641530511650192507012) (lf 1117015860944044122) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4765294601) (lf 2039929) (lf 954846689926742040)) (node (node (lf 35736342732825) (lf 8560262102494514708488) (lf 35736342732825) (lf 35736342732825)) (lf 12544308436063486623764) (lf 3244351) (lf 100067638165556)) (node (node (lf 11879702695) (lf 891817184522125334) (lf 11879702695) (lf 11879702695)) (lf 1558297154224209946) (lf 3359103) (lf 15435907174))))) (node (node (node (node (node (lf 286725) (lf 16643981424) (lf 286725) (lf 286725)) (node (lf 16040452267) (lf 909834881834975254) (lf 16040452267) (lf 16040452267)) (lf 6376087639) (lf 3506559)) (node (node (lf 385035) (lf 1116992771199549494) (lf 385035) (lf 385035)) (node (lf 4094124077) (lf 8191327250706466537534) (lf 4094124077) (lf 4094124077)) (lf 1630363545429098570) (lf 6715317487938654404632)) (node (node (lf 7822230220957885309060) (lf 1117019159479058534) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 5973270537) (lf 16712122600) (lf 963853889181499416)) (node (node (lf 87045020344130017658339344) (lf 666609712812425228) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 119311307415701) (lf 3162439) (lf 117659824472116))) (node (node (node (lf 1597579) (lf 136347495383084) (lf 1597579) (lf 1597579)) (node (lf 12282405043) (lf 891817184522125344) (lf 12282405043) (lf 12282405043)) (lf 1585320401054597152) (lf 12886007872)) (node (node (lf 1433759) (lf 1008906378532306998) (lf 1433759) (lf 1433759)) (node (lf 864796144030826654) (lf 8781650087062056714310) (lf 864796144030826654) (lf 864796144030826654)) (lf 131407076245678) (lf 123155503644696)) (node (node (lf 1677893641) (lf 666607513118081032) (lf 1677893641) (lf 1677893641)) (lf 44535388921925) (lf 3227913) (lf 117658213859356)) (node (node (lf 8338730055520019054755) (lf 882782497342144524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 135804250415303) (lf 3408215) (lf 12214730806))) (node (node (node (lf 13221666949) (lf 864790088797077556) (lf 13221666949) (lf 13221666949)) (node (lf 4228309031) (lf 8191210143922015158310) (lf 4228309031) (lf 4228309031)) (lf 1613989) (lf 1138800)) (node (node (lf 96766755176584) (lf 8486466149786613104704) (lf 96766755176584) (lf 96766755176584)) (lf 1581232) (lf 2023651) (lf 7896017195049270280216)) (node (node (lf 86871821664394) (lf 891787497707929608) (lf 86871821664394) (lf 86871821664394)) (lf 7449862223) (lf 3473693) (lf 8264952078723155656732)) (node (node (lf 1035927981061849222) (lf 792710505600253964) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 66526426882073) (lf 3391851) (lf 136352327729216))) (node (node (node (lf 106507) (lf 954862084565925940) (lf 106507) (lf 106507)) (node (lf 8120705079) (lf 8560262121186212380714) (lf 8120705079) (lf 8120705079)) (lf 135805726941351) (lf 7516815371)) (node (node (lf 99516339626131) (lf 1035944469642133588) (lf 99516339626131) (lf 99516339626131)) (lf 127007486173379) (lf 974935) (lf 7822284261949826400280)) (node (node (lf 2214846487) (lf 882780299124572168) (lf 2214846487) (lf 2214846487)) (lf 5839167571) (lf 3457325) (lf 12080021548)) (node (node (lf 3288719403) (lf 972858889278324756) (lf 3288719403) (lf 3288719403)) (lf 123709622493337) (lf 3473785) (lf 14362214486)))) (node (node (node (node (lf 286739) (lf 1035926877187244076) (lf 286739) (lf 286739)) (node (lf 1450033) (lf 118753162035222) (lf 1450033) (lf 1450033)) (lf 1008928926440472734) (lf 83569997447179)) (node (node (lf 81605370723245044590002182) (lf 8265006136212335362102) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362575901) (lf 8560181070686570725444) (lf 4362575901) (lf 4362575901)) (lf 62129856929895) (lf 702645110793535512)) (node (node (lf 84023517546408279848181766) (lf 127551201411104) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 5436383241) (lf 25502318652) (lf 9150548914451132366872)) (node (node (lf 2617548835) (lf 6493920523659648335884) (lf 2617548835) (lf 2617548835)) (lf 117112082825364) (lf 3408201) (lf 12080463924))) (node (node (node (lf 7158066364012550996100) (lf 105560632983596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282388627) (lf 1071961172301299744) (lf 12282388627) (lf 12282388627)) (lf 15101313240) (lf 14227767307)) (node (node (lf 1187857) (lf 1116992771199942710) (lf 1187857) (lf 1187857)) (node (lf 864796144030826654) (lf 999917870841004112) (lf 864796144030826654) (lf 864796144030826654)) (lf 62129454063665) (lf 136349643374616)) (node (node (lf 5972893705) (lf 693629111150755848) (lf 5972893705) (lf 5972893705)) (lf 1495239061920104460) (lf 3244303) (lf 10469900316)) (node (node (lf 12148056197) (lf 7010456379322219577356) (lf 12148056197) (lf 12148056197)) (lf 1108004270019068102) (lf 3391835) (lf 737338))) (node (node (node (lf 319495) (lf 7822284277342989189172) (lf 319495) (lf 319495)) (node (lf 34638307581975) (lf 7453376409769309945894) (lf 34638307581975) (lf 34638307581975)) (lf 61029942616103) (lf 5100634123)) (node (node (lf 10403094675) (lf 1116998268758130752) (lf 10403094675) (lf 10403094675)) (lf 15235326147) (lf 1859763) (lf 819738698957897752)) (node (node (lf 15944730714125) (lf 7231871349203642138632) (lf 15944730714125) (lf 15944730714125)) (lf 14966972615) (lf 3244321) (lf 9150395794262824747036)) (node (node (lf 58827831894059) (lf 8560172032700990390284) (lf 58827831894059) (lf 58827831894059)) (lf 5973385241) (lf 3309935) (lf 868428))) (node (node (node (lf 1155211) (lf 9150548929844295155764) (lf 1155211) (lf 1155211)) (node (lf 8120606745) (lf 1044931877553176624) (lf 8120606745) (lf 8120606745)) (lf 9076870068535266394278) (lf 117654858416139)) (node (node (lf 117108525703317) (lf 1035945568885227606) (lf 117108525703317) (lf 117108525703317)) (lf 1035941177349128326) (lf 7986667575) (lf 963853888912982040)) (node (node (lf 4228112411) (lf 7969885227341442498568) (lf 4228112411) (lf 4228112411)) (lf 14295916739) (lf 3424565) (lf 622636)) (node (node (lf 3154468903) (lf 104457765650454) (lf 3154468903) (lf 3154468903)) (lf 1008925627905638552) (lf 3375485) (lf 868442)))) (node (node (node (node (lf 1204357) (lf 864791188308672556) (lf 1204357) (lf 1204357)) (node (lf 11216124835161333678096) (lf 855768595756744730) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 122609909481630) (lf 360459)) (node (node (lf 1433745) (lf 100061598548022) (lf 1433745) (lf 1433745)) (node (lf 1564735) (lf 1044942872669454404) (lf 1564735) (lf 1564735)) (lf 7449960527) (lf 98966247473176)) (node (node (lf 1677910037) (lf 5460866824533992112136) (lf 1677910037) (lf 1677910037)) (lf 7047159889) (lf 210014640521278) (lf 1008889886931681304)) (node (node (lf 11476967587) (lf 7453151215494289850380) (lf 11476967587) (lf 11476967587)) (lf 48934106488855) (lf 3457357) (lf 105565330604086))) (node (node (node (lf 9463472261) (lf 123152416636972) (lf 9463472261) (lf 9463472261)) (node (lf 12148162724) (lf 7969759141945038684196) (lf 12148162724) (lf 12148162724)) (lf 1859779) (lf 15033171979)) (node (node (lf 3288473609) (lf 1116998268757737530) (lf 3288473609) (lf 3288473609)) (node (lf 4362592305) (lf 1071984262045827152) (lf 4362592305) (lf 4362592305)) (lf 1657386792259289136) (lf 963853888912719896)) (node (node (lf 118757524668552) (lf 891787497707847688) (lf 118757524668552) (lf 118757524668552)) (lf 5436465223) (lf 3162391) (lf 864776894657429532)) (node (node (lf 10847144907794593103878) (lf 855760899175350284) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5973401685) (lf 3342687) (lf 12885524544))) (node (node (node (lf 1630343) (lf 9150449850652492824628) (lf 1630343) (lf 1630343)) (node (lf 135252682399922) (lf 1044926379995037734) (lf 135252682399922) (lf 135252682399922)) (lf 128108608643239) (lf 98963563118603)) (node (node (lf 14161240211) (lf 8265105231896812109908) (lf 14161240211) (lf 14161240211)) (lf 1613893) (lf 958549) (lf 7896026202248525037592)) (node (node (lf 10478020867438799912972) (lf 7231979435594699227144) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 6510223437) (lf 3162407) (lf 864776894657544220)) (node (node (lf 11678343306) (lf 81366008119316) (lf 11678343306) (lf 11678343306)) (lf 8120901657) (lf 3482023) (lf 14227816532))) (node (node (node (lf 1155085) (lf 1116991671688314932) (lf 1155085) (lf 1155085)) (node (lf 1405189058732671000) (lf 7969876249829001691198) (lf 1405189058732671000) (lf 1405189058732671000)) (lf 7584161895) (lf 7516930055)) (node (node (lf 117108525670533) (lf 9150593984532266614870) (lf 117108525670533) (lf 117108525670533)) (lf 5436399685) (lf 16577781975) (lf 83569997873176)) (node (node (lf 12819095707) (lf 972852292208951304) (lf 12819095707) (lf 12819095707)) (lf 963886882651390098) (lf 3277113) (lf 868396)) (node (node (lf 7449468967) (lf 855775192826560534) (lf 7449468967) (lf 7449468967)) (lf 52232909840411) (lf 3473789) (lf 15033253984)))) (node (node (node (node (lf 1204359) (lf 105557411708972) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 855775192826560544) (lf 1466419) (lf 1466419)) (lf 53332689952801) (lf 12214255627)) (node (node (lf 1695883) (lf 8265096208204882935862) (lf 1695883) (lf 1695883)) (node (lf 4228341815) (lf 972886377069412422) (lf 4228341815) (lf 4228341815)) (lf 16040902830) (lf 10201169944)) (node (node (lf 1677910025) (lf 7231754255613330292744) (lf 1677910025) (lf 1677910025)) (lf 12101532535098593296452) (lf 3350935) (lf 100066027552796)) (node (node (lf 12013854883) (lf 8559955859918876213260) (lf 12013854883) (lf 12013854883)) (lf 103367511405016791359471638) (lf 3391829) (lf 12214550582))) (node (node (node (lf 10000375941) (lf 7896026217641687826484) (lf 10000375941) (lf 10000375941)) (node (lf 1499191) (lf 8781623046772594769956) (lf 1499191) (lf 1499191)) (lf 15638225061) (lf 1138794)) (node (node (lf 5436219409) (lf 7896161332227578953792) (lf 5436219409) (lf 5436219409)) (lf 12953567408) (lf 974931) (lf 83570400264216)) (node (node (lf 50031738724379) (lf 693629111553441800) (lf 50031738724379) (lf 50031738724379)) (lf 6375989323) (lf 3326231) (lf 1116978477548273692)) (node (node (lf 127005875298467) (lf 7969732107153134878732) (lf 127005875298467) (lf 127005875298467)) (lf 66526963769431) (lf 3490145) (lf 123158187999296))) (node (node (node (lf 684626317392527492) (lf 954862083089530932) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4362526773) (lf 8560172049193664806954) (lf 4362526773) (lf 4362526773)) (lf 128108608413863) (lf 1008911876090232839)) (node (node (lf 46731190542357) (lf 116555749474388) (lf 46731190542357) (lf 46731190542357)) (lf 116561454579844) (lf 8121147495) (lf 819738702179123224)) (node (node (lf 86321998758028) (lf 8560145008904202862600) (lf 86321998758028) (lf 86321998758028)) (lf 6510223377) (lf 3309863) (lf 9150449837458353291292)) (node (node (lf 24741897609229) (lf 7969687075554907602964) (lf 24741897609229) (lf 24741897609229)) (lf 136904298930391) (lf 3375481) (lf 136353669906516))) (node (node (node (lf 85771571798154) (lf 963870381587251254) (lf 85771571798154) (lf 85771571798154)) (node (lf 11584834534455804051482) (lf 8560181067388035842110) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 16644907238) (lf 136347495776267)) (node (node (lf 7822122132367603810436) (lf 126451354222682) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 5973352519) (lf 8121147497) (lf 8265096191712208519192)) (node (node (lf 53328528777241) (lf 8781623031379431981064) (lf 53328528777241) (lf 53328528777241)) (lf 102762974708232082422267924) (lf 3277119) (lf 12080070708)) (node (node (lf 12819243183) (lf 972881979022753814) (lf 12819243183) (lf 12819243183)) (lf 1558295504352788506) (lf 3383707) (lf 15435956326))))) (node (node (node (node (node (lf 155659) (lf 819754091852234796) (lf 155659) (lf 155659)) (node (lf 12819226791) (lf 107757508788246) (lf 12819226791) (lf 12819226791)) (lf 105784551419033653416149022) (lf 10200743947)) (node (node (lf 385055) (lf 864791189114060854) (lf 385055) (lf 385055)) (node (lf 4094124061) (lf 8560262132181328658494) (lf 4094124061) (lf 4094124061)) (lf 1630363545429098538) (lf 702645109854011416)) (node (node (lf 47832447000599) (lf 136347495825514) (lf 47832447000599) (lf 47832447000599)) (lf 7047012361) (lf 16712122584) (lf 8265105198911463276568)) (node (node (lf 87046200935750735069642768) (lf 6051198665889813790732) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 118761551708356) (lf 3227975) (lf 12080332852))) (node (node (node (lf 1335443) (lf 954868679756480556) (lf 1335443) (lf 1335443)) (node (lf 12148170915) (lf 104458973855776) (lf 12148170915) (lf 12148170915)) (lf 15101313240) (lf 12885426187)) (node (node (lf 1695903) (lf 100063075057718) (lf 1695903) (lf 1695903)) (node (lf 105565935550638) (lf 972888576092667978) (lf 105565935550638) (lf 105565935550638)) (lf 62129856913489) (lf 126454038577176)) (node (node (lf 5972893717) (lf 666607513789169672) (lf 5972893717) (lf 5972893717)) (lf 44535388921869) (lf 3260681) (lf 10469720092)) (node (node (lf 1351717) (lf 909804095509020684) (lf 1351717) (lf 1351717)) (lf 122609976631495) (lf 3424599) (lf 136351656640566))) (node (node (node (lf 13221798021) (lf 98963160514612) (lf 13221798021) (lf 13221798021)) (node (lf 4228309015) (lf 8781505954281794551846) (lf 4228309015) (lf 4228309015)) (lf 127558517031076) (lf 16644104312)) (node (node (lf 1204243) (lf 9150548936441364922432) (lf 1204243) (lf 1204243)) (lf 13356277955) (lf 2023635) (lf 8486313005409049673752)) (node (node (lf 1286173) (lf 74772159660040) (lf 1286173) (lf 1286173)) (lf 13893198023) (lf 3490077) (lf 8486313007608072929308)) (node (node (lf 1035927981531652230) (lf 7969786150348663422988) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 6510288981) (lf 3457387) (lf 14227767372))) (node (node (node (lf 221195) (lf 9150539922645040398388) (lf 221195) (lf 221195)) (node (lf 8120623129) (lf 855780691592855600) (lf 8120623129) (lf 8120623129)) (lf 131407143297191) (lf 116555346771979)) (node (node (lf 117108525670547) (lf 1035944470044786772) (lf 117108525670547) (lf 117108525670547)) (lf 127008023044291) (lf 974903) (lf 7896071238244798824472)) (node (node (lf 4228128799) (lf 7969876220142187741192) (lf 4228128799) (lf 4228128799)) (lf 6107603027) (lf 3178801) (lf 12214255660)) (node (node (lf 3288719399) (lf 1071938082556870676) (lf 3288719399) (lf 3288719399)) (lf 136903762026649) (lf 3506553) (lf 136353804124246)))) (node (node (node (node (lf 548883) (lf 98963563118636) (lf 548883) (lf 548883)) (node (lf 62126769446957) (lf 127550328799254) (lf 62126769446957) (lf 62126769446957)) (lf 123160269340830) (lf 10469212171)) (node (node (lf 1187979) (lf 8486367065097252634678) (lf 1187979) (lf 1187979)) (node (lf 4094074925) (lf 909834882237677636) (lf 4094074925) (lf 4094074925)) (lf 7584211051) (lf 8486204919017992585240)) (node (node (lf 84023517546408279781031942) (lf 855775196517744678) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 7047159877) (lf 7449862207) (lf 1008889885857890328)) (node (node (lf 2885984291) (lf 7010429357724455305228) (lf 2885984291) (lf 2885984291)) (lf 118761551593620) (lf 3375437) (lf 12080513076))) (node (node (node (lf 872488965) (lf 1116998268757737516) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 118753162035232) (lf 1482805) (lf 1482805)) (lf 1843416) (lf 14228217940)) (node (node (lf 1140957193) (lf 954868679756480570) (lf 1140957193) (lf 1140957193)) (node (lf 105015575691422) (lf 1044953867785797712) (lf 105015575691422) (lf 105015575691422)) (lf 1657386792662138960) (lf 819738698689380376)) (node (node (lf 119307280490633) (lf 74768938352648) (lf 119307280490633) (lf 119307280490633)) (lf 1495239061920055308) (lf 3260687) (lf 136349911810076)) (node (node (lf 98967120789636) (lf 7969687071156861091852) (lf 98967120789636) (lf 98967120789636)) (lf 1108007568553951430) (lf 3473755) (lf 15033172026))) (node (node (node (lf 581639) (lf 8265006135112823734324) (lf 581639) (lf 581639)) (node (lf 105015642841255) (lf 891803991053746214) (lf 105015642841255) (lf 105015642841255)) (lf 57731273252903) (lf 6040158219)) (node (node (lf 12013707411) (lf 1117015860944044108) (lf 12013707411) (lf 12013707411)) (lf 13624729795) (lf 1728691) (lf 7084369463003828371480)) (node (node (lf 18143888187405) (lf 7305658325498614562824) (lf 18143888187405) (lf 18143888187405)) (lf 16040714439) (lf 3277089) (lf 7084369465202851627036)) (node (node (lf 90067113590792198824411146) (lf 891789697402585100) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 66526426865689) (lf 3375473) (lf 917580))) (node (node (node (lf 1269899) (lf 1035926877187555380) (lf 1269899) (lf 1269899)) (node (lf 8120705049) (lf 8560262124484747264048) (lf 8120705049) (lf 8120705049)) (lf 9076843046387410583718) (lf 1117010364661170262)) (node (node (lf 99516071190661) (lf 117655261102166) (lf 99516071190661) (lf 99516071190661)) (lf 1035945575395639430) (lf 16712130791) (lf 83568924131352)) (node (node (lf 4228112407) (lf 8560181037701221892104) (lf 4228112407) (lf 4228112407)) (lf 14295916691) (lf 3178809) (lf 14362001452)) (node (node (lf 4228243499) (lf 5368971286) (lf 4228243499) (lf 4228243499)) (lf 1117012018962530456) (lf 3391869) (lf 917594)))) (node (node (node (node (lf 1335429) (lf 1008906378532012076) (lf 1335429) (lf 1335429)) (node (lf 12886352046) (lf 972862187813208090) (lf 12886352046) (lf 12886352046)) (lf 1843297) (lf 1138732)) (node (node (lf 1695889) (lf 1008906378532192310) (lf 1695889) (lf 1695889)) (node (lf 35738356244535) (lf 8560262135479863541828) (lf 35738356244535) (lf 35738356244535)) (lf 7449927727) (lf 100065759117336)) (node (node (lf 18143619768329) (lf 630578716099051528) (lf 18143619768329) (lf 18143619768329)) (lf 5973352457) (lf 3187075) (lf 9150593950447406153752)) (node (node (lf 12013838499) (lf 666609716033650700) (lf 12013838499) (lf 12013838499)) (lf 52232641372183) (lf 3490125) (lf 12214435894))) (node (node (node (lf 10000343173) (lf 136347495776300) (lf 10000343173) (lf 10000343173)) (node (lf 12148162708) (lf 7969786163542802956324) (lf 12148162708) (lf 12148162708)) (lf 1859747) (lf 15033524320)) (node (node (lf 5435957257) (lf 1117010363385823290) (lf 5435957257) (lf 5435957257)) (node (lf 4362592289) (lf 8560289168072744091736) (lf 4362592289) (lf 4362592289)) (lf 958563) (lf 83568923869208)) (node (node (lf 14496768136) (lf 74772159578120) (lf 14496768136) (lf 14496768136)) (lf 6376005711) (lf 3227927) (lf 954848888547016732)) (node (node (lf 10847144912192639614982) (lf 972854491231813644) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 66526426882133) (lf 3375457) (lf 116561118134336))) (node (node (node (lf 1122313) (lf 954862082686812212) (lf 1122313) (lf 1122313)) (node (lf 135252212596902) (lf 8560262118987189125158) (lf 135252212596902) (lf 135252212596902)) (lf 131407277777095) (lf 1116991672963498036)) (node (node (lf 945853788618653843) (lf 963886875604074580) (lf 945853788618653843) (lf 945853788618653843)) (lf 5704884293) (lf 958517) (lf 819738701105381400)) (node (node (lf 86321998758028) (lf 7305766411889671651336) (lf 86321998758028) (lf 86321998758028)) (lf 7583965261) (lf 3211559) (lf 85769020981276)) (node (node (lf 11476942986) (lf 855765297221779476) (lf 11476942986) (lf 11476942986)) (lf 123709622509781) (lf 3506545) (lf 123159530176596))) (node (node (node (lf 42334217805837) (lf 1116991671688364084) (lf 42334217805837) (lf 42334217805837)) (node (lf 1405189058732654616) (lf 8781532989073698357310) (lf 1405189058732654616) (lf 1405189058732654616)) (lf 8121032807) (lf 136348770959450)) (node (node (lf 117110136348821) (lf 1035951066443415642) (lf 117110136348821) (lf 117110136348821)) (lf 5973270597) (lf 16577781943) (lf 83570400526360)) (node (node (lf 14966579355) (lf 999873890375827464) (lf 14966579355) (lf 14966579355)) (lf 1744981) (lf 3359035) (lf 917548)) (node (node (lf 7449600047) (lf 972868784883023894) (lf 7449600047) (lf 7449600047)) (lf 1558297154224275530) (lf 3506557) (lf 15033303136)))) (node (node (node (node (lf 1335431) (lf 116553870164012) (lf 1335431) (lf 1335431)) (node (lf 3691421747) (lf 855780690384781344) (lf 3691421747) (lf 3691421747)) (lf 53332287299617) (lf 12214951990)) (node (node (lf 1302663) (lf 9150539923744552026166) (lf 1302663) (lf 1302663)) (node (lf 96111964126363120197550110) (lf 1044943972181082182) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 131407076245678) (lf 116558433779736)) (node (node (lf 48929945346057) (lf 7305541231908302716936) (lf 48929945346057) (lf 48929945346057)) (lf 58829979623499) (lf 3482023) (lf 10469457948)) (node (node (lf 15235080355) (lf 8781316788803793485836) (lf 15235080355) (lf 15235080355)) (lf 119311441748167) (lf 3424597) (lf 123157516910646))) (node (node (node (lf 11074117765) (lf 8264961099116549947444) (lf 11074117765) (lf 11074117765)) (node (lf 4228309043) (lf 7969759143044550311974) (lf 4228309043) (lf 4228309043)) (lf 15235326117) (lf 917511)) (node (node (lf 9731940489) (lf 8265096213702441074752) (lf 9731940489) (lf 9731940489)) (lf 12953567408) (lf 974899) (lf 1116976278525018136)) (node (node (lf 85232590957989897410068490) (lf 747672307484590088) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 7449731147) (lf 3244315) (lf 810733698726395932)) (node (node (lf 127005875364007) (lf 7231889365801174908940) (lf 127005875364007) (lf 127005875364007)) (lf 53332287348761) (lf 3514795) (lf 126456722931776))) (node (node (node (lf 79174032212100) (lf 8265096207105371308084) (lf 79174032212100) (lf 79174032212100)) (node (lf 3691421721) (lf 972870983906623530) (lf 3691421721) (lf 3691421721)) (lf 131407143526599) (lf 1008911876090232843)) (node (node (lf 46732801155093) (lf 1008922871877861460) (lf 46732801155093) (lf 46732801155093)) (lf 1630279) (lf 8121147479) (lf 819738702581776408)) (node (node (lf 10537304204) (lf 8781505937789120135176) (lf 10537304204) (lf 10537304204)) (lf 7583965201) (lf 3195179) (lf 8486457122796149047324)) (node (node (lf 26941055082509) (lf 8781343814799604269076) (lf 26941055082509) (lf 26941055082509)) (lf 123709622509721) (lf 3408249) (lf 14362034262))) (node (node (node (lf 85771370446980) (lf 1008906378532044854) (lf 85771370446980) (lf 85771370446980)) (node (lf 11584825526706189451290) (lf 972881979022901310) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 61030076801099) (lf 136348770959466)) (node (node (lf 7822230220957885309074) (lf 136347495776346) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 7047094343) (lf 8121147481) (lf 8486457120597125791768)) (node (node (lf 53330676293661) (lf 8781695088973470040072) (lf 53330676293661) (lf 53330676293661)) (lf 12544308436063486509076) (lf 3309887) (lf 105565196386356)) (node (node (lf 16040468655) (lf 999903577189629974) (lf 16040468655) (lf 16040468655)) (lf 1826911) (lf 3408255) (lf 136354877866086))))))
set_option maxRecDepth 524288 in
private def p17160 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x156c2ba82708bf309245a5853916690b3616682cb09a117de02c8b2d166917c65a185108bdf17d42f5c5bd084117a601c805a84b32d3c5a5425184a2132412c4211809a08422f1c04d1651161e02685868bb70594591455d83d215722eac47315cd044e0b2811280bf015402f45cd82ca2dda2e5c165165d171e18b8ae280b3012402c41b3809a06ca09fc067027d0b8e02782e2836f01340db41bb809a06ea0dac04d036906e602681b8821f012c087410b8096042a086c04b0219042602581088463135c118437d89aa0df21bfc4d506fd0dee26a837a83a301a40e8437989aa0de22d3c5e30b4d16fe2f885ee8b2317c42c845738bb615ca2c1c5e916e915e62c185788a93160c2a445bd8b7e16f22d8c5bf0b6116a62df85a88b4316fc2d045978b7e165a2a3c5bf0a8d170e2ea85c68b2b17542ca44c38bfa130a2e0c5fd0b8516d62fe85c08b0316042da45b38b6617322bac5cb0ae9153e2e5854e8aa717ac2a9450d8bf214322fac5f70a1917be2f7850c8bb317d428644c38bb2130a5a5c04d17012cd6065804b16692c5e0298b6295db13c458b4adf80e22bb203fc06d00fd01ee036807a8383014c0e041c980a607220e2c0530389070e02981c2838f014c0e341d380e2074a176c05505d9018e028806280f301b403c407d80da01f20a0c06f0281050e037814285df015417742f180aa0bc2175c05505d515961678ade80bb17542b24035806a014402e4b27803a00a417642f380aa0bca2bfc5b30afd15660f9804d02da2db42ac8b2695d7092429445598ab2176c2bd4833880620ca295c03915d5084659381cb0421061e05c806b1696107c0c3852a82270324089810895af00e456b452f86a22dea05fc0bf0a5d2e1e23a8af68a5f00d4569408d8a5e02325a5c33316952dbe5b78794970b007c00b805e97070e4420a4b6596ca06222c3c58701192e060f68b2696ff01c40fc80aa9673023459c810a864701cc1914b7d8ffa124c4004b7b80a607ec0554b79849a14a223fc47f15912dde024811702152dd6295808c96e7023429585e90ace2dc615d821496532ca40da4b6f85321e4a5a0c04916812db613c829e968300c402c4b2f822e02cc0f385288abb0ae410a4529809214a42d9855d036600340028b2e8a530124294853b1681161e2c381b88afb172c2be45638b66158a0cac19503ad2be60388af883af01c40eb4b6b80862da60c981ae963f014c58f41cf80d2073a5b3c145019a057a5b2cb3b0a992cde23d850495ab014401b8ad48b3301b40608b368a3b14742cc4af983362be25b1c1fb03812d8628685df0be217ba290c5210b412c7e0fd8b1e96bf17fc2d6c5f10b592d7659d85608a6314c40464b5b8b5216fc302459d8be216725acc0eb046d2d5e27284030a292c4e111829d04f917b62f6850c8bf717f42fd8b1296ab08341624b53806e0182299c0bf0a652d4601c8060969f176c2ac45258bb614925a6c04b011a2ce40874b4b817a02322bbc5fd0aed2d2605382ae84272c941094ac98986143456485d8968f2d0c28a4b4589a62c4c5a1c50d159217ea2f9c5f30a192cde01f80788abf17ac2af4587966e156228cc04d0a3114ce036803500f11476046851d0a6514b6296808c8a6f176c2c34519832206d228bc04b016a0474046852b0a5a145c28c85230a6e2d0602c800302112cfe01c8ad2967b2ce4046456b8ad6023259dc5db0a6d2ce629b8b378bb614b22b5c52f15c2042228dc51b0ad514d62f485349647012c01880b3022e2b9602c808d1646148a2a0c5cb0a8108465728210966b05ac08445558bd2155202dc05100b516162f48584830f145c2a58186966706140468b230a952cc60ba81448a7314e42e5855a965f042402c8b2d8a6a17a429141d580e20752595c51b0ab917162ff85f10b892ca62ae808d0a3614c20eac20303a92c9e0c881b2964b02342b38b238bd214aa590c053040e2c7e0c981c095eb2bd42894b1d80a6081c0c981c28ba712c428fc51f0ba52c6e049809501860b14155405d817e017258cc4db0a262b1656285008553006401581ae828b01bc0a242a78552029415345e187a20d6c23c85e0962f0f6428345e7833a067c26845218a42179a58ac17d08452c4e26d8514962303ac5864b0f89d20b841cc4b0d844a08da585c0a908252c262798506960f2c0c2114197832e00b2582c4f107c2141a581c59d0be216e2580c36b07b603b41c4459f8bc6167a57fc4ef0a0916ae2fe85aa95fb0e6457dc59b0b4717f42d1456d8bc615b257cc20103a52bde2888af5895e17ec2fe85ce8bc3140421085e10bc616ea579c4d5076a0d941bc4af1802a00a416e4aef80e20654576c20303a52bae02880c300b50186028806095d301cc1a382cf06452b9e573897505fe25b2573cae312f20c0c4b54ae58aaa17a42b34ae3862a0bf44b74ae18b9614e20ccc09d014600b20cbc1970332134256fc055068e0baa56ec35101550dd6068837495b7131426583aa95b313bc2844ad780a22b56061805e95a7014402f4ad183fe128a207c055058e0bb2205c40f014e102a567c37106e6133c11a8acd835a06ac0164acb87ee14342d58ac98bfa17b2563c31f07f92b162ee8ac38bfa17ea560c36d06de00b255fc223052e0a0413d4abd8f3e0ef43cd4abb84ca1e92280c4d30a01233e1ab835b119d) (ReplayFast.packedGroup 6 0x86a2cbc26f16cd157605c855c8b2b05dc0a0458f84122f92089c04b0225017e061805e898305dc633448989820ff2196c32d0c850fee1a68b2e865b1704033806b0912163c1ff832d07f619ca2c9c29505850cb6244864d0b5e16545d18679065a10ba2c7c5c1091219342c986791746163c2ca85ab09ae165c14785d88b2f019c0358bab0c9d164e2e08429065b122432685970cce0ec4035806506ae0b5c19685930b3e0dfc57980df0cda0f7c306459789120f8c1f2867d04da1832244c64d00d6019403484890b92165c1ab832c8c9b135c03580690cc21994326828f174a1222328cb5509691706328806b00ca19541ab832d0b1e1704329865500d601a42444c6f83f6071a0e2c193038931b61248a169863133c12b4b6980722da250bc18d036526de1a8892b82f21042492c191186105260a489b7142d049e4ea8939022a24aa090c9d50242049c4924c6186022a322eac4f7086611aa2c4c5890ba9171e2c489790b8e25ea2c4cc610b1114e629c810c98d71344166843b887600b2562c4db158a1442634c4571721319e06a8144893b04a405980588937126c054849c988700641754be3831a310a4d7cbe30849053e0b280b9167105260a78149135d31960b883970215251e4a383f0951b2a341868313153d2a3654483191519251e1b5838c928b250c4a382f51289317617a89368a3b0bfc62e437d8b3a0df21b0c51d06c10c0e181830f12c12a8e5518a8b06362a32551c31106262a8a631c2fb060e0c1454b4c61860a0c041838aae98bf06442f1451983da14624b8c96f05ee25a2194c9710652248a2c4c589062e0c645514589953a0c6c54f45378b1214dc570852d000e042a62ec2f912c9316e26584c50759316629a810897f305ac5fc4b0396060dfa62bc365161d31561b2837898a704844974c5182322492493c92f022a249a4eac129024a04744ea4c4f837614e40874c4d8a2a17ae2f58604989713cc2824c49886611ba623c365161e10842d185b6988b005c0e0429f82ce0a7a621c1e70bc52bae08e8aea988306340fa81b4987f00ec0304c3d83320bb261dc45d17f52cce0b382b7166530e62f381c0986f0ad410a4c3582d6032c0874c33819e005c11380fa986307b40dd4b6784d21e42357cb6702b5170e2e185ae8d0b014c0e180230155171635780770d0912161b583f789f2134210dc4010436130425e84850b8a144210dc40104360fda617c4db0a0130b61498077185717642ca832e87ef10041fb4c29808201fa613c2bf041a12c2612c3e70a0d3046036806f02ad291e1248a469593037460844eb89d610c45644c2389aa3086111829d1359307e1ab84ae948b086415f49a9948a26a419289a4948b0c9c1948a0693ff27fc1248a44983b100c20286709837008c0e04c1984320b1260bcbe308452ee61ee8bb8982b0f5c5d84c1386ce0dea608c36507720dea604c5d90a3e12ba5b1c5d30bb12d0e5a18512935b0a145b144b38bb2147c259414d829a26b24dac09901360abc160414d981227840a689b4935b26b450a4c0f8476303656b82c494332864514814b1391302e036806f02b51486290837a97532ea42f949db97760de24d6c9db029e26b2604c1490296263a4dbc14d136d301e100819b038530165968108980707ec5fd4c01808201ea5ffc4930b7e17fc5fa4b6383962d8a0d1c1a1034613425fec06903ca14c25fdc19303852fe60658b3897ef01ac19e8582823f047c0864bf589c6144a5f9c34f05e12fc60148bd9158203f22fdc5fb0bb92fbe193832513212fb62588beb8a3e17925f4c999023e26025afcb5f07f12f9e021810097cb119c0e44be38b7a17d25f0c071040602aa5efc0c90196260a5eec0d302892ce60258b38839f076c0c881ce97b7011c0164bd988722f5e27b84d097ab02a404b8b8503852f4e2558214977f0e8459ec34d05e116c61a38bbe8977059459e810c843716c430285af0b86123c24284bb0a21085e10d8095042d2f460fe82ae979f0fa428549f7848e27da5e6c36507660dea5e2c36517892c1e1b283b308062c1c1bd4bcb88062d5c5e4c423178f16f43024bc587662d5c1bd859f0c012f0e2648236820b03340a040ff820a005407f4bc1891e144a5dfc2cf05d92ef62ec851f09692eee2d085f4977313c42834bb789f20eba5dac36b07152ece2ec85c309152ec61b58388975f13e412a4489891e12225d6c4f907b60eaa5d5c40107f52ea62cf837a974f080c1554b97886e2e5a5d2c5c10bd9078610781e096c32d84280427f844209fa5d1c06b00ca0d64196458b809a162c29b8b2b0a5a00240da4ba180d60cfc2c14b9f802a06ba15cc0b7015e02d44e2429f83d20ae414f457f83d20ae4298857f053d2e7606981409737030c5ccc03b15a52e5e21a802c88c7030c031445f88be118c26842d385a60b442684b95859a0b725c9c36b070d2d765ae81d097230d3c1764b8f844a08d25c6c01315a50a960f6819100d201342968b4f05492e2e01b8ad2971307fc10c4b81815e00bc02c4add82f22b725bbc0fd020a033c11a4b6396c609ea573c35115cd2dd616382ea95bb082c56e4b3584922cd45a5c539037117f62fe8b4a96db092459a4b638aee17b2597c2c716530e841754b23858e0b72573c20b09450a960d9823d05492b8e1c8844905e5096612c85608bfb)) (q (ReplayFast.packedGroup 6 0xdb41c642c989ea171a0efc073059107760ef8a59138e077451b41df937a07640ef89c2937b26f40ed8a3499c70a6413e4cc7998e0b725cfc027173d0b26164802c917b22f41e883cb0fad338626d8b6099bf0e34472c4cf046d0fde1fb8ccd11c932d60498cb48cdb135c3364cdd81d604d25d7cb5f175e336e10381c294df23643bf4a33869a0bb22e5ca3312f629bc50885cb14ad33661cb8bf887ef08941fb4cd787961e6266ac2f912d9334e1b980d6999f2b346658cce992313dc65684d091e332444784cd1858e30f264cc2c719952dbe64c8b6e88370f4420d4c8b99161ee251cca691472076452d4ccf81ca08da666c4f90b8d332e1138229005932b61158cac8dd3014c05086e899930fac663c2c70b1132b6116802c99330a6c14e87a8992b08240e14c8b84d61e12478c8b5053a224a212c3550849238e20188f0917b326464583d311c50f3e45e8788878b0f141e74c9389f20dcc11684d091932b0401680e70711230e649826b118522a6075823a90fb0a6414d887c913f22a444f48c3992a230c1e388c8992b0f2c64a4a21856a0adc5104707995a1c3c202870699430f1c6504cc5808a0b7408082250599165e3e285970d59330e2cb869499831f143d382630d5932fe1378cb784ca1a5a64bc8af053a2222648c29b05322212068cc7d0ef61dfc1318694819f033c06884d0991f136c65b4bbd88f613bc2374ba384d611e43e14a038fba0ed43f34913819a056a46cc26d191d22f65d187bc8e17244c5de46e9813e1b9e15582508dcb049c6488790824f049c64b43cf8dd2230a1e2c3c5076e0f141e786e6878b22f41e286e48e031c2c38048c791b20f3450146e9918e0ee437446f987960f5437c4a07878222f2385c3cd076a1c2a46bc4f508d91c0646b83c30e01236646c83c30e05280e1da870c9267281c4998301140521d612f86ac8ccb199443a4cbd8992141a65dc2c705dd32e61b287de97db123c5f68c2e88a7123422943f987f217b265bc4e509ce228a5aacb55096132d604b841488770fa4283443989ea134421c843a96b72d6c1cd4c6b89ea31aa659c2f907312eae3dd82650f392d7e27c825690e72eac439484f87b2142228ac4e506d210145af8514905320a442748a19142097c3824c83827605625e4cbc90a2920ce419828f190532c6200840311dd20ce2008832995f03b41f38388995b1004201870498fb31f4134825d0d2d32ae1d583ad069a1042654c25d0f79329e1048c38994b13b41cd48e586e22b322dec5bd0841218e5f584b48967083c14584b290af0dc426845ab90ae2174431831f11c90fe62d583f899470ed41e6870699430eec1e986f88baf141428584f107d916f62de85d68ca316fc2e886508b9f083c25845b58b6a173a3e5c3570f95327e16b8af2993b10cc2234ac786ce2b1a64dc01700560b725ebc4bd0a9121562198bd68c1b183442a828b102132661e68c8a992f1dec132877e91530f1c4544c9587a222fa649cc9310e60f1c4334c9387a20f2c42f4c918f4e09743e2412784d609843ca41218242049a647c26b0d35322e38b83c70e05322664583c707a23222646c4790d55322e64683cb1915323646a83c111c5322e1da88f499130eec46c4c8781da32161f38389098e3092243c431091a121a362c3d307761b12641c403080221a2640c77f05161d9263fc0c104312a0623c878e88370f541e08706881b025c206441988322a0420f8a2a8833106c20c8a26950b28a453f841d150931f634d825f0f2931ee0fc81d290530a244144c7184c231c210dc31f04352b6623d8ad88b2708342c94c7981da057a21bc437086630f2446cbab04c209ac4464c77837a31d6237846d18e70d3c1754c7184da1b62330c3d10cc1319e23984468cc311e43304b1588062c52631c401168d20ae147882a90530a3c4144bab9756232203cc03d018201e2428c405080223d2406c85105162032427c80b0516213a5b0c4d316c130de1f2842e982f13d42684bf586ce0d944784be585ae15225e9c39713352eee5f189888a23100c288473f8b7a16a42d084e506ca100c39f4bb389ee095a4edc3e109e214222a4c4d513b501fe01f807e82ab143403b854902a92eae12e88a8974709ac3fc49e784d61f024efc9df13ce052c4cf437f97760dfa4d7c355135d2d9e2018c16954b025404b8b66919709843d14673814e0ab2332c6731195183614482831169170e135826d0dc912de273829b0a25122e552884e8913199430643fd891212dc25c848b0b860ff2244c5ed176616ac2444b6783a600ac19148e590ba23944314b2f88f21402460c26b11812a96132883e908f11ec2198846954705fc0aa48f386b626ba422c405108923a623d8afe91cf138c248851091cb219410d885e8e971d2c474484789de11aa422c2e115491d2e24888e48e931f0c12e87a48e83123c24988e68e7f0de41cc82f50841171e1b984d08b1316242e3467d880a23ca33cc40513fd19ce135880284ff0a0c13f445385c2114a336c4d309aa219a333c49117e912ee02584ba8ccb0a0c14887568cc316fc2ef8c2e8cab1d2c14388488c9b193442282870e81194e13686968283025404981d3004e0502327c28305220a243aa464d851a0a0439f460d908e0a1c3a445c983d230da2e0c0bd17a51476183851c8b5f318c551421b891e) (ReplayFast.packedGroup 6 0x32720c2cb9b1a75051e4cb804f130a059408c8335017635244c48247056e051c0c28b3b03de14be57c898a830b26140b2804f021a04241cb800717be266c046806f02ee07a40fb898d133e030c2974147930a02ec08c816515c2153c0868109030a0e5c0638bdf028e16544cd4d49848e06340f981b31a4f156c5a78ae10a5a001c0844c4f848e26025a5cb3f130d06ee5a5810c817b267c2558339017a11240f183911302012c0b7800d131208044c58bfd0b66349a006c16f00960934004852d169a2d3c00681ba8013001c0048c4e9a8f267c6a2c343067e34944c94213862e24520ecc06908ce264c0278459133a02b404b8093012a023c0c389151a7e265c4c2898d066a12b40f281d91a52084a0c3c467030d350e0c781ed0369130605680c3122a26142608989154b02546a18993154a070a6a1c0c313e327c448a4aa58056025c17644c182ca07b4575418793261164183899c8283130402a8179069a2f840568141131a030c48a818704072bac4c441879a06301c27b824f08c213420a0c34d02f22f840a08aa5132905061a6817917c2080c0a0899907420bac01581d28283012c08d8187028e05026a0c45d17aa0bb269fc051018602aa0f7c06903de14b269ecb7517b70c344c84bbb859a2f6a5b8c04f066601ac05d82f505fa34e44c8899913362e6c4c68d071a52160c2a58567177634dc1ad8b7097770ccc0358b51130e2eec69e899297772efc224845d177534f661f8d3b85ea264269cc06b05fe267417a899117362634683898501760cd402781690b0634e2683c1e303ca079c0f5898b1312341c4cf4d39930a10740b482f513222e6c4c6803b0176152c0308d37822234d615d8188883f064c4c38b85074f005c015819f033a34d404b80c3131a066c4c581d91332265c4c2841f00560bac1d3842d0ee534d61d282eb012e2b4a5e9cadd17a534ce231898c988b311456942f985f22642698c1191309317e0348c5e8bc702e40b485e29a5f0cd44cb4d2d81722612693cd27093134ae4c28d2982ca2602693c4831a4b2ba44ca45e3889a178c03481d51315178e0f385e30316064456f898a9a47266c690c16913092de64c08be916f1314e681898a9857085415d898493e30c044cb4949851630aa459c8b312ce0c0454948b385ea0bec4ba4881846a2c3402180fc875322cc14d829911010e961d2839f09a10e9e1d383a90bcd04b60968949023a27c2096c12d18a50eae27c83aa9a3f0a241478283103905260ee8149111a1cd2628c117021927fe1a78c9508ce00ac17949f980320bb2064c0c90ad51d7e02281028e8f038434145db868a176a367c9f913fd037e347875f01be1d1a366c6cd0d9d30b614e8c4c93ab135c616492793aa31444934cfd86020bd44b4461984d6186260bc36b182d306e07b8c10951b12842ea49df86ca0edc1bd414b81c2277a0a4c149029519e627d85968037006c23c86448c671324266846a865f01dc197462388e60c1c546401b8c9633f468f84730a0a13c404c809d082a026c156801b011e306c314861f0c4618cc31882970cf1347e2398c4b13693476285812f178614125c6c08f1719185e31e86170396188a68dc2930b7d346605f81308a5714ac1624761817e04e23a6c76101be1d32592c0bd1649096e27b825a9a2711c4689824f09a1345e0e0819d046934561d085649a27081c61c4d11844e08d2510ca210059114e23a84529a1f05ac0b1892e9a1b0dac62ac4f907592d6e1b284e516ae100c1d98b5a975b0dac5d64c15982a0f5c022838695fb31541b28afc9a170d4449c4a9b89aa135c3614a518922138c57b41b983e606e2459c8b3053a223a526c2070381279610281d293bb13542df450987c61422227c44f149a112c528444f889e113454d414b933227740a589e49837306c055493984161282095c119025204ac49c4d0982f21052683c19b08b2070a4f5c16713d509f6111827c98a3048c4ea8c50964b07ac59285c09a0b030c1624b6582ca2d940844a8583ca0852520c2491481106620c8a849a07066c10081c09a03089402182368023002c00885e286fb169416a837c99ff332c01680e3046d33f62398c4a946b089451a8bae99f703dc5864c27852a17446134cf995820e1a67bc2a305792d5624784db05820a545e086030a3e2d5267ac04703bd33ce22e840e99e3064c0e0458d8b3a1632520c247148133b617d8a94940301540298a0113ea11444fd49f9848e09144fc45218a4214025dec43300aa014c5de4c9588ce32522e0c1eb0b81193e2788cec8c9b193c3264bf189e610ea2bfc02b17e115ae025856a8423059c2bf41cd839a084229bc04b0a6d00162ad852700b200140da4bf980ce2fe2677c04515e203f2676c3dd0a1133ae02282dc91bf0f2c1e888de8bf717ec6174ce98d3e09b43c14ce7814a029c2504cd58b5e259c66a897a999b0eb451983aa944332b4666488d944229a415d8a2889172234245460b87a20f543054ce587fe10a2366c2990d99333e27b846e913f335c44f436f86de0512661c045020123ee116814491c7214447188fa90af13e442b48d984ca186a2cbc8d90b2d29be20185ee91b329bc46c8cc298d713dc0de825697b306b46674a5987be10ba51bc1af146b064c5af4a07844a2f624e3c3cb140d270e1e88788937b0dac63545c785b2))) (q (q (ReplayFast.packedGroup 6 0x9340c8802903de0bcc1c88b4d186a0c845ae41ef889224942ad857d03db0a7c4c241e5869a0d1c4cd83f5132907660348161130205bc025813b03ca02345708bfd0b6600a401381d9133e07b4224845d15d226744ca84a9090612620f6c98102de0584063802905e60e441238b4c83b3082423381d883cb00a4013833103ca163c233822d19a60bca0f2c99f067e34920d9c98102de01a402581610a7e150459d808d036626240f282091a8d079619889810052009c0ec84671a8d07660e482f3047a0e4461a41b38a7e2d3c0c8824d036506ee18d8998837308f415741b7867a265a0c3c46108d21342084cd31021105860b08187133e07c42974187830e0d3c0cfc3510696265c4c9899b132a0c0469c8914833b0bfc4ce418782c2078c0108027001a074c4c581e5131a34fc48a8187038505864c481ed1316078c01381d2805705840ce819f074a2664015801705da025c18b81d882c300ac177414182ca261208fc04b1301001e0b7852500960cf40f7898b0a46001c2c181f303d226244c6811f122a301c23380a6823f066c60384590a9d029e1808992800305bc025833d0002000c0188109130e2cec60183011326119c4cf833903ee14b202fc34f001a07fc69f801300bd007e00f80a7133a02e600c805f131a0b3c4ca806b058e26444cb833301720c244cc40b99a0e261405c8bbf1a52115c22e899f131212ac0268b72814f007c16389910616265a00fc34d14660bac1d08999003e262422e899d062a265a042c00d03c607ac053401f946626144cb8085023e267422b899f03ea007a08fc085132e0d344c2800d0036007c0f181e7014f34fc4c6401f946611241a682eb072226040b2801f131e0cf462f8bf9131605044c14085930a0d34175898102ca0e445198449011609240dd401f849a14e40dc400d82c2007c4c48997067a2614042899b02f205dc4c0898f13062f7c0f9824d00ce00342b58353083d0036042899b1302003448a898505f2264c05380930222046c02d899900322ca2042c00d122a265c19e82f91326007c4c48161014e024c19b811f022217a402d898700320bb4224808517c634ca08fc981132e0cdc0068915130a0cf417c8993003e2624053811f02ea263c0f9824d0726112417885b10722265403584ba823f007c4c4800d122a047c0f3898d15ae261c0c68983132e261420e833705f2264c0b080a704922db429d853d165616040db844905e216c41c8899507ea101a08fc98300ce2f7c4cb8337067a007c4c48161049215aa006c997067a0be44c9801f1312029c18b830d063226644c8899d081e2dd41fd844908ae0e444cd899f1302047c6a481f5001a2fe44c781751305107e15b8b648727007c4c48997067a07cc17c8993001a0e446214085932e0cf417c8993003e2624053806b00ce02144ca8983059e05d44c0898f001a0e44175433d8176261217cc99718a2051e1808914823f0d044c98345067a267c4ca82cf18d1032e19b8996803f2604065899f023e130400f411f823e051c4c9839505f1051e4ce8c45047a2614065899f1302058420f854f131a02e40f584a90232051c15d810d042a146c29d42f9823e311411e89850196267c4c0816106860be42a7898d017207ac0a38bd285f3024c5c2411f823e31444c9411f814a107c059c45d0385007e4c08161014a24546a489850166007c4cc8393023e2b84293805906360c14018899d132630ec4c340cb81960be24ffc11d12290e5669889808197024c00b8ad3130a24544c08117003e2cb44cc401f922a02cc08b8395133e0be40c98987006201642918535003e032c6a5401f82c205d400f8bdf02150e5648a81170166058468a84c1072a000400180310ad6261c0f8819513150e5608b84c1016605841ca8059000e30121cacd490092058405984c10bee2b944c181f702ea263a1c9c915072202944cc8be907260e544cd899302ee2e6c4ff8983130a26744cf80b3187613042fb8031130d051e1c880931886264c1cb899b02f2263c0a38b4a9887029c0498c4315a5311604980a5188931460498b9913220bd44cb42f9814a070c22c8c9505f2264a5cdc1791302032c4c242f9933a2e6c4ce809317320be2596c91502c2064c4c3803118a2263c0ba8179130a26045ef899b01660e4c02c8b2d021531464c2829518a2267406589809a9731444ce4d498252261268ac343068a0cfc4c9899b1a2a2652260c23d012602940e08d030326262c4c3806903e235242608b8512293526123898e98a3029c0528459093d2f4e29b84bb00d2002c4c582e30892301a065c98f048e032c4cf8915016605845e98987006217dc02c89830a4605dc29a899b18a20e441cb89ff13252f4e065899f122a2f4c18389928197245405980cb130605dc4c7850f13352f4e0c98c948197263c5e98d450196019c0b082470ad52f4e05380a508e6245404081f103ee262c4c7819b02ea05e44c2898113062f7c4cd8117032a261c01880590bee148c11e8535039217346328391132611845ba84468bb70c644cb44c182f226142ed899a83b32b4c48a401f8336262c0c989870046007c260846703b22f4c4c944c18336262c1c8802b0046007c6a48993072e266c56e84c1018935261a782f29a7707c44cf81e5131a07642604b9b860e24522a7c0c303f6070c56980390076) (ReplayFast.packedGroup 6 0xe4016804f858e0c2c4c8404b803e267c02f898d00162674233898903ce265c256804a803f002c4ce801f089211342258989132601844c38bfb012a013a030c00b133a007c2258993089a26242248061012a0e9c0e140618016267400f84490896264c2268989009f2b4c5ea89f8803f265c00f804d9326002c0ce401f803e002c4ce8997094e01344c687fd012e002c56b8b991939013600f8347132a01ac4c2834d133605a44cb841d00162674253833d0662025c0f5863f06c22e645f7401f8016267400d800d003e2624026898d01862dea026c00b133a12a44c289971a52047c19c864305762c9200fc00b133a006c0428985003e266c0b4804f131e01844c68d2d095201342ae4061803e266c4c28169068a002c4ce801b010a014400680c316fe262c0db8c5e809f0d14005899d0036261400685e3131a07f469f401f9a56002c4ce801b010a007c4c68d2d0952012c026c04d0016267400d8051000a15a42b38b4f174206d462089950316261c16780390059007e005899d00360214028800d01862dfc69f898b03fa263c122804f0a32155c2af8191130a0a640e8849518be060400f404f800a00342ac8010809734b4615400b932e0cf44c2898102ca012c06a898d1a0e013c4cf800b1326115c63485b1003202e44ca806113362fdc20e854b1a6d002e4c2898102322604002800b072e266c06b80671306057c2ca40d78016265c19e83351302012c4c2816501aa263468385830a960e5c4cd8391009e267c5b889950696003417a8991187e34dc20b8412801726144c08997067a03544c68d07066a059429b800b029e12ec17a800f047a26441718b99089202540e3811a801703544c68d071302265c19a898502ca0cf429b804f133e2dc44ca834b00d2002c4c582e3040a112424f404f81ae013c4c940d7932e03544c689851302059408c82bb003e266c20e80d70aa2146c2e040d5930a2e344cb833d1302059402580c301aa267c19c8ad715a604644c38019009e264c6a08989049207d46938a16809f013c4cb40d5932e2614006805f01aa264c5b8899481af34b469a40d5869607fc69f404f85be06144c68993130a12ac0f58335009e0cf406a851b13020594321853081ab261415d85c0816702cc069c319133902ce01580b2818f2efc09f408d930205bc5bc407380e60bec4c9407383f602cc4ce854f003b176c48a4011828a260a004c0050046004c0128073003626544ce833b1326115c61e4005800a264c6978011133e035c0db800913020584063898502ca0422008c005132602344c48451036e00244c0816102820042004c1b7130205044c0808d131209244c0839102c2031c004899f01ae043a004c0d3011a2624002899302c211442c3800913360074010800d00d626541a48cb50155034e004899b001a02a420a408d930a0234004899b0402262c034816103f6263469689810096081c4c7816f0a5a2cec05480c7002a00345c18b390b9a04440308914811b265c046898301aa00144c98029002a007401080270382070c64884550339002601380091312034c103819f047a07020cfc009131226040b8800513260e5c0b080c7036e2d34085c0690a5d034e0db898f000a264c0638981189e05c41cb8161169a035c0d9400981a600144c9810b133e11444c08171072e058406381b700122d32085c0d7130a06dc4c08171000a264c1cb8161018e042608c8b3881af009c03489e5131500462c5801105c5023600289931a5e02344c780d7131a042c00681b901ae263469681ba81af04244cf80d7131226040b58161004200340ff81b7033e34fc5758914833f04244cf8005033d042e6968109133e035c4c48981000a264c1058205131e262c1268d2f021504260db898101ae2624124800513260d0c4c0816b02c2019c06b898908a2161a06bc13b000a264c00e8021004e00340848207036e070411e822d01ae0dcc0dd8331068202ac65a899a837726040b5806702c2031c087cd310ad5042e4c08067009609e410889848213263c046c005132634bc0db898102d6019c0258161018e02345708c4f0211034e1248980800b034c4c0811b000a0794069823d1302012c013846708ba2c5c68181c1133e26744c6898b040e12a4696898f02de043c5fe82970a362a12002c395000a245400f8083932e0cdc4cd400593020474041808906620794224898102c2031c01482eb0722042c57080051312119c22e899f133a34540dd41e580520bb4069823d1302009c05481c9023709244c440d381a60d344cd8981066205c44cb833d018e05841a3899500d615ac0888097002a016c4ff40d3932e00a4175898101a6266c1d089990426007c08d898483b3266c1d0813f862e2662069c33d00520bb422482eb06e60e444c08161018e05c419b8b4d00ce00244c1898901a6061a087c069130205840638021004e00340b7813f131a043c4c481fb03b234fc48a8985022e313c2b58d45133e119c0e1410f83b226041268191027e26340b78069009605840638029021e158429681d1092a267c02f8915130a045c294413f930205bc0638029027e262412681d9021e15ec0f6413f827e07661a6834f133606ce287899e827f04fc4c180d301aa061c593410f96762d3c0878ae3124904fe69280c7130205bc0d9813f02c201a40f281d91312)) (q (ReplayFast.packedGroup 6 0x4c213ec4cd0992133c2378ca70c6506d663081b512dd09e668c815e84a7143c53f422d92020f2c470420587b604ca025caa1155a0bfc55b40398072064c569809517f6012c5b48b1b0409085609e851484270264155421184ca1d9a105c4f9075a316c267885714410676033819c840f1e6c3dc82650fcd081627b822504a903164d480c5134e0cac505416f900a1de410787c482db0e0c1ba416b89e630920b2cd0f127a0594496416382c605ac0b2816f1429058e102816302da27b2102c9eb13d1080e0ba8b9c84032a6452e84831521079e0f38ada8097012c56941f3956212a453541f19662055a0f7c3b515e6163418e41ed8b6e10820f5c48f1811079e5198c5a831f00741038184831b063c0c68a3e83cb2bc43af40db83ca1d3406e80db10cd0796381869101c21b2a0ecc4d509ae21320e8c4d509ae1e0a0e7c7c30d5609a43c741c98f6a09ac3c041c78caa0a0c148875883870f4441f41c186d210141cc41bb876a1cfa0dcc1e7039d06de2728510836b0bfc67e41b387b634320d8c36b18290696012857e833f2bc4662419d868233620cdc28119c5046e08d88c6832f098443a4191886a10da0c5c043032d06162638c3080230044459830505fa0bdc4b2401180220614188830912d50616544831712c100460088a8a811b1314266808c83032f5c0434173880631320b8c4f1109d05a62f6857704f905862488af4827f10cc624846b041204fa0aec1bd0349053e26a8ba8828f03b409c4141827a0fe209fc351094104b606c8c8282570ad42e9405189aa0142092cafb073900460088a9c821b11ec62540af8cca279c3c6402f805e24142498906805f123c2488902801f02bc01780590a4614d42c28065009205c41a08c65072e2b94007810d03620b8a08fccff01de2c3208dc3c10df1045e6508ca30dfa0f0c46a4101808a0e145788100803f095412b8207003d043e65e823482170f8c2854109844a0fda035c2a900d632b451b40df946a2e3a003c00708d9035e0e5827e81ab035439a82810e65035614582850ea9034e14982871049015602a8c98819713541bf40c792ca0c9c4b140c59352281205ec2d305d502e600b802701f902ce06f80b301ba038436340b38dfe036c43040ad808600fc0ae40a78396121a046c2d305dd022e43e888a8113122c439408787922d82042cb97088d020e22384cd047101ce6808b8e80d7010c01c813480c308945af405f89a62d8a028c0dd1751013e02789d9024a24da027c115023a24a2026c8ed080623da015c02b13e604744a5402b8252046449d401d898e133c12a401191660c344b6400d825604b2005c1cb04460a74142827a801305e42094007899a13141294005866e05cc2c140038d9a0a6c14e86e28003000411e800d131226040018009003a2c7c4c38d3b18a500060058009018a00344c4800313020024048808f001624540028aa50002263c003898b1a7607c44c3899f163e064c232824f0055001e000898f001a26240cd8ade800300244cb800d131226040058915130a045c001808b010e02b40fb8001133e0164291800718b10036002800d002226041248009132e002c48a8985022e02b42fb8033006226444c3844301a5000e001808913020024056800b122a265c1018d2f1326002c48a83370672266c4cf8467018d00ae01580731321000e4c0800b122a04744c08141009e26240858981001202b4005891500922b9400180310ad6261c11e804c809f260400480ad001624544c2816515d501360c98009009702540e0402b83262eea00ec00900160312004c05f1326002400e834d1a45007600e899700be264c0058d3d12290076004899700be264c0058915130205c40ec4009932e002c48a8bdb00be264c1638009131601c44cb805f1326015400e800d00560bb45f080ab05d6263c10280bc8057002c48a8049003a34b4015898903ce017c4c98347132a0d344cd8bf70ace265c1a7899f095608541588009131600340258ba7131d012e00e802b1312079c696800b122a012402f8993068e26541a6899b17ee159c4cb834f133e12ac2e44009932e002402f8993003a00ac4c481e7001624546968049001a01a40c88c5f17fa11242b1830d13220b1c2d88b9105da26544cf80a909062c940e882b105320a944c740099a8e032c4cd801d005626240f38d2d00162454025808d131e017c4c9805500122b72025c08300be264c1fd80508057002c48a8997014e265c01580a9001624540258cf317b5012e4cb800b01a62452015c99700162454069804d003a002c48a845d018e266c19b804b133e00ac0f581c9047a34842d8899500d6145c4c0404b88ba00341a7804e803b002c48a898d003a26740308997009626240fd845d0165012e0258987132e00744ce800b122a110c5ed404b932e263403080550096003404285230aaa350c620898b133e0d3c5bf40858016245419e8d49168101864c9805f801627c2025c04b131211245c48219133e02a42288993081e01464c8899700160c3448a404f80aa02ac01282ec8097265c224804b009b264c0058146809707ec00589150166265a00fc5e70385007600e800b932e0134025800b133a007c4cf8997069e013c176404b8016267400f899f00be26344cb801b00a2001422484671312079c0258569169e06d40c5818d130e) (q (ReplayFast.packedGroup 6 0xa0440942df90f20a1440a42d19a3e3202154c5c50da1093e13287a88417089c105423185260a1c40440cb85ae032a0d8c1b105160a2440741b1905a0a3c42941af996a10aa005c00b08f2001c0d8400b801611e400387a504ce323206bc2d9044e0af2005c1af04fe06bc23c80070652134c0e385ed0aee035c26985ed0aee09843c6880f0016212206bc8ab103621043a9888301ae04f4453421d8c4614744b0830b12d507ce0f98cbf04ce1e520f9ccb70d3506fe0df826104ce1a520eec2fd057a08da0dfc6530ef506be0d784790fb506c655d87c2835f11e400387770f4a200461187b0834f2dbc289419f850e0a1438c4149817e057a09fc0cf01f9048616c842482130db41c340538526032a020c28f0506208a01cc2c700a5001e0208039000e042400d8121044a0522090c007007204240d7832507ca10cc2398121069611145b5838e8213006c1b583d7036201041c3843305b20cda003c041000e00e427d819f08e610cc27b801b171e04241f782df084e0d3409f419f89ee001c1128039003611cc5c781ab035a215419882d1033d030e5e08b7d0a25001e0208a81034e030c1548a81007211cc5d182c5000e086404b8a59081d030e06181af9502069e1368c8c818711cc01c8a81034e2e8c00382c50432030c09841a7993a13dc67582c7033f04fc215418b87be04da01cc039008105de05280ad81260862020c47908ee1ff201cc01b015a01041128039029304840d581ad05c6215201cc0ad008211cc27d8039171e08941f88b5110aa0b7c2398b0d06ea0b942c44041807202b427d83f1086613dc00d8473008204841548c75037a2dac212838e824310cc27b801b08e6327416d82d918ee0d3a020c039015a10cc27b847300822d445cf82a917ce31d40df82df012e086427d83f10242052412a829506e2134c27e8707168d052627d824f057e165a020c039015a106c27d83f108e6327461f858908e6327421984f7033e30fc163840f18ea0b7463980a9012e2be4020821903ba04843b686bd0d720d640f940ad815a10cc00d811f82122e3a056c4f7023e2e7c15480ad06d6111400d818a815b0dc408f82a900722d4427d83f3117a2e7c5f38a8109ee134c00d85f30ada05241b184cf003a095c0908b31037a33a40d78393015a1a0a0a4cbe7034e10cc19b8855007e08740af823119d209b43a3411f8866006c2398c9d023e0b6460b822b0849047e01c8473193a30fc27d83f30b120ba421984730072327427b84fb117a0b5408f893908da093c42a836319d20dc42a4411f88e6327421982e705ba0104174803909ee067c27d88bd07e6326c0eb801d10aa047c46b84a119ce07fc5ee815f057e052208fc1bf05d20eac208815f012605dc10c8cf7029100e627b84fb003611cc193844500720b7c04b8b3f071a08940d581ad023e281c16982e319120fac66a438d864e11cc01c8445086613dc1548c7516d60fd41c68371083a0a5400e441d968a11e4209ccb10fed0fd6193847300720b7c04b8b3f09ee10cc1548c7516d60fd216fc4f7081e0aa416f841280730c9c21984f7003611cc0848039012e0ba459f8c4916d604c201cc43308e600e446b893904a100e61938433003604245b58038864f13ec2398c9d083a025c5cc8327083e0b64664441f803611cc64e84f7064e10cc63a81bd084a107404b8b99083d109621982db069d107e67583f4883b11cc64e84f7064e103c16384138baa31240df84a0864f11cc64e84f7064e0b2c163813f176d103e21984f718ea0bac0df8a8c864f11cc64e84330036324c20782dd05f20c9a207c473193a011401d8130845b0f44116440d8b861b0c137884c880f13e466643fb82fe109201cc03902610fe665d858887ef0bcc21a810887eb13ec09cc3eb0271047e0d5811e874f1334265801e8733300c15f41e7886a079a1cac28910190e4e14880e1029d0d26135886a81ab03541a48287052620721bfc36b075d0dc61b8828f05061da21b9c2a305810dc63be82850ec90d86049840c86a305fc392434f85c60cda0d2c01903490af607c82bc869713dc63a8ccf06da0b1c1c34349851a03520c5c18b071903360668142817302e402942bd81d200b2028c36500a1001e15081bf057a13dc0fe81ff000d0cf61b8833c868f0f5c5c94343858a0b041a0cbd102f210aa195c13d0bda15dc58941a38346075a194c0ed04f10c960788b0c818b031408e80c7818e0ca4192832b12410cfe4bd811d142108e607b88e4806b00d40af420b817208e203ec0c100f9014e029820a8317014c0c5406b80a601aa08fc053023d02160298084867b014c21c433b80a633d219bc05319210cd60298b968667014c67c433180a633fa193c0531379077e02981de8643014c5ec410980a6042218ec05311910bf60298cca85f3014c65641a580a60692179c05315990bbe0298ace8157014c055402d80a600b2171c05315810566075815885bf089405e425987d210ba0dcc25903710b3e597847917d6307a063c0c712390ab617d8a4a814310c4229409186ca053a029c0530142024460c40a381ee0e3a04fc0f719bd014e31286e911b2191c374861b0142027c156862501462ef432084a30536014c31c8491148e2802157ca4113f50a9608c8942853f123425741b5836a25e46768a9e84ff03c411d82c515ae) (ReplayFast.packedGroup 6 0x6e6100830d14da295453081cd0371077658e8398831b16641624189928a06340c44047808e112a0c6c1190213317449a40b7808a0a9405b4047848a00c413b804708fa0fe40c680f9046606ac156810903b90ab61c384c705c6095c04d8bfa84ef0914220850a848b00c40d581ad048a0e1416c8b0d03b90916023843505e2110404041dd936a0772023c2c5006209c4122804703560b640ee4245806209c4122818d01f206ac1994271811e026c10c424d88b60042122c03104fe23a41f8421b8d4a1a74355821b0d4508761aa835b0ded06a620d83c2831b23941c540b784ee15d4293818d016e2e040d441f9880a1a320d4c033049226920d1ca9715260c644b3419f962e2934161418d8bfa09c42ba8527170226fc18689c082eb0e5417841418282092412289fc828327dc52140d3971608ea029cc0d08d100c60188469181a00c2022c21d05e900c60298031171e011413c823b16ee006400882eb00b302a404b8395148900c601880450e02014c02c850b02820cfc354405980620114380847301a611f421e841100b20ad445641418016200a069c053017b2c24056405380a60fbc229805307de11ec1608053055a0fba058c6a9018a1f32029c44b01620b541d88031017a04c406c805300160162029c76311d6014c41b40bd88a6110c058c441058a0b040fe81310466086404b808105e202f427b80ac811b0a1c0a0405987ea3382025cb1f16420afa018c04b086e012c01884fb02360fbc02c80b104f2111c64e808d19a902c6025834b00620164058843f01a613ec08d83ef001606340ba8a64831b340c0e98aef14ae28440fc8a87049a172a0bac5890aca2aac24182c718e62ae2069c059006213ec02583ef08220fe2058c03109f6012c08d800b07de016454b897b061a2aba02cc031009613ec23e8433082202b2025c045009608ec077846680973034022c13700620ec400584db033e2d82018c46500b208d411d84cd00622ddc02284468063016411d8235099a2e3c232842701de111c4da8055185200c4097842f1912102c471804a806308d426484cf03460b1411a8227171e09f458b803080b3109c02c83ef086e00343564059884e303409880d9026e0ec43ee87e701a61cba018c2b1045e044413b85750a4e15cc2a685710aa6063420b82c102ea02c402c8b81006226ac4dc89bb0bf2268a0c6cc8907d600bc24d8a3d12fa063401881a888d308ec01b84679a0a2b4a232c4410895116e22d82d385a6066405e4427884e114e62580ac867706ac19d444b971e02b217ac2f512a1109e23d842685eb253417a894e884f0b04156c4270159087610e830d0602292210ec2ad149d06d648e892305ea247a040c21d0369016613b856f0aea1554293849d00b22e0404089b1134231b44d942a5823a05944994189854a24ca05bc2770aea149c02c8b81016e273c17d89ca82cb0c3417d8a088163059413b856f0a6a112c22980b10311118602280470475116622c830d0632273222cc9d30626272a229c91712362db448c444d92e6254c241897e889724bc49f8b6d127911262d7897088731ab440287e70f4e041c2478a1287870f0c1e983bb0e190f0e38b83c311e910de5a98b51047510d60548097183110c658f8b17046a30cc11d4427971e089427982a117f6095a208cb0d082213dc0674425820e1f9a18fc7d1063e1fc2207c4750ffd034e1b280d3029d0ff61aa88d0872b02a45a443798b7a12d2195cd0b1a250b7e66d8256856b1d8c47584d507ea22e419588fe84f3103c11d40ad858a0b045e881fd015907be16b81ee849f137426f88c4840f137c1de8b608113093c04487a283030ad425840898302093c00582cb19c202241278cd683970f2c6704181824e09e40f94089811230dc0f94089849e13ec044889f05be0224127800b09a617d45b085a1097a060444e889703960de20c0c24f01120b7c0c087970397093c16b87988303093c00581810f310226127800b05be022404f820707a21d4444b8817114a21fc18f813d03960ff2103c24f03e6002c16f808901e22d8410383db176a0b6416d82370c3e0bf2103c4df09f6081a044c4fb01120f4467042df849e0b7a165c2cb0729093e13287c104ca134c3b58c21049d107e1688b60859f0f2c1e0885a84f303ac13c40f3891e0b3a04fc09f18360b64079441d8f6e277c3dc429f86b60a7a1f2c28d05161cda165c28d05161cc20f3c43303cd051e1f28146838313940e0416d859605b21e4c031093906061e48180809301245724411844a2202190c4d30cc1028627480a081e70c84079440f808a2dda1fac3f505260a143ab43f590420a1c39d43ab8866305a1c4c389104e0a14457438985160a0440f423981ee08e41c4439590f20a1c3a74393904e0a4c3ad438389ea13341c982fc859b1344166838319d508b627d822c8427026c109439385ce11c21c7c4af1552120c530438d86da0af20cfc19f0e3e0a4c3b4434f9226057a1a6c39510562032020c04110920a14407434b8356082a19bc7a504ce1aaa0a0c369080a0502198c72b0eea01dc3e6404d809a100433e420384060c9e148828f0e3108c638e82930ecd080e118871a82eb080c0ba8105046d0c961c78c0102bd0ba617482850506201a174c813051e20e2172c4cf075903ce11a823b01e60bf216fc2df0516))))) (q (q (q (ReplayFast.packedGroup 6 0x13841338261025a30dc36486c10a020d5c431412d84c21384044842f076214042ef859d0b5a077c09641ff96aa2062096c87110b22194096878c83eb20c441a88210506021a096cac7025a304a0dac1b5024e1e64093818d00161c743bd82910395049e093818d001609840d781df96aa1e320eec3c10fa506d60da818d03a606e64e182610371074e00581d3064e33820e9c18d0eca0634005871b052633820e6c76f1a361c920dcc3d10f3d06d60c68c37037d06be3d282610f1d06a61e881a90e720a3c3a241a985260a444054127831a049a0d1c9c704d60b3a053c6a90d261a9c35580a70d3106365c7818c833f11f42234199877e2c520cac69f13be1a820c8c1f319810636006808883171ca414387ae83130d9c65c41878d420edc34f416584221daa0b0c9270c11050e1f18b0881fb0b6415e40c5800e2d8426e84df049e09bc384405980b220bc02c80c481d303f4074413f87622e4c0d4411d823a048c08c89d6823b278408a89ec821327b41248a1c81fb0a1414588b481f302a433940e9904a0a0441740e58826199c02640d78e821d2a045c08b053a21f445840c5851a1cf205cc95d15060c0453e40b787d2043a039cc9705320a6c43d406187ca0e4a02cc29305161d7202ac05502520464498405593da04744a0405397ea053a008c4911685003e2718160801b014c00780ad161a03940068b8f00220fda023c35b1131003e16280ad001e003401e818b09f208940398b0d171e04fc12b8433180501161528188807b0f5c217401184e20b12007c00d001e2e3c5868073044a13e40088b0515da312c09f825708aa0772008c00d001e2e3c51a800d001e2c340398011007a08940308187073e1174084403d844a121407481908023003c5c7800d146a003400784f9044a01cc586801104fe2e54040800f003311045c74011802208941d5401181fa008405c400f801a003c27885050022110400684f10a0a2bb4582823b16ee006402c847b05d900460078011001a13c4016c4410a090046007800d160a2bb413c823b0416075c0cf822f15da2c145bb803d09f60ac402280b70311003e162802d001e08ec11b8599032a08a4008811715a216c40234011832a166408b801106762b44023c47d018e07344e98a611552031455a401188fa0202007c2c5005a11f4023800d00aa010c119800f0022038c1388335074a0422008c0fd0052045c176400f8b3208cc0218c6f0022038c138833505de1344088847d0b120e8c23e80c7039a003a008c3f319de004202acc6f08fa003411a89b5099e13242668229044e111c2308cef00aa077c0a180c702220b041d78ae703322ad452a8a9f1436283c0fa8451166900b6023800d09ea035c11d8237099e08a411381310059035e162800d0866035c0218233035609c40c640d7808e003411a80d7193a06d467540d7801a13d41628235008e035c07780f905ce26d417e40f9801a08d4267843302ca0b0206bc22707e622f45bb82e5003200f408b8c7b18d20c8c0638ab113a2297c55380c589060cc2023c047047608dc4da8229035d011e062847d058a003407c80e904e20cd40d1823301ae011a0d1c27106d608d417982d9070e0e940d140c5858a09fc21881b9046e08ec00681ad04e2031416041b9858a00340dc8233075506e611a8227001a06e417389b5057906e611a84cd001a13d413f843108e207fc08b84a0805b00341f983ad05ce06b44da802c801f29544bc89d3141e2a7c0078ab2818b031417e41b585ce09f20d7c5c705e5068e23e82f305b2020205cc3f30171066600588030ffe0c7c22741178152025c10c41098b122c8c08b810906360c3c18a8964832733542d7830308910636164833d0059059627a832b075d045e084811706220c244bc411792d20c5c54a40c7818e0d541ad87ce818f1f2c3fb40c589920e0c17389b706fd00c601886ad07a21a92058c21b0d5100c61ea83d30ff100360188c0f001900c6006803101d62d4a006c00d01470b1416081fd035e0862006c031018e003404f83ec801b00c466e80a30a0e10bc264823701ee045c00680b08147028c0188239018a118466340c581461184018823905ba0b1c66e8443171e10bc0d4800d0096283454e80c50d2e1aac35286a109c20e5c2f040a382ca00c40518cdd023604220b2c031015a2e3c5868073044a06ac072824d08f904260d1810906160c344bd410992ea0c4c55740c781d604c2062c6ad084a1e9a041c0c316fa12443fd4047810603e40424031806209fc21b80468163102c02587071559012e10e871506ae1bc2022c04b008a02dc12482a90369011e023844a809724cc0b28108808f1114018804719be03a4025838706da02c44da82f281630e1c263836d19be08cc07480f904ae0b040c982a303321054214404b806209fc0638441008e337c1c083e30762063411982b1009606ac0eb80c5010215941788bf30152025c10c80b103720736005840f100906e6100844d061a06e4507824914a903160eb80310866134426c827f0102159422f81cd00161f4406286ac839b02c421c8201089a140419b830d0bca147c1c740c7888200c40238cdf07020f8c0c6823304fe0ac411e81ab10aa126c0ee808105e21594054809703a6086405881b9018e113400587d083730ae422c81b900160c4c18c831f151d) (ReplayFast.packedGroup 6 0x6240a74011816606c4008401587ae00a41a34005802a1fdc002800707a230bc2ef84d306e216fa022c535022500c61dd835514dd001600a8005100900560188005079e1fe43c4877304da0a3c35280450fc21e243b9828f000e33841d8806b0029011600383c119c100c601882d10642001401887790f22135c3e2835b0966123c057403180620dc41904031800a1e443bc828f09ae0d6c01887dd078e0132018c779051e135c1ad80450fce00c41b981c28063135c1ad8031009b17bc20087f0808b0eec537402b88ea0282002c0050fee00140158045021a044458287e50fb61e3c31f86430ffa00261e384030376051c62386050b4a169c1ae8353036e2d5c2ce85bb092e2f3421180e1166500160158111001213ec11e804d021a011441480050fe501360158b05008a0024086804d078e0eec3e9404d81060d6c16881d10bb223cc2f7851f0576013423a84b48107076404140c38806029a002c49109c611d406184d5029217c45a185d90b7e0d7c28f813f0962197432f827503d200142b740c390be22fc26b812a814f10845e388e681070d6c0538475069a020a053c0a7069a20cc52840a78292020e02685ee809712445c3404582d600ae00484f300562bb459b818d03a2073c168804508ea068a022c35b0292068a015c00905a206340cf81cf06b6077c279850508e600ac20181b280570de42f7820f09ae1dfa004c10d00121104625400989e600245828c2505820a540fa837101c900266258b0900120b04162846308e607d414a83b106e202c42df85f30ba217fc2cf892701b2079c0a78c13097a030c3f6400980120dcc16282c105420864060815f02b6039c0a2400980122c142798c2505820a5410181d10bda2b0c0d88083168500261628463001203fc4938a9b0406029a004c43505822c241ec800905e20b1423182b109f608f4025892700560e14022404b8e0e012a046c4d7011903960d885ed168e2b0c07241f589aa07d2053cba5014d07d626b85aa83cf1f6c3e3801f0fb1079624d802f14e1077e349876504d21daa0eec37305820b1435782a118fd075e3ea87230fa602343d541d58f6a1a74134878083a71a8c3dd82690f0d07260e4878283972f1415b8b0682570a2409541a383461efa0e4c7b704d21a7a0d9c7850d4209a43dc41b189c613943f141a986b619420d1c6a704d21e2a0d0c257163a09520cfc6c5033e09a41dd86a0833f0f4c34d418d8d4a1e2413487bc83030b7c12a404b84ea012c2ba8a31147625dc29383c8808b0114383413f8ba217fc09f417382e62044142884a82e70a3c14188248143028414f412b89c612442ec812b168505262488c08827f124409f40a18b6a02820a3c3c706ca100c587413f8302199a09ac8cf07fa2402096c3bd0cb219c404686108243001c0d040f587960772079c0ed0292051a06bc2250426095200ec2ab0039021e465878c810b30bc2ee8ac309b62f042c98bec80bf04b416240518772014201dc1c90fa100e62728172803f124460f4017831a00540438017003e06d427d800b00720f441e083cf191604841a3403985a2338200fc015031a13ec05781c9001600e41d8842f003d00e626d8b6101e606c200bc05f0072005c5808015031a002c61b82d1035100e601d8015031a04fc01d8039002a063427d81a3026a007a01dc18d002a00e4043800b09f611f40da819f010a13345d780d7083d00e60c6801505aa021c005803905a2007c5b084dd01ea230443040398076068c01c813e80770b4416a81cb036600e664d83df026e04cc01d8ceb004a00e20e5c0f50819005e00a818d09f6005c2cb41a989f6322c10383ce802f021c00b8027002a0634005864d035106d630c8628835306a40d9c0d716c106a61e08c8a82bb137c26e866a804f0f6c013413f8796103207ac4d30b7e177c5eb8500802f005c00a818d0c9a002c0e5840c81af137c26e8349049d007e27d88c2802f005c14a8015031a19340058ce1003e13fc2698b42803f0f2c06b4017802a063400584fb01ea007c09a88c3002d04d60da819e81eb00540c6864d010e002c0f28c9b15e2007c00e81350762338202fc015031a19e200fc1a3002f136c3268b60802b00541d8801709f610bc043800b00be007c305841b027e13e45d882db05b2039c17c83350599017e1168b5511bd00a61b582d9080d009e1b58bad036628cc16c8386802f0054014818d03520b14106800b002e009c1e887f6805300541d8842e804f123c02f401f81da1d8463c401787a21fd200ac4fb03a607540eb82c5010e09c419480150182300403d801701ea251c0ae401582ee09c40ad836f11f6051442a8027002a00a400f831d09f20fc20d0c42b07fe06820ebc2c5041a063400581d519c201045f684db0f1a0a3c0fa41d588560ffc00581a183420b02096c12d07be2b5409b41a1852a17ea0aec32501ea0cca090c43302420684115815c8343075457c81d70342096a0e1c36b07b613e46554085802e009c64d8084826b04d462a803b19a106d61ef81e6825b0f7c0994127876204dc45e4087836a0634005812d024e021c0e181de810f002c0c6812d024e0ba426d879f010e1e620e1c1c3157a2c041e88c70825b002c0c681b5025a10bc1d881df8112082c0ff820103bd082e420881b04030a3c670412d811210bc1d882c5041a)) (q (ReplayFast.packedGroup 6 0x1e2c01d80110f05001e00180010036142c085850509de0ec426c804d04c61c843dc87bf0f6e001c56482e106ca0492026c0010f361c74014c7a10f322b24170859b0b4607043ce401186ca2b2408382e10249000e00880290006006a014c01105820b142178c0b03fa10ac0bc80ab1a7e03040af834f1a1200341d08029010100d600081bf0d96065c3704011812e018c00880350a0a13bc3278081167a10aa008c0350a0a004416084c9009a111411a404d8002034201ac0010686006a008c0010729000e0008003054e0d041624003858200d4282850b0216014c32782f1000201340018010809b193c085850b0762141402982f1006a0132008c0b9002229e41838958809b0b04000842b124e01541ff80d901160ea40398365009a0df4040403596a600d202bc001035d00665b782a70032256c01f8a290252015c07581410d2d00665b782a7007e050400c869701d6015e153803f16de015c4ad81410e3a03342998a1880af0a9c01f806b00ae01b409b81f280db2dbc153822f007e01e44e48b810a4e15d40a0827280d722340a0879480c301845be403f854e00fc035810f00d600fc0368d0316de28e43b2876704ba1daa035c06b007f340c1538b6f00de2c7c5348cf1012a296c03881db139200fc03d406f8dca340c1538b6f00de28e4038c1650ef101be6888b1680db2b64637406b95b20712030c491091e1fea02dc25d0f05014e27784f507dd01361da8c568087139c14e8c62807b100c2f581b680771e1412f86a0806f00043cd402f8fce09843c24029870a330a012c7a710ea1e42011c0010dc900863c2825d0f3500763e282990f65006e0008190803304445a9811c802f0004044401388ae2fca008c31905fe255a003c795020e1ee2000c001000e00a40068007800e004c0088001160a0062008c013000e00040088bf1003100460098001013a026c012801905d6005c0084019836a192a009c00700320434010805f004619b4000801b011e004c569812705820b1414a820d003a30bc58c85e50a3e191400d848f096a0d5c331401d8036196c32b8681003a19ea011c023000100860008007003200bc6058c37021a006c0108631006e33841db862e8043027404d84a10042004c081806d00de195c33f86810c2619a4247814a805f001c00c810d005e10cc27b8001013a026c01284a1007630441ba82c105d6344a01dc00700320434000802f0042004c081808f00262b4c09c402f8002006c0368c79005e134c31884df183a04b45b08ac5038e123c244402f8cb6195c3378613011a19da00cc0070002027404d8099011e1a14017805f04a206144958018805f0004003801b00222fc46058c37005e00dc0ae801b01ea14042ef866d0b7d00de0e38b55091100460088000805f00840098103013a026c252806d00de195c334802f0296184a011c0990385001e0008023000e00a601484f701ad00a6000808f013a026404d86850dcd008e0068006803300940108013004630f45db4011813a026c24f80710c7a18ec32286370c2e124c1ad8a62800f0004605808f0026016c01080fb02c100060088007000210cc08f4011800e037c0004007800e13dc0008225007600dc0148855007a03bc07182d3003217546738010807b089463540198032000201dc00709ee10cc0008225006e2ecc0de803d171e010c01d8b5310aa033c169816d032500f60008225000e00dc5d98473037a0434014885506c60e3408d80d9007a136c6708521071100f6074803c807700040038225006e2ecc0de810d07de33ec0d282bc800f0134000803b16222e3c11281a109e633ec0148007078a09bc0c34007971e2c441128b0d0342001c26c80d919f614042ef859d032a09bc20e404d80022e3c11281a109e600a4035403d80a61f7201dc001006e0364006803b007a134c00384db01ea013428085df0b3a277c0e6404d80c2338201ec03b0002003401e8059009900ee000800d007600dc0d681ab007a03c417180fd00fa0e1c1d880d5018901f6006806b88fa085c0b78805081e0792026ca030fa21f743f3836517c900f600084f3044a06040d58b8e80772e3c0004037961a0002014c00d0001009e06c8132803b0a0c0d440178942211a008c18f00390016201835b014d00060028001004e00441ef806b002d00460088001000e322c1e084df083d009e000867900230004002842f07620482000c001000a00445dc8a590b2d00460088001000a009c5f8860d0fce03cc0144027800200142cb81df09e6141c2828143076211cc23d81c9039e068c01381b3080a074a013c49111ce180430185a70a3e315c2e787b88023009c000800500222fc439787790c9a085c0b78805007601dc2198357138a1c2c614807f18cd009e0028001002200f427c83a7004e0f7c09b8133006e033c081403d800200140088bf10fce193461b802980761f7400fc36505ae0ed42a440118c9a165c2798505028611cc23d81c9039e27742e881a3003e0752000c00500020b141608373054210ac01484090d5e03040554001800a000402f802880030014014803d01fe004406d8779058a01f4000402981460012000c0010e5e01dc3e8401183ba00145f8814316120ec40868bb9058a05dc08b8ad105820a5417881d1040610540268011005101363f287fd16fa21143f7402983ae) (q (ReplayFast.packedGroup 6 0x136582804d11a623a446e800511b501c6007800300a70034000807100d21fc4029879d0f76139c14d8263001e013c3ea84d51686123c3f64071801a00045d5406980d21eec146872680d3003439382910f0d019e45d848f117101961238ca48053000c0074025804a00a2024c025009101766788d1680af024c5ee8b58809f30940788bc2809b0f9c05e4009804a002201bc0010f3900be00082610f3900b637d825f113500ae44a825f0ddd009e0178036804b000430e802704ca0092013c027004b009431340278c2a00ac012806500d200b40bf817b0c6a181c013854500ba01c403940278c920fa4015828d00ce01940138152805b00ac146806700ca054403480010c3a150c2bb8abf0c4100ae3078649004a00ac196823b046e1324016402b865a03dc07580d9001e1854315862d0c4e0a2c1e680ca804b00341964011960a003a001c0250006097c0088111009e01343c288e90f1600ac3c6404d804a0444027835b0006097c00884f10a0a11cc47480570f150096001825f00220094474878a804b000c12f80110f122ee43c28075017a0f8c3c18365076213b408382e1073a16942ce8c9f0f01000e0018025000223a43d0400380ee044403a84e300021e4c14184d7000611cc027849100990096088802480ef00043bd407580020444068406f95da001a035caed1602001a02bc4e709222bdc2008786809b2d0c2df8c2680970ed404840158f821cac0bf87f4800b0eec002400f801e005434a82830d310056007800d0d360a0434c400f800e1a7400786a1002a007c34f4015816200c427283e306ae005402586a709de11ec284401599ca02c2007c0b10062013434e835700ae1ab4327847308f61a9c0078699053a005434b405789f6001a026c0070d3e1354018804d06ae1a72026c0b10c9e11ec3538473029200c6031804f160a1f94029878f00821cb4148804d0fee135c01887ce8083014c3c780010f4a01ac029878f0082036402687f701da1f6c02b880500de0b045828295178a1f92020c0010f4a01d4020880480c701d440240418082014c3c7825f190a1aaa020c0530082018a03ac05300ad01ce029806f0f1d01ae12f86aa80831f6c03587e5009a014c3c784d70fee06ec02085f480d72c14027c6ab0002013c3d2405380021e9400687c300e61ec402687f700a61cb400687c300d6036407887db0f9e0f1c1fd82d7160501ae0358805046e132461287db09aa00043d28223001a1f0c14b8777135a2002029c00d0f8600043d2806b100a014c07b823704c6133c65786aa80a701343fb800d0f8600043d287db09aa0f1c02986ab16b203ac11487b105020a5c3e780c705ae01dc15d87c30eee085c4a48a6700ea07c203bc04d0f9e26bc3fb4053801a014a035c06b001a1f0a039c2630d5501c614581e080df00043a4406d80ae21da026c06d0d560134029c7c304c6014a036c259100a01343e1806b80022aea026c04d0d560964006806380ae2012026c04d00a700043d2404d84be0132027c26304be1f0c026c00d0f1d011e000879f19521e2201dc48f0079005e0068016806b00340008b6e80230444003c01b001a0092001c0070002000c3cf4007800e0034003801100020094282850b098a0ec401a8047007614ac22340478002001c0128011006a142c00185d702e22bfc00082c1009e04040ba8080807700ec080804713de04544f140478232048c4ec403b941a0464517403586aa011a003c03b006a000400384d509ae0134444809f10750136008803b000e060c029403b80021e5a003c0110076060c00380010099001e01a809f000d00ee01a801b002200ec0318269000e00040b8809f1079001e003801a80c7006c0018001111605c42eb403b806a00441df8403084616e42ce8001193e00ec444809f009900ee1df840309ca2f241598b66806b004401d8183003600d40b880010f2e08c43cd803100a70d54485403b803600d40b880110002221c3a7888b02fa06641df840309ca0d542dc85bb0b22169c40a8d1b065e12e4659890c806b00440008035110e22243a784d501ba05f401d404d98fa20ea01dc74f0596055440a4035802200043cc871d0f2e08c43b384d501ba01dc2fa85471545004601a80010da20004008850b0762000c36c81710daa0d5401e86dd0002123c36f402989ca100c1b283b309aa2d9c0488a6f0bea17c45a38167017616a419c81f701920e6a008c035000f175c001c001000e004400186e10c9e142c085850509de1b541d886d309b21b6c170802915fa101436b402985ae1b42001c007000600a400886910a0a13bc347864f0d160b8426c810b0d12142c1d8868705ae07e457e4029800e00a401d864f0216141427786f30dda1bac26a83650d620a4c37a8bff047e13aa01dc007006b006c00680348053004400380290d7e193c285810b0a0a13bc35a83b10d66136435d82e105ae2bf420286b6805300a4008800709aa1ab4085869e80530a4c00880070bea1684356864f02161a8464f869e802313ec00d800d09f600d4003c0070c9e0044012c001037e0092008c0070c9e003400d4007805200440008007037e1e9a003c00d000d00a6008800704be099c00687908023000c00080110e3a042c0088aff0a160ec400080290f350046001810b000e003428284d90a160ec457f825f0e36) (ReplayFast.packedGroup 5 0x53401186cf055e1c943918729072e2d6a011c0010e390076002809708f60bc200dcd1d0009002e00680010f2a1e6c3cf81cb0f31001e5b78418800b00140038022800b001404f801a800b001c029801d000a006c00f804d042a01d2003c01b00a2001c00d801f00020014005802700f201ec03f84d70506010a013c00b0036007c00280830002323c00380270f1201cc02083bb1859009e00080070116001403384d706d2006c00f8083191e009c015400b8036007c03487af00fa0d6c005803c800f006c13f8006805f0294585401b803600b600080ac8037018c01b801b00ea00b401584d5091e006c02c85bf0bfe12dc02f850d0af20a645a184bf033604f4002401b8002021400d822f011a135c017807700e2139c5a1848f005500be00d825d005d006e0298037005e00ec15380850502021c10b891102d204ec0ac801a80cb01945ab405f8002017a020c78906b601b200fc01f040a01ba00fcaed003e006c0788022803f2bb4003806b07b62bb42178089003e0b54006804080a330dc003404180a2010401d89d500e900f61dd803c807f000401f40258f3200943cf40678442087c02f400b8016019a00ec00b00390236005860c8117002c0b9405980160162044c00b0269021e005816e810b002c478408380162142040c00b04e501fe00588a280fb002c45b407b801623d203cc00b10d901de00588cc80eb002c39740738016210a038c00b112501a600588ba80bf002c442405380161eca028c00b0fa1013600587e68083002c3bc403b80161e4201bc00b0f8900be00587a6805b002c3ee402b9006002e000800a804f2b2c23f85f0803f0f6c5c94017801e1e7c13187bc8017002c00b8087002e13ec011801f010a00c200fc4fb002e008c1e081b9004e017c0144009801e2dbc02a4005803e1eec016802b0f920034004800500521f540208b0511d21f7c3f582e108ea07ba015c00d0006002405e8005190e0f64015402d805a00bc3e4402b805a002405e83b1005500be1aa835711f100b60048259001a00a2015c70f0e0a1c4c377835900761c4200fc01f000a00dc04f87d509aa00aa00fc01f0f0d00ae3b887ad18421fb200fc25d006d00263f88009005e00343c3400980022eac3f84005806e002412e87bb0002007c00287f0803f00bc004c0530f0d001600f80bd000a0fa41f183dd1142002200fc0bd000a0fa41f183dd001200b40028069003e02f41f483e307ba00ac004c05300d21d0c34a885d00a221a2002c05300e22c143f4800910d221c4474800510dd00263f48071160a0444026807311d223bc33a800911f901ce03887e9160a23a43ef80050fd5)))) (q (q (ReplayFast.packedGroup 4 0xd140ce8049144a00cc5ba8a22802b0014004804f001a00d4003813101b203ac01187e10fae062c025400b800a0064007804f006a002400e89f51212006c01380070262036400584e704820052013c019004e003a00ec01b000a0064007804f006a0024117801d0492092c121890f002a009e1d88007026d005600280090032003c027800d006a001c09880d901d6008c3f087af0fae062c1b2837b0b362b0c2bb84c3034e09ec24080148047008c5e283510f71008e3db817f0e4500763cd879f01021e642b780451789006e00480350036001400c800f009e00d400481090f361e7c1d987988037007400d879e803b00d4084401b97961e6a00cc0350035004e00682a6801300d4002800d000200245dc801d07d210ec5e784c909de001c15384430046004c11b80610032257c1888a768047008c0138957062229ea013c2f705f6256a011ca7512aa0c14539401d80020a9c007801b800e0152004c01b001a001c00082a70011006e05b8004800f10dc05f8007115203ac59f805702ad001e0038b3f01a5001e0028b05012e024c20a80050036013c000800d085a007400387d700320ed43f04007800200341538006803b04cc00dc0050126025400d8503025e0fa41b0801d046e00141f4812f0002013c05f800d054e133c5ce8c39006a) (ReplayFast.packedGroup 3 0x1ee41b283b10032006c0168001001a224200dc02d00020034061888e803300140168009002a001c1f48046802f00b45f98b3d05e22ac455680f904a50056016801500021e5401f8a530492283200ac005005a001c00a801f17721edc1e38046802b00b400387b90776004e2178046801b003420181ec8023016c3cc400d8b462b0c2018064801707ac0184009800e00a2001c003000f0004002800b002200240068111002e0a9c01a800700620d6c513812912b1002e009800a801f23a4002400b8032003c0058007002a00d40048131128203ac02e89ed014a02a40f1802f03f608240828a2b143e28b40b18a15016a)) (q (ReplayFast.packedGroup 2 0x1c12e829b001200043c283b50072011c1f4843b09de1e2c00b80148007001c000877b000a002c1da8391001a0024000800300220fa447480170f4200561708a9c80230a241bb80010049002e00682890012001426a80010f36276c239800b0f45003e0008010801b00b4002800f001200541f387b707c2) (q (ReplayFast.packedGroup 1 0x14004800d000e000c00783e700260014003800d0006003c00f800b00120f9c1dd8039056e28ba005c0010041000e0028009160a00b4002800d0006) (ReplayFast.packedGroup 0 0x1000e00c40018357000a1e0412e8796800b00b43da4003805a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17160 : (runProg 6 (evenMask 217) (s17160,get4 s17160 0) p17160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h75 h80 h84 h93 h94 h100 h104 h109 h114 h117 h118 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u120 := (R u126 (R u118 (R u114 Z2809 114) 118) 126)
  have u102 := (R u126 (R u118 (R u114 Z2815 114) 118) 126)
  have u86 := (R u126 (R u118 (R u114 Z2816 114) 118) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17160 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1167 71),(R Z7264 u75 75),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u63 Z2404 63),Z3883⟩,⟨⟨(R u7 Z305 7),(R Z5426 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u62 Z1504 62),(R Z7788 u104 104),(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2732,(R Z4724 u120 120)⟩,⟨⟨Z490,(R Z5850 u120 120),Z490,Z490⟩,(R u36 Z1825 36),(R Z3092 u64 64),(R Z4864 u117 117)⟩,⟨⟨Z775,(R Z6884 u75 75),Z775,Z775⟩,Z2166,Z3613,(R (R (R Z5077 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5231 u86 86) u93 93) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1242 57),(R Z7440 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2475 u46 46) u64 64),(R (R (R Z4135 u20 20) u84 84) u93 93)⟩,⟨⟨(R u71 Z328 71),(R Z5473 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1584,Z7827,Z1584,Z1584⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4759 u20 20) u84 84)⟩,⟨⟨(R u28 Z556 28),Z6725,(R u28 Z556 28),(R u28 Z556 28)⟩,Z1885,Z3337,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),(R (R Z6902 u75 75) u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2220,Z3713,(R (R Z5097 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5324 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z1343 28),Z7598,(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u118 (R u114 Z2599 114) 118),(R (R (R Z4178 u20 20) u84 84) u120 120)⟩,⟨⟨(R u71 Z363 71),Z5612,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R u57 Z2945 57),(R Z4788 u102 102)⟩,⟨⟨(R Z646 u93 93),(R Z6784 u80 80),(R Z646 u93 93),(R Z646 u93 93)⟩,(R u7 Z1995 7),Z3446,Z4939⟩,⟨⟨(R Z964 u84 84),(R Z6977 u104 104),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u36 Z2250 36),Z3784,(R (R (R Z5123 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z5377,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u28 Z1398 28),(R Z7680 u104 104),(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2655,(R (R Z4539 u102 102) u117 117)⟩,⟨⟨Z459,(R Z5771 u120 120),Z459,Z459⟩,(R u36 Z1773 36),(R u57 Z3022 57),Z4811⟩,⟨⟨Z705,Z6856,Z705,Z705⟩,Z2054,Z3521,Z5019⟩,⟨⟨(R Z1100 u54 54),(R Z7073 u80 80),(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2278,Z3860,(R (R Z5158 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5194 u86 86) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1174 71),(R (R Z7273 u75 75) u104 104),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2432,(R (R Z3980 u20 20) u84 84)⟩,⟨⟨(R u7 Z315 7),Z5433,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u62 Z1513 62),(R Z7798 u104 104),(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R (R Z2743 u54 54) u61 61),Z4741⟩,⟨⟨Z514,(R Z6197 u75 75),Z514,Z514⟩,(R u36 Z1829 36),(R (R Z3121 u92 92) u122 122),Z4871⟩,⟨⟨Z783,Z6888,Z783,Z783⟩,(R (R Z2185 u110 110) u122 122),Z3647,(R (R Z5081 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5240 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1271 121),(R Z7457 u80 80),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R Z4140 u20 20) u84 84)⟩,⟨⟨(R u71 Z332 71),Z5492,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z7835 u104 104),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2885,(R (R (R Z4764 u20 20) u84 84) u117 117)⟩,⟨⟨(R u28 Z563 28),(R Z6743 u104 104),(R u28 Z563 28),(R u28 Z563 28)⟩,Z1931,Z3357,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R (R Z6912 u75 75) u104 104),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,Z2232,Z3722,(R (R (R Z5102 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5337 u93 93) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z1349 28),Z7605,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2613,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R u1 Z389 1),Z5636,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u65 Z1692 65),(R u121 Z2957 121),(R Z4796 u120 120)⟩,⟨⟨Z653,(R Z6789 u80 80),Z653,Z653⟩,(R u71 Z2018 71),Z3458,(R Z4948 u117 117)⟩,⟨⟨Z969,Z7005,Z969,Z969⟩,Z2254,Z3808,(R (R (R (R Z5140 u20 20) u84 84) u102 102) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5382 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1406 28),Z7701,(R u28 Z1406 28),(R u28 Z1406 28)⟩,Z2659,Z4584⟩,⟨⟨Z476,(R (R Z5783 u117 117) u120 120),Z476,Z476⟩,Z1808,(R u57 Z3032 57),Z4836⟩,⟨⟨(R u7 Z714 7),Z6861,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u57 Z2095 57),Z3547,(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93)⟩,⟨⟨(R u7 Z1137 7),(R (R Z7173 u75 75) u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2287,Z3866,(R (R (R Z5165 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5206 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1203 u20 20),(R Z7288 u75 75),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2451 u109 109) u127 127),Z4096⟩,⟨⟨(R u71 Z319 71),(R Z5440 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u62 Z1519 62),Z7806,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u63 Z2830 63),Z4749⟩,⟨⟨Z546,Z6497,Z546,Z546⟩,(R u36 Z1833 36),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4879 u109 109) u117 117)⟩,⟨⟨(R u1 Z823 1),Z6893,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2189,Z3672,(R (R Z5086 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5273 u86 86) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1313,(R (R Z7480 u80 80) u104 104),Z1313,Z1313⟩,(R u57 Z2518 57),(R (R Z4156 u20 20) u84 84)⟩,⟨⟨(R u7 Z336 7),(R Z5512 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1606,(R Z7845 u104 104),Z1606,Z1606⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4773 u86 86) u102 102)⟩,⟨⟨(R (R (R Z593 u75 75) u80 80) u92 92),(R Z6755 u75 75),(R (R (R Z593 u75 75) u80 80) u92 92),(R (R (R Z593 u75 75) u80 80) u92 92)⟩,Z1977,Z3388,(R Z4922 u86 86)⟩,⟨⟨Z935,(R Z6932 u80 80),Z935,Z935⟩,Z2242,Z3739,(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5347,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1388 u75 75) u92 92),Z7622,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,Z2632,(R Z4271 u102 102)⟩,⟨⟨(R u65 Z422 65),(R (R Z5750 u102 102) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1700 65),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4802 u102 102)⟩,⟨⟨(R Z676 u46 46),(R Z6813 u104 104),(R Z676 u46 46),(R Z676 u46 46)⟩,(R u71 Z2023 71),Z3473,Z4959⟩,⟨⟨Z1049,(R Z7027 u104 104),Z1049,Z1049⟩,(R u36 Z2259 36),Z3827,(R (R (R Z5146 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5394 u109 109) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z7732,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,Z2665,(R Z4624 u109 109)⟩,⟨⟨Z482,(R Z5794 u109 109),Z482,Z482⟩,(R Z1816 u100 100),(R u121 Z3047 121),(R Z4852 u102 102)⟩,⟨⟨(R u7 Z723 7),(R Z6869 u104 104),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u121 Z2123 121),Z3582,(R (R (R (R Z5065 u20 20) u84 84) u86 86) u109 109)⟩,⟨⟨(R u7 Z1145 7),(R (R Z7198 u75 75) u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2293 u100 100),Z3875,(R (R (R Z5170 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5218 u86 86) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z7366,(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,Z2459,(R (R Z4128 u20 20) u84 84)⟩,⟨⟨(R u71 Z324 71),(R (R Z5461 u102 102) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u63 Z1557 63),Z7817,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2848,(R (R (R Z4754 u20 20) u84 84) u93 93)⟩,⟨⟨(R u28 Z552 28),Z6715,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u36 Z1837 36),Z3322,(R (R (R Z4904 u20 20) u84 84) u86 86)⟩,⟨⟨(R u65 Z847 65),Z6897,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2210,Z3696,(R (R Z5092 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5313 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z7535,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u121 Z2547 121),(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R u7 Z342 7),(R (R Z5582 u93 93) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1614,Z7851,Z1614,Z1614⟩,(R u57 Z2936 57),(R Z4777 u86 86)⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z6760 u75 75),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,(R u7 Z1987 7),Z3427,(R Z4930 u86 86)⟩,⟨⟨(R Z942 u20 20),Z6946,(R Z942 u20 20),(R Z942 u20 20)⟩,Z2246,Z3759,(R (R Z5118 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5370 u102 102) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1392 u75 75) u92 92),Z7639,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,Z2646,(R Z4396 u93 93)⟩,⟨⟨Z440,Z5759,Z440,Z440⟩,(R u114 Z1746 114),Z3018,Z4806⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z6851 u104 104),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,Z2044,Z3501,(R (R Z4976 u93 93) u120 120)⟩,⟨⟨Z1077,(R (R Z7048 u75 75) u104 104),Z1077,Z1077⟩,Z2271,Z3833,(R (R Z5152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z294 u86 86),(R Z5418 u93 93),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1461,(R Z7777 u104 104),Z1461,Z1461⟩,(R u36 Z2683 36),(R Z4659 u117 117)⟩,⟨⟨Z486,(R (R Z5820 u109 109) u120 120),Z486,Z486⟩,(R u36 Z1821 36),(R u121 Z3060 121),Z4859⟩,⟨⟨(R u71 Z751 71),(R Z6876 u104 104),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z2157 u46 46),Z3596,(R (R (R Z5071 u20 20) u84 84) u86 86)⟩,⟨⟨(R u71 Z1158 71),(R Z7224 u75 75),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2318 u46 46) u61 61),Z3879,(R (R Z5176 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1169 71),(R Z7265 u75 75),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u63 Z2407 63),Z3884⟩,⟨⟨(R u7 Z306 7),(R (R Z5428 u93 93) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u62 Z1507 62),(R Z7789 u104 104),(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2735,(R (R Z4733 u20 20) u84 84)⟩,⟨⟨Z491,(R Z5864 u117 117),Z491,Z491⟩,(R u36 Z1826 36),Z3105,Z4866⟩,⟨⟨Z777,Z6885,Z777,Z777⟩,Z2171,Z3620,(R (R Z5078 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5232 u86 86) u93 93) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1248 57),(R Z7453 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2477 u46 46) u64 64),(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨(R u71 Z329 71),Z5479,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1585,Z7828,Z1585,Z1585⟩,(R (R Z2876 u120 120) u127 127),(R (R (R Z4760 u20 20) u84 84) u109 109)⟩,⟨⟨(R u28 Z558 28),(R Z6726 u104 104),(R u28 Z558 28),(R u28 Z558 28)⟩,(R (R Z1923 u109 109) u117 117),Z3351,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z6903 u75 75),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2221,Z3716,(R (R (R Z5098 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5325,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z1344 28),Z7601,(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R u114 Z2602 114),(R (R (R Z4179 u20 20) u84 84) u120 120)⟩,⟨⟨(R u71 Z366 71),Z5615,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R u57 Z2948 57) u61 61),Z4789⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z6785 u80 80),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,(R u7 Z1996 7),Z3451,(R Z4944 u109 109)⟩,⟨⟨(R Z966 u84 84),Z6978,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u36 Z2251 36),Z3801,(R (R (R Z5124 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z5378 u117 117),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u28 Z1400 28),(R Z7681 u104 104),(R u28 Z1400 28),(R u28 Z1400 28)⟩,Z2656,(R (R Z4540 u102 102) u117 117)⟩,⟨⟨Z469,Z5772,Z469,Z469⟩,Z1791,(R u63 (R u57 Z3029 57) 63),(R Z4813 u93 93)⟩,⟨⟨(R u7 Z707 7),Z6857,(R u7 Z707 7),(R u7 Z707 7)⟩,Z2083,Z3524,(R Z5052 u117 117)⟩,⟨⟨Z1129,(R (R Z7077 u80 80) u104 104),Z1129,Z1129⟩,Z2280,Z3861,(R (R Z5160 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5201 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1175 71),(R (R Z7278 u75 75) u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2448 u109 109) u127 127),Z4024⟩,⟨⟨(R u7 Z316 7),Z5434,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u62 Z1515 62),Z7799,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R (R Z2744 u54 54) u61 61),Z4742⟩,⟨⟨Z515,(R (R Z6329 u80 80) u104 104),Z515,Z515⟩,(R u36 Z1830 36),(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z4872 u117 117)⟩,⟨⟨Z811,Z6889,Z811,Z811⟩,(R Z2186 u122 122),Z3649,(R (R Z5083 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5242 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1276 121),(R Z7458 u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R Z4147 u20 20) u84 84) u102 102)⟩,⟨⟨(R u71 Z333 71),(R (R Z5503 u117 117) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1603 u93 93) u127 127),Z7838,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2888,(R (R (R Z4765 u20 20) u84 84) u120 120)⟩,⟨⟨(R u28 Z565 28),Z6744,(R u28 Z565 28),(R u28 Z565 28)⟩,Z1937,Z3382,(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨(R u114 Z899 114),Z6918,(R u114 Z899 114),(R u114 Z899 114)⟩,(R Z2238 u75 75),Z3733,(R (R (R Z5105 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5338 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z1351 28),(R Z7607 u104 104),(R u28 Z1351 28),(R u28 Z1351 28)⟩,Z2619,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u1 Z398 1),(R Z5648 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1694 65),(R u121 Z2961 121),Z4797⟩,⟨⟨Z654,(R Z6790 u80 80),Z654,Z654⟩,(R u71 Z2019 71),Z3469,(R Z4949 u120 120)⟩,⟨⟨Z1032,(R Z7011 u104 104),Z1032,Z1032⟩,(R u36 Z2256 36),Z3823,(R (R (R Z5141 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5385,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z1407 28),(R Z7723 u104 104),(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2660,Z4604⟩,⟨⟨Z478,(R Z5784 u117 117),Z478,Z478⟩,(R Z1813 u100 100),(R u57 Z3033 57),(R Z4849 u102 102)⟩,⟨⟨(R u7 Z716 7),(R Z6864 u104 104),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u121 Z2112 121),Z3550,(R (R (R Z5060 u20 20) u84 84) u86 86)⟩,⟨⟨(R u7 Z1139 7),(R Z7179 u75 75),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2289 u100 100),Z3868,(R (R (R Z5167 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5208 u86 86) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1205 u20 20),(R Z7292 u75 75),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2452 u127 127),Z4116⟩,⟨⟨(R u71 Z320 71),Z5441,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 Z1520 62),(R Z7808 u104 104),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u63 Z2836 63),(R (R (R Z4751 u20 20) u84 84) u86 86)⟩,⟨⟨Z547,(R Z6513 u104 104),Z547,Z547⟩,(R u36 Z1834 36),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4880 u109 109) u120 120)⟩,⟨⟨(R u65 Z840 65),Z6894,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2196,Z3674,(R (R (R Z5088 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5277 u86 86) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1322,(R Z7484 u80 80),Z1322,Z1322⟩,(R u121 (R u114 Z2535 114) 121),(R (R (R Z4160 u20 20) u84 84) u109 109)⟩,⟨⟨(R u7 Z339 7),(R Z5516 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1607 28),(R Z7846 u104 104),(R u28 Z1607 28),(R u28 Z1607 28)⟩,(R (R Z2902 u54 54) u64 64),(R Z4774 u86 86)⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u92 92),(R Z6756 u75 75),(R (R (R Z595 u75 75) u80 80) u92 92),(R (R (R Z595 u75 75) u80 80) u92 92)⟩,(R u7 Z1981 7),Z3390,(R (R Z4923 u86 86) u93 93)⟩,⟨⟨(R Z938 u20 20),(R Z6933 u80 80),(R Z938 u20 20),(R Z938 u20 20)⟩,Z2243,Z3756,(R (R (R Z5113 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5349 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1389 u92 92),(R Z7623 u104 104),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2634,(R Z4299 u117 117)⟩,⟨⟨(R u65 Z430 65),(R Z5753 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1701 65),(R u62 (R u57 Z2966 57) 62),Z4803⟩,⟨⟨(R Z677 u46 46),Z6827,(R Z677 u46 46),(R Z677 u46 46)⟩,(R u36 Z2035 36),Z3489,(R Z4963 u120 120)⟩,⟨⟨(R (R Z1072 u86 86) u117 117),(R Z7029 u104 104),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,(R u36 Z2260 36),Z3829,(R (R Z5148 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5401,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 (R Z1418 u20 20) 28),Z7769,(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,Z2666,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨Z483,Z5797,Z483,Z483⟩,Z1817,(R u121 Z3048 121),(R Z4854 u102 102)⟩,⟨⟨(R u7 Z725 7),Z6872,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u121 Z2125 121),Z3583,(R (R (R Z5066 u20 20) u84 84) u86 86)⟩,⟨⟨(R u7 Z1146 7),(R (R Z7199 u75 75) u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2294 u100 100),Z3876,(R (R Z5173 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5219 u86 86) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R Z7390 u104 104),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,Z2461,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R u71 Z325 71),(R Z5465 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u63 Z1560 63),Z7822,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4755 u20 20) u84 84)⟩,⟨⟨Z553,Z6718,Z553,Z553⟩,(R u36 Z1838 36),Z3326,(R (R Z4905 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),Z6898,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2212,Z3707,(R (R Z5093 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5314,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z7558 u104 104),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u121 Z2548 121),(R (R Z4172 u20 20) u84 84)⟩,⟨⟨(R u7 Z343 7),(R (R Z5584 u93 93) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u28 Z1623 28),(R u57 Z2939 57),(R Z4779 u86 86)⟩,⟨⟨Z599,(R Z6761 u75 75),Z599,Z599⟩,(R u7 Z1990 7),Z3428,(R (R Z4933 u86 86) u117 117)⟩,⟨⟨Z943,Z6947,Z943,Z943⟩,(R u36 Z2247 36),Z3760,(R (R (R Z5119 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5373,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1393 u75 75),Z7656,(R Z1393 u75 75),(R Z1393 u75 75)⟩,Z2647,(R Z4416 u93 93)⟩,⟨⟨Z452,(R Z5763 u109 109),Z452,Z452⟩,(R u114 Z1758 114),(R u63 (R u57 Z3019 57) 63),Z4808⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z6852,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,(R u36 Z2047 36),Z3503,Z4981⟩,⟨⟨Z1079,Z7059,Z1079,Z1079⟩,Z2272,Z3854,(R (R (R Z5154 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),(R Z5421 u93 93),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1469 u61 61),Z7778,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u114 Z2694 114),Z4668⟩,⟨⟨Z487,(R Z5821 u109 109),Z487,Z487⟩,(R u36 Z1822 36),Z3071,(R Z4860 u109 109)⟩,⟨⟨Z770,Z6879,Z770,Z770⟩,(R Z2159 u46 46),Z3609,(R (R Z5073 u20 20) u84 84)⟩,⟨⟨(R u71 Z1161 71),(R Z7258 u75 75),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2319 u46 46) u61 61),Z3880,(R (R (R Z5183 u20 20) u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1171 71),(R Z7266 u75 75),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u63 Z2413 63),Z3885⟩,⟨⟨(R u7 Z309 7),(R Z5429 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u62 Z1509 62),Z7791,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R Z2740 u54 54) u61 61),Z4736⟩,⟨⟨Z492,(R Z5866 u120 120),Z492,Z492⟩,(R u36 Z1827 36),(R (R (R Z3119 u92 92) u122 122) u128 128),(R Z4868 u109 109)⟩,⟨⟨Z779,(R Z6886 u80 80),Z779,Z779⟩,Z2177,Z3642,(R (R Z5079 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5233 u86 86) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1265 121),(R Z7454 u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2480 u46 46) u64 64),(R (R Z4138 u20 20) u84 84)⟩,⟨⟨(R u71 Z330 71),(R Z5481 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1600 u93 93),Z7831,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4761 u20 20) u84 84)⟩,⟨⟨(R u28 Z560 28),(R Z6731 u75 75),(R u28 Z560 28),(R u28 Z560 28)⟩,Z1925,Z3353,(R (R Z4912 u20 20) u84 84)⟩,⟨⟨Z859,(R Z6909 u75 75),Z859,Z859⟩,Z2223,Z3718,(R (R (R Z5099 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5327 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1346 28),Z7602,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u118 (R u114 Z2605 114) 118),(R (R (R Z4180 u20 20) u84 84) u120 120)⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5620,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R u121 Z2955 121),Z4790⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z6786 u80 80),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,(R u7 Z1997 7),Z3455,Z4945⟩,⟨⟨(R Z967 u84 84),(R Z6987 u104 104),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2252,Z3803,(R (R Z5125 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5379 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z1401 28),Z7683,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2657,(R (R Z4543 u102 102) u120 120)⟩,⟨⟨Z472,(R Z5779 u117 117),Z472,Z472⟩,Z1803,(R u63 (R u57 Z3030 57) 63),Z4828⟩,⟨⟨(R u7 Z710 7),(R Z6858 u104 104),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u57 Z2086 57),Z3531,(R (R (R Z5057 u20 20) u84 84) u86 86)⟩,⟨⟨(R u7 Z1132 7),(R Z7078 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2281,Z3862,(R (R (R Z5162 u20 20) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5203 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1182,(R (R Z7283 u75 75) u104 104),Z1182,Z1182⟩,(R Z2449 u109 109),(R Z4035 u117 117)⟩,⟨⟨(R u7 Z317 7),Z5436,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u62 Z1516 62),Z7801,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2826,(R Z4743 u109 109)⟩,⟨⟨Z518,(R Z6341 u80 80),Z518,Z518⟩,(R u36 Z1831 36),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z4874⟩,⟨⟨(R u1 Z814 1),Z6890,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2187 u110 110) u122 122),Z3653,(R (R (R Z5084 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5244 u86 86) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1277 121),(R Z7460 u80 80),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z4151 u20 20) u84 84)⟩,⟨⟨Z334,(R Z5504 u117 117),Z334,Z334⟩,⟨(R Z1604 u127 127),(R Z7843 u104 104),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2897,(R (R Z4766 u20 20) u84 84)⟩,⟨⟨(R u28 Z566 28),(R Z6748 u75 75),(R u28 Z566 28),(R u28 Z566 28)⟩,(R (R Z1948 u46 46) u54 54),Z3385,(R (R (R Z4918 u20 20) u84 84) u120 120)⟩,⟨⟨(R u114 Z910 114),Z6923,(R u114 Z910 114),(R u114 Z910 114)⟩,(R Z2239 u75 75),Z3735,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5342,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1358,Z7612,Z1358,Z1358⟩,Z2620,(R (R Z4211 u86 86) u102 102)⟩,⟨⟨(R u65 Z418 65),(R Z5650 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1695 65),(R u121 Z2962 121),(R Z4799 u93 93)⟩,⟨⟨Z657,Z6810,Z657,Z657⟩,(R u71 Z2021 71),Z3471,Z4950⟩,⟨⟨Z1038,Z7014,Z1038,Z1038⟩,(R u36 Z2257 36),Z3824,(R (R (R (R Z5144 u20 20) u84 84) u102 102) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5388,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z1410 28),(R Z7725 u104 104),(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2661,(R Z4607 u117 117)⟩,⟨⟨Z479,(R Z5791 u109 109),Z479,Z479⟩,(R Z1814 u100 100),(R u57 Z3034 57),(R Z4850 u102 102)⟩,⟨⟨(R u7 Z719 7),Z6865,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u121 Z2117 121),Z3566,(R (R (R (R Z5062 u20 20) u84 84) u86 86) u102 102)⟩,⟨⟨(R u7 Z1141 7),(R (R Z7193 u75 75) u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2290 u100 100),Z3873,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5209 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1207 u20 20),(R Z7298 u80 80),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R Z2453 u109 109) u127 127),(R (R (R Z4123 u20 20) u84 84) u86 86)⟩,⟨⟨(R u71 Z321 71),(R (R Z5456 u102 102) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1553,(R Z7810 u104 104),Z1553,Z1553⟩,(R u63 Z2839 63),(R (R Z4752 u20 20) u84 84)⟩,⟨⟨(R u28 Z549 28),Z6713,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u36 Z1835 36),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4886 u120 120)⟩,⟨⟨(R u65 Z843 65),Z6895,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2198,Z3675,(R (R Z5089 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5294 u86 86) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z7508,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R u121 (R u114 Z2541 114) 121),(R (R Z4163 u20 20) u84 84)⟩,⟨⟨(R u7 Z340 7),(R Z5519 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1611 28),(R Z7848 u104 104),(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R (R Z2904 u54 54) u64 64),(R Z4775 u86 86)⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R Z6757 u75 75),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,(R u7 Z1984 7),Z3422,(R Z4924 u86 86)⟩,⟨⟨(R Z940 u20 20),(R Z6937 u80 80),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u36 Z2244 36),Z3757,(R (R (R Z5116 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5350,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z7625 u104 104),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,Z2643,(R Z4303 u120 120)⟩,⟨⟨(R u65 Z431 65),Z5754,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1712,(R u62 (R u57 Z2971 57) 62),Z4804⟩,⟨⟨(R Z678 u46 46),Z6848,(R Z678 u46 46),(R Z678 u46 46)⟩,(R u36 Z2041 36),Z3498,(R Z4966 u93 93)⟩,⟨⟨(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R Z7038 u75 75) u80 80),(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,(R u36 Z2262 36),Z3830,(R (R (R Z5149 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨Z247,(R Z5413 u117 117),Z247,Z247⟩,⟨(R u28 (R Z1419 u20 20) 28),Z7772,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,(R u36 Z2672 36),(R (R Z4637 u109 109) u120 120)⟩,⟨⟨Z484,Z5800,Z484,Z484⟩,(R u36 Z1819 36),(R u121 Z3058 121),(R (R Z4855 u102 102) u117 117)⟩,⟨⟨(R u71 Z745 71),(R Z6874 u104 104),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z2131 u109 109),Z3585,(R (R (R (R Z5069 u20 20) u84 84) u86 86) u117 117)⟩,⟨⟨(R u7 Z1148 7),(R Z7218 u75 75),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2310,Z3877,(R (R (R Z5174 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5222 u86 86) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1235,(R Z7414 u80 80),Z1235,Z1235⟩,Z2463,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨(R u71 Z326 71),Z5466,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u63 Z1566 63),(R Z7823 u104 104),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z4757 u20 20) u84 84) u102 102)⟩,⟨⟨(R u28 Z554 28),Z6723,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u36 Z1839 36),Z3328,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),Z6899,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2213,Z3708,(R (R (R Z5094 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5318,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1341,Z7563,Z1341,Z1341⟩,(R u114 Z2590 114),(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨(R u7 Z344 7),Z5608,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1653 u80 80) u92 92) u94 94),(R u57 Z2940 57),(R (R Z4781 u86 86) u120 120)⟩,⟨⟨Z609,(R Z6764 u80 80),Z609,Z609⟩,(R u7 Z1992 7),Z3430,(R Z4935 u86 86)⟩,⟨⟨Z958,Z6955,Z958,Z958⟩,Z2248,Z3762,(R (R Z5120 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5374 u109 109),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u28 Z1395 28),Z7665,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2649,Z4441⟩,⟨⟨Z453,(R (R Z5765 u109 109) u120 120),Z453,Z453⟩,(R (R Z1760 u100 100) u102 102),(R u57 Z3020 57),(R Z4809 u117 117)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6854,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u36 Z2048 36),Z3505,Z4989⟩,⟨⟨Z1082,Z7064,Z1082,Z1082⟩,Z2274,Z3858,(R (R Z5155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z297 u86 86) u102 102),(R Z5422 u93 93),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1470 u61 61),Z7780,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z4715 u117 117)⟩,⟨⟨Z488,(R (R Z5829 u109 109) u120 120),Z488,Z488⟩,(R u36 Z1823 36),(R u28 Z3080 28),Z4861⟩,⟨⟨Z771,Z6880,Z771,Z771⟩,Z2160,Z3610,(R (R (R Z5074 u20 20) u84 84) u93 93)⟩,⟨⟨(R u71 Z1163 71),(R Z7261 u75 75),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2320 u46 46) u61 61),Z3881,(R (R (R Z5184 u20 20) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5193 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1172 71),(R (R Z7267 u75 75) u104 104),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2423,(R (R Z3979 u20 20) u84 84)⟩,⟨⟨(R u7 Z314 7),(R Z5432 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u62 Z1510 62),Z7792,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2741 u54 54) u61 61),(R Z4740 u102 102)⟩,⟨⟨Z503,(R (R Z5869 u117 117) u120 120),Z503,Z503⟩,(R u36 Z1828 36),(R (R (R Z3120 u92 92) u122 122) u128 128),Z4869⟩,⟨⟨Z780,Z6887,Z780,Z780⟩,(R (R Z2183 u110 110) u122 122),Z3645,(R (R (R Z5080 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5237 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1270 121),(R (R Z7456 u80 80) u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R u71 Z331 71),(R (R Z5485 u109 109) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z7833 u104 104),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,Z2884,(R (R Z4763 u20 20) u84 84)⟩,⟨⟨(R u28 Z562 28),(R Z6733 u80 80),(R u28 Z562 28),(R u28 Z562 28)⟩,Z1928,Z3355,(R (R (R Z4913 u20 20) u84 84) u109 109)⟩,⟨⟨Z864,(R Z6911 u75 75),Z864,Z864⟩,Z2226,Z3719,(R (R Z5100 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5336 u93 93) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z1347 28),Z7604,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R u114 Z2610 114) u122 122),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨Z387,Z5623,Z387,Z387⟩,(R u65 Z1689 65),(R u121 Z2956 121),Z4794⟩,⟨⟨Z652,(R (R Z6788 u80 80) u104 104),Z652,Z652⟩,(R u71 Z2016 71),Z3456,Z4947⟩,⟨⟨(R Z968 u84 84),Z6988,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u36 Z2253 36),Z3806,(R (R (R Z5138 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5380,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1404 28),(R Z7700 u104 104),(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2658,(R Z4575 u117 117)⟩,⟨⟨Z473,(R Z5780 u120 120),Z473,Z473⟩,Z1805,(R u63 (R u57 Z3031 57) 63),Z4829⟩,⟨⟨(R u7 Z713 7),Z6859,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u57 Z2089 57),Z3545,(R (R (R Z5058 u20 20) u84 84) u86 86)⟩,⟨⟨(R u7 Z1135 7),(R Z7081 u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2284,Z3863,(R (R Z5163 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5205 u86 86) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1197,(R (R Z7285 u75 75) u104 104),Z1197,Z1197⟩,(R (R Z2450 u109 109) u127 127),(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R u71 Z318 71),Z5438,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u62 Z1518 62),(R Z7803 u104 104),(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u63 Z2827 63),Z4746⟩,⟨⟨Z519,Z6413,Z519,Z519⟩,(R u36 Z1832 36),(R u63 Z3231 63),(R Z4876 u109 109)⟩,⟨⟨(R u1 Z817 1),Z6892,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2188 u110 110) u122 122),Z3671,(R (R (R Z5085 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5245 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1288,(R (R Z7479 u80 80) u104 104),Z1288,Z1288⟩,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R Z4152 u20 20) u84 84)⟩,⟨⟨(R u7 Z335 7),(R Z5511 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z7844 u104 104),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R (R Z2899 u54 54) u64 64),(R Z4769 u86 86)⟩,⟨⟨Z587,(R (R Z6749 u75 75) u80 80),Z587,Z587⟩,(R (R Z1950 u46 46) u54 54),Z3386,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z6928,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,(R Z2241 u75 75),Z3738,(R (R (R Z5108 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5345,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1378,(R Z7613 u104 104),Z1378,Z1378⟩,Z2623,(R (R Z4223 u86 86) u109 109)⟩,⟨⟨(R u65 Z421 65),(R Z5736 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1698 65),(R u121 Z2963 121),Z4800⟩,⟨⟨Z663,Z6811,Z663,Z663⟩,(R u71 Z2022 71),Z3472,Z4953⟩,⟨⟨Z1044,(R Z7017 u104 104),Z1044,Z1044⟩,Z2258,Z3826,(R (R (R (R Z5145 u20 20) u84 84) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5392 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z1413 28),Z7728,(R u28 Z1413 28),(R u28 Z1413 28)⟩,Z2663,Z4616⟩,⟨⟨Z480,(R (R Z5793 u109 109) u120 120),Z480,Z480⟩,(R Z1815 u100 100),(R u121 Z3046 121),(R (R Z4851 u102 102) u109 109)⟩,⟨⟨(R u7 Z722 7),Z6867,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u121 Z2119 121),Z3581,(R (R (R Z5064 u20 20) u84 84) u86 86)⟩,⟨⟨(R u7 Z1143 7),(R (R (R Z7197 u75 75) u80 80) u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2292 u100 100),Z3874,(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5215 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R Z7303 u80 80),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,Z2454,(R (R (R Z4124 u20 20) u84 84) u86 86)⟩,⟨⟨(R u71 Z322 71),(R Z5457 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1554,Z7813,Z1554,Z1554⟩,(R u63 Z2843 63),(R (R Z4753 u20 20) u84 84)⟩,⟨⟨Z551,(R Z6714 u75 75),Z551,Z551⟩,(R u36 Z1836 36),Z3318,Z4887⟩,⟨⟨(R u65 Z845 65),(R Z6896 u104 104),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2207,Z3677,(R (R (R Z5091 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5308 u86 86) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7518,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u121 (R u114 Z2542 114) 121),(R (R Z4164 u20 20) u84 84)⟩,⟨⟨(R u7 Z341 7),(R Z5557 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1612 28),Z7849,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u57 Z2935 57),(R (R Z4776 u86 86) u109 109)⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u92 92),(R (R Z6759 u75 75) u104 104),(R (R (R Z597 u75 75) u80 80) u92 92),(R (R (R Z597 u75 75) u80 80) u92 92)⟩,(R u7 Z1986 7),Z3425,(R Z4927 u86 86)⟩,⟨⟨(R Z941 u20 20),(R Z6942 u80 80),(R Z941 u20 20),(R Z941 u20 20)⟩,Z2245,Z3758,(R (R Z5117 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5363 u102 102),Z141,Z141⟩,⟨(R (R Z1391 u75 75) u92 92),Z7628,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,Z2645,Z4308⟩,⟨⟨(R Z436 u75 75),(R Z5757 u117 117),(R Z436 u75 75),(R Z436 u75 75)⟩,(R u36 Z1723 36),(R u62 (R u57 Z2972 57) 62),(R Z4805 u109 109)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6849,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,(R u36 Z2042 36),Z3500,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R (R (R Z1074 u86 86) u93 93) u117 117),(R Z7044 u75 75),(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,Z2269,Z3831,(R (R Z5150 u20 20) u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5415 u120 120),Z267,Z267⟩,⟨(R u28 (R Z1420 u20 20) 28),Z7775,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,(R u36 Z2674 36),(R Z4644 u109 109)⟩,⟨⟨Z485,(R Z5818 u109 109),Z485,Z485⟩,(R u36 Z1820 36),(R u121 Z3059 121),(R (R Z4856 u102 102) u120 120)⟩,⟨⟨(R u71 Z746 71),(R Z6875 u104 104),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2136,Z3589,(R (R (R (R Z5070 u20 20) u84 84) u86 86) u120 120)⟩,⟨⟨(R u7 Z1149 7),(R Z7223 u75 75),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2316 u46 46) u61 61),Z3878,(R (R (R Z5175 u20 20) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5225 u86 86) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1239 57),(R Z7435 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2472,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨(R u71 Z327 71),Z5471,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1574,(R Z7825 u104 104),Z1574,Z1574⟩,(R (R Z2874 u117 117) u120 120),(R (R Z4758 u20 20) u84 84)⟩,⟨⟨Z555,Z6724,Z555,Z555⟩,Z1879,Z3335,(R (R (R Z4907 u20 20) u84 84) u93 93)⟩,⟨⟨(R u65 Z853 65),Z6900,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2217,Z3710,(R (R Z5095 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5320,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z1342 28),Z7574,(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R u114 Z2596 114),(R (R (R Z4177 u20 20) u84 84) u120 120)⟩,⟨⟨(R u71 Z361 71),Z5610,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u57 Z2941 57),(R Z4782 u86 86)⟩,⟨⟨Z625,(R Z6780 u80 80),Z625,Z625⟩,(R u7 Z1993 7),Z3445,(R Z4938 u93 93)⟩,⟨⟨Z961,Z6974,Z961,Z961⟩,Z2249,Z3763,(R (R Z5122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z5375,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u28 Z1397 28),(R Z7678 u104 104),(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2651,Z4443⟩,⟨⟨Z456,(R Z5770 u117 117),Z456,Z456⟩,Z1765,(R u57 Z3021 57),(R Z4810 u120 120)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z6855,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,(R u36 Z2049 36),Z3519,Z5016⟩,⟨⟨Z1088,Z7067,Z1088,Z1088⟩,Z2275,Z3859,(R (R (R Z5157 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R (R Z298 u86 86) u102 102),(R Z5424 u93 93),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1472 u61 61),(R Z7787 u104 104),(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2731,(R Z4716 u117 117)⟩,⟨⟨Z489,(R (R Z5833 u109 109) u117 117),Z489,Z489⟩,(R u36 Z1824 36),(R u28 Z3081 28),Z4863⟩,⟨⟨Z774,Z6883,Z774,Z774⟩,(R Z2162 u46 46),Z3611,(R (R Z5075 u20 20) u84 84)⟩,⟨⟨(R u71 Z1165 71),(R Z7262 u75 75),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2401,Z3882,(R (R Z5185 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17160 ok17160)
