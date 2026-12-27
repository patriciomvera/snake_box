import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s31726 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026938369496236056) (lf 90117) (lf 90117)) (node (lf 96768366002312) (lf 7822338321638029361206) (lf 96768366002312) (lf 96768366002312)) (node (lf 65427317907527) (lf 855777395541000234) (lf 65427317907527) (lf 65427317907527)) (lf 3318163)) (node (node (lf 647215) (lf 918820093004709916) (lf 647215) (lf 647215)) (node (lf 12752183462) (lf 125358687682646) (lf 12752183462) (lf 12752183462)) (node (lf 6376087631) (lf 666609716033650700) (lf 6376087631) (lf 6376087631)) (lf 3195211)) (node (node (lf 2214797321) (lf 8855473075661373751336) (lf 2214797321) (lf 2214797321)) (node (lf 8338874188302428700867) (lf 8486511196778003169364) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 1071978769856315454) (lf 66527500755045) (lf 66527500755045)) (lf 3449251)) (node (node (lf 1008894837821505680) (lf 8486340042399976734772) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 100344827939107644646129676) (lf 1130496974085505032) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2007251) (lf 837755296490422296))) (node (node (node (lf 106663500726404) (lf 126450951569432) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055131661) (lf 9150620988537844842550) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426882133) (lf 1130511271360757822) (lf 66526426882133) (lf 66526426882133)) (lf 3260687)) (node (node (lf 9731940489) (lf 1008892085552283676) (lf 9731940489) (lf 9731940489)) (node (lf 34638576115755) (lf 126459138850916) (lf 34638576115755) (lf 34638576115755)) (node (lf 12986944728738600517712) (lf 7969687075554907602964) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490135)) (node (node (lf 18143888236565) (lf 7527109346167288709164) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377247941) (lf 8412724221582542372950) (lf 125908377247941) (lf 125908377247941)) (lf 1630361895557480490) (lf 3473791)) (node (node (lf 12148121763) (lf 9150503893848021368884) (lf 12148121763) (lf 12148121763)) (node (lf 6375989319) (lf 1130494775330652172) (lf 6375989319) (lf 6375989319)) (lf 8121147447) (lf 954857684640038936))) (node (node (node (lf 73735) (lf 810733700873879580) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 8412670162993851039802) (lf 4228259887) (lf 4228259887)) (node (lf 16711885013) (lf 138001997692998) (lf 16711885013) (lf 16711885013)) (lf 3326247)) (node (node (lf 14161240211) (lf 7822239234749645635624) (lf 14161240211) (lf 14161240211)) (node (lf 4094074909) (lf 9150539935839179931724) (lf 4094074909) (lf 4094074909)) (node (lf 7181459491) (lf 7969714100451206758426) (lf 7181459491) (lf 7181459491)) (lf 3514795)) (node (node (lf 8117288054694580748428) (lf 8412634126500250615852) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023044291) (lf 1080989262411497562) (lf 127008023044291) (lf 127008023044291)) (lf 15906676909) (lf 12080021511)) (node (node (lf 1026919682362589316) (lf 1035926877187555380) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 6107603027) (lf 1130494776270176282) (lf 6107603027) (lf 6107603027)) (lf 892989) (lf 12214255640))) (node (node (node (lf 614411) (lf 9150422815860589019164) (lf 614411) (lf 614411)) (node (lf 131953275011240) (lf 123158993305676) (lf 131953275011240) (lf 131953275011240)) (node (lf 6510321741) (lf 7010483398720960593928) (lf 6510321741) (lf 6510321741)) (lf 3391803)) (node (node (lf 954848892909928580) (lf 8265060171711282511912) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819284126) (lf 1035940071595622476) (lf 12819284126) (lf 12819284126)) (node (lf 65427989127239) (lf 8191264189316566958122) (lf 65427989127239) (lf 65427989127239)) (lf 3506539)) (node (node (lf 1302683) (lf 1116987273641672748) (lf 1302683) (lf 1302683)) (node (lf 58829979607107) (lf 9150621013826612281444) (lf 58829979607107) (lf 58829979607107)) (lf 1153054011731837104) (lf 112156226453511)) (node (node (lf 126456052375714) (lf 9150666023434607001652) (lf 126456052375714) (lf 126456052375714)) (node (lf 102762974726248130400518164) (lf 1130512368859136032) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1810621) (lf 15301640216)))) (node (node (node (node (lf 286731) (lf 1117010363385823256) (lf 286731) (lf 286731)) (node (lf 58827831894059) (lf 954863182601158710) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311441748167) (lf 1130514568553513002) (lf 119311441748167) (lf 119311441748167)) (lf 3514795)) (node (node (lf 1695903) (lf 8412670146501176623132) (lf 1695903) (lf 1695903)) (node (lf 3691323417) (lf 136353804124246) (lf 3691323417) (lf 3691323417)) (node (lf 123710025162911) (lf 1071938084570038284) (lf 123710025162911) (lf 123710025162911)) (lf 3178833)) (node (node (lf 1269787) (lf 98967589650476) (lf 1269787) (lf 1269787)) (node (lf 13758931139) (lf 1026937270387376212) (lf 13758931139) (lf 13758931139)) (node (lf 66527500754985) (lf 999917870841004112) (lf 66527500754985) (lf 66527500754985)) (lf 3219847)) (node (node (lf 123156108116112) (lf 12080332852) (lf 123156108116112) (lf 123156108116112)) (node (lf 1062970472097464516) (lf 1130514566271811592) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 137455329886418) (lf 85769020735512))) (node (node (node (lf 4630585349) (lf 7527028272577902870556) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865974057410572) (lf 116560715481146) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 66526426882073) (lf 1130522266477199422) (lf 66526426882073) (lf 66526426882073)) (lf 3195163)) (node (node (lf 11879456905) (lf 8855464061865049227292) (lf 11879456905) (lf 11879456905)) (node (lf 11584834534455804051482) (lf 15435907174) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123710025179297) (lf 7969714097152671875092) (lf 123710025179297) (lf 123710025179297)) (lf 3473755)) (node (node (lf 33537051025421) (lf 116559775957036) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630279) (lf 9150593984532266614870) (lf 1630279) (lf 1630279)) (lf 7315742797) (lf 196619)) (node (node (lf 11611218053) (lf 8412670159695316156468) (lf 11611218053) (lf 11611218053)) (node (lf 14966972615) (lf 1130514566540247052) (lf 14966972615) (lf 14966972615)) (lf 7986667575) (lf 1080958476085461016))) (node (node (node (lf 22541666230281) (lf 810733701947621404) (lf 22541666230281) (lf 22541666230281)) (node (lf 1450033) (lf 1008908577555562554) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 138002266128458) (lf 52232909840411) (lf 52232909840411)) (lf 3457325)) (node (node (lf 46731190542357) (lf 9150422822457658785832) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107373) (lf 1026932871938129996) (lf 12685107373) (lf 12685107373)) (node (lf 15504007363) (lf 7010555469509138186272) (lf 15504007363) (lf 15504007363)) (lf 3424613)) (node (node (lf 8117414157133615890572) (lf 8265096202707324796972) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13356277897) (lf 131948912394330) (lf 13356277897) (lf 13356277897)) (lf 16108085478) (lf 12482723847)) (node (node (lf 56627600613411) (lf 8412724202890844700724) (lf 56627600613411) (lf 56627600613411)) (node (lf 14295916739) (lf 1130511268944838682) (lf 14295916739) (lf 14295916739)) (lf 2056429) (lf 1026920777309929496))) (node (node (node (lf 81000834017446539126980612) (lf 10469720092) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 131955086458956) (lf 3959857203) (lf 3959857203)) (node (lf 6241755165) (lf 792708308187611144) (lf 6241755165) (lf 6241755165)) (lf 3244351)) (node (node (lf 954862087519248516) (lf 8265096200508301541416) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 5033730115) (lf 1117004865827848268) (lf 5033730115) (lf 5033730115)) (node (lf 13208400238713586335814) (lf 1071967773800349744) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3408241)) (node (node (lf 1826975) (lf 9150593961442522431532) (lf 1826975) (lf 1826975)) (node (lf 113263389532354) (lf 1117019159479009382) (lf 113263389532354) (lf 113263389532354)) (lf 140753663525040) (lf 117654858416139)) (node (node (lf 57727649128487) (lf 8412553067204515938358) (lf 57727649128487) (lf 57727649128487)) (node (lf 117112149942421) (lf 1130525562998865952) (lf 117112149942421) (lf 117112149942421)) (lf 25636552766) (lf 16643981336)))) (node (node (node (node (lf 548899) (lf 1026943867054456856) (lf 548899) (lf 548899)) (node (lf 102815948431523) (lf 9150539923744552026166) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564384967) (lf 138000118644778) (lf 14564384967) (lf 14564384967)) (lf 3260681)) (node (node (lf 2214731789) (lf 9150539909450900865052) (lf 2214731789) (lf 2214731789)) (node (lf 8120606761) (lf 868442) (lf 8120606761) (lf 8120606761)) (node (lf 1008928926440472734) (lf 7969714092754625363980) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375445)) (node (node (lf 85232590957989897477251082) (lf 8412526040109193527340) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125907840311491) (lf 9150621005030519259220) (lf 125907840311491) (lf 125907840311491)) (lf 66528037642281) (lf 3441021)) (node (node (lf 1368227) (lf 12080463924) (lf 1368227) (lf 1368227)) (node (lf 8707854107422429315212) (lf 137997836943368) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 958517) (lf 11274616856))) (node (node (node (lf 1122437) (lf 9150341751067296202780) (lf 1122437) (lf 1122437)) (node (lf 15906218155) (lf 125356808634426) (lf 15906218155) (lf 15906218155)) (node (lf 66526963769369) (lf 130854635348030) (lf 66526963769369) (lf 66526963769369)) (lf 3440925)) (node (node (lf 1812111379) (lf 94569274638376) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150619963546) (lf 16643981418) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564941984) (lf 7969849205141493235732) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244383)) (node (node (lf 85837127663781805736230924) (lf 125355869110316) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12027736550504854511622) (lf 9150621006130030886998) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7584194605) (lf 954857684640038923)) (node (node (lf 15369314437) (lf 9150539922645040398388) (lf 15369314437) (lf 15369314437)) (node (lf 62128917192783) (lf 1130488178797658132) (lf 62128917192783) (lf 62128917192783)) (lf 13872496543863466164312) (lf 954862082686615576))) (node (node (node (lf 9740061028098951421958) (lf 7822239228152575868956) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 91882494582086001678942224) (lf 1116994970223067194) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12765561280206010400794) (lf 16846274640) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3309873)) (node (node (lf 99516339626131) (lf 11275026472) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992669) (lf 8412724216084984234060) (lf 12684992669) (lf 12684992669)) (node (lf 107598678076773038304280644) (lf 972865487422292000) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408231)) (node (node (lf 6375612447) (lf 8855392013067104190508) (lf 6375612447) (lf 6375612447)) (node (lf 118760544960648) (lf 8855464099248444571744) (lf 118760544960648) (lf 118760544960648)) (lf 1974385) (lf 737287)) (node (node (lf 88859811120685952419553286) (lf 9150593965840568942644) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 963886882651390098) (lf 1130525562596212762) (lf 963886882651390098) (lf 963886882651390098)) (lf 2105581) (lf 954865381221548056))) (node (node (node (lf 112710479093893) (lf 10469851164) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557187605) (lf 123159530176596) (lf 3557187605) (lf 3557187605)) (node (lf 14832804045) (lf 5903624713299868942348) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 12215107730) (lf 8855401018067335692328) (lf 12215107730) (lf 12215107730)) (node (lf 13624713411) (lf 8855401042256591503444) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 1071964476204941374) (lf 127008828350631) (lf 127008828350631)) (lf 3359091)) (node (node (lf 53328528777241) (lf 1035922479409578028) (lf 53328528777241) (lf 53328528777241)) (node (lf 13826089154) (lf 138001460928574) (lf 13826089154) (lf 13826089154)) (lf 974931) (lf 123152416636939)) (node (node (lf 3288670217) (lf 117659958689846) (lf 3288670217) (lf 3288670217)) (node (lf 9003002018649834406036) (lf 1130500274633703462) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17249018097) (lf 1008922871206674456)))) (node (node (node (node (lf 1597573) (lf 1117015860944044056) (lf 1597573) (lf 1597573)) (node (lf 102266125508770) (lf 1035927976699183158) (lf 102266125508770) (lf 102266125508770)) (node (lf 14967038151) (lf 138000521101360) (lf 14967038151) (lf 14967038151)) (lf 3326221)) (node (node (lf 5435957257) (lf 85769021243420) (lf 5435957257) (lf 5435957257)) (node (lf 1405189058061467672) (lf 126458870415456) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 53332690051153) (lf 7969849200743446724620) (lf 53332690051153) (lf 53332690051153)) (lf 3490133)) (node (node (lf 86871888846994) (lf 8412535047308448284716) (lf 86871888846994) (lf 86871888846994)) (node (lf 13758931077) (lf 1026938369496268886) (lf 13758931077) (lf 13758931077)) (lf 1630362445917470794) (lf 3359103)) (node (node (lf 15235113123) (lf 8265060178308352278580) (lf 15235113123) (lf 15235113123)) (node (lf 5436465223) (lf 1130484879725854732) (lf 5436465223) (lf 5436465223)) (lf 2007221) (lf 1080956277062172696))) (node (node (node (lf 13221601413) (lf 774704904928591900) (lf 13221601413) (lf 13221601413)) (node (lf 15906218125) (lf 136351925076026) (lf 15906218125) (lf 15906218125)) (node (lf 15101272279) (lf 138004682801220) (lf 15101272279) (lf 15101272279)) (lf 3277089)) (node (node (lf 10403094675) (lf 98967321215016) (lf 10403094675) (lf 10403094675)) (node (lf 4094124085) (lf 8412670172889455689804) (lf 4094124085) (lf 4094124085)) (node (lf 6913040483) (lf 909808493958610964) (lf 6913040483) (lf 6913040483)) (lf 3375457)) (node (node (lf 121506572230805) (lf 136350985551916) (lf 121506572230805) (lf 121506572230805)) (node (lf 15503777987) (lf 1035951066443415642) (lf 15503777987) (lf 15503777987)) (lf 16175177957) (lf 1026915279751708683)) (node (node (lf 15369412741) (lf 963869283418030132) (lf 15369412741) (lf 15369412741)) (node (lf 101553901350691461298487312) (lf 137998642053140) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16712106200) (lf 1026919677798285336))) (node (node (node (lf 92368641532036) (lf 7822257242551085383708) (lf 92368641532036) (lf 92368641532036)) (node (lf 132503030833321) (lf 9150666026733141884986) (lf 132503030833321) (lf 132503030833321)) (node (lf 6241869909) (lf 16846274664) (lf 6241869909) (lf 6241869909)) (lf 3522869)) (node (node (lf 117108525670533) (lf 11275157544) (lf 117108525670533) (lf 117108525670533)) (node (lf 11732412989545260630046) (lf 8486529206778466173004) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789637) (lf 7969849217236121141290) (lf 15369789637) (lf 15369789637)) (lf 3359083)) (node (node (lf 10805829787) (lf 8412679162496524402732) (lf 10805829787) (lf 10805829787)) (node (lf 14497120392) (lf 1080987063388291168) (lf 14497120392) (lf 14497120392)) (lf 1657386792527724592) (lf 15301640203)) (node (node (lf 127005875314855) (lf 1035926877456089140) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933972254741) (lf 1130496975696117792) (lf 48933972254741) (lf 48933972254741)) (lf 2007261) (lf 14227767320))) (node (node (node (lf 918820095555379332) (lf 918820091930968092) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134153036538004) (lf 131955623329876) (lf 134153036538004) (lf 134153036538004)) (node (lf 53332690034775) (lf 7010429357724455305228) (lf 53332690034775) (lf 53332690034775)) (lf 3227975)) (node (node (lf 117659959279762) (lf 9150593959243499175976) (lf 117659959279762) (lf 117659959279762)) (node (lf 14161600707) (lf 1035944469373599828) (lf 14161600707) (lf 14161600707)) (node (lf 127008761233574) (lf 972881979022901310) (lf 127008761233574) (lf 127008761233574)) (lf 3252619)) (node (node (lf 10625756950164884619280) (lf 9150666019036560490540) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535388921869) (lf 1130484879457419272) (lf 44535388921869) (lf 44535388921869)) (lf 679987) (lf 136347495776263)) (node (node (lf 11879653543) (lf 126456051843126) (lf 11879653543) (lf 11879653543)) (node (lf 1761367) (lf 137999850012710) (lf 1761367) (lf 1761367)) (lf 3162371) (lf 1080980466318344216))))) (node (node (node (node (node (lf 155653) (lf 1035945568885194776) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 918834385582129206) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151174) (lf 1130507971483648042) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3350935)) (node (node (lf 81605370723245044590002182) (lf 9150503880653881835548) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421737) (lf 126458199326806) (lf 3691421737) (lf 3691421737)) (node (lf 6376054863) (lf 7969660049559096819724) (lf 6376054863) (lf 6376054863)) (lf 3342667)) (node (node (lf 48930482233353) (lf 9150620980841263448104) (lf 48930482233353) (lf 48930482233353)) (node (lf 1613893) (lf 1008922871877861460) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 130854635241534) (lf 57731273498665) (lf 57731273498665)) (lf 3473785)) (node (node (lf 123156108132508) (lf 112162266251316) (lf 123156108132508) (lf 123156108132508)) (node (lf 121509793849541) (lf 1130500272620437512) (lf 121509793849541) (lf 121509793849541)) (lf 2056419) (lf 10469212184))) (node (node (node (lf 1089541) (lf 131948912394264) (lf 1089541) (lf 1089541)) (node (lf 33538124898317) (lf 1080963973644107830) (lf 33538124898317) (lf 33538124898317)) (node (lf 48934106603545) (lf 1130512370872401982) (lf 48934106603545) (lf 48934106603545)) (lf 3293455)) (node (node (lf 10805715085) (lf 8855446047466539712540) (lf 10805715085) (lf 10805715085)) (node (lf 34638576050203) (lf 15301689444) (lf 34638576050203) (lf 34638576050203)) (node (lf 12986944728738600517664) (lf 1071941383641841684) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3359067)) (node (node (lf 18143888236557) (lf 837764094731173932) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289221) (lf 8486511197877514797142) (lf 117111747289221) (lf 117111747289221)) (lf 1941613) (lf 3506559)) (node (node (lf 15369347235) (lf 7896161325630509187124) (lf 15369347235) (lf 15369347235)) (node (lf 13893198023) (lf 1130496974353940492) (lf 13893198023) (lf 13893198023)) (lf 974951) (lf 963864884028997656))) (node (node (node (lf 319495) (lf 8264952078723155656732) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 9150539925943575281722) (lf 3154468903) (lf 3154468903)) (node (lf 16711950553) (lf 138004682817606) (lf 16711950553) (lf 16711950553)) (lf 3195179)) (node (node (lf 1220629) (lf 819747498272145448) (lf 1220629) (lf 1220629)) (node (lf 4094009373) (lf 963882476483821644) (lf 4094009373) (lf 4094009373)) (node (lf 15504023779) (lf 7969849208440028119066) (lf 15504023779) (lf 15504023779)) (lf 3539297)) (node (node (lf 8117414157133615939732) (lf 918828889097732140) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127008023109831) (lf 1117018059967332442) (lf 127008023109831) (lf 127008023109831)) (lf 15906480301) (lf 12080021515)) (node (node (lf 1026919682631024772) (lf 98963160776756) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 6107619411) (lf 1130496975293464602) (lf 6107619411) (lf 6107619411)) (lf 761917) (lf 954863182198259736))) (node (node (node (lf 1155085) (lf 112160655638556) (lf 1155085) (lf 1155085)) (node (lf 131953275011216) (lf 125358016593996) (lf 131953275011216) (lf 131953275011216)) (node (lf 6510321693) (lf 6494001586253917896712) (lf 6510321693) (lf 6510321693)) (lf 3506491)) (node (node (lf 954862087519248530) (lf 8855355982071061905448) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015844192414) (lf 8855473095452583051340) (lf 105015844192414) (lf 105015844192414)) (node (lf 57731273252903) (lf 999892582073499690) (lf 57731273252903) (lf 57731273252903)) (lf 3539307)) (node (node (lf 12819095707) (lf 8412724198492798189612) (lf 12819095707) (lf 12819095707)) (node (lf 99739700883462732043010058) (lf 1080989262411546724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132507124990128) (lf 112157300195339)) (node (node (lf 1384489) (lf 102266795671606) (lf 1384489) (lf 1384489)) (node (lf 121510599237843) (lf 1130514567882424352) (lf 121510599237843) (lf 121510599237843)) (lf 9445858999802391134396) (lf 15435874328)))) (node (node (node (node (lf 548875) (lf 123151745499160) (lf 548875) (lf 548875)) (node (lf 90067113590792198824411146) (lf 8265096208204882935862) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564384979) (lf 138000118448170) (lf 14564384979) (lf 14564384979)) (lf 3383707)) (node (node (lf 13825720464) (lf 8486457122796149047324) (lf 13825720464) (lf 13825720464)) (node (lf 8120623145) (lf 15033172058) (lf 8120623145) (lf 8120623145)) (node (lf 123160269340878) (lf 7010456379322219577356) (lf 123160269340878) (lf 123160269340878)) (lf 3244369)) (node (node (lf 50031738724379) (lf 7527082324569524437036) (lf 50031738724379) (lf 50031738724379)) (node (lf 14295802051) (lf 8855464092651374805076) (lf 14295802051) (lf 14295802051)) (node (lf 66528037642341) (lf 130856379940944) (lf 66528037642341) (lf 66528037642341)) (lf 3375485)) (node (node (lf 1335331) (lf 123157382692916) (lf 1335331) (lf 1335331)) (node (lf 990904631520952460) (lf 137997836746760) (lf 990904631520952460) (lf 990904631520952460)) (lf 991349) (lf 1080949679992307736))) (node (node (node (lf 4630618117) (lf 7822176177757792567324) (lf 4630618117) (lf 4630618117)) (node (lf 11879686315) (lf 117660227125306) (lf 11879686315) (lf 11879686315)) (node (lf 66526963769429) (lf 999903578733396030) (lf 66526963769429) (lf 66526963769429)) (lf 3244315)) (node (node (lf 11879587985) (lf 1080949679992946716) (lf 11879587985) (lf 11879587985)) (node (lf 105015911211163) (lf 131956831289446) (lf 105015911211163) (lf 105015911211163)) (node (lf 1153045214564942040) (lf 8191075026037589147668) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3490139)) (node (node (lf 18143888187405) (lf 117659287601196) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027664488512300269574) (lf 8855464093750886432854) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7315742765) (lf 7113736203)) (node (node (lf 15369347241) (lf 8486457135990288580660) (lf 15369347241) (lf 15369347241)) (node (lf 16040714439) (lf 137998105182220) (lf 16040714439) (lf 16040714439)) (lf 2039929) (lf 1116987273641295896))) (node (node (node (lf 79790579942186610048679940) (lf 8855247889082935050268) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 62125695688745) (lf 1035930175722438714) (lf 62125695688745) (lf 62125695688745)) (node (lf 12765570287955625001034) (lf 138004682850378) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3506477)) (node (node (lf 46732801155093) (lf 112161460944936) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107357) (lf 1035940071327088716) (lf 12685107357) (lf 12685107357)) (node (lf 15504007331) (lf 792721502327144480) (lf 15504007331) (lf 15504007331)) (lf 3457381)) (node (node (lf 1302559) (lf 8412670155297269645356) (lf 1302559) (lf 1302559)) (node (lf 14564253833) (lf 136347495776346) (lf 14564253833) (lf 14564253833)) (lf 16108085454) (lf 1008908577555300359)) (node (node (lf 88858040197222780681601030) (lf 8486511179185817124916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295916691) (lf 1130512368456482842) (lf 14295916691) (lf 14295916691)) (lf 2056413) (lf 100062672109592))) (node (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 136353133035596) (lf 3959873587) (lf 3959873587)) (node (lf 15101305045) (lf 855758702970912776) (lf 15101305045) (lf 15101305045)) (lf 3277119)) (node (node (lf 12282224787) (lf 8855392010868080934952) (lf 12282224787) (lf 12282224787)) (node (lf 5033746499) (lf 9150666036628746534988) (lf 5033746499) (lf 5033746499)) (node (lf 13208400238713586335782) (lf 999895881279586352) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3441009)) (node (node (lf 14966841503) (lf 1026915280154820652) (lf 14966841503) (lf 14966841503)) (node (lf 113263389532354) (lf 9150666050922397696102) (lf 113263389532354) (lf 113263389532354)) (lf 974965) (lf 7114276875)) (node (node (lf 2751782921) (lf 837769593363054646) (lf 2751782921) (lf 2751782921)) (node (lf 121510599237781) (lf 137999447556128) (lf 121510599237781) (lf 121510599237781)) (lf 210014640521278) (lf 1080976068271767576)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035951066443415576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102266125508770) (lf 8486466144289054965814) (lf 102266125508770) (lf 102266125508770)) (node (lf 122609976631495) (lf 138004682588202) (lf 122609976631495) (lf 122609976631495)) (lf 3326217)) (node (node (lf 5435957261) (lf 9150548916650155622428) (lf 5435957261) (lf 5435957261)) (node (lf 8120606745) (lf 16107044954) (lf 8120606745) (lf 8120606745)) (node (lf 122609909481630) (lf 7453250294686092181516) (lf 122609909481630) (lf 122609909481630)) (lf 3391829)) (node (node (lf 85232590957989897410068490) (lf 8486313016404165951532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182403) (lf 1080980466318524500) (lf 125908377182403) (lf 125908377182403)) (lf 13282160193960349040680) (lf 3473789)) (node (node (lf 1400995) (lf 131953475846196) (lf 1400995) (lf 1400995)) (node (lf 1062970472097415308) (lf 138004682309640) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2040053) (lf 954855485616750616))) (node (node (node (lf 13221568645) (lf 6641602571436743295004) (lf 13221568645) (lf 13221568645)) (node (lf 12685025453) (lf 126456320278586) (lf 12685025453) (lf 12685025453)) (node (lf 123709622509781) (lf 138004682752062) (lf 123709622509781) (lf 123709622509781)) (lf 3490077)) (node (node (lf 3422773267) (lf 7527046293573482151976) (lf 3422773267) (lf 3422773267)) (node (lf 1126003273486385306) (lf 136355548954736) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1153045214564909216) (lf 1071961174851436564) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3277151)) (node (node (lf 88521223397525) (lf 126455380754476) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217821735768159698950) (lf 1080981565830152278) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7315693645) (lf 963864884028997643)) (node (node (lf 12148121733) (lf 963869282344288308) (lf 12148121733) (lf 12148121733)) (node (lf 62128917192781) (lf 1130491477332590612) (lf 62128917192781) (lf 62128917192781)) (lf 140754200461528) (lf 963869282075574296))) (node (node (node (lf 9731907717) (lf 8264961085922410414108) (lf 9731907717) (lf 9731907717)) (node (lf 11216124826914795126800) (lf 9150593969139103825978) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12765570287405265141786) (lf 138003205652568) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326257)) (node (node (lf 117108525670547) (lf 123156577386536) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 1008918473831350348) (lf 1564735) (lf 1564735)) (node (lf 13134604257418583777378) (lf 792724800862027814) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3424615)) (node (node (lf 4228112411) (lf 9150539918246993887276) (lf 4228112411) (lf 4228112411)) (node (lf 13289160840) (lf 9150612004428334268512) (lf 13289160840) (lf 13289160840)) (lf 62129454063665) (lf 737291)) (node (node (lf 88859811120685952352403462) (lf 1026919678201331764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1744981) (lf 137999044902938) (lf 1744981) (lf 1744981)) (lf 2105565) (lf 102260621656088))) (node (node (node (lf 112711552835717) (lf 131951865233436) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094074901) (lf 125358553464916) (lf 4094074901) (lf 4094074901)) (node (lf 14832803997) (lf 6124985642184786214924) (lf 14832803997) (lf 14832803997)) (lf 3178821)) (node (node (lf 14362591378) (lf 9150548923247225389096) (lf 14362591378) (lf 14362591378)) (node (lf 14161584323) (lf 9150548947436481200212) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 7969885257028256448574) (lf 131407143297191) (lf 131407143297191)) (lf 3391859)) (node (node (lf 53328528777233) (lf 9150620983040286703660) (lf 53328528777233) (lf 53328528777233)) (node (lf 1679437) (lf 138001997799494) (lf 1679437) (lf 1679437)) (lf 974899) (lf 125351439925259)) (node (node (lf 7046832169) (lf 12214550582) (lf 7046832169) (lf 7046832169)) (node (lf 9002984002601856041108) (lf 1130507971215212582) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17249018081) (lf 1026937269984591896)))) (node (node (node (node (lf 1335443) (lf 125351439925272) (lf 1335443) (lf 1335443)) (node (lf 12483649698) (lf 1008906379203444790) (lf 12483649698) (lf 12483649698)) (node (lf 999917878962176198) (lf 1130525564072607792) (lf 999917878962176198) (lf 999917878962176198)) (lf 3162383)) (node (node (lf 3288604689) (lf 1080949679992815644) (lf 3288604689) (lf 3288604689)) (node (lf 1531963) (lf 15033253984) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 1071961174314565644) (lf 53332690018385) (lf 53332690018385)) (lf 3539285)) (node (node (lf 102265185861787) (lf 819749697295401004) (lf 102265185861787) (lf 102265185861787)) (node (lf 15369674949) (lf 1035945568885227606) (lf 15369674949) (lf 15369674949)) (lf 1630362445917470762) (lf 3383707)) (node (node (lf 11611218083) (lf 8412634130898297126964) (lf 11611218083) (lf 11611218083)) (node (lf 6376005711) (lf 1130488178260787212) (lf 6376005711) (lf 6376005711)) (lf 991351) (lf 1116985074618007576))) (node (node (node (lf 1220741) (lf 9150359765465805717532) (lf 1220741) (lf 1220741)) (node (lf 8707709976289488486540) (lf 918836584605384762) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 136904298930391) (lf 1130514570432561222) (lf 136904298930391) (lf 136904298930391)) (lf 3162407)) (node (node (lf 14161191059) (lf 810740297943646248) (lf 14161191059) (lf 14161191059)) (node (lf 4094124077) (lf 8486457149184428113996) (lf 4094124077) (lf 4094124077)) (node (lf 7181475939) (lf 7969903248337021779988) (lf 7181475939) (lf 7181475939)) (lf 3408225)) (node (node (lf 88521223348365) (lf 7822338316140471222316) (lf 88521223348365) (lf 88521223348365)) (node (lf 14430101703) (lf 123152416637018) (lf 14430101703) (lf 14430101703)) (lf 16175177933) (lf 94565113888779)) (node (node (lf 810742502202294404) (lf 9150548929844295155764) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 12396716473473078771728) (lf 1130525562193559572) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 140754200461528) (lf 1035926877187244056))) (node (node (node (lf 106507) (lf 837755298638151708) (lf 106507) (lf 106507)) (node (lf 132503030833297) (lf 116561923440716) (lf 132503030833297) (lf 132503030833297)) (node (lf 6241869901) (lf 5460866824533992112136) (lf 6241869901) (lf 6241869901)) (lf 3211577)) (node (node (lf 117110136348821) (lf 131952670539816) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911309471) (lf 1026932872340865100) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906676933) (lf 855777394668585002) (lf 15906676933) (lf 15906676933)) (lf 3391851)) (node (node (lf 1319071) (lf 9150548925446248644652) (lf 1319071) (lf 1319071)) (node (lf 1663051) (lf 1117015860944126048) (lf 1663051) (lf 1663051)) (lf 132507192107185) (lf 868363)) (node (node (lf 127005875298467) (lf 9150620987438333214772) (lf 127005875298467) (lf 127005875298467)) (node (lf 102762974726248130400632900) (lf 1130500274231050272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007229) (lf 14362001432))) (node (node (node (lf 918828891648401540) (lf 8265060165114212745244) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1499191) (lf 136353669906516) (lf 1499191) (lf 1499191)) (node (lf 6510338139) (lf 7231790286609372577804) (lf 6510338139) (lf 6510338139)) (lf 3293511)) (node (node (lf 2214797333) (lf 8486529186987256873000) (lf 2214797333) (lf 2214797333)) (node (lf 15235342531) (lf 116555346821204) (lf 15235342531) (lf 15235342531)) (node (lf 130857387475110) (lf 130854635044926) (lf 130857387475110) (lf 130857387475110)) (lf 3375481)) (node (node (lf 123705863954589) (lf 100067638165556) (lf 123705863954589) (lf 123705863954589)) (node (lf 42336231399437) (lf 1130488177992351752) (lf 42336231399437) (lf 42336231399437)) (lf 13651122103079349665842) (lf 136347495776267)) (node (node (lf 11342766217) (lf 12214681654) (lf 11342766217) (lf 11342766217)) (node (lf 52232775721043) (lf 1130525563401519142) (lf 52232775721043) (lf 52232775721043)) (lf 3187075) (lf 1117009263874179096))))) (node (node (node (node (node (lf 286725) (lf 117654858416152) (lf 286725) (lf 286725)) (node (lf 58827026571307) (lf 8265060179407863906358) (lf 58827026571307) (lf 58827026571307)) (node (lf 12618104422856315822162) (lf 1130511270018580522) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3449251)) (node (node (lf 1302673) (lf 954848888949997596) (lf 1302673) (lf 1302673)) (node (lf 3691421721) (lf 14362165334) (lf 3691421721) (lf 3691421721)) (node (lf 105784551419033653416149022) (lf 8191020978444014092300) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3457357)) (node (node (lf 5972959257) (lf 1116985074618548264) (lf 5972959257) (lf 5972959257)) (node (lf 55531042086981) (lf 8855446078252865290324) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 130855037894724) (lf 66528037642343) (lf 66528037642343)) (lf 3506553)) (node (node (lf 1008894837821505680) (lf 116560312827956) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 112713566560397) (lf 1130507969201946632) (lf 112713566560397) (lf 112713566560397)) (lf 2056403) (lf 1026906483658555416))) (node (node (node (lf 872488965) (lf 136347495776280) (lf 872488965) (lf 872488965)) (node (lf 11068532865974057410602) (lf 9150666024534118629430) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 66526963769431) (lf 1130514569895690302) (lf 66526963769431) (lf 66526963769431)) (lf 3326223)) (node (node (lf 11879456909) (lf 9150593952646429409308) (lf 11879456909) (lf 11879456909)) (node (lf 32439015923739) (lf 131956697071716) (lf 32439015923739) (lf 32439015923739)) (node (lf 12986944728738600452128) (lf 6272613642368306118676) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3391835)) (node (node (lf 15944730714125) (lf 9150422824656682041388) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 1008923971389489238) (lf 125907840311429) (lf 125907840311429)) (lf 7584194667) (lf 94560952975371)) (node (node (lf 15369412771) (lf 954862083089530932) (lf 15369412771) (lf 15369412771)) (node (lf 14966972619) (lf 1130507969470382092) (lf 14966972619) (lf 14966972619)) (lf 974935) (lf 94564040146968))) (node (node (node (lf 581639) (lf 8412526031313100505116) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 963872580879171642) (lf 4228243499) (lf 4228243499)) (node (lf 1117015867454570708) (lf 138002265931850) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3260715)) (node (node (lf 46732801122323) (lf 102265856147496) (lf 46732801122323) (lf 46732801122323)) (node (lf 11658617006051033448476) (lf 8265105227498765598796) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15369789635) (lf 7453250305681208459296) (lf 15369789635) (lf 15369789635)) (lf 3375461)) (node (node (lf 8117414157133615939724) (lf 8855355984270085161004) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035945575865442498) (lf 126450951569498) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 132507192058063) (lf 12214255623)) (node (node (lf 1026919682631073924) (lf 1080962874132348980) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 6107586579) (lf 1130500273828397082) (lf 6107586579) (lf 6107586579)) (lf 1711431637323710524) (lf 963870381587218456))) (node (node (node (lf 42334217707533) (lf 116558702215196) (lf 42334217707533) (lf 42334217707533)) (node (lf 131953274978448) (lf 126457528238156) (lf 131953274978448) (lf 131953274978448)) (node (lf 6241820749) (lf 7010510420318724866056) (lf 6241820749) (lf 6241820749)) (lf 3522875)) (node (node (lf 954862087049461892) (lf 9150503887250951602216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1597507) (lf 9150621000632472748108) (lf 1597507) (lf 1597507)) (node (lf 56631493189671) (lf 7969849220534656024624) (lf 56631493189671) (lf 56631493189671)) (lf 3285391)) (node (node (lf 14966579355) (lf 1008900881645305900) (lf 14966579355) (lf 14966579355)) (node (lf 99740291233317385788735498) (lf 1117018059967381604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1153054011731837104) (lf 1080976068271767563)) (node (node (lf 3288670247) (lf 7527109351664846848054) (lf 3288670247) (lf 3288670247)) (node (lf 119311307530437) (lf 137999447359520) (lf 119311307530437) (lf 119311307530437)) (lf 7986733119) (lf 868376)))) (node (node (node (node (lf 286739) (lf 7114276888) (lf 286739) (lf 286739)) (node (lf 90068884532267570048622602) (lf 8412670160794827784246) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 122610110881991) (lf 1130522265135022122) (lf 122610110881991) (lf 122610110881991)) (lf 3178761)) (node (node (lf 1187857) (lf 954848890023739420) (lf 1187857) (lf 1187857)) (node (lf 8120623129) (lf 15301640282) (lf 8120623129) (lf 8120623129)) (node (lf 123160269340830) (lf 7969687071156861091852) (lf 123160269340830) (lf 123160269340830)) (lf 3293521)) (node (node (lf 85231410240267290920763402) (lf 7822230229749414133804) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15369543875) (lf 9150611997831264501844) (lf 15369543875) (lf 15369543875)) (node (lf 62129454227497) (lf 999917871512141912) (lf 62129454227497) (lf 62129454227497)) (lf 3391869)) (node (node (lf 2886000675) (lf 125356405981236) (lf 2886000675) (lf 2886000675)) (node (lf 1062962225558880396) (lf 1130522262853320712) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 958565) (lf 1116978477548142616))) (node (node (node (lf 9463472261) (lf 756690505345335324) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 12482986042) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287332377) (lf 1130525565012131902) (lf 53332287332377) (lf 53332287332377)) (lf 3277083)) (node (node (lf 792721505079361672) (lf 1116978477548781596) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1126004373065261226) (lf 136354877866086) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1013431976714764448) (lf 1071944682176774164) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3539291)) (node (node (lf 85837127663781805736280084) (lf 11543461932) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736546106338197510) (lf 9150611998930776129622) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7584194661) (lf 11543085067)) (node (node (lf 12148088965) (lf 954862084163272756) (lf 12148088965) (lf 12148088965)) (node (lf 16040845519) (lf 1130525561656688652) (lf 16040845519) (lf 16040845519)) (lf 8121147497) (lf 837768490630152216))) (node (node (node (lf 9739988966106397196292) (lf 100066027552796) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 62125695672361) (lf 102261695660090) (lf 62125695672361) (lf 62125695672361)) (node (lf 12765570287955625000986) (lf 138003608223824) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3522861)) (node (node (lf 46732801187861) (lf 116559507521576) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 112157300310092) (lf 12685058221) (lf 12685058221)) (node (lf 1035953273856082082) (lf 855771895499833376) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3506533)) (node (node (lf 2214846491) (lf 8486457131592242069548) (lf 2214846491) (lf 2214846491)) (node (lf 14564237449) (lf 8486529217773582450784) (lf 14564237449) (lf 14564237449)) (lf 131957436235982) (lf 13690830859)) (node (node (lf 88859811084653856798556166) (lf 1008905279691817012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430134467) (lf 1130514567479771162) (lf 14430134467) (lf 14430134467)) (lf 2056381) (lf 1116992771199516696))) (node (node (node (lf 112710479126669) (lf 125354795368476) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 117661971955796) (lf 1482805) (lf 1482805)) (node (lf 15101305037) (lf 1071961174046130184) (lf 15101305037) (lf 15101305037)) (lf 3309887)) (node (node (lf 14429905043) (lf 9150539916047970631720) (lf 14429905043) (lf 14429905043)) (node (lf 5570650179) (lf 8265105231896812109908) (lf 5570650179) (lf 5570650179)) (node (lf 131407143526599) (lf 130853695717424) (lf 131407143526599) (lf 131407143526599)) (lf 3457393)) (node (node (lf 1318945) (lf 8855464070661142249516) (lf 1318945) (lf 1318945)) (node (lf 13826097355) (lf 1117024657037197418) (lf 13826097355) (lf 13826097355)) (lf 958547) (lf 131948912263179)) (node (node (lf 7046766631) (lf 112162400469046) (lf 7046766631) (lf 7046766631)) (node (lf 119311307415701) (lf 138004682506272) (lf 119311307415701) (lf 119311307415701)) (lf 25636356158) (lf 963886874261880856)))) (node (node (node (node (lf 1204357) (lf 123152416636952) (lf 1204357) (lf 1204357)) (node (lf 11544125602) (lf 9150548930943806783542) (lf 11544125602) (lf 11544125602)) (node (lf 14967038163) (lf 1130507971886301232) (lf 14967038163) (lf 14967038163)) (lf 3178765)) (node (node (lf 2214731785) (lf 1008892084881145884) (lf 2214731785) (lf 2214731785)) (node (lf 8120508441) (lf 16643981402) (lf 8120508441) (lf 8120508441)) (node (lf 1843297) (lf 1071950179198124044) (lf 1843297) (lf 1843297)) (lf 3424597)) (node (node (lf 102815008792731) (lf 810742498040643628) (lf 102815008792731) (lf 102815008792731)) (node (lf 14295867589) (lf 1117009263874359380) (lf 14295867589) (lf 14295867589)) (lf 59930564976683) (lf 3506557)) (node (node (lf 1859747) (lf 136351522422836) (lf 1859747) (lf 1859747)) (node (lf 1695823) (lf 666609718516678668) (lf 1695823) (lf 1695823)) (lf 2007269) (lf 963862685005709336))) (node (node (node (lf 10000375941) (lf 94568469331996) (lf 10000375941) (lf 10000375941)) (node (lf 11879686285) (lf 12483117114) (lf 11879686285) (lf 11879686285)) (node (lf 14564384981) (lf 1130512371275055172) (lf 14564384981) (lf 14564384981)) (lf 3522845)) (node (node (lf 5570256915) (lf 8855211866882985787432) (lf 5570256915) (lf 5570256915)) (node (lf 1126004372998013082) (lf 954875277229064268) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1153045214430691488) (lf 7969876226739257507860) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3293535)) (node (node (lf 88521223397517) (lf 11543593004) (lf 88521223397517) (lf 88521223397517)) (node (lf 13893165251) (lf 1117010363385987158) (lf 13893165251) (lf 13893165251)) (lf 7315693613) (lf 94564040146955)) (node (node (lf 15369412781) (lf 8265105214304626065460) (lf 15369412781) (lf 15369412781)) (node (lf 12396644407632502292496) (lf 1130496974890811412) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17181909236) (lf 98962086723608))) (node (node (node (lf 11342520453) (lf 102265050841116) (lf 11342520453) (lf 11342520453)) (node (lf 11216124826914795094032) (lf 9150611983537613340730) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810525) (lf 138003608305758) (lf 1810525) (lf 1810525)) (lf 3424565)) (node (node (lf 117110136283283) (lf 125355600674856) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228341815) (lf 8855446073854818779212) (lf 4228341815) (lf 4228341815)) (node (lf 13134604257418382426180) (lf 7969849215037097885734) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3457383)) (node (node (lf 6375596059) (lf 963864884297777196) (lf 6375596059) (lf 6375596059)) (node (lf 118760544960648) (lf 1035951066711900256) (lf 118760544960648) (lf 118760544960648)) (lf 1657386792527921232) (lf 15033171975)) (node (node (lf 100616656707747) (lf 8855464075059188760628) (lf 100616656707747) (lf 100616656707747)) (node (lf 48933972369477) (lf 138004682457114) (lf 48933972369477) (lf 48933972369477)) (lf 2105533) (lf 1116994970222805016))) (node (node (node (lf 112711552966797) (lf 136349911810076) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363716799950764785684) (lf 126458065109076) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14832738461) (lf 6272559594774731063308) (lf 14832738461) (lf 14832738461)) (lf 3162439)) (node (node (lf 14362787986) (lf 1080956277062582312) (lf 14362787986) (lf 14362787986)) (node (lf 15235326147) (lf 1008922871206723668) (lf 15235326147) (lf 15235326147)) (node (lf 130857387704518) (lf 1071965575716585534) (lf 130857387704518) (lf 130857387704518)) (lf 3424627)) (node (node (lf 53328528744465) (lf 1080958476085968940) (lf 53328528744465) (lf 53328528744465)) (node (lf 44535388921925) (lf 16845283408) (lf 44535388921925) (lf 44535388921925)) (lf 811091) (lf 1080989262411497483)) (node (node (lf 57727649128457) (lf 123157516910646) (lf 57727649128457) (lf 57727649128457)) (node (lf 9003002017000365523092) (lf 1130512369261789222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17248952545) (lf 1035944469373550616)))) (node (node (node (node (lf 1597587) (lf 1080989262411497496) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1026920777712959542) (lf 1417261) (lf 1417261)) (node (lf 1777753) (lf 138000521297968) (lf 1777753) (lf 1777753)) (lf 3211535)) (node (node (lf 5436088337) (lf 1116978477548650524) (lf 5436088337) (lf 5436088337)) (node (lf 34638710399019) (lf 131956428636256) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332689952801) (lf 8191327223218675843084) (lf 53332689952801) (lf 53332689952801)) (lf 3359063)) (node (node (lf 102265185853586) (lf 8855256905078282829868) (lf 102265185853586) (lf 102265185853586)) (node (lf 14295801989) (lf 117654858448982) (lf 14295801989) (lf 14295801989)) (lf 1630362445917274154) (lf 3408255)) (node (node (lf 12148088995) (lf 8486421107193269551156) (lf 12148088995) (lf 12148088995)) (node (lf 5302214727) (lf 720652914045222924) (lf 5302214727) (lf 5302214727)) (lf 8121147495) (lf 810742494416699416))) (node (node (node (lf 13221666949) (lf 98966515908636) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 954865381624414266) (lf 3288719403) (lf 3288719403)) (node (lf 16711885015) (lf 138001997496390) (lf 16711885015) (lf 16711885015)) (lf 3227943)) (node (node (lf 1269907) (lf 6863008542915004121128) (lf 1269907) (lf 1269907)) (node (lf 4094124061) (lf 954875278302806092) (lf 4094124061) (lf 4094124061)) (node (lf 7181492323) (lf 972858889278717972) (lf 7181492323) (lf 7181492323)) (lf 3440993)) (node (node (lf 103914654638221) (lf 918828888023990316) (lf 103914654638221) (lf 103914654638221)) (node (lf 15503843527) (lf 1117015860944044122) (lf 15503843527) (lf 15503843527)) (lf 16175177901) (lf 1080958476085461003)) (node (node (lf 1026919682631073954) (lf 1008905279020679220) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1728595) (lf 138004682407956) (lf 1728595) (lf 1728595)) (lf 2056379) (lf 98963160465432))) (node (node (node (lf 221195) (lf 8264979100320919928860) (lf 221195) (lf 221195)) (node (lf 132503030800529) (lf 117661435084876) (lf 132503030800529) (lf 132503030800529)) (node (lf 6241869853) (lf 7010429355525432049672) (lf 6241869853) (lf 6241869853)) (lf 3277113)) (node (node (lf 117110136283269) (lf 136350717116456) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819316918) (lf 8855464088253328293964) (lf 12819316918) (lf 12819316918)) (node (lf 1099008066820260036) (lf 1071961176327831594) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3441003)) (node (node (lf 12819112095) (lf 1026915279752085548) (lf 12819112095) (lf 12819112095)) (node (lf 58829979623499) (lf 9150666047623862812768) (lf 58829979623499) (lf 58829979623499)) (lf 141303419363505) (lf 16107044871)) (node (node (lf 100066833784994) (lf 1080962874132480052) (lf 100066833784994) (lf 100066833784994)) (node (lf 102762974726248130400632852) (lf 855771897982861344) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1941725) (lf 737304))) (node (node (node (lf 918828892453732493) (lf 8412634117704157593628) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228309031) (lf 14362034262) (lf 4228309031) (lf 4228309031)) (node (lf 6510338135) (lf 7305577262904345001996) (lf 6510338135) (lf 6510338135)) (lf 3342663)) (node (node (lf 1677893641) (lf 8855464068462118993960) (lf 1677893641) (lf 1677893641)) (node (lf 14161633475) (lf 1117009263874228308) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 972881980096708670) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408249)) (node (node (lf 123705863938193) (lf 102266661453876) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388872717) (lf 1130491476527284232) (lf 44535388872717) (lf 44535388872717)) (lf 2056437) (lf 756690501989793816)) (node (node (lf 97318121824393) (lf 131953610063926) (lf 97318121824393) (lf 97318121824393)) (node (lf 52232775721031) (lf 138004682555430) (lf 52232775721031) (lf 52232775721031)) (lf 3252619) (lf 117653784674328))))) (node (node (node (node (node (lf 548869) (lf 1080981565829988376) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 7896161326730020814902) (lf 58827831877675) (lf 58827831877675)) (node (lf 122610110882003) (lf 1130512369530224682) (lf 122610110882003) (lf 122610110882003)) (lf 3482023)) (node (node (lf 1695889) (lf 8265096193911231774748) (lf 1695889) (lf 1695889)) (node (lf 8120623157) (lf 131955757547606) (lf 8120623157) (lf 8120623157)) (node (lf 123710025162959) (lf 666609717644263436) (lf 123710025162959) (lf 123710025162959)) (lf 3490125)) (node (node (lf 5972893705) (lf 9150666016837537234984) (lf 5972893705) (lf 5972893705)) (node (lf 11953940561512599404548) (lf 9150593983432754987092) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129454243881) (lf 8191327257303536304202) (lf 62129454243881) (lf 62129454243881)) (lf 3187075)) (node (node (lf 123156108132496) (lf 117659824472116) (lf 123156108132496) (lf 123156108132496)) (node (lf 130305886871693) (lf 1130512367248523272) (lf 130305886871693) (lf 130305886871693)) (lf 1859795) (lf 1035913683047514136))) (node (node (node (lf 1409359877) (lf 92369446043676) (lf 1409359877) (lf 1409359877)) (node (lf 11068532865973856059404) (lf 112162668904506) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53332287348761) (lf 138001460625470) (lf 53332287348761) (lf 53332287348761)) (lf 3162395)) (node (node (lf 10805715081) (lf 1026906484061798428) (lf 10805715081) (lf 10805715081)) (node (lf 11584834534455804051498) (lf 136354743648356) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12986944727638820388896) (lf 7010483405318030360596) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3440987)) (node (node (lf 33537051025429) (lf 112161729380396) (lf 33537051025429) (lf 33537051025429)) (node (lf 8412670172895966150788) (lf 8855446079352376918102) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315742821) (lf 196615)) (node (node (lf 12148121769) (lf 8265096207105371308084) (lf 12148121769) (lf 12148121769)) (node (lf 16040714443) (lf 1130512367516958732) (lf 16040714443) (lf 16040714443)) (lf 974903) (lf 1008900880973791256))) (node (node (node (lf 1122313) (lf 8486313007608072929308) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 9150548933142830039098) (lf 4228243495) (lf 4228243495)) (node (lf 52232909905995) (lf 1130525565817438282) (lf 52232909905995) (lf 52232909905995)) (lf 3375405)) (node (node (lf 29139004497941) (lf 837761895707918376) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107381) (lf 1008918473160212556) (lf 12685107381) (lf 12685107381)) (node (lf 15369789603) (lf 765699904562872352) (lf 15369789603) (lf 15369789603)) (lf 3391845)) (node (node (lf 8117414155484147122316) (lf 9150503889449974857772) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14564253893) (lf 1117019159478976602) (lf 14564253893) (lf 14564253893)) (lf 131957436235982) (lf 12214255627)) (node (node (lf 1368103) (lf 1116991671688183860) (lf 1368103) (lf 1368103)) (node (lf 14430150867) (lf 1130507970409906202) (lf 14430150867) (lf 14430150867)) (lf 2105595) (lf 1008906378532012056))) (node (node (node (lf 42334217805837) (lf 117658213859356) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 13691076684) (lf 3691421747) (lf 3691421747)) (node (lf 6241820701) (lf 747672311913824264) (lf 6241820701) (lf 6241820701)) (lf 3195197)) (node (node (lf 7822230220957683957892) (lf 7896161319033439420456) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4765294659) (lf 1080976068272013388) (lf 4765294659) (lf 4765294659)) (node (lf 65427854647335) (lf 1071964475265417264) (lf 65427854647335) (lf 65427854647335)) (lf 3375473)) (node (node (lf 1564831) (lf 8855446056262632734764) (lf 1564831) (lf 1564831)) (node (lf 113813212455107) (lf 9150666049822886068324) (lf 113813212455107) (lf 113813212455107)) (lf 140753663541424) (lf 116555346771979)) (node (node (lf 26940786663433) (lf 837769592289312822) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311307530389) (lf 999887086058979360) (lf 119311307530389) (lf 119311307530389)) (lf 25636552798) (lf 16107044888)))) (node (node (node (node (lf 548883) (lf 136347495645208) (lf 548883) (lf 548883)) (node (lf 90068884532267569981440010) (lf 954863183674900534) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14967054551) (lf 1130525563669954602) (lf 14967054551) (lf 14967054551)) (lf 3227913)) (node (node (lf 1140957193) (lf 8855392004271011168284) (lf 1140957193) (lf 1140957193)) (node (lf 3557105689) (lf 15435874394) (lf 3557105689) (lf 3557105689)) (node (lf 123160269275294) (lf 7010483400919983849484) (lf 123160269275294) (lf 123160269275294)) (lf 3342673)) (node (node (lf 85232590831888008332066826) (lf 7896017206044386557996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747289283) (lf 1035944469642133588) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500738601) (lf 130856380072024) (lf 66527500738601) (lf 66527500738601)) (lf 3416479)) (node (node (lf 3422904355) (lf 126455917625396) (lf 3422904355) (lf 3422904355)) (node (lf 1062970472097464460) (lf 1130525561388253192) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 958549) (lf 819747494782369816))) (node (node (node (lf 10000343173) (lf 8264898035527627112476) (lf 10000343173) (lf 10000343173)) (node (lf 11611234445) (lf 123157785346106) (lf 11611234445) (lf 11611234445)) (node (lf 66526426865689) (lf 138001460822078) (lf 66526426865689) (lf 66526426865689)) (lf 3326235)) (node (node (lf 1204243) (lf 6715389554328785485864) (lf 1204243) (lf 1204243)) (node (lf 1126004373065261210) (lf 16107044970) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9445746397716005191840) (lf 7969786154746709934100) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211615)) (node (node (lf 85837127663780156267462668) (lf 123156845821996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736550504384708614) (lf 1035945569153761366) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7584194637) (lf 918828887084204043)) (node (node (lf 15369412777) (lf 8855392017465150701620) (lf 15369412777) (lf 15369412777)) (node (lf 1071978770998051014) (lf 138004682342412) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8121032793) (lf 12080021528))) (node (node (node (lf 9740061023700435124228) (lf 7527091322972686172188) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11215841098488869093392) (lf 1080966172667232314) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12765570287955624935450) (lf 16845176912) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3178801)) (node (node (lf 46732801122309) (lf 117659019165736) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685058205) (lf 1117004865827717196) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 1071961175656742944) (lf 1876069) (lf 1876069)) (lf 3359079)) (node (node (lf 4228128799) (lf 954857686116761644) (lf 4228128799) (lf 4228128799)) (node (lf 14497136836) (lf 1026943867457142880) (lf 14497136836) (lf 14497136836)) (lf 16040902862) (lf 14227767307)) (node (node (lf 88859811120682653817520134) (lf 8855446060660679245876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430134419) (lf 137999044706330) (lf 14430134419) (lf 14430134419)) (lf 2105589) (lf 12482723864))) (node (node (node (lf 112711552868493) (lf 126454307012636) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094074931) (lf 14227816532) (lf 4094074931) (lf 4094074931)) (node (lf 15101304989) (lf 5682263784414951669772) (lf 15101304989) (lf 15101304989)) (lf 3350935)) (node (node (lf 14429905055) (lf 8265105207707556298792) (lf 14429905055) (lf 14429905055)) (node (lf 13356277955) (lf 963886875604074580) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 7969876249829001691198) (lf 131407143526567) (lf 131407143526567)) (lf 3482023)) (node (node (lf 53328528793625) (lf 9150611975841031946284) (lf 53328528793625) (lf 53328528793625)) (node (lf 13691871426) (lf 137999447662624) (lf 13691871426) (lf 13691871426)) (lf 974947) (lf 1026943867054456843)) (node (node (lf 57727112241161) (lf 116560447045686) (lf 57727112241161) (lf 57727112241161)) (node (lf 9003002018649834406084) (lf 1130496976098770982) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 210014640521278) (lf 116554273030168)))) (node (node (node (node (lf 1335429) (lf 1080987063388209176) (lf 1335429) (lf 1335429)) (node (lf 12483657899) (lf 1008906378532306998) (lf 12483657899) (lf 12483657899)) (node (lf 14430134471) (lf 1130512369932877872) (lf 14430134471) (lf 14430134471)) (lf 3195149)) (node (node (lf 3288473609) (lf 1026906483659063324) (lf 3288473609) (lf 3288473609)) (node (lf 1405189058061565992) (lf 125359358771296) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 53332690051161) (lf 1071953477733056524) (lf 53332690051161) (lf 53332690051161)) (lf 3473749)) (node (node (lf 102814874558611) (lf 100067101294636) (lf 102814874558611) (lf 102814874558611)) (node (lf 15369609413) (lf 9150666041026793046100) (lf 15369609413) (lf 15369609413)) (lf 58830516477995) (lf 3539325)) (node (node (lf 11476983971) (lf 918833286070501428) (lf 11476983971) (lf 11476983971)) (node (lf 5436465227) (lf 1103463281961631756) (lf 5436465227) (lf 5436465227)) (lf 2007253) (lf 1008898681950502936))) (node (node (node (lf 1155205) (lf 7822194192156302082076) (lf 1155205) (lf 1155205)) (node (lf 12684992653) (lf 131953878499386) (lf 12684992653) (lf 12684992653)) (node (lf 136903762043093) (lf 1130525565414785092) (lf 136903762043093) (lf 136903762043093)) (lf 3178785)) (node (node (lf 1220755) (lf 9150359772062875484200) (lf 1220755) (lf 1220755)) (node (lf 1548349) (lf 8265096220299510841420) (lf 1548349) (lf 1548349)) (node (lf 1859683) (lf 7969885233938512265236) (lf 1859683) (lf 1859683)) (lf 3318163)) (node (node (lf 86322065875085) (lf 131952938975276) (lf 86322065875085) (lf 86322065875085)) (node (lf 14430036163) (lf 1026943867054456922) (lf 14430036163) (lf 14430036163)) (lf 7315497005) (lf 1008900880973791243)) (node (node (lf 15369347205) (lf 8412679166894570913844) (lf 15369347205) (lf 15369347205)) (node (lf 12396716465226540220432) (lf 1130507970007253012) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 140754200461528) (lf 1008905279020367896))) (node (node (node (lf 11342585993) (lf 7527109337371195686940) (lf 11342585993) (lf 11342585993)) (node (lf 97318390276241) (lf 9150620990736868098106) (lf 97318390276241) (lf 97318390276241)) (node (lf 6510321755) (lf 138004683014238) (lf 6510321755) (lf 6510321755)) (lf 3473717)) (node (node (lf 99516339626117) (lf 126455112319016) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228341807) (lf 9150593979034708475980) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418583777348) (lf 855775195645329446) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3178857)) (node (node (lf 6375858207) (lf 8265105209906579554348) (lf 6375858207) (lf 6375858207)) (node (lf 14497136776) (lf 9150621011627589025888) (lf 14497136776) (lf 14497136776)) (lf 1657386792527921200) (lf 15033171979)) (node (node (lf 127004935774371) (lf 9150611980239078457396) (lf 127004935774371) (lf 127004935774371)) (node (lf 46734814781461) (lf 1130494776672829472) (lf 46734814781461) (lf 46734814781461)) (lf 2007277) (lf 13690830872))) (node (node (node (lf 774704907479523460) (lf 7822338307344378200092) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12685058197) (lf 14227947604) (lf 12685058197) (lf 12685058197)) (node (lf 1826911) (lf 6493920523659648335884) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 14362787998) (lf 1116985074618417192) (lf 14362787998) (lf 14362787998)) (node (lf 13624729795) (lf 1026937269984641108) (lf 13624729795) (lf 13624729795)) (node (lf 130857387704486) (lf 7969903271426765963326) (lf 130857387704486) (lf 130857387704486)) (lf 3473779)) (node (node (lf 10625473221738958618640) (lf 1116987273641803820) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 51132727140427) (lf 1130480481410842632) (lf 51132727140427) (lf 51132727140427)) (lf 811059) (lf 131948912394251)) (node (node (lf 7046766601) (lf 125356540198966) (lf 7046766601) (lf 7046766601)) (node (lf 9003002018649834291348) (lf 1130514568285077542) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 141303889133792) (lf 116555346771992)))) (node (node (node (node (lf 1597603) (lf 1117018059967332376) (lf 1597603) (lf 1597603)) (node (lf 33538393350187) (lf 9150611981338590085174) (lf 33538393350187) (lf 33538393350187)) (node (lf 53332287348821) (lf 138004682637360) (lf 53332287348821) (lf 53332287348821)) (lf 3244303)) (node (node (lf 5436219409) (lf 8412724189696705167388) (lf 5436219409) (lf 5436219409)) (node (lf 33539064422427) (lf 136354475212896) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287299617) (lf 7010456383720266088468) (lf 53332287299617) (lf 53332287299617)) (lf 3424599)) (node (node (lf 1286173) (lf 102266124582956) (lf 1286173) (lf 1286173)) (node (lf 15369543813) (lf 1117010363385856086) (lf 15369543813) (lf 15369543813)) (lf 13355929156955920744490) (lf 3441023)) (node (node (lf 15369314467) (lf 918833287144243252) (lf 15369314467) (lf 15369314467)) (node (lf 6375989323) (lf 1130491476795719692) (lf 6375989323) (lf 6375989323)) (lf 8121147479) (lf 11543085080))) (node (node (node (lf 1613957) (lf 7822230220953321111580) (lf 1613957) (lf 1613957)) (node (lf 3288719399) (lf 8265096210403906191418) (lf 3288719399) (lf 3288719399)) (node (lf 15101272277) (lf 1130525565549002822) (lf 15101272277) (lf 15101272277)) (lf 3309863)) (node (node (lf 1728659) (lf 100066832859176) (lf 1728659) (lf 1728659)) (node (lf 4094074925) (lf 8855392030659290234956) (lf 4094074925) (lf 4094074925)) (node (lf 7181459523) (lf 7010483408616565243930) (lf 7181459523) (lf 7181459523)) (lf 3490145)) (node (node (lf 6936696433977169445004) (lf 8265060173910305767468) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15503909063) (lf 125351439925338) (lf 15503909063) (lf 15503909063)) (lf 15906676941) (lf 1116987273641295883)) (node (node (lf 1026915284316078212) (lf 1026919677798596660) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 5839167571) (lf 1130491477735243802) (lf 5839167571) (lf 5839167571)) (lf 893021) (lf 1080962874132037656))) (node (node (node (lf 352267) (lf 837755299711893532) (lf 352267) (lf 352267)) (node (lf 97318323159184) (lf 13690945612) (lf 97318323159184) (lf 97318323159184)) (node (lf 6510321749) (lf 7969660047360073564168) (lf 6510321749) (lf 6510321749)) (lf 3359035)) (node (node (lf 810733704834072708) (lf 7822338313941447966760) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819316894) (lf 9150611993433217990732) (lf 12819316894) (lf 12819316894)) (node (lf 1892455) (lf 909820588586516522) (lf 1892455) (lf 1892455)) (lf 3457387)) (node (node (lf 14966595743) (lf 94565114265644) (lf 14966595743) (lf 14966595743)) (node (lf 58829979639883) (lf 8855473108646722584676) (lf 58829979639883) (lf 58829979639883)) (lf 140753663541484) (lf 16107044875)) (node (node (lf 126455112851618) (lf 1116991671688314932) (lf 126455112851618) (lf 126455112851618)) (node (lf 102762974726246480931749908) (lf 1130507970812559392) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1941693) (lf 15033171992))) (node (node (node (lf 918828892453707908) (lf 8486421093999130017820) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819292327) (lf 123159664394326) (lf 12819292327) (lf 12819292327)) (node (lf 6376087639) (lf 7453151215494289850380) (lf 6376087639) (lf 6376087639)) (lf 3162443)) (node (node (lf 5972893717) (lf 9150611973642008690728) (lf 5972893717) (lf 5972893717)) (node (lf 15235375299) (lf 8412724220483030745172) (lf 15235375299) (lf 15235375299)) (node (lf 62129454243941) (lf 1071975471321382974) (lf 62129454243941) (lf 62129454243941)) (lf 3424633)) (node (node (lf 88521290514576) (lf 7822257255745224917044) (lf 88521290514576) (lf 88521290514576)) (node (lf 100344827939109294114947084) (lf 1130494775062216712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2007267) (lf 774704900767711256)) (node (node (lf 11879653513) (lf 136351656640566) (lf 11879653513) (lf 11879653513)) (node (lf 52232641470535) (lf 1130500274902138922) (lf 52232641470535) (lf 52232641470535)) (lf 3260675) (lf 1008923970718318616))))))
set_option maxRecDepth 524288 in
private def p31726 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7bc6174da5810636940bc4e67843a097a732c39f0105398e1cf839b074238146124e619b42315a72ece5d17a938ee0c98e3a9cbf05a420780f29cbb0a8c6094e5b8cde19f272cc5bd045a085a6eecddd0105395e30e80829b7f0a8c0418dbf021934f604183bb1a7a186a72ac30d1a7538ce2c18e329ca7021412f4e518546082a727c457078611e42264e4d80be082a713c5451bf3171c2e4855e9b2b17342e585bd04be0214052811b1b2a02e40a44bb187360e7c1d08e0517c51986387866084f309e45e28e2703e62f4a13cc2791762389c0f18df9005e392e05480589bf337e45bd46198cde18626fccdf917a53926052823504bd37e60fb8e268f7b029411a8df884f3030c2e6857d0f7a09e472447bd9c4e0a3c3f247898f121ef44d680c910911e263c480c7019622323c4c7f7019a1e22724ce270afa171c3de82950b6a277a723c5c50dfa1c3c3864e45810a377a721c2eb065512be21c84ae8c13182434c4e418e3a1a9638786a48dff1c0437f46238c46020a349c70f0d25389e71388d89c7f0dc46124e3d8b8e17247084e3b8b7a086a71cc21b180538de02185bd1b56072c6f68bc29c6b07641404e3389ee13e4718c3ab0a95389e7138e2f8b7a28d2716c5a508fa17aa713cdb71c4e38ae0e28bc69c5302e408e4e2785a6071416a8e270afa171c2e489fb0502076455485b517a62ac42828569155d389e0fc828113f5389613e8bc0838b05840e24e2387420e7c1cd8e05179938860518da28e331c6c38c8d869c3f07945e0448d891a2dea70ec5c70b920eb47084e1b82ce0b7a70cc5831c2f13e42a74e15875a123a703c3a1073e381a5d9c0a10c752e7e5cf8bb3173204845cd4bb38256048c5d84b9f97662efc0928b9e9c27171c2e48059010e38462b4854a84a715242a78551072a094a707cc091ac2301a706c6f90c79382e37c860e9c132e246b08b869c0f2fdc6b08bf48cbf1c6c32f4e059ac230f230bc7090c2d369e6d382509a5f15ec2e28d2f0de1380e6ff85ea9c03162c6c38dff8b8a34bc38c4dfd9a361b126fdcc3d1bee31326fcc03700ed37de1d48de49bbb186c38386148c7f00e403d463b805a01da301c5cd0b9600b401781468c0319f404186030c4917ee31d863f0bf61804306867b1bb937d630f80828bfb020c30d861f0bf617f430686791bbb37740274df381060cb430f8df18df219e26f7c043008a2fd26f6c18b043537ae0c681cc9bd30bac1964de78036086a6f2c4190925378e6b08c3e84a7094c0414de182ba0b7a6efc02f00b115862e485c70ac1094e31182530ca318043284ddd800e0cb26edc05d00be2f0a6d1c13b1b4518b6372862c9bb316f40cb821a9baf058c16f4dd5883603ca6e9c1351b7537462a98c509b9f1c1c31d4dcd8e1218a26e5c5bd1b93021416f4dc78326086a6e2c55318b1370e38386749b830e6402281550106186c30f85fb0bfa1a2433c83b508f20caa6dfc6290e1218726dec15d1b5936d66da862282ef05dc0418da59b4a18da6ddc5bd023536e605b80f09b6f059c6d64db5839636ce300863e9b631c7436dc70f0db536a631f80830c02188a0e2c5bd1b5106f60de8017038936be00a801b037d36b62de82de9b5706340e54da9817a0472127c24f1b4f020c3278da58e0e186a5dec11f0242048c5de8baf1b4700d403b4da187420e7c6cfcc431ac2312a6cec19103b9366e2e3857d0b691bb60c881de8c0f181c3764d1d8b3617a4305cd1d0b61181638c871f0c16181437386d30aae07942754d99925210844954d97814e01626cac5bd0239364e1d484929b2316f42a7808905bd363e2cb831508e20fba6c6c593088216ca304c6090e09362e2318171094536260368392825b042c0964d878b3617aa6c2c59904f135f60b582de894b17142528d7d0e19360e2c985f10b6536066aa80209aff164c1e3843701b60fc26bec70f0d751bd637a857a8c6318c434ac7010d2935ee2c985b48cc71aac36086629af31a44351c71b0d4535de351871b0df535d6055825e8807100c348869d8e361a72157c5bd055d195638086549ae7006c00e84cc9ae3066410a4d6f8b52109c2024d6d8b8a1c4430286c909a535ae238853f06420e226b4c1931ab9359e6ae8d65832608526b1c0a903fe01626b0c3a305ee0dc2571c0b701bd2b6656c8ae309fe142c5724ae395d614045714ad995be2b742828ad88b7717cc2dd4d5f8c761c1c32742b38b7a0b241594d5d8b7a0aca6adc085010e123a0c0c087011206026acc58d09ae355e2e286c90e021c426aac1950b11354e1d283709aa3029c0ad817e9a9f157c6a6c3ad0115352e05d83d09a9311b41c743b9872e0ee26a3c0b701c1062623683928307062404281829a8b24e41648a389a87110c2dd4d418b2616ea69fc6751a7b1c1c344448d971211245c7448b891a02242454d3b837206940104d3988ea0b442f14d3788ea178a69ac45b06ba14a4699c44b1a6317143518d2f8e361c2a696c52906ba1472695c6fd0d8f1c3c3634d298b8a192437787129a4f11b42f144818902179a692c45b06ba1142691c58101ae09e2690c4570899347e05d80c10285347637d8d1b8e361c6268cc0c102312c9e68c8b0508422c9a68cc42508562bc268bc2c3126d34561e483cb0041344e22b84790786112a688c8cf084a234a2d8c58b0b61) (ReplayFast.packedGroup 6 0x172410e8ba900ee01f401c8388975331141cd8ba900ce11ec1da4dc1889239e47558dc11c1d39f673e85fd0b7a3ad475dc2df18593ace2a882549cfb172473e83a706da172c1b882f11d660e4a73ece7d1d73112475bc5fd0b7a0b7c6124eb58b7a0a8c6e38c0e9b6b31141cd8db49d6717f42e3854b01163ac605285689b6b17f402085bd184a311404c82e304f609fc5fb8243031a07ac6da80829cfb16f41518e7d1b8e3a9a755c5bd1d3f086c00f83a706e139f61518dc1889217f42e585c90b7a39e41d3836d06e20dcc00f82e505e20e4c73e8dc10436302a6e0c05d0132370273ec5bd0482022c10d80a517fd39e62de8dc7181139ce73a8c509763376460545fd82b639f45d881c5011217f47398bcb1cee3a7a739c15b02d217f45d880891ce636dc74e4e739d562ec42fe8e731cf207146ec8ddb029601040418db70c3a1c2432186291bb6052c758811118260a8c6194eb1829602146098bed18662ef4151821d022600341054eab976217f473981c51bb2376c0a5808900823aac34781670cde3a74312c625010539e62fe8e7902be3ab40e28bb11bb2376c04485fd1cf2057474e814b0082057c73980830c361c1c344854b1cee154461f8c3d08920edc7528c3a9cf305a473c4e9d9d3a09146118e7718653a766ec8c03180e39dc74e4ea99d3a30ca73ccbb10bfa3aa4739c0891d5e368461f8e791ce53abe73b8c3f073630f2754cbb11bb217f475381671d5209140e28ddb02960104041861b0e0e1a247558ead98ae11246cf4eab8bfa2ec4044854b1cee154461f8be11cd630f2754cc23185a35842248c249d4f383c2248c0e9d473a8c1c74ea586e60db2750c03900ed37465ec8121176917f62fe8ea11ba13a8e17883709d432ec41948583032207e427a81de9d37010400b80231d353a7e0e28bd49d3b09146094e6d83c639b274dc04f03c6077a749c39918a117f61948089008e17f41ce8399188a38fe1b882f106a517f6044854b0aa2153c26f8bb1038a37646ed814b008238fc2fe8c11189e09140418e990c3e0edc37c83730cf20db419682eb189117f671f80890a9e137c0e28bb11bb201042fe8e93065a0b94175837102b62f8a749cddb029619e437c861f010609140ad8bd88bfb0104044814b176237640e28ddb0a9e137c71f8e990a9615442fe8e9b0776125474986790df2187c041824502d2303a749c04106620cb41fc82eb09163a4a74dc5fd02d231322fec0410112052c5d88dd9038a376c2a784df1c7e3a642a585511cd6302c12281f70bf93a66345868f0df219bc33c8625065a020c17282eb048a0dc46044e7b9bb62f0c5e782451a7b127469e4e3f9c7e059c6174e3f9c7e059c0ad8bde9c7f38fc23b816b1cf538fe044854f09be010471f810103ee014430687070cea0cb41758e929c7f02242a585510a9e137c02081670112309c24e83bb0d161be433c832d05ca0bac71f4dd19ba202242e385c91c22307a74ac2c31a5d0d8612282a3001e00440898361041d17f602085fc9d2702240208c471ac20dc461f82e5065939ce6b08c469ba339cc74980890a96374462c4e93976237640448e730a9636dc0e285bd146e39746194e8d98860e746254e7b82d230b2703c61b010537b6020805097af39fc1208c029763056c5d88bd7012a07145e0805d1d26052c020816917f6381c041861b0e0e1a240448e8d0a9615447358bf897633a4c0448e8d0a9e137c0ad8169038a01045d88bd117d2017404a8e7b1bda3a2e044854f0b0613e46268d61072e311a73dcbb102d207bc62a4ded8296020c30f86f90c7a16f46d48deb1bd92ec674980891d1a153c26f815b038a052c02085bd1d2a2ec45df80951c46398c10d801f03160dc46d480611799398e6ed8bc3031a36a25d8ce951d260224746854f09be056c0a5804100ba398c7458e7b176236a2745c5bd031606347454e6380ba3a547318e9301123a342a784df029601042c185bd012a13e41948d611d32062c006818d0436383c1cf84490106187430f87090df218a431e811305aa074274ccda907363a5e1cf8c449d2b398c746815b02d207140f78beb17a602242a785cb0b06171c2de84f90962313c6b08e3b093a312460884491cd30a8c5244e639d260224746854f09be056c0b38169029601047158bdf1c7230b402e80951cc639a46d44e9381123a342a5815b02ce05a40e285cd0b96171c2de8e95048e08fc1218e2b17be30b46018c15042e396412c8c2f028a2e942588c2703de3a4a74ac16717e6091471d8bee9d27048c24e882e9d1b059c7468e8f97fa091c6194e8d9d1a056c0b381690b7a2ff45f68c3318ae3a3c748cdc718253a3e0e28bd500ba052c0208da10106187438486430c52022404282a3031a082c10e8bbd021a04440078449189635841b68c4306e637046284de39bc6311a746c15b1cf936a66d481cc9abf02242a7854b09be15440e88d5f04a93a2e10d8bd88de71c3c379857a9d130634151821d04153a1e2248e858b7a27cc16a8a2c9c7316f40c5818d1c713a0e1fc849509153a0671d8c129c9339245e24e7f848a08f460a4e7d812a39ee04c8be49cf302241ce8c3f18ae39de279854e809b0104014804c9ceb153c2798c3c9ce7171c738c5c90ad139be26f832c9cdb137c0ef4e6b893a0eea6f6cded181d19ae372866a9cd3)) (q (ReplayFast.packedGroup 6 0x2fb4740849d1cd10b9619582e505d60dc462546198c3230b45f981551d7e0e6403e805d00820e9c61282eb1c5e37a475dc4e3185d38be33b86790e121be4340861f06c6020c1bc8243174a39646014619873201742fe804102a6186474780831c5e0fe433e4e2f8c3e1be433c861d0e1218a40a9839900fa0174020800f8656003c08982a31d01186630c83f90bfa19f614080f68c330e9c0a9839900ba01042de8e11010609141238e7917de0bac72c821706562e8410e867d06f2186475d4e118082187430f87090df218a433c820d065537466e8828101f137460a9805d0b7a006c05780b70436044c08782a31ba108360a9807d00ba003c1758113054639e203ec20d1d823b0c717820d00fa3afc2fe85bd1cee3b3c611407d841a3afc717807d0b8e172476a8e109db317f46d64ed58bfa3b12761c20d1daa3b0a76bc2e505d60dc46224ed580fa17f4717848f092a124c1fc820d1d7e01047494ed38b7a05345ef8ecf84fe0b8a749c3990a96153c2a884df1d253b266de8c269d270cc469f83ba9c5f083403e8e0f875a3afa1dacec518a10836106808d0bfa0ed40454e059756396460543b5841a0264755807c841b01f42fe820d06b60e9424783b50772171c2e48e111b3d0ed61da807d0bfa08341d2848f0b8e17241cc8c511c220ee61b882f106da172404580a503110ed6106807d074a0dc42fe848f06da0dcc172849307f2383c122805d02a60104041861b0e0e1a2430f86f90cf23b6424a83b51c09083603e85fd041a3b3c7648e0f041a0a8c1af8e2e841b0834707824500ba054c02080830c361c1c344807d0bfa3a4c6fd8e9b07723b266fb8c3a9d3717f42478495183937ee2fe8ec8983b39d42a5855107750ee603e85fd1d26123c24a8e0f048a01740a980410106187438486430c361c1c34482a308ee3b540c6820f06ba3b2474d8c1d0a8e15441dc8dfa983b010426f8da903ce07bc60e4ec99bee310a74dce930082020c30d87070d1217f474d8eb9081a310a75cc0410a9e137c75c8c4e9d3717f4749848f092a0ed2749c3a9075a310a70bc03700fd0836707824500ba054c02080830c361c1c344807d0bfa385c1068c4b075a152c2478551188a12541dd420d9c1e091402e81530082020c30f86f90cf2187438486430c52186c38386890c1a0a8c03e85fd06c23b246f48e930656137c1b9835d06f20fe474d820d0926087404383ad00f62eba70bc32900fa160c7698c4b075a385a769ce0f048a01740a980410106187c37c86790c3a1c2432186290c361c1c34482a300fa0d8476485fd00823a4c195835d07f2083c249818d075a2ff2764c5fd00823b4c755c3ad18a13a4e020832b1d060ed2707c07d1d920d6c76b8e0f1d563a4c6cf4e0f86b6383c1cc8c0a9daf0e941b8801f0b7a086c76b4ed980820caa76bc5fd074a123c24a837105ca0db41b9835b1c1e3b5c33a87070d120ed46054ed78bfa01047694ed58bfa37dc5fa4ed389260fe4195440d8b96171c1d48493081a123a765c0ab09693b2603e8e810bfa0eb424784951d96376473b854b180e3b4c2a88ec90cea1c1c34483bb18153b4e7678c3b1da30e5c61e4ecf873a0e646224ecd8482091c5f84ecb8bfa3b1e7638e1c831701042de8bf5180e305c10d81e703160732764c5fd075a124c1fc80411c8639e2763c3ad1d8b124c24785cb0b06171c2a784f9081b103425a8e7d8156022a03ec07d1cfa315a761cdb7184d3b0604a8099184e3af66de8be49cfb01f475f807d1cfa3af40aa805d1d8202646284ec1848a368402080830c36187c38386f90d1219e46b08c431b423144020847f08f60cac1da82e506e60dba75fcdb718653af603e8e809d7700940344e7d889201f46254c3784fa2fda03ec07d186e35841d3836d06e230fc1b982e5189a0e6404c854b0a9e154426f83b71a7e3ac26e0c4e318a930de03e8c4d0bfa16f461b8e7d181e37040a98eba9b83153c26f807d188e0e5c04c805d0bfa01042de8eb7185a0b8c6e08de9187e39dc5fd8c550486063475cc1ef1b5137a61cb80411bd13ade2a784df072e026402e8041048a020c30e861f0e121be431486430cf218f41b08eb1187e39dc5fd8ebd18a93ac6020832c9cfb152c2fe85c70b9216f410b808b04b615a261bc07d188e31342fe85bd186e3aea6e0cc47072e026402e80410cf21be430f8083048609fc5fd4c3780fa0eac61f82eb010e0e5c04c8e7d00ba01040a98e3b181e0914041861b0c3a187c38387090df21a243218679065a137c2a48551076e0dcc1ae837506f2083461b8bad1b6b087431f4c49843e34ba5d4c689076d01f62fe85cb0b8e1724624854b00fa0db45d4837080fb01f475c4c4980fa3124224815500ba0e9c6da4c49889217f42de8eb71d560b7c6014ba985e22ea4045407d9cfa17f42e585c70b923704122807d074e0db41b8808b0a960bc45d4ceb1072501f6224815500ba010462280990736020c30d861f0e0e1be434486790c7a01f42a5854f0aa2137c5d48c3b1cee2fdc6248ebd83de37aa5d4c39b013201041dd8479066101f602e8449188a02640aa80410736020c30f86f90cf2187438486430c52186c38386890c1a17f404383ab18762ea4105807d021a3ad6057800f065639b61fc80f2975301040c58011000a0634196804f1cda2fda03ec11f0b96) (ReplayFast.packedGroup 6 0x183403e810903ce013c0018ebf1cba044a1dacdb71d1d011e2de8e91004f17f42de83ad004e0b7c0c040278b7a17f416f83ad001e01740138bfb183630b412381e71b823a22013c5bd008e371c013420d8106083426f82518ad21522023c3a7010e003c02e80411cfe020c30d820d0e0e137c34485490aa20eec1db8e9706e62fcc6128c1506f20dd40f38da7174a36d46104027874e021c007807d00ba17f40208bff18062fbc12081e701063a2430d861d1c22137c383870907f21524306864f0c52154402782511ba20094013821d1746368c5da400f8bfa0ed40078395008e0ee473a8da10bfa315c2068c3c8773011c1ca839d0742313462283b9091d011e1ca8399072e378c6cf848f1cee0ee461d400f876a17f4007804702a63b247694047808e003c1da8e73041331441d58c3c808f3b6402e83b51bb2003c0238c510082153c60584df184e3b5c1228df2808f011c00780511d56315a028c3ad1899011e00783b51bb201f40208047001e3142023c05d0b7a0e9c6228c2716ea302c17582450546020c526861d0a2a145c2f287090c52190c340811304120442007c3b50bfa014400781531cfa3b4a007ced900a20ed402e8041001e3a74041861b0e0e1a24023862f1bf6315a317ce771d3630fa023c05d008201441da800f1d3a020c30d87070d12291402883b50bfa39dc60e849d1cfa2f82007c051076a376402e80410c5e011c75480831d7e187c37c86790c3a1c24314807d00ba17f40208c5709260fe4007404786520ed46ec8bb7008e30b25dbc5fd0082124c24783f9092a3a4a023c047181e3adc71f8c468c5f18bc522cebf00a217f473e84771c5d18be02883b51bb201f402e85fd0082152c2a8862f0cfe39f45ef467f88ee303469e462f876a01442a784df0a9615446ec85fd1cfa0ca402e8041008e18bc73080831c7e0832317ce991cd501462fe85bd05be0142307c5bd149211f4522405180a2183c313c1531d7d183e0288ebf076a37640288ea900ba0104041861d0e12190c314861b0e0e1834043807d1d020a8c0898003001a013c10581e31ccd01461da8dd900fa017402085bd075a0e9c1d5818100a2308c5b98c07187e30ec1518245149a020c28a85170bca187438486290c861a04088811306c208261b18469001a02d40598e95041506060a98155185901461d683b51bb201740208eb10106383c02e80411d62020c1d383ad076a376403e85fd181a39843078245184a0bac31785490aa230bc0fb80510e0e19d4313867f06560d941fc8209022602bc0794051808218343448051009e0eec07e8025092a2edc5d2813b030118be175824500fa017402084df1bd230bc33a867703ee1c1c384860d0c521a04027836500060824089460f876a376402e80411d62020c03e83ad181a39841d380870bfa300c73c8c050a92154460881f70c1e12540c3460f80ba01041dd868b0d1e1be4337860f0c5e013c00182d7022530362e585c702da12742588c4e980b376402084df1bd2304433a81f70e0e1834028804f0202041c07e8023004a00a47308c0d176a2e8c602813b07da351a758c3a7075a0ed46ec807d00ba010430d861d041a1c1c38484df0c1a1a2431485490aa20eec7588c2d181e315415181f70226000c0274eb1874e187c37c867900823a5c61282eb08fa0caa74bc47d1c2139865ef824517b1383e6168245181d313e2de8a491676082416b8c02841b187c37c86790c3a1c243148de91d62083461243b58bfa36b41da4615848636aa1dac615076a309a30cc4691a5d0ed630a85fd0c320e541da8e61072a38646b08e97189918660a9805d0c2a186462885fd0a9630e45fc8c0b048e063475c46198c2a31440a9861500ba01041d383ab188a2fe461e82eb048e020c30f86f90cf20cb42718c4e8c2b186430a8e0f1daa3afa734c677186b1c2434046198c2a17f430c839507320e5c7628d9e8c33054c30a805d0bfa010430c849307f23b1474780830c3e1be433c8dfb174f010417246198c2a0eb47478bfd00ba054c02080830c3a1c2434086430c520eb41d483a500fa186461d8c351cd20d8a30cc05d02a60104041861f0df219e430e87090c5201f42fe8e8105463ad4089461580ba186430a8de3174e30b45f981551d7e17f42a5854f1872137c60182431d85378e1cd83971bc52e9e30a8edb1d1e2ff402e81530082020c30e87090c52186c383860d02a601f402e80411d020a8c0898003174d3b6e0a9807d00ba17f402085bd1c32152c2a7855109be30e476d8bfb17de091415180830c360cfc3838a450d1211f41dd4edb82a601741238ec383d63a2602080830c361c1c306804f000a36a261cc5bd042e2ebe12d808a8c2b186430a8c2307563afa30ac3950c3201f402e804102a61854747808317fa3a2430e87090d0218a40a98395010e01f402e8d9f1d020d8c151837306ea0de40888c39175e047c01c80789d13186c383860d0082001c5d3c1eb009d18560a9839500ba16f41d383ab18762fd412380830c36187438387090c2a18a43218681186a0d8c0038361180e396410b8ba7043a01a261ac247010e01741b9837506f230d45d38e590072301c744807a9cd3054c02e83611c76301a30cc3290c32386475f86190bfa39f47344ec197fa138c62c4e6986523864717c5c70b9612c403e85bd18ae))) (q (q (ReplayFast.packedGroup 6 0x106c028c439030d009e0e98003004e2dec5e78bbf01520ee2013c60103a6376c0138e190a9e37dc26f805117f6311c5f48c4d18aa010c0c6839702e707b404e8da880a337dc001805101661232028c5c70b9637dc258800300a20a8c5c280b38152022a028c0030b7a2924307808b082202a45c6849b1715009e30081d31bb60e541d683ab004e02d408880b317d202740284111988a02745f140b3854637bc2e385cb096216f422480b314921c2423e86770fa605d47218be0816b309c04e8bde81671a043218629089216f4151836104a6082c524820f022604441b185e50a56145c05a80b308d20b0c0b98b6f1a5d18be0018b7d013a2e2a300cc1300062e04054808b18122f0c60183ad0bfb303c007c449001d0ee604e80270115074e0e9824504862fca0e9ca4d1805009e1d58def075a0e546ed8083004e074c1dc8e25178d0ee61ca83ab1bde020c30f86f90c7a0eb41dc81e3081a2fcc6118ebb1bd5103613d8e85186e112413e8bfa87730e541d58def0106187438486430c52186c3838689075a021c132825f0aa208741dc82a3184e2f7c7358c2c83a70e541d58def0106187c37c863d081a2f045e5818d118e074a206c395075637bc041861f0df218f430e87090c8618a41d68281081a078c6d58bf317ee3a1c5fd440d875637bc1d6808704be08741dc82a317e6308c617818d09c6074a1dcc20b04a700340c6811317ee11245fd408f9c661522013c6210dca1acc30e87090c520e546018c091786302c6078bd90892127424283f91ba1000e76c8003004e38aa03ec395073a39dc611402780fa009c1dc83a71c79009e1dc802700fa38f2013c07d038a009a023ce7f17ae2ffa013c003075a012404783ab072a021c0208bc5179a2f3c5e5824100c2011c013837306ea0de426f8bc9173600e403d821d04a5100619e83ae80fb01f41dcc1c500062f5204ac40107fe34ba03ec3b9000617f42e685cb0b7a01f404a807d0bfa18045228e190c5e10346f14a458a96000c2fe8e7701162f2c055825d04b63652317c07d0a96153c26f808f000617f40208e19081a30e402481c517822f4c12381ef1cc518062a5808f06520e6470c8bb7000601246ec8551011e17f4020808b0156097412d8d9517a239ec5df407d800618bc300807c8c5f000c1d5862e8c03000c1d38601038a29146ec8003075a01241ca8087011e09245e18245008e009c1b9837506f2137c5e48b9b0a9200e403d82591c91291600183a70c0207145224a4d848e2fba522c003075a01241ca808f1782091c01388c789c62f4a1dcc0031c5502565e78dbb023a022c05c83b8811f000c2fe8095011e02645f28bab1ba62f3a317c1c5179518060e28bcc877302940558148876b370c306407d838a2f3a024c157038a2f42023c0610082009c04184df0c36152438385511751009e02080610c0237a2001c0270006026404a8ebc804f000c04c808f012e01f42de8c19184e38141518027008e07e44634047800601f42de80490fa5009e61385bd17f20a0413e89e680073b6403e85bd004e062c0018c32804f01f40018ebf18263764007c2811d09000e001800f072a38f2001ced9004e000c628402780060ed402e8041004e003c0238dd917ae020c30e87090c8618a45d88c270006003c03e805d0546044c088800d0162047c105821d04422ee45d58e3d0076021c03b43b582a6309a023c047000601f42de8c2703170a8c5164047804e000c2de8bf91816309c123821702a6087431740278006003c60c4003801e171c2e480030ad20e641cb8d9f072a152a001cdb70316009c6ec8ea900ba010400785c70b9215941da8ebf02a6020c30e87090c8618a430d87070c1a000a013c0470316009c2fe8c43077237940c04047876a062c5228dd91d523afc0a9805d0082020c30e87090c8618a430d87070c1a37640234a458316009c62183a903020ee60c583b51d1e3afc0c585bd0772085c10e8bfd0c5f017402081e7049d0ee602e80410106187438486430c52186c383860d008f062c0848c131cba011a1dac00f183e062e76c8027001e01f402e80410b7a0ed40c58dd91c7a2f5c1d683a7075606045b98c3b187e308c60380830546187452687090a2a145c2f286290c861a041b0811306c6003405a80b306ee3124105418b801e009c1da8e3d001e017402083ad075606045fa8c23048e079c041861b0c3e1c1c37c864f0c7a062c26f8eb30a91062e5fa80411bd6062a1dac00f182e0eac71e40279b6e0ed431383b51d7e0ed40138dd91d52017402080830c3a1c2432186290c361c1c306800f0b8e17242b28c1f0007304c1518002804f003c1da802700ba010474783b90c4e020a1dcce8f0c36187c38386f90c1a19e431e8ba7183e0fe42fe804117fa079c0278005039609ec07b43b5801e009c71e4047801e171c2e485690005009e0238627001e009c6ec80471b6e171c2e48565183e3aa402e80410106186c30e87070e12183431486431826000c106c2a31d7d000e03e805d008216f40898a4f00060034027824d0415011e01385fd0b7a0eb40238ecf0301011e2fe85bd05be0e9c007805d0082171c2e480471cfe0832023c3a7004e3764007805d0082171c2e48c0317fe09041064027804e189c0078027076a011c1018c1f17fa017402080830c3a1c24314861b0e0e) (ReplayFast.packedGroup 6 0x2e1405481fd17be37640248c27016a308c606804505d6020c30e87090d020d8c1ba8c2100660162006c00f1bb2003460482a300062e2405481fd188e2f8c2e585c70b7a12c4622849d00b200bc0168603173e2172006c00f1bb20034609802785460b92006c181001e37646ed85bd004e02a40248051021a094c0fe825f04ca08742a88279001a02745ec818b17d109e62de8c4d1816062e224818a801b020c30f86f90cf2187438486430c52186c38386890afa171c2da85bd001a303c62a8c3f05460d8451c832d0a122312006c449001a39ac5ec400d85463944006811284a709147308c0f18161124606410d872a0e7475740518b8e172c25885bd008a301c61f8c3d17c20a8c24e874a80930eac73b402780062e04151860e801f009c007805100922f545e28bcf013e057c5e08043075a123c249849507f237dc7498bca8093003c5e68061004e2f445e380491782010c7668bc5179e094c30f86f90c7a2f040868bc680a3003c5e68027178e3b345e28bbf04fa2f5404d8bc71782010c13c84a9073a0d7c5e58e8500a209ec6af8df68953018425784a9179d12be04d814f0086020c30d87070c9e014412a44a98aa62f4a13ec027001e2f145df809b178e053c5e08043179a01847668bd11c46020c30f86f90c7a043670f827d1c6d01460f48bd2801f009c00784a91d7e160c2e385c900a2057c1d68df7021901461408003170a029c2e585c702b603dc0c38051095512a60078027184a30545ef814d17e608fc021805d03ca309c60a8bdf0136189c30d87070c9e09542a98c2e85cb16f41728a2c801f38ec2e38027001e172460f856518260a8c62885bd1b8a28da007c5bd1b8e003a127c09f049d10362e585c717b6306c22484b1081a3062007c00f0112152c2e380271ce1003e2de800f18120a8c1408c3713c5094e04f839b0105082e2de8a2d0b96171c623847f08f628ac2578a2e83a7188404141738b7a28b2058c0030b7a2e04246818a801f009c766815300ba15f42e385bd03a602c45fc8bef17e20e5c04f82a302e6003c1d6848f0952094c105821d050216dc3a4824f13c60a2c51c425397e22fbc5fc85cd0b9617242de823b071e2e841bc82211241003e0078bfa82e702c45f782a30b96171c2de8a2d089205cc5fd40b1804e074c1298e1d0161082e01680a70b96160c2e385c900f60e241a4810d8ad213e42a340b180863b340a986010bfa0a8c0c6800f189a0e5c053805d1836027c041861d0e1218a4321820b043a18ec710811f177602c408646018b9a172c2e485bd04760e3c30082a313ca231c60c8c4d0442112449149e5801e2eb2463c5bd06f2248451d82210892306a300c5bd1746303c605844906f228ec16a82811405094e01381d31d9a172c2e3825302e6010c0a9805d0bca0a8c0c6867d0c3a1c24321820b043a180233ec62718322f94626809b1cc9189e1cb8083013e02745ed4601805a02842e685cb0b92161431d807b02860e2405b834d069237522f2c5c70b9612c45ec8c0f18161124206c49d1515094e2e385cd0b9617241c7814502e616f412982a30c4e112451642538b8e172c2588ba317b2303c6058379093a29820e9cecd02a601740018b7f17162e045c18043013e0e5c151818d0106187438486290c86082c10e822116ee00dc0e98e2101462de403b80b1023e04320e9c2a30b96171c3078173875a0ee2013c02702e62f1c5ea8e3b179a2f3c1cb80890a9e137c5e98bc100062dec0a581d3012610345cd41d3848e010c0f68e6282e705cc75f8e3b03a605cc01380890a9e137c6178c2717e630940018b8504a62e94206c02d1ac5094e1cb8e39008601740a5809303da36a20b9c1731896009c0b4815b02e6179419485cd0b96172414082531cb20e3c0a2840d0c01094e33e8c570892094a0b9c5e500ba009c044854b0aa205cc5fb8043048e3114194814b02b605a45f18111188e378c69e46019d0a1804085884c82e738ec013816902b61794194805d03a60a0433e8e8717f60634021816902b602242a784df02963a2c5f48c4d02e6315233ec5c70b9612c42de8c0b17b23a9c607849d142e0b5452446278b7a2eb45f48c4d02460de442b460f8b8e172c25880030b7a12345c78b8b16fa127452446018b7a27ac4f3835d13c9179601380891c323afc01380891c32312c01380891c3205a41408e8505cb112462b40279c76009a106cddd00d1009e013820d0c4e2f52106c20d178e3b1c024420d9d8e0602104c3ab0115009e6ed85cb0b8e18040138bd5041e0824054820d1bee0b9433e84110956061a172cddb0c02009c5ea8209041a0b9475f433b985a2f7c2e585c70962309c24e8b3a85cb2f546fb83291d5a094e62b85cb0b8e0cea106c20f04a619f41fc8d51023e0a0407880af041a3a346f7810d0c561be433c82e51885094e75f8c4b0b96171c12983b9891e124c20784b484a7160c27e8c4318ae1124129433b89620ee46284209804e082433e833b0cfa021c1d78487030d08260138ddb0c0208246fb81d31d7e31441518def072a021c5fe8bed031a0274041861d0e1218a4321820b043a2ef408680af050203c2104c3af0652312c2e385cb0962315c22482091d7e0ee62de82a3149212745f642538b7a0a8c7608a4a841f000c5c94027804e02ac04583ab075a009c05585850cfa)) (q (ReplayFast.packedGroup 6 0x248e1e089218d4e231e34a83dc90bf0c5c1c9485d81b20fd242dc4c7098a008242bc5ff0b691d2e21583db06060e4a3a4c5250a391c6e16485e28e031164380417d82fa05ec04547178c66089a38ac43f09551c4e72385b08e17018402d870a8e23018402f87088e1f16c4386c6ff0db91c2e1d9837e8e1312ec28f470781b60fc2380c3c108a10026021867b1be236cc6fa800903991be6051808a8def00540dd457b89d6183c2bd46f586da0dc417881888c2f185c33b46f1865a0ed402744b384820b62256c46f0291024e25985d3095901a62c48d55004213140e1402b812600ac1be80688ddf10e425546e589da162236fc4cd0b111b6620c80f28dab02ac0bf42f985f60be42c446d39cb60caa367c05f048a36fa365c53b0abd1b260b3808a8d8305a407846bf802a016235bc2df05963572359c4710bc51aae18a83888d4310d41e38d8e8d3f0b9c1954699839a004419642398c4e112a11bc239046e178a344c63b0c4a183472d86888d1f35540df4689809e001c195468781a20674010468585de0d12341cd5503851a0627182e7065919fe0b38db8827b04f403b467d803636140e146798062016233ac27b05c119c617a82f30b1119be0538dde8cdb16e431484a0853316bc14c46458c8a19ac16c420d80b60832333c0431b5117ee02285fa8ccb0e6c735465d8482095232cc5931a85013e020804e8097010402544d58b1a13520e5c043039501a602d8068821f0174087411380ba044a197c045065d0cb6022832c865701141954333808a0cca198c0450661073e02181ce839b010c0e641d1808607421b1c06106c509d62c8827487c3163c1f043df8b1e0f7a1eec58f07b90d96030836487b7163c1ed464f9a2e21ca26bc58d09ad13462c684d089a7163426941818b260602326c7010de9192638086d28c871c0434f463d8e021b222dbc70f0b6d18ee3838e068a2f1c1c28b46398ce2199231ac6710cb118ce338864c8c5f19c431a46298d821afa313c6c10d55188636086a08c3f1b0434c461d8d821a1a30dc6c10c65185637786de8c1f1bbc36a46038dde1a12300c6ef0d95151e38d85468bff1c6c36c45fd8e361b3a2fcc66f0d1d1796372865c8b8b1b9431c42c58e120b122ddc7170b8916e638a85c48b6f1c342e245b58e1617122d9c7130b8915f638885c48af71bdc2bd45478de215ea162c6670589004e2ff80128a2f17e400942a38546054c12282d889bb010c30a44af814200b402c44a988e635fa246c5930b750fc62cb83f0881b165426e43f78b2e0fda1f9c59707e50fbe2cb83ee87eb165c1fa43b9859e348a1b0c5930b710ad62de82b4856316f415842ad8b7a0ab21afc35b00f9000e0018e088677000c5c742e580062e3213ec003171109e60018b8284a7000c5c0425180062e12105c003172107160ad8db8831717dc2f141418dde192209fc1410bc204fa0c0c43d0b6505ce29f8317071104460af8492821b1adc33640958c7a1be4334408388fa255203ecdb7001901263378682801b07140064027803a0c9a007c0311ac50036001800f001a2f345bd8bd500922f2c1ce82eb004e020c0fd800300fa2dea041c00316f607ec6ec8ddb178e2efc0a78049179601145e18245178a026c041861f0df219e40c88e6f03bd009e0068bcd001e37645ea804917960bac1ce8bc7178609140018b7b1bb62f3c0138095177d009e022814f013a020c30d861f0e0e1be43448679065a137c2a4854f0aa20eb47358bd0801b003c0018027170a07ec013800d000601f45c240b583ba005c02c4027801e02d40fd8026816b0034013807d9aa2180c6cb402780fa0a8c01385bd041e28b40018e1d091901f60078dd900062e040fd800f1bb200340018b8100fa180c6a8407d800637646cb8b80804f00340078027012a083a013c00f001a009c04a807c8163056c045409583fa00c46cb407d854602ac0018173091a011e0af8d4c804f003c0068dd900062e0401880031bb22e040fe80ab00b100360138c25001e37646ed800d1d7e01f45ef814d182a026c6ec80470092308c02280830c421b94359861d0e121a041758c0316e2171c2e585bd184e38f41d684b1185a112424e833b06c6292424285150a2e0ddc14f82a50129009e006800f1bb2009c60482a3041638746254051832206fa013c00f001a02c40fd800f001a02c46ec805118260a8c05a802700b2172c2e38085010e0ee2013c0270bc902d62e585c90b7a00bc016860300662e7c1c8885b10be0d7442b4051801e012400685c702a637640238ddb0b9238f41d685e500a2103433e861d0c3e1c2437c86290c8619e41b082511bb20124028815309be06041968c3f187a2f846208449013e154c33f40b19bb202c470e820e801b003c006820f0b8e17242af80a903fa0992006c00d001e000c1d680490a96153c2a884df021a2e146128bdf00fa309c05a8c23008a0bac19686750e0e1a241dd83b7093e0dd4614834d18410436007800d075a153c26f854b0aa201246ec8ddb02a604346048c45022230ec12280450732020c30d861f0e0e1be4344867907763a0c198410d82a6003c00683ad0a9e137c0248dd91bb6043405483ad02d2022a0c0c39d1da104360018b810c5e2e2c5c38245072e01141758df2801b003c6ec8ddb030200346128c2d08923afc616839f0006) (ReplayFast.packedGroup 6 0x1dcc11386470c961a8c30e838106060c143b3872b0ee21c5c1f783c70e591cae2ee85d10e291c4638587430a460174030805b00be11dc39a87110e5e089c32386a3089e1daa38bc4410e551c463a1870b08ee1cd42c8852300b6017c2dd87170e211cee3928373006e01ea39cc3a506d91cd615f872f0e23148c02e80610e761cf429c87390e221b84313844f0e691cee291805d00c2150429e87750e221b84313844f0ed91cbe3bb853d0e751c2e3a1870b0eb51cb603087691a261daa395c77b05261caa385c72f0e161504396470b8e4a148c030805b00be1cfc28f86e10c3a189c38583810e9a1d643ab83050bba1744255843f0e9d1d3602e806108ee113c3a9473f89761d62399c6a308a11cbe2c8806100be0afc28e47258e4a14fc3a647258eb2148c02d805f0e4a1ccc397853b0eee1cf4371c711057e1c5c371472f8e66148c02d805f0e5e0afc3b18227148a1c42399c53d0a861d92392c7330e4a150c3a647338b22148c398c05b00be0afc69482268e4b1744291872f0e761c4425d86dd0dc218f434a86270e4a1cfc28584d28e4b37cc39881810e661c946fbc0cb184537ce02e8061193e0ef422887349bdf16942f34deb886a0fba6f2c2c70559378e00d8015038104f6051813c8de318ec005832a839f1bc40e74ddf858e0aba6eec1f91b3917ee37885fa9bb70eb40b5848e9bb30af4433487988b221e2661c30517bd33066608cc30a5e14b456d4cc399822d8c2998ae699831494294852715b9305e4a78531162521e6233846510f1301e60b8cc2824304846038cc09bab11ac1f84d93898613d2623cb11060a2b92209c4131b25135e29684d7188e155a0c9c193037d04b622e812c9ba716243388dd189960082305c59b0c16179a174c2e906ea0d8a6e2c17d090e03ca0cbc197042937061d2848e9b7f097c29e82649b5711bc16885f51b5536ee0c881e0975b12e45d68be29b73108c2138429160d323629984d0979f11641e083da894f2f3c253412b87a21622090c12b024232326dbc473149536d6206858707e936ae29e85e284fb0d7c13e4c2588b230926d4c4bb0a4e134a69bc5991a6d2de61e3847116f1369e2cd85e696f7150c5bd4da385d60d8a6d0c53509ad1bc600880050de1367e29c840c9b2f0efc1ed4bbb85a22eea6bfcd7f1add34de1678d369b2b130c27c4d7f8d3a1ae205ac1fd016912ce0a784b28bf717ec0e64d63843608546afc2c9055d350e043854e86d30bc41b44177829e05da691c1f304a9345e1658d36822711240894cd3879a159e17f85888ac7158c2e88566895b0b440a28e29095921160be8c8a8fe716cc30a85188f73185435447858f721fcc3c280cb11111fce06380cd0fe51ee63dc8845019226a265fc59d0b6132c61e38588993f11046c74c8f89761342645c46f096131a6292847b18d215d42b885191b62179a634c47b0a4a2efc6274c678b3616c21ebc57507ae13525d1c45f174531562ef85dd028a050c01a807a98a3130c2064b898a5a12ec5c48518989f115c23d844a989b12f428c4c4b85a2150c03a823a98930c3418f8020804f00540134039807201fa623c63d0dd531163488c438d3a1012620c45f0b1e09ac16a8bfc987f2f3c251443b8876350261ecd1b0bd130ee29c85e2987311d41c746578c02195a61bc0c3028d30ce2358433149530be2dd862f025d30b625d84d2985314342694c27885a30961e083dc98470efc21183dc984316cc3038554983f16cc30084d0983b185428d4c1b90ae146a605cdff0bd12ff615d8bfc981330246054c19878211ec69a4c179962049464c4c099812329c0928c8e9817302c65f4c1588f61132304c60907b9304e30385b298230f04607c8c70af930365c083da8e27162c3894c0b993e04ac6454c098242048c63c4c07824a3242602c19103f2077a601c52b0b6e2ffe38e8bf297fb14ac10385b50cbe0a9a5fdc1990b112fe62ea85cf0b8e2fde2c481991ab92fd612381571be92fce2d185e897e302ac0ae808a97df02ac0af808a97db08ac109c19304252fa600e8bcb1a2a03825f2cbe518d207ac6694be583e607940f88c6697c714b45da47198e321bea5f0c33700411c1e2378433078e1c1a5efc4bb09a92f6e2ab8bd98c0e1c0a5ebce4108992f560518c8097a700ec0724bd189e607825e7c6290b712f3601f8020979713242c44bc9810e152a5e3c06f04752f161678d849787146c5e0c2d304060ab25dfc6270e461aa430a85190ade179a5dec20719b92eee23a807502912ee62e18bb108fa1a445dbcd1b0bcd2ed625c84d297630efc20f83dc975b13ac5d5c5fd0d892e8e1df8ba29753170c20f847d1c5a2e9e2518ba58c521c8a5d1c41f1c5a0f7434a871e9743143c2d84b9f88d6178a5cdc46b07dd03a62f88d7a81c703a400a80e297270b4c7164b91862a0fda5c7c3ef171b161c2064b8b8c2a1d225c4c4d1170f18f436e4b858be2178a5c1c5390ad12e0630f85b896ff11ec22b84a296fb1a4c36384d10aea0f6a5bdc07507252de619083f48a3b14ac2da85ff0a392dde1e383f296eb0c6c1fb4b73815612ac0af8d4e96e317d42f14b6f8bea12d2527c5b3149b185428f4a4b878e0fc2522c5ff0c8d28ee21f83ee945b107425549eb85a60aba30dc61b0b71279e349847d0d7612824f2c5df0baa157a4aac47b089d)))) (q (q (q (ReplayFast.packedGroup 6 0x1da45a588ad078203342be869507ba0f7c20e83030726024c0ad806f02fd1d8e21c841a8ebf0e9c2a5470f8ebe16443b3870f16160b043b188868e1f164438787770582229444f88a3112a09be3a4859b09760f0436e826f0c991c3e40a8525113622a42158c690e1d22ae34a827307b91c3e44b87490b36142c38748a998d2227244dc5910582033470e8a4f0afa10ac2ba88c6902b205444d88a8902b164416080cd1c3a1dc4215892316811d9e2c8876716262c0c58a8afb111a2c24160852d0a1616d466286a3083a10946278aef077a106a3b3c5910ece2d6c5a788a116b214b428582c1198a10bc40a47679156277444c88ad0ece229a4eec591058203344ee8e43085630447088b3e9c87398c5a549dd8a5a1da44e78b3e91572d244558b6d139f383c1e0842b12411d7e3af89dd139e38ac4d249cf9c8627244e889cf1c9210bc3db4e439c86391c2158e491cc331a44df4e498976142c28f86dd0dfe319a723cc69138d390e4e289d5149b293470749dd93be274c4ee89c3139a26b43b3c59b0856142c3b34b518b221dc4436476d84b63584724808701120d9c6bd876d062e39823bdc1091abd1db62f985d30422080c1ad877b0726018c03980210eda391c2c88b510ee6390c44d8aa48edb264453b8be30b222abc7338b4f11422cec29683c10b6a1db435181090896357c23f82e101da2c92733cbe30b222a4470786270b7214b45514e658c3604c23bdc5f306b60c0c3bd8e470b222d443b98e43113622a45a080cd1ccd1dee4c88a7717c61644181877b169e228459d8e6516b11dee1818be31cd62a442c88e0f07821a9c31386950b720f7c066877a9cd72d244558e679c1e0f046bc83de9247248c7074e61835639825a8c59116a1399629680cd07822e041ef4e639a62383a730c353006238ea72ec47b1c1e390472cc5a30bcd38ae4d78c69134d226e2c8852709761dc428f82c10dc238ac44d4e499c9235ea728c43d083539262e9837105e208be11783929c8f262c4c98c691311390e6348857058221a271fc5930b7a1622455c8ab019a2c4a1a8c05906a11d8e4428c69111d096e12d83a70ec6174c2af47678b620f043b34e2b8c4e383e1e08c4e99270084614c3cf0b111d8e1d3836701121d8c3bac5f50abd1d8e2b1822d072609642de82c9170a080c1ad8c930ec630a418b877499c30f0467087008eeb1dd405e8d5e8eeb0b4c17080ed0ee930a612c85bd05922e146144763845a0e4c12c85bd05922e1410183171c5e383c17080ed0ec5383e1818e2f1c1e357c0848e2a9c1f270c4e689df078210ac6278ce19af20f6a649c22d072608446704b2388fe2c8a3bac5911a46324c16087750b220b0406687711c1d38de06680cb0f051d8e3b1898a84b7096c71b4d779aee2d6a12dc37105e2096412d80191ac238ee02c83529c6f08bc71b4d7788f62d2a3b3cd77189d1d8e3b287670ec6263271cc527152d38de1b882f11c6d2e162c98b849c6f0e4c719c5d30ad138be5d68b7a9c571d9c71289849c5317d42584e25931226343808a4d897629343544e2390ae29e2290c4bd0a413886285860a9c3f110c2554e1d8ee2215c5b34e118a163312585c77110ae2c2a707cba31501382630a8e078e4217a2702c31706a537ee2c88bf49be7162c2c789b097170c941c94b519b821dde3bb87710b662e2c5a84d239a463706160886a9a472a5c2c8877099c30c640104cdf883a0d82662c5b719871bf46334cb18e1a32fa3b9c773175a1dc42d98b8b161532565c384d2992721d4617c291104d30a65588c27852223625fac771154a215e3a4852510ad2f8e160887097bf1bf42d84bbf82e21f825dcc97d057a20f25d8c58f13221dc44c64bad930a0b044324b7b935226b451dc58d0ee126ee14389f68ef71dec29688a692ab0a1c50747ed884a1fb23bdc5250a4e22a23bbc5250a4e2d423baca770ee229ca3b9c5250a4e2c2a3b8c5270976293a3b7c2b9058221523b6c58f05820334617476b850e27ea3b4cb6d0a5a2d923b3c9910a4e26323b2c42b083e26ea3b1c9950ec6143c45c4763932a26444c68c6709761c3428f475f8ebe274c29289d48ebf14b429389dc895b11bc2564687835a1a1a367c1530d9d19f605b867c8eb713fc5d647598b4613a23abc2411a451d3e0218bf48e9b16945dc473f8a5a30a239ec527198504b615e812c8e771164613411382aa044a39bc59719611cd62928bbe8e63115c4aa472f8bea15a2396c53b0ad1199604e86648cbb026c32e472588d628ea174c39705d11c5e0b28dc08e1711d45bd46e382b603ca32cc52717bd192e2928c4c887713fc5f1423788be2ec2118c5f30cb1017e2f9843a80b71c2c3a185910a4608dc32587170dc6016c02f80610462324a38bc2370c96016c030853d00be3594649471185e20fd2325c7430e161c5c11b872506e6016c02f864b0e220e9c64a47118e863a94392464b842a007c1b742378e861c2c38885910a461cb411b864b0dc71cc439e464b8e5e17742e880a30962192c11b852300c2016c02f85391aca338466f8cc5093a1cdc371876e8e5f1cec11bc5dd0bae17442e482368e5b1d0c385872506e61cb404380a106d60bc417b83528e5b1c941b987170c7e01ec00c802d06d60e8c1a947178a7a1d7a325c7250bba148c030805b00be1ddc3978539057e) (ReplayFast.packedGroup 6 0xafc4944eaf8c7a1cf256dcadb0a6a14cc4a14adb92d614dc56d4ead8a5614a44a04ea7922a0b0c7534eab8be21dca754c5bb00ce18bc0984ea78b1e24544e9899f0a6e0c1403388878b7218741c0487b94e2118c432487790f63a9c43b8461110d3a9e2318469156d21ee232845f08ce21ea74fc8791d3d3a96448846915813a7e52d846910c92ee653d8bb913093a762808cbe9d3714a42938a629d330a444694e978a52149c4cd4e959cee3a4e17082ac9d2315e413a4e8f8a52149c56f4e8d991a3a2e6958c669d0f187c1f04cc396fa330a742c2ff09993a0e14389ec9d0325ec14588b89cff00740dbcc49081a0bfc0db80209947328c6568123191115961d38564915328ec53383050a6622a42c88b8096a3298c55185910a52293c2dc85750c3e0f740668b509cfb09642b44b8197020f825e3c5bd17952dee23e8c3e91570d3c019835690bf0e9c2a7438396f6217c1c188ab01122c4a455c06f0592217c2e98bc70abd217e5bd885f011222aa5e3c3a7178d217e03782c91aba2dec08c801d06e20e9c42f87bd0ac539ee08c8d5c9cef39dc1564e798212357273ac2db05592dee5bd82c900de39d473bc1631ab939d616482ac96f70b240378d5d16f6046400e8371074e006c739c56304b20702738c163023139be25d85271ad91fce25d85270fe52f1e5d78bc701151c6e2de871a9cd70c54385422d9c0e3a7c23883150459381e70e84710592084470380751cc239243854e6785261f7a730cd1507de0fc41788e5181a60082724c2f107da008408b81469c5f192c386889a9c4712dc206422f88e20c841174e07842238bc1088e1d1a2a11c42cb85bd0592178c7038e230bed38be21f8e2e9c8f169423f8e029c5f387468a847107de024c17883711c57021c044817e9c4b2e942504e238422387468a8c9e8e23008406f8710845b0e4c1168562977f2efc4364e1d88e20c8c708c0730725381e2388315072608b4039825b003a0dc46fdc3a70ac5379e23f8b2497c72a446898a8497a72f8c4c84b1988fa2c625bdc0150032217608c808906e10c96238832310b9096e238831501be0fd2037c06f08ea0b4403a832504b6379c08e8bd3028d096e044825a93ab1c8c72c49b185222342439cb7b13110c96037887313aa0c944d88bf585261f625dcc28713dd26c619289b110e6080c1ad89e117721d245c4c2930fcd293614389f28e1335e45464325936216f4168847506b60c9453c8a7b14de29346348a70864b26c4101835b0e120c9454a8bb90e922aca384c9b110e616446b0820306b61d7c5c48bb90e922fd455285c10e112e262c88a9515262a3425d87490dba18f439f8b8911a213fc54784f509f6161c0ec8e5113e629f413385a7077e19324d8c87313622d0614987e4864b11d416885bd042201d4526832493632a4453b875f0b7a0b4423a8d6106b626c454d8ab1149b164c2f985e293630f0423d8e0f0d4e189c35286950e461aec4d88ab11cb22aa420f8a851ca2161c27a49dd879a00824eac06f10e60844101835b167e2d044ea89dd149a37ec53982030a4e12ec28f86e10c2a189c3908e070eea29c2703c47b0e62361c08482d31ac537ee1ad8bb91af2371e14987e0949b0b4423a85bd170a29ec2de835b177229346bcc5270e1129361688475170a2a9a4eec9dd13c30a4c3ee49dd85a211d42de8b85152927560378a9114ee2d043ba807506b627164e2874b1535271616884750b7a2e1455849b189460f740b680c3177526b64f08e4713a121ce4ee89ad0b8216f4101835b149a264443989c513aa2ee44d489af1af226c24eac51f09761d244ea49c5937e271c4e28d798a162e22439c2d108ea0d6c2c985e30be621cc4c48bb90a3e12ec4e48e6113a92ee61e0807505a211d41ad8bb897132ec45c44bb98dba1b8434a86270e0204240a380c307be2ec6181870a949b26b42e0820313222d044c2877505a211d42de8b8500ea0d6c4c48a4d16f71d2c4c54a4d93ae29344e84b4f83b213ea5a0c3a706e20bc43854b3f88ea0b442de85950bc601d42fa8325864a1c2a589c40d16170bfc1b849ad93ba26b2192c47506220c941b88021010e022408b81870289277618b870a935b080c1ad8bb116f51d2e1e084751c1e1a9c34a874a92470454045476f8ede2ee2463c61f0d9901be0378dc691570dc4451c2ff05e210323b9c3a70abd096e10d801f06e101be101835b00de096c3b98bac90e7269471589ac8ee71dcc1608be310d214843b4886e8ef70f042158e0f11561a9a3b9c991131214843b4898e8edb20544ca425b84b6080c1ad87730b221db47118a768edb1dcc2c8825b0eda01bc101835b0ef621cc42b87690ece2a441e088a30dfa1a4c1ee88a9819a21c2451caa91137141465f487386b62abc3b48a930a422aaa3bdc59104060d6c559885715611dde2c3841a8a43168c29087770c2a0b4c70347778a421b84313877b0e011dce1ad820304b61db46f9899110ae264a3b4c31718a11c3e2828d1c84df344c6bc823680df1db412d8d6104060d6c03787690eee164443987730b221c3c42b886904de21b2439c5911c3a205616088748eef149471787490c2a1c844ca859b0bd20b4c3bd8e248ed3264c439870f858237ea037c70f155e264453b8be300de2a8c5f185910a5a142c6628767885e1f92037c59108da)) (q (ReplayFast.packedGroup 6 0x189c4ea89da912b16e4697861f04e20f720d1c17700f225643bd8459110e068c44a495988be1dea439cc4d151d1dee439877a91530f04606487383460e0a3bdc36f003e39fa0d1c1a3167d1d0e1828b7c8e83166c707847b0acb189c39185e6830b0afc73741778aca01e42c7835b02ee1d0422c874312722a7c15f81848e870f0422c858f0b361d0c29384bb0e9624bc15f899d0ecb09c4697474b88b2163c707877b1a611d0e22c858f152e24c4707877b0a5634c23a0c58f125a2a545458a8d057e14ac2cd845f097626742be863d04e20f5c69741778eca2624484898d132a1d0c3a0898b0b36383c23d842b139e1aa431386a50c2a1c8c35d8d790902361c25184a1040a03ec04e81768c071adc157406f870601bc62545658aca180c3a58a9f06b6117c1c18aa710e62a523a5c74b115222ee22c8a8a91531d2c1c1806f1896096474c477185a60ab23a5c35b08be0e0c037807518961d2c12c89b08c0735841ad836d06de0e9c1788603153e2a9c54a8e0f0d4e18f439e8a6a8c07221c3018a8b07822a5c3b88a608c07163c21586030ef6383c3138e9b0b71180e54684bb14be0c14746850f0ac60964468456586b615943b283830c06275c4e389d110e7383c353863d176219623b2c45908be26f2301c35b070601d443945659ac20db41b783a705fa0bc4443860313ae26844e389d10782159420e841b0ec9221e22c846508be2b1a301c603139226644de83c10ee33aec2b246038856263425d8603078215944c14603932e0c14746850f0ac6096445d4565860a0f6c092c6970c021cf203cc079024a228c1b883a71d6a0d6c3b985f513222ac454d80cd08ce273c54843818d46383a092c11f00f22f4c09283810aca3aac1b885db803e00640e141299d5604a41b6456588ce03342c7835b168225dc5b28b4b0a6a221c1e0857d1c862ba434a8b5b07ba17d42368a2c8703047c5e984670b1e0d6c4e189d3122a3a9c1e085350b6a1a8c707844b139a11fc2fa846d0dde26e2092c467023e0e0c1b7801f003a06dc08f846707060dbc03c82ff05fa049471f8ab0824b0d6c03c8467023e0e0c1b68bd3024a0b241b7801d011239ec1018aa30ece22a2092c4670b1e270c4cf89d3078214cc182857d0b6a16cc34a86a30c060f7c3808125070114861018e78827b228c3b98370825311b409e8e2881cf0424158407988ce047c094838300f20b042c78d6106b6039c29088a306e20e9c75587731b2617d449c852b0b6a1a8c2ff8c4d16ae383c5a3452181ce119c08f8129070601e416080cd0b1e16f41ad85210bea11b42558e29083a04f43f9858f12de2d0c2958c10827b11b47558b8506e204f437a452185820334233858f06b615943f9858f06b614842ed852b0afa16d434a85ff0a3215d41ee841d1b05176e4ae896304de06044ac45658582119c2c785d50be2148429387710b6a080c3518d5d02121c0454a45218b1e2d4c4b78b43030b14ac73140e788ce047c094838300f20b04066835b133a039c1d3837100320bf4451818508da1bd4714851d814601da0c2c01d05820334233811f0b1e26ec290852b0a3a15f42da82030d2a17fc3c28c4d0a32176c2ba8bc707ba10ac5a640e788ce01e406682c10252047c1c1899d0aca228c1b8808701121dcc2ea85f5023e061406680e7042a39ec05e8d5c81cf047c00b801b01ce01dc08c8ca2933b163c293857d0caa1a5475b499b85261e7a2b2c35b0aca157a3c2cd5d1cea0462384c52b1261159616080cd08ce163c2ea85f50a4214ac2da86a30aca080c6ae81090e022a322b2c4670b1e0b042da85ff019a047c69189cf0e1114864ae89cf12c504a61b6836f003e00742908215074e022408f81288a430dbc00e801f06da0e9c0448079023e0b2473d82030a42157c1ad85f50be206dc16084671476047c2c78adf168630646914521823e0db41b7801d01120b2473d82f105fe14842fa822b0ac91d8e14888d48a430d6c20682c108ce080c51d811f16a210ac691413d803204f2093c46d095501e6233811f0b1e0d6c290807907063acc3f94079823e0d6c1b6836f010e02241d3801d00320bc403c80e7024e080c094c9e51cf5049e2338d7914761b844c486270e02260c0938129060a31ea290c467023e163c6b0835b0a420e0c75987630afa16d434a86a30bfe1e144518371074e1dcc6c985f5189a270470789ca8f0b119c08f89bf0782383c4e4846d0bea12ac20e878507b91d8e29589088a43119c08f858f1ac20d6c1b6836f01120e9c00e82fd0a42267475988a30b6a26fc4cd86a3078234d4707847f13921d8c4db499d86de007400f81b7131914862948e971216265c6c982c9133a14841018e7a9db71b7476cc63d176902d61a980a901693b5e1018d78910f0b0423388869d4f119c7534e879d0e1b3276ac47d0bcd3b4e14389169223149c29589109da3165418b8393081a161c01b8068981b163c6064ec58b1e3b142dc4ecf857e20d2766c45f10d5291625d85270cb20c0c1c9856900c6092428c8a4504513b262f88ab09d8f0a3c3cf4ec58c3e37da761c25d01153b0619f841a9d7b065c140488780ce221a75dc41d069d221e2c78305110d159e17e85669d7316cc30a8c4c9d6f163c73782750af216bc1ee4ead8a4e3ab2485c52b0a52242a75ac5f10abd3ace16189089d63) (ReplayFast.packedGroup 6 0xe140cb8e9298330b2c1ad88a71592107416983f7026e0aba1c2c5871bc5096e03784710a760e1470e825b00ea32c41c9425b80de14ec1c28e1d1a2a11c4164811f1c0e30642678d8907ea1e144e68371003a096a60cc98d0a7611c470e8d1505920c84589c3f50f0a273458947858f0a02e46ae438580de14ec42183231a2a0e12191c47106450e16238832518320e146584c19859611c429d839307ea04dc59f432380e20c8c1c94b5188e20c9401082f1072604dc1fa4b3f842a3572451c2cb08e214ec19088a31aca0e4c6ae8071022e0082421c06f023e1d8c2c5835b027a1dcc42187f31319210e59f884308ba26f259fc45708c62102301c28705261f0224cc46b0bea38a459f83f502660b2c2f1853d042a180a08fc49906de0bf400c801d003e0db4044811f00de0d6c7248c1908e62d447304c198a4e165c60c8bc710dd392624c836f0252371a617c9cf14c2116c54549cf88ae26c62308a5e90e715e46274499893201bc3b1852709760d6c4d888730a4e12ec4e74ac789a6293e69585b0939f1a8453e847d139d26c625d852715161a8453f847f139d21ce23d89ce90bb0f2c42e8e7105651dc62bc8ad0893301bc24c876388e214ec2cb85f5137226c224cc06f0a76047c24c8c2f0ee2381c5638c4b04b21d8a3b8c2cb0b160d6c3b88a8d152e24c4384847b057e16d470086a305a61cc462781090aea293c15847718596162c1ad89d31aca21cc1498e4908f61e7c15f852b0ee23802724c92f15320afc3b88c02985f01bc436813d035630ba24cc06f093221ac5638d0b951a115c54b486b90d2115c4354ac786421c2a24cc5bf0a760d6c56382cb1c92115c54688a313a60dc454783a7109211f424c849714fa10d46854e498b7e0d6c54b89d31aca2a643b88ac89bc7076c27e4cb1859639247304ac7827a225c22b889e823f162c1ad811f058232c429384bb1ce60db41b78089158e00746f182c91cf6293e1018a4e9bc7378c739c11f00de165c29d84711ce617d44d8c71b136139ce65882c10b160d6c68b87f29cc70b4c158485d87920f2c42e82b49c870d4c5d983929963047c0378cb106da0dbc7218e63167f02242358b3e9cc7047c044801d059239ec1018ac7003e0b042c5835b036e2a5c5468a631d3611ec52785751a6906de29e81b6958f022408f845508ba11a42318b3f158d390e6588de3823e0dbc00f836d042a0bf400c801d011201bc698ce7b0bc21c42658ccb11a62371a6d8c47f16413626164853b05e20e141b8823b011209646f18e7a9a6306ac691c29105261e4268bc45d08c62a2a658c06f023e26c4658835b027a1c24160858b0b72189c3508a8d152e344c54049b188e214ec2fa8e291362022459f4cb180de047c22e8a8d027b11c429d813d0642228c2ea839306e2021c0448d6500ee005473d4ad18caa18f413a8ad109a9328e18183f49833140476d8c4c98233ae45564bb1945a2a7a5d6c53918a11c26293870896a310d40794b4d851a25ea59fc08702fe38a2568c30301860fd2516c46310e927ae4f5888308c222924f5c46908c62b5a4dfc9bf08c2118c43e49cb93962984234886a939711842318862937f2b44234889e907f361c1c1c10913d504a629c88a280df01bc53b89cb145a14ec4df8383107e28b429d89cb0b2617c44dc806f175a14ec2c985f1137216f4094887b06b616443f98a72936f14ec75a483f945a14ec4e585f10b2626dc38d438380de272c516853b0b2617c44dc89a5107e11741c1890d058626a42c6835b0fe52be657c845b15752b266268db117e528b64e5836f05fa0bfc71f4a098a5627524ebca0908ae282a4eac47b1091274e29c8d610986364c20683a706220dc24e5c06f13962fd453d49cf8a3236c46d349cd81123a4a4e5c06f1309229e2938c4d0a0232c2424cc4d1b62396241cc5350b6d20b61e0877b877e2c7a09ec53902791dce759883c8e970b04767474188ce3b322edc4751b11068e22c8465159101be037853d0a7214ec0bbc5db06dd01e61438a0280df01e403785bd0e8204a203cc06f137e05dc03785f10b2601e41ad8741034627242c788a11132212441c88a71c1e0afc29a8d30834726e40d14741905a01be3a5806f0bea1dca037c1770e962a44558845913221d040378259184d1d2e0bb877b1ac21d2c451836f06e20e9c70289c5801e158a3a5c35b13922a8c548899115361d2c4e1c53512691d2e2c7874b12ee0afc721477b82ee27243bd8177139227144e149c988b2117c59d49c586b605dc03c887100ea271454849c386da0dbc1d3801f003239ca4e0c0c304e905de0748176937f228c7558370937316f468b482d8be2164c38d882d136f115423a8382905b17c40d1417782ee17d409e882c8ee71dcc3a0499d857e24b2416c82d02ee17d44ce877388da38a43b989b186e21bd400c80a3108a01da4cec74102ed20b60bb85f500f20d6c3a0846d095610742af83a70dea01d41c185bf08b2225c44e84bb0b36146436e86ff174220b412c872e8ee70e9c3ba47418bea068e3b9836c82ef05dc0d18d6111460dc41d38d930e82258e22c845f15151d061ad8741152a2a7c707847b0c4e1c8c72c8aac8e830d6c4ac858f0e8224bc15f852b12bb16cc30a8c4d15311d062c7874110e724b415f852b0b66185443949599312262c707847b0e82))) (q (q (ReplayFast.packedGroup 6 0x14ac1ad8ac9151d1b3e03281290d9d255e4ab83c308fe1cd639a844a827b161c09e46cf925e0b2c2c8835b057e14ac36785b30b6a185468d86a3153a2a2c3a489430a32080c16985750562042422846cf8a56358416585bd06b61b3c3c28a8b185e29fc29f832108fe31444248a98928714642b785e88d9f11cc2ca85f70bc614fc61741418b2215f42d98655028209d41138063186d0196451835b02520194367822d153629dc22f85910b6a0e0454846cf8d9e0bc418b836e91332ecc1a94711955e14c449a46cf8252019454d871106da05dc1d386ce8ef30afc6ff46cf9ac20d6c6c986ce8e232a6c29f87110ef2305a42ecb6d0a6225da3bccc5106b62abc298895f1cba25c2388c35b18a21b3e45184990b2216d468d86a306fe383c548437f95f60dfc587449988be115c57d43c58b7a374a191c47d1b1505de1e28ae70a6e25d2032c129168201940bb831508e204a45a0806515360c8c1fa8499193e2d2a27ec171187d1266061822d06b6327c22b859112ee0afc2be85b50caa1a8c42e4323825208b41ad8a91077a164422b88a3093108e635386431add0196032832104230bc41b740659ac20d6c11c84fd06da0dbc1ca83a7003e0bf4108859100ca2d245a5895f078a364c19182bf168a2c7430ec5b50b4611f45db4065842a164438883c5114601921e2c52f0a62250a032c5b51a361a8c68980651b260c8c597837f88f63962032c5b90c3a16d435189770ef22ba41d9847b189e1cc41bf8ce30ae20f1403280670d9e380a388c59115ce25d45b682bf0a6e0c8c24c83c3166513f611c84fd0a7e35842c8871116922d2c4af8c510a620afc5a285b50b46346c2f3847d163a1e161e383228e2313f4238871107ea0fbc061878512d614c415f889892d711044bb48998b2216d4351857d0caa0d6c42ece91189d1e162208b6c8ec7190c35347118a7e2e3227ec53f09fa226211ccd610b220d6c59d8b5912ca2d6c29882bf0e220dbc56982fd08b60c8c59283c30b7211fc11c471196b225942988b3b1ac214fc38888a108ba31445aa85b70e3a2e3472c83231bcd1c4629f84fd85962e3409e840c845b08b4298852d12d512662dc8627189d08b65b1853512e904f6238832107ea14fc26382ff167e0dc405c808916a20462094c06f0b2e04a423585f50ec61c6c714836f003e007400c82fd05e21c441fa82cb02662cfa094c129023e2642094c13d06da0e9c08f81290a7a08b475a8ab0825304f41b78019003e04a40e1422d823e2d02108c46108ae2b3209ec11f1322047c0378499156201bc09e853b1c3a2174108811f059211c411684fd07ea1e143b5485d827a39ac037413d827a047c03788a310b9226623184571131228e15f893490bb0d6c42e8a9b13b61a8445149db93862a8a451c5910b6a1a8c5f1485d9536115c548422f9a362e4a09ec53b00de11c4190813d059238743858211045e2c4a108c85d0422345209ec3210a7604f445184c708191c6e29e871a93ab0aac14048738b7a1cda3f9c2bf125d1b8623d8b18893317c42cb853b08e226e47558371003e007400c82fd0e21047e037811f08a717c46c64323886e106a0dbc47d1091047e03785970b7a047c23585f51c521d8c1b7801f003a006417e82f10e220fd416581330bc614f459f411f86460dbc17f836d074e047c6b0835b036e271c4d089d10a5211ec42484f513b506de08f832306de0bc400c801d003e0db41d380871ac20d6c22981b71d1e2a5424c86e08e671ccc22d845715ad1cce59e8461159d1b8654f89d51559114e191811f00de0dbc17e81291d1e0d6c658845289330d4c2b184fb03fa0162229c597178e164460c8c108647047c4ca806f093239ac191438582120b4c2f58e410e610c8e24c82cb00de164429d811f06b630643f983bd07920f1c1b8808906463454439838505c20abc1568109040635e43708627152a210c22943858a4e0f241b883a7077a0b2c6b0835b070a274c1698bf90e66148451d49d38596273675e82ac90e701bc1e5811f10e6274c553487380de047c238853b0b7a0d6c76889cc8e6716d43998a088fe730642c8847106b61fcc5538527097632c42be85b50d462a5454f887315a132c654a8457153d306615f893897f3282422b8ac916ad28265648b46939b2d0c5a9896f14122d8240ac4cb0b111fce16584710a760c846b283f5072604dc6ae449980de14ec08f835b0932149c3f982c91c0e20545d885910b6a1a8c54a8a9f08f6313c39885710212398c70147f3976216441ad874b0fe5266600e801901bd1266037853b0932381c42e82c908e213f41fa87850a7638744e68371003a037a421c47f08f62ca227ec3211b1108be29d822f00dd1266037811f027a2a9a12dc99908b626f208fc25b06de0bc417e801f06da022403785970b7a126408f825b00de165c27e836f05fa0d6c4c488430a4e212423d898a89fb13f408f825b06de0bc417f898d0a7a103227ec11f04b60dbc17e8019003a007c1b6806f0b2e0d6c0948215131a13f42398e61083a229c421cbc7131d13f60448d3084b701bc12d801b003e0dc404484fd059208447358e7a89fb096c037811f0a76210c65883150a4e165c4dc82cb003e0dc41d3808908e235841c98c1917f2161c27e898e97f30fd409b8bf89963263400d84710a7616f476844fd89fa) (ReplayFast.packedGroup 6 0x4f42dc8627078229ac69280cf82122552062c06514f5004e0378385133a2a2c28b8a4d00ca221c49e8591059616f42da85ff1522004c1de895f00b724b44a68a8e802724f42158a910b2216e430f8c0d07ba031406783030b2224f42da827b099e0a6c2cd82710a8e12dc25f84c1081a14e402d83070b66181c2da8d1b0ea22a4c00983b30cd6129c2f484b30ab10c1e3b083068a2f0194537438580de25441c243078a2e19cc183495192a2019444382cb08f6359c6d381090e3a1a94569499f92aa042456949558596359a4a8c7f300ca221c2c8893f0b72189c54d83c1059629844d68d24929b300c25e8bc292770cfc27c4385933e24ec0328915184e25541ae85910596166c23d82fd18d2212415f8951129a2eb418f830d15f635946b483850559309e4cf893b00ca245444382cb184e0d742c882cb1d620bf2613c591129e305e15f859b08f6380c60ac2d313992ad60eb8afa933f019452d493b80ca24542c8888712922adc15f85b90b6a189c68d85ff00ca2c0c16582b0910f221c55a4915922a14dc294894e922b2af4295893a9217242c4cf891498230f046904bf98782349255acbf908c2115c55a4bf9956e116c57a495f8b2a130c2c4493d92be14a4295893c95a70f0460a493f95a614a4295893e95a72b4c29b896497c730644ca4b8b9ac2106a038c4750a7e01c45c54717898e131457d406f8d9e17dc18b806e8723117c22c8b3c85230a4414388be80df0b2c6b384750a7e01940378717071101be08b84750a7e16542de806f072201c4206858700d12ede22c8ce09727115c57e4b6380de0e22032c31b00c92d4625e851a9667036c6c2406580ca11cc2208d8d07de17445c649b388fa11ec4d9406588e621740324b1386ba0bf24d6c1091acd12964c58431084a1eca032c0650596034c6b38079822a03ca032c47307ee0fd41e583c900f21294032815d021234ec4d683bd083a2c4c37e8c671326144445c89c7833e06c468a415d8596028c157815d028526b64ef89c713420d744d6407980f2129623985390949267e29b899e96271a944c889831a4a26224cbc46108ae265a57dc2cb00422b9608b8b3e85070a0c142828f117d0a0e3e082830f212b162d0859f13e111462da86a31c9e114452e835d15092b0e21284310fb5028e0a181470146061a511c60313fe0a143f449b193ea0a143ef495d878e11cc6f5495786ba31a242ec3c71bd505de0bb85290a5614944a2406586360192291c4bd17862fca032c06508e6148c252cdb501b212920c5c85d0a5614944bc413d827a14a42958946827b25dc29b8ae880cb04f44ce813d0316255c2c8806512ba11f42d285e70e3a26c42db495d88e62a5421b8a7c80cb019429f8473072201c4252c95d081904f60c5895700ca2b0c25282bf114635ac09e44a5958611ec22b8591059616cc2da86151a361a8c6b584a50bce17b42b780e78ae20b4c28d8d210406039a252c4570b2216e431485b51a3615f4321847b1446396456283b3094a128420e810506c22092562cae915f62b82511c47b08e62db421b8b33078638b416989d3144635bc4114ac388f6115c2c88473059616542de8539175a2b2c56185e3183216d468d8ec905fa39641ae8ae48317255c0328473059616542de85ab16262b14291818a923b14ac292891c958b01944ab8b13158a2d444f04b5988fa10947128da696a32d4415f8b59027b249c1ae813c96b3228c5a8c47b08ae16442da8b499a36369a59dc1d9098613da562c06512ae2b14589cac316262b3658e85290a56249a4afc95f0a6e2b3258ec9350a6e299a589cac3175a0b2c5898b1d13c12c9623e8a7c963b11ec58e82bf124e24cc1ae8848963b11ec22b859105fa16d41ae8d1b163339645324ac38a722b0a589c539184e10340d8895c95f73144573c5d11af52b2e29c8b84959304241574ac58b5601e24abc9571515259e220836092bb11cc2c384c7098a39441fa495786362a6c733895d00ca11cc5648ac50b860afc4b38969127e10dc1ae8956958b28ec2c88473059630bc2d985b50c2a346c35182b115ae10dc562847f1bdd0ac61ae8d2d1286146410182d30aea0ac40848d24959314fc561c47307220b2c6b381370a7e36d242bc35d08b6215c2d985b50406185468d82ad05a6250a51dc5250a56259a21bc3c7086e0fba4b5c5050aa92576545806512d62a6c497895d06ba298250cca9f050e27d2504c31b1759257618d852b057e16445d68c2f12b925ae136853908e60b2c2ca85bd06420e44038840d0b0e359c08b806880cb0b2c03283a50e2e123c3c2c16b055d019613680648ed314fc3b446cf8b2a14fc4dc41b785a6274a03cc2cb0b2a16f429f84750315019603c86cf00ca04a4496835b027b31a449b40798d9e358416580650b2204a41ad82bf0a5625ac03c8785027a0db41d38d9305fa06dc23085b30b6a185468d8c4d14322c6c2d38ed4836f2b0c0db8aca85fb115c504407982520194367896b0a560afc239859106b601e42d985bb0c2a18d409e851906de15dc17e82f113820fd2504c5b50d4616cc30a847b0e62313c08485750ae2147c70182031cc501e62308457027a01e4399413d859604f44edc53f12eb0c84206497188fa1094305496b8a560afc2c8835b13a60b4c3af896b0b6616d430a8d1b128525ae22b8d611b26)) (q (ReplayFast.packedGroup 6 0x16340738991150a08be15f85a5078611441c18e02836f06dc49640e781ce0afc1c2416f8026020c335816e82eb249c4ab893482df273c55b8b2502de0ba42a88a850fca0ac40ba84270942042435c822f1bbd0ba61658c6906ba29744d6817482df05bc49640e788ae16342db85b50e3a1a8c2ff847b097617b407385e6843f12ec2ab821f192a309a041c0130b7a0b2c23a8b85045a19ac041422d845a1494295852712d9020e041801312aa04243708a8102ea2a320dbc2e90ef22622041c955021206dc041892b02ea24b20dbc955021206dc22f845712ce29ba0dbcb250b1a06dc2db85b50e3a1a8c17483b19a4215c42f342e99bde29f20dbc5bd059611d45c281b7164a0afc0b782e902ea261a0dbcb25150e2a4c3f383c31c9e1a9c31386430e4635bc71681b713f90ba659282cb02de05d44a88d8501b629b20bac5a50aca393a0b7cb250ea229f454887dd0ea6169421384bb0bce1c7439186c70db618a4613851909461284102816f02ea0ec432c8e57186a0ba2041c47b01051ff623d847d0ff92c9623d8b24985f38246134b858a762e12613c4bb0a35307615f893097ef16f45fb8b3e97b3355c6474bc388be115c57b4bb785962cca5acc5b3163b12ec60e4239847229ba3b1c76308092c661d3856706e125461e08d210d4e1a5439a83c112a1231e1ef88c7191d2bd6757857c95cf0d741828bcf176e1a5c08486151dae357256dc58d03092ade7568ada847327bc3ec8a6d078608e255ac5bd167e357400d8ab4847311e411c8e4e927f0f0422f82cb0b7a030c06883dd127e042455b4ad58ad2003c1a94ab7967e357455ac01f07a22fea4cec58d1cdd25661df8a7c927f1a443518e4f14b924f60a18145006a03923b0c3bf188916a62d4840485630ac45574735885a107c3ed47178a4a14ac49b46cf852a1f7a339c3cd1a75156614589168a2f232c14a87d6894f0a2c3e042b18766299a032cd7f0941016e16982031bc9004e02d85ab00262b9c253806480e30d6c1c4406580e22a2c0388a9b00e201945388071127e0194443805b0b56004c16583c10562267c260c42f0fbd0ac635386dd0e3e0ac4530407180b616ac0098ae700e2129e367805b0b5617da038c05b0b56004c032807115220b2c51d8a7680e3016c2d5801315ce0194443805b0b56004c0bb8071152629bc21581b914be16542de83b3094e2d6453e8a8f0fba0cfc38b82950b1213e446883cd156901c6032805b0b5601c400940c58c3e2542038c2cb14762bd202dc071153601c454880c500b62642062c06514ee256421687e480e303145458071018a2a5402d898915ce2a4c26083b314bd130649682cb037206bc49e85bd0982156437486e70a2e1b6c68d847d14fa148c0c08a8f0ba21c5c3b044c1849a2342062c071018a2a7c02d898b127e01944438595059616f40dc81af0ce6252455b88e90e2e2b9c1ae8b05098209342ab8507160216241de873508fe2bb44ce81808ce72b9c54e8a6107820b2c49f8065110e0d74260873508fe24bc0d781b9127e16f4339855711a629fc283871703022a644cec5d10ec1031603880c5002626745738ab2933b0314634835d14d5031602d806515aa2614062841f070a264c2f88181130d031623d8457018a2674181871d1cb20e144c78bad13252b5656a8ae715eb296c4ab8a7895ab25642168ad515cf0b2c0dc87171ace367c08b8e5495ab1f9c634835d0fad1d862ca8589079e1d824acc45712aa042456986a70d2a0f044ac4acb879a162251dc47b0782117c215899f0d4e1c7c5698d8702120b4c6ef499f8d2a25424cec6a5133d2566165895186fe0f7245dc6a308990dfe0618d8480b709b402d42fd8d4e1a545e7426f8b4a3b52067c47d1cb101be15f8eb1114624b4493835d030224ac3cf80cb04dd016e037801300ca016c2e082bf1d62228c496847b00e2249c1ae8e0f18d22124353893712661a546c18bad083a0c0c5e7405b91760dfc067806f00e216440bb8065110e16d42ff85b70e3a0b2c02d82fd08f60d7458c437f81d2004a067c06f002601944ac837f0ed205dc2c884990b72189c06789509177004c2618065059638fc6b381171175253617c84f886ff256403284990b220b2c03881771ace16dc2dc81090e3a189c4a6837e80e314fc03883170e2e10324acc065059616f456584750932164458e85b91ace189c0848951893229dc4a6cad31521250e17082ae8e93119456a406f80de2552339c24d11a501be084859100ca0b2c3f9806f127e221c2db85b90b6a1c7431385ff15361d2433948bb95ce31443b0830d07a11d862618c5118920cfc0c884f88e931fcc54585910b72189c1e08d2514c119ce57a82b1156d19ae21e83608a8f17c40c0406f8026151c037853f00e216f41658475170a2a6c3f98a3b15161c5c206830319be22a22a3c8bb00dd145e37486e70db6346c2f385ed0ade2f0a260c6e90dce1b6c68d87491782250a25fc5b709671c742f3406f80ca29c2009c01300de2622253c96b17b2226a1c0c7030c1e13aa037c013132a004c032898b13222614215806e818b2f3c4c1869106ba0e02037c2cb00ca01bc0098985110e03144c9838592ae260a062cd6702122b4c3538695179e260c181835d175a2562009c06f00262a5460c80c4860f0cfc1ab40c5818a01944438ab10b22) (q (ReplayFast.packedGroup 6 0x116c56049e195fa119456749df88762ab2408cae714d5113e1e083c315e5110e5588aad043f13fc10f405b888612d2009c05b0026113c54b462788fe189a400c81108522c82227c44f00b6004c55147b9884a2002227c05b0026277c227805b00261ee44ddcdc713191ee65db844f00b6004c16589bb0f721c242c58931131a305c54649df88ae2a32400c431100126ee1658a73107f28ec54647b993762632227c01300b629721c2c459142d039e28c87b9089d016e1c2805b01ce399a1c2c0e7070920562c4873189923742355c53b0d55189e1e185b91c8e189c1698ac90899075e26581d709f1016e02d80e713151b3e40a802080b72edc0738a9b01ce016c4c5418588b2274a02dc1850a4e016c073816f059616f441f86cf0e62278461686c51a3617fc29184c113bd278641f85990a02277c21789d11025277e2cc8b0113a31c8c61b483f89522bb421487f08e6323a4326c42f0f2d061602d85270b36039c1658d8508a21fcc2808a9911a629343438b6313e905d623f856480b7039c02d89d105962ccc32641418b1a0612073c0e702ea050402d873108f6115c1658935114614d441f473181ce05d40a0805b0a4e115c23d82cb0e6220fe7008c1514451cc615f899a8acb1bf437d86a51a3620fc22644b384061b6c61340e78282039c21885650f5d039e2b2899101ce12cc1e3859702ea05042b282cb08f627545fb81090e6230546c347318e3a1a94398835d0d42260a4eacb4d0f5d12ce0ba81410aca11ec710859b08ae0b2c4c2899315ce260c23a84b30d5326141e086930d4a1aa41ed40e782ea05042b28457059626cc2cd8987078626b471682d3055e042407341858b5e0612127c241049d26b611c871e934327844c4417582ea27840a0495b98861bea0bac565131105063268141078e26b422b859700b625dc2b282cb0b1a256c5fb89a1183216e43138175032e27524d0c9df17c62c4c35089a092b7016c2b28771944626520a0c9ad08ae1934239805b12ee15942c682cb132a30642be85b50d4611ec0ba82030282042469083bd0aea1dc20a0c58d0b6e1c7416582af05a6391c2f5895b0ae605022b2cbb70c9a2b4c2b24c958a4e11423f9c5270fe5292e21a8a4a986f06740d6802095a70b2c51d8a910856166c293845115a614042878c36989f1a1c6c24c37859628ec4688ba79b0a1a1c5478b6383b2132419c84f895a70b2c51d8383870627ca49fcd67026636122b2ca770c9a0ac42b284310fb115962b2859b08a2140428787538b3205bc16585bd14ea23346c289cd0d0e0b6c39180f28d530c0c29d8b63071211dc1ad844a8c9b004c02d8aa700b61aa454f426784ce169c32646a980b62ac402d893f12ee1aa45f1858d08be16d4351875302122b4c54a4b85867e0d3a3a9c05b127e1aa44bb84bb0b1a117c5f185b50bfe0b2c3a98d5c8d53016c3548a9e963b14ec1c94af5860a3a1c39e49558a1a087a354c93f00b61aa45584723879a2f2a354c45f00b625dc54a87231bbe3794084820315a62c74354472380b62a5423d845f05a625540848ad30c4e1c8c2f649778a6a149c4bb4ae593ee2ad614687e094bb016c5534a4d851a1f7a522ced31211274e285821e939f29344c449ad80b62a524abc9fb12a30a343f2443785121fa210fc5350b1a39bc10f84370dd1253e14687d8927f016c53d47f38a1e11423bcc38906b629123a9c2030a351d4615f8e830ed61cd62c68af48d7709742b145658a6a149c4a744a9885e10843ff44518b621bf421bc6c718590e1602d8a9e87070a343ee42e98a7626e2158c7d9051a27ba11cc6430809039e3b1844c80b7016c00980e7152d08be25b84d481cf039c02d8a9a81cf19ac07341b78512234a073c96701cd05be165801b15c9039e07385270b1a016c5458a7f131629c42d2847f0fe6057622c84be81cf0b2c599815d0596016c0738a7082bb0b2c599847500b62a2c53f8a710fbe11641e085a508fe179c38e86930d4a308c22680c302120572073ca7f01ce108c3ef40e795162b9c5304083974e17aa037c50d0bce37f4616405b8026016c03780e9154901be02d808300262a8c53189571519016e009808301ce016c0b7806f0b1a2adc165822f036e2c4c158422f8106004c073805b02de01bc11782bf0a8e24da117c547132501be55b858d059608bc11c8937126a24242f88b131b1a01ba11cc47b08ae16341658239162616dc542871d1bdd08e615f8991130e12ec1ae8d130d52189c30a87230a3e2f04716422f88f6115c2c6892714ba08bc4c1405b81ce020c165816f00b612a411c82b18a8e2aba11cc1b704722b9c20e842d1b061f9a11cc54714f106de2a38a6880b7039c02d80e9155d016e0b7808301ce0b2c25d81b706ba0ac402d823913a60b6c6c280d101e508e64fe845313dd016e23d801301062adc165827b0b4e08e423980db02ba042439886a90c4e1854391851f00b617aa158c73515cd08e62c9823902122ad20dbc59305961f5c52e84271b0a036c49f8a5a82df039c0748a9281cf004c041816f01cd05d623d8457055a357416981091c0615c469040e7956e0b2c4e781b705d205d423d85510b1a0b2c073899105620afc2db86bb19be1282174c58d156e297c5488989125a0afc2d986010cb21cf40c0830314de174c21b41b7939e163459281b702ea) (ReplayFast.packedGroup 6 0xab409a8ab28563018c20e8013091a29ea0a0c22d00c61634165813702821fcc15883a506cd0506031822d026e17cc6cc85e70842191c22c8141130d191e2108a7c8bcf29bc25d8a7914da166c285847f09a637f42f345f380c60ac403c43a5874a10842178804888710a43fc4367962a2d2c3238b348563018c20e8894826f1074009846f059636146b38133026e12d404985d10562352209aca9508b225542218afb11b9016e031841d002611bc165805b0bea14ec25a84ab02f6250c09a838f05631bd41b38d5280b7016c1588bb70c050ac6158805b00c61596494842f0f3d0ac6031805b056212ce3b38a7685630ac40c2c42f0fce06143ee43a595de10a43fb426794da10a43ec405b845a018c259805b083a004c09d8ab109762f8c2c68a7b132a2a541e084590afa099c4ff42ad883a123202dc063083a1594009805f096608b42c682ad00b61fcc00985f308de08b470f84770e0a042454883c108b222ea156ca7700b7004c2f982cb08de016c70f817b0e0a04d424983a505c20e2c15683030406196436285ff184d12ce031841d00261b040498b2109651b06009817b09670b841d4cd651bc901e653d8a8908461fa2034c6c10835018e3b5806300d212cc00985970bea01e40bd85bd08de0b2c2f1872b09260ea41d689c506ad12ce2cb801308de0b2c380406990ae01a41168a4d09662d04034485780d212cc2858b888c4f11fc69a4565802604ee23783151b1e0fdc1e486270ba20e4c1c4813b10ad12ce2b28991045a01a42b282cb0966264a42bcd530125189e23784b5095604ec6a9838a8c07180c4ea406980c6165c00980690ed611bc16586270e0330cc1e3870117ed189e009806902de1dac4538079802617d423784b480d315940318597002616f40b7807918660f1c06c806880f3159442b8be3045a163416588cb0c4e018c46588570aca2f8c116876b0b1a004c237807907ee0c0c32c86010b662a5422d8a6a80f3232c451806302de1dac00980d9124601e423782cb055e051416d807b14ba024a491c2cb0266359a465c0630ed6004c2378b911196004c237806311461dac4e981371246266c6c749d382de0b2c15782db01e5266e1f48392924711bc2e884b49197004c0b788a782f603ca451c56510ae1dc244ac48d0025215e00985f30ed635023f9c8a313211de62d18b308ed7018c21f80128ea70214170462796962cd4574845b0c4d1d462a48bc71ba11c1600982cb12861e140bd8c8a8e0304cc5b746a9826612d228cc4bb0a3115965db8062823f0a343fb411588b2119450140638aca04540318a770d520b2c2c68991126a1dac54882bf0a6a116408f46a9802617d42cc82e902de299c2cd830515222f3c30f87051d3a2e84554895111b227ec1c1cb63186d047e2db8c1508a1018e2b28115023e0e0c031868793362422031c1150aca047c34383830596004c0318ae70d52260c14987d68d53116429380130b1a11bc16589cd05a611442db82bf0d5111462cd8a1680c7149c4c482bf0b3611442808a8f00c6297c23287348d0f0e0c52283830a4e004c16589cf08b21a1c573875113051a1e1e084590a4e17d423789d5057e1de21c1c0130bea166417485bd0596149c0b783830d0e11641e08ae70b361fcc4cf88cb0dba1c7c2918a650e0230da343c4bb14be166c18287f31d1a23442808ba6870717d42cc82e905961a1c1c14227867e10e41aa411f8aca04543a9806d97ea2612031c5270bea0b2c29d811f0abe018c03685451246089a3a9c0130bea16641748a5b0b361fcc537835d114e1d4c158476b8ed62642343cae713da0a343eb4565822a0b2c116856510ae16344c98a790d0e2abc49b82bf08b20f042cd84bb1129215e08a85650596142c116858d0d0e274c22c8b4d10ad274e1168bd690af26444518cc48acb08b408a82cb0aca215c5be82cb0d0e274c5578ae714d1274e2858b4d14ce0c1466148578aca163416589d30b86296c5378a7910ae29da4e9c9d314ed15961658bd70aca2df622c868795222a4c259c50b1a3a319c16986fd09660ab22b2c599059616f42b28aaf1526166c1e087f3133e236c36e871f0a461f9c555828d1b0a27f4343870183b213244a6456580260b2c2858b4d1522319c1e086fd0aca1a945be847f06062a1421c87011acd2e1621c8b84982f27f414687e692b30f044ac4bd797ae29da5edcbdb18cd2f5e53c8b4d8a1629362cd845093a724a44e98a78822b293456481151561204621c8b6e822b293408a8ac9169a0b2c4088a94969b29345648a7a822b2934564811515611c061e0845908de0424226870108ee0d6c04981350715045608a80130a7617d42de8d37023e004c23782cb08722dbc09a8d66822b045453d4b3386060d3a08ac939022a004c54a8ab308b2110c4aa88dd08722bea08ac16f0596359c08a80f095f70cfc5b188ab03ae2bea564c05f002529365268ac896430b2c08a8784917722ec2da4b138b4a26b42f34ac995922ac2323c4590c4d089e1578d5d05a6080c1138c3d0c8d1de629d858d181a16cc18186010ef12b264bb82cb14f62a5422c8a890b4a2b22569c5a50b4e285208fc53b1a92047c1d286f4959311fc56485e702121c742598d5c9593169423f83c317ae179a02dc5f300b529760438492949b08c40094a178e3a17a24f0c9e108b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24861e08921089532a64698171104d2aee23384691575323e18b8bfa84e30efc1384123878203241ee41218242048a631c43f16dd2e3618d8b8d0e49310e18d885c96eb11ac21f8b74987b01641ac4c398606217261ac5431a7130b60ec8200984f17546bd4c1f8ac636fc2af4c199be20cb260ac5d50bbe39f25fdc53f0819293e5278ae697eb224422f88a497df118c22f888890d7345c4354be98586118c2db45d7893a05440bc45cf8b9e175c2b44be58a5a12e460f4bd98a4e2f62377c4870ddd2dce58084310fe9204e215842f1025205e215842f102d17662ec85cf0bae2dca5ebcb910abd2dce3978b7316dd039e294835d08b6039a5e5c5970502059c395873701e5089615d8224974f00d403f4ba188e20c841f74b91875a2fba5c5c5390abd1e160b2878493b324cc55482071465260621f83269227244c4c0820713b126b62d289ad0bd52dae1df85a51c5a11f420f89ac814311cc14e402d805a02825afc80505e200324b4cc3308d610cc01e83ee8807365c1df840292930eb42a549018b1e16443d848ff88e60fd247ec5991b0a17342c441d1848e074247dc1d707f6008245bca3305aa27e20eec1fb032209fc0ee43b188f6346c35183b08f4f11c41fb46f38a162f62091cc831942048c65445078de6141c47f890709fe240a379c6f30f4e23f428288fa8f4f140428589008de71424287851116bd141e3798b670a0e2d82379c5030a1a2daa35ac1f51bd91ac6175839d06591abe21f8dd48a8309ac15441bb82d203da0a1c031038206ec2a0840c8147028c0ad81428cd302f445b43a387460bdc1a2464b80120cb4324c00b0022199a322c47d0c0b1f6c0b888668af702dc07a449793da0a1c4c143b7872e0eda242c463187d111e23585f50e290fee264834109f10e7e2c687130ade35b21c0c0db17890bb617687a708561e821bbc95312d210b43d542ed886210bc4a442a18b322f2a14ecd1507dd093e1cd8157049d092e2f083f0838f0b4c0e3828083932fcc6fe843a831f12f42cd858b051618141c085e91b4e055c12585570dd21bac36d86490c96146c27484eb048a0ff40e4818f040e0b641508668831f09140ab818f0de6111c17685b7053a1912176c3fd073e125c24286b1054337c45a6424b8b3612f430285e91b4e055c1c0828b0b16093412581e509d61b4432486db0dd6192c28d896b073e126c0c7857b07f60bb422384850d5e1ad40868c3505b20d8c14e83770b6d063e150818f0c8b19147264381897a166c5ed85b103ca0e025bec4bb0c02134a5b8cd531715198e331844c96b316345ac4b4d873a0bac1954b4b812e013a59ec10b1c9d2cd618d8d9e96632ed46958cbe8c1318242d84b218a4e1b1c5da4b1f8636314237ac36d0a761bd257dcbfb1ac52bbe27981de95d307040df887b859a36123adc5a30eb5146629385188ee7149c61346ab88e21aaa3a0c74110f51d2e3a5877295cf149c6474ad3858e3612560c0b70dc50e3600f8be887170e342ee838a8eaf090431186510ead2a460188d809073163441c4a6989422e942f54a5d8b1a16da52dc59f085216c2526c40d033e3122318c45d078203241ee8631025929162a7855e84e315f434a83dd181a09c41818e231a5d288e5118b6d0a5e2ba2511c5250a522baa38cc71918cd2866044854a86870d0c4cbc54509e90286050807a84b7265c12d4313898a0c4c206499b9336297c2328a6e93ab28644c547718ee2288c4ea48a988b222a250bcdbd0019210e16f82808ef3166c3bc415982b20472072c03d01c912ce42184b31679280e1b6800c93ff008408b82ae86030f3418042b18e7e0ac2336c47d0cd9129e25389d3917e27161468790894f0a5425342fd85fa383a112c2070449266e22c845b14b525862de82cb0919255629b852b14cd17b623b85ec927f24fc5838461158124fe22f846515ad248e6a18562919724a422f892e916f058407948a79b92097a451cd4304bd2256043825e90af058405e80f08def006c37b480b85e20082402c37100191ffe14087fd82ce03ca339c5950b12165461486728fef021452e477b8b2237ca3bcc5a50ef11dae23f8a888e0b0b3c382476787a202ec6c24751859e361420d816901a203c239fcd230f5e0a5445c444f889e1dec57e47058e0a34ea2f9c5f3117d1cae05f85888e0b03446c2470181a20082360c40b0b11191e2a785628be70b5446245e79b2200322bfc57107b5159651c82d513fd12ce23e8b1e80f304d403c44ad88e6345401080d307e112362378b70886f17b45f98b4708f62d5a1d2c07518710d9e3fe880b08fe1ffa158c99511ba0a3c3f442ad93fe10dc46e429194520b544f74267952a11ec54f418597ca07dc0f981ed18c505ee05d858882df166c569406b82fa022c03584ac8283262423f898682770a447404137859624fa09ac2670842099c21787da80b7018c20e801308de05bc02d85f5096a12ac0bd8dc480b7018c20e80130276018c02d84b30026018c02d841d091a2ac202dc05b045a018c09a8565030a0b2c53c850b0b3630b436289cd1a360b4c2f441358976016c0a0822d00c610740b7858d00260b2c09b813505620ab45f1897912c211642d985b50c02185468d873f0a4622dc4b9833f03b213e445584fb0b0e15fc3a842b1891a254a09ac2b100c6016c0a0841d0026) (ReplayFast.packedGroup 6 0xeac005808a821f043c0ff8c76821f320408781fb18e5043e643855303c6011c6388043001608fc04e80c118fa043c32985f90cca1b64642410f9ad20952060c23f0732138c1dd868b1be2383434c409f874e02ca04ec04718e2010c24e849f018101760238c7107320eb404f400598fa31cc11f8099072a32241d383ad18fe32140028d350c950016021800b02a231c4023805d18b62d3433d8e5b1b66184c04e8004821b055c6b24107815e321a060cc83017b397c64240af98ee07d405786110bca041c6dd827b053102be0468c0518ee041c35a40a7847e010c0058e0b1c1a012404ec27b01e102060838dec80bb010c0058e6c801300243248332800b0014027404983ce0274002c0050395010e6448043017e00745cc8b970a9e137c3728c7d048601240058043011602340868c73017a31bc040839d0c96053463880470bf6316a024c043021a31cc0f78c86808704346398d2b008635ac63e4043821a31cc06080a718ea06341ca8043017a31bc02e8081015e2e5464483ad074e321463f815508920bac0e98df50c4a199c3168df1009213942738113021e2d341b28363053e0a941ff85150c31029e05e8c6f014e055464283ad1911029e1ca810d18e6010c05e8c6f00ba02040e9862d191202bc00d83ad074e321463f80a70225090e1b88c7e83df002c0f481ef18ee02cc62d414b87363202086c0c1048631f402280bd18de052c13f8c7902a609ec02e808119020e64311810d02a6020400d82a305b2029c63a4243829602fc5cc8b970b1203b400e84f105ce322211ec4f10b11052e5cb8b99017e006c0f081fd1911030604c8c80814f0a6c10d40819912006c0a5808103c22e645cb80bd017e09fc63c8afb014d020612183ab18fa0e9c63f82eb075a32140a58081015e2e645cb84df065a19dc6e6823d0536044c0fe80c118dd08f60a5801b043631d411e824518ee31e413f8ddc8487052c5cc8b97017e153c0fec4ef0b1105866af81970569052e00d800b18e608fc1218c8918ee31d40a58215175e152a0a5cc73048e31e400582df19120e9c63f83ab18fa0bac1d68c85048631d41238c79010202bc14d82ab18de044c3158df11a71029e1228c74813b079c5a5409b8776321a04bc3ab0166002e640800b073605a4642400b813a320404c809b18b6029c0ad8c71012e31f40058c730086052c12381d30b8a05a4642849d02f20d2c1a28c828137026c053c05d02c231ba04dcc810132026c0058c730296321c0f78e89048e02760b38c788133026404e83b48137137c044854f1911025e640800b18e60e640b3815b18f231c4123809d012e316c69a85fb03de321a04bcc8107320584637805d0296002c639804302b631c404e816718f2091c6fa8df102d2321404487990aa2025c64183fd0662137c2a68c88812f0d34643868118f5002e005815b18e1002e1db814b02da002c62d81fd190e31dc04d816702c205a463c8c6f190a0174640839b093a154c3ab875d0eaa38a42fa85dd0ad1002e08083b7001631dc0fe8c5b02d2025c64286110b8a056c0538c70801735a400543b598e2011c62d400b8906002c63e819117a23222005c5d718b6025c70580410906052c0b38c79048236ec64384df02d232141d08df500160ed204bcc87076e025c0fc8c76812f025c35a4483876e175c62d81f918ee321c04b84830c1a1ad2241c5d7076e05a46428c5b03f231dc04b804102ce056c63c8c7101de1f6c39484830c75175e0fd83b7810a0edc33c8c5a876f056c63881010f22078c1db80850cf10ede64381f718b5029e0538c80868b056c0828c7085cf0eac1a241cf83de138c0e740b1815602c2053c0990202175a04fcc85190e12741dd40479ade011c641809f069631f204fc04719063534642834d18f632246398c87014e138c17383a1065a37c434580b1074e320463f800f18ee027c2a983b6808f32046448c87014e011c63e83ab016135be01880a703f601626b5c3ab191135a604f8c80829f053c6b2c27f18f103e613f872b01f11e5e6418361020e16bc3cd40ad990e154c124816d015a015c1a58c83093e04140f987969a7b10646424799873634f23cbc7990f2e17d42b485dd16dd358e69a81ce8c77053c120863a876b07dc19683b51bd92f360fb8c86809719c45e6402997322e5c02580238046064401480210ce231ea6a9c1071aa53536053815f1a9a32226a9ce5f190535260b480f29a730cb469ac4e3190d34c60c881fb03bd2ba604c804e808f011c1758c7f19120e9c69a4047808e3222195c19115d1011e05383991a620cac1fe8047190934c66988d35814e02c2698cdf10d160e641d68c8509360eec0078c768777027c2a983ba9a5f0e9c1b64d2d8e5603ca695c1ed190d349602a83589a473614690c03b01c1345e3eb8983052629aa21bc5e90b3610da671cce1106e2422486ca97085629ca41bcce1057625f2419c9f705aa28c2204c4090b111e8648b82d5123d1e76148842b13ea0b54517437794f621d4066899485db0bb41bb477f8efe1e7441b80cb10651e7606380c912191dfe3d0877f019a1e72670c2bf0572247a65cc47507110dd61ba8cb906f632021bac37d06ea31fa577c3ab15dd337e2ca859903220702577caef09e6007c1a24cc3988e2d821dbc375076d211e3c3888b0196211a654cca90f21)) (q (ReplayFast.packedGroup 6 0xeb470c8d61001a0d7c194800302d602ca1edc2cb13fd0eee2938c2e80df149c03743b78a661cd21dac58b19890e962328af48743005433e439b8b3216221cac03b1b010e462a2833d1b2505ce2368172824f17d409343718fca05c4438436586b632e21b1c47d14d10c961b18012862714fc19083131b3e161c26388ff064a39421b1c54313710d162ca8c3a8683167428085350e250cce1ac868506ad0cc6261894909e90cbe2c78c0e865b256c2d842eb88ba042c45d42e188ca1d0a057c58f015d0ad619f83c7083504fe2cb813e855717d423684b0854f14945ed42a584ee038a151c4d30cae090a150c52713850a7e25e84ea84530b0c03384691a5208a214cc5e11b09095e18b8d9e84ab2f5c2b4424788e20fba122c0b700d1090e13482b904e908fe23184fc82c7058c1704209893639620fac2950a1e0a2c3e441f18aba156c2f141ef818e032c43241e9933213346b9801701bd079e20d80ed17c1078641a82bb10a9074e16182bd124907462c78b80839f005c00d80e0839b035c06887308397211c0e580c9019a1eea0e5c7f5018e26aa0c6c3710715061e103804c82f30c144634175817627720b2c2a10d9d055615e861b0259046605c811882a3007c10c414f88561c4a0a6c2ff06dd052e29d85f51a4d04fe2fa8b9e823b149c5ac4113949a06c442d410f860a3232086c1b3020f03b40104103867e2d3a07cc57108ce303a060c4c9068213d205ecea3072502be23380c9181d02b605680c90196212a056c88f018e26ba053c0a7110a031c4d240a78192032c420409d9b720274217843115d9027e4098b72813b36e45948db9085a2bca04dcb1b08fa2ce204bc09710321fec20f88088133059408e4097812e12a43f8409788561fb2040cb9d1cc901861818a4e809b14945a84049862a1e9a023c3c302e9010e103826b05aa0aec1534041884200a61df830508ca0f6a011cbf508ce118c583401187222e4c583400b8ba617441c440098a860e92003c7c105aa1f3a002cd610715000601480071b9e008c0008061011a001462d8b99172e002413d800b18e600440f1825709ba31d46b885891ac6105c63e4011801631cc0028c5b03d60042014cc8100c20e641cd8d3d18f900460058c73001209ec0038dcf0046137463a8011005231e40e884df1a863222014c061004600040558c7105562b4c09f82b100be32a2008c00b18e6001c6e7800904f6137463a8bed0001002e0308001000a2e645cb8c05191213cc0fe840b06ad0026005804301e1001e021800b01e2008c0008c81015631c403080091906103c642849d000e31cc31b808d000a316c080814f02f10026011800518b600040038c730c1a02ac638808d00862e645cb8103009a025a003c60d000a316c0f58023000202ac638808d000a316c0808dec800301840038c7d083232142088c83000a316c63b800118e6029c3458c810736126c04d400798ee0004639823f000a316c0f3806107f2001c3068dc31b9e34d40e68011065d001e021800b01e2001462d8c77000231cc0f3806107f2008c046827b000e32142078046800f08fc0028c5b03ce008c1d0800902a231c45ea8ae90092001c36986408013008c0468008800331dc03083f9004602340028c5b0082010c00580f104fe31e412081f1013231f4040860d0052354c0808c8518e20e840868bd50d1200045744081813231f40028c5b18ee002c02180f103e209fc63c824100c20fe4011808d0082370c6438081015e320c72f8c850742043437840818016010c078806107f2001462d84df03b2020405e87968133001462d806100462e645cb8411082e320c11e810681030e846e183308047010c005802301e50186021800b01e5011e0408c828047320404c806118fa011c6398023000a316c20884191906321424d80a70d16026a04cc06118fa010c00580f30832052c64240099a6a0022030cc810046011c639823f000a316c0f38d69073234d42fd404f80a221ec0e040479902008c6b4800518b601040058c870aa6022c1ca8047191206441d683a703c2321463f810d00c209fc3ab8c78808f321c023833d18f9011e26f8395000a316c0118553001632241d683a7190a31fc6f48df10d160eec3328495030e31c2011cc77190e008c26f80470046002c2718c89041231f2011cc890016008c0454047980a31ca011cc81000a316c1d38c7f075631f46f48e5b0c2619ec6d98df100c20eb464283950132011c6398023179a013a011c00518b6010c5cc8b970045025e63d805d8322012a023c00518b6002c3a781cf0cea31e2002c00b19120014023805d18ee02b42a2808a80bb3204023800509be025c63e8c8900160e6404583a700ba31fc34582eb1831011e64380a918ee07cc0028c89013e31cc2778c87015231dc6408553012e31f41cc84df008e31c40058b99172e02741dd868b0d1a37c432883310cba0fe407c8c78813f025c63e809f190d001604b8c7d190e34c46398005013f021c05481ef18ee320404e80c0800b025c63e8c871a6231cc2718c89008e31c4005810f000a31dc04f8c81011631fc1cc83ad05d632141968d3f0cc900166398097190e002c0f4808b000a3202087c09718fa321c6988c7309c6043c2a880ad18ee07a446b40ad821e099204bcc89012e31dc0898c81008e02b463841139912) (ReplayFast.packedGroup 6 0x1ace70d8280824302dc09046ad954a1a9e2828aa08d3f1cac3ff469b83b224ea34cc05d06a51a365f78467113d1a2e1e688148d1306b46b38ad30d0b02e407046819a2a091a2fcc4330bf119f62fa846d096919ee15d88388cef081c1dd4675840e1dca333c5f71a6d020603380808ccb1b142ff87728cc70fd432ec3cb079206cc0d080208293056c07b41478292051a051c6690145195e0ea80208c4b166431246099b56018a0acc1590c11194e1df8421133d0b861708bde8ca314b45be460d86ba1832187c2b7181905660618ad2829305640a44247861e091a325c0d70e01192605b80f28c830efc197463b877e101231bc0db11fd18d623287128c6311ac38a462d8b6e1142315c4b909fe1342312c2c70295188e2358c628c37118c389461985760af441d46178a7e0c842388db48c270c6c2208d410ba2174c5c74611803a313a306cae70bf72e1c28c439993660e644de447995262a7423c8a868bcb143446e45d788fe2a522e2c58d0b1e2c322aec53d0e5d120e2d5850b0905156e21f846b07ed154668a83f48a832b2c6494097813a025a244c9f115120a2c467432b878629ba0fdc45d14dd07064fb8aa7051623520a1c827109a0a2c43a404f806207ec698800f009e337c0c88143065602dc2268021067e1224391414380620704261814286570cac6c285df18a1127e2a18188809f07ec0188cdf0692003c698848900ba02dc0278d308913160c70984f483bb108421588ee809f00c40fd8059010e337c0c881dd16be017405f895f009d120e5528ab30a1e236a226c0b71c8a03ca0afc4b502be12aa221c3e91a950e763f3829313250d7e210844280570d7c30b802a873311fc4da43978b2e1aca1bec89b0e1a0132019c033064d0dde752846708ca220a1b9c96f12f207244b942a3815a1e2c06687be8483090415187cd08421f12151c423085e2852120c7c3140e10a450840bb8b12361405d804a841b0e747348b4c814b17d42368569071e0294096418187920f2c61b410f88ca0c14743810e825b0e3c75083888237046c56f853712dd046e29a8533128d031e4bb896f0a562d92039c3cb00e5009606380250baa046c0c08a9e823704b42ea80c7023504b6063848306e629ec2f08c43018e120c553837314f604b42998240825b120c063837715660dcc53d85e1025a2ab452580c3041a140c1be420d825a031c55684b9043a3514151820c86fb305446e4377818e0dcc2418a7b025a2ab42f082d1004a21ac1068591056e0ddc55384ff18722f921bbc5e1018e0dcc2418c4314f50dce2ea8373083a350421680c70fd10dce10680c705a20b3410e85d503020f4c6a283770ab63092164c17105910836241820c859310b431842678b1a2f62106c2cd018e265205ec5e10bbe02f2096c0c7059a120c4ca8025018e0b44241812d059a08746a28a95153e042c106837714f6099c60886a70caa090a106c0c7090608746a2812d152a042c0128a9f05a22ec42ef82c9041a2ac2164c591056e0ec42da42418d4229aa106c5270a522a9c53584c312e904b62ea82d1018e35ec43a41238aba1bf2063c2d1059a1784063885d14960c7457140c7825a031c14987d9018e0b442d582cd059208742158122825b031c0128e66818f08341668025018e0b24120897d131626242188171025a18bc3618b7e84830b343d7420d859a0b4441e40c7804a0b44166820d04820dcc063883c86e703fc3db842b0f61031e06380fb059a08343d740c784820b34106849f018d08361688e37041a09062f080c31495083616881ef83de1f620a9c5d50bbe15a2063c2c905a20b3442a897d018e1f3a02fc45d0fb900960128c3301660b441668ae2804b009420e8551004a0b4416682c90baa087423b805f0fba29bc217811b83022a5202fc11b130a1f6402f829314f5046e20e85d50b8a175415b811b0f9e10bc0c08d4482370f0422c810b089a1a9c35686550c5e017c08d842f0f5e09a4066827482370ddc3f48105025902ae233810b0782198c2a04045808a2152046c19b03520082022c2d51099009616882cd004a02cc5718c32804b175c21c82d1059a17842ea80e30bca1224243841906fa32dc25a804505920b4408d8ca1043a05fc6a886f905be32f404680ab18be301c0008399195e00940a98241072e08341b98cba86fb0b2416882cd0bf605b41be45fb8bc2175425a40a7814e1fbc06687b489cb05fc25a437d86fa127c06384e4893f26243d7863113090df62fd849f0f590dce1b9837d06d232d21cbc379072d17ee06380c912fd17e61e38b9a872f0e5c10645e5887215422ebc43905a20b342ea85c59a8213f22aec6931849048e27e855d152a29ec1bb8d450fd2156c091455d89fa0a4c3ee87d90f9e11641e080cd07ba156e34d8635048515462f085d50955153668d8bf28a2b163c2c8898489fb20f43c1829310e913ce273852d0891139e46d8993051e1f9a272c0cd0fb112a671c8a9a893f127c42c80cb0f01127e06680c70fa112765528527155d126e24d881d0a4e208a039c07301bd126e296852510350dc61b88a9a890717540c04449931a1f8414788d4882f26ec55342e18a660b82091c45902450a7e2d1829e87ff116449042258a56089202dc4cf00b5018e2678062873b0e746d1435f87321a7a194c21d106d02ce1e389688007))) (q (q (ReplayFast.packedGroup 6 0xe3e280805305922a3a155c05305562a8428488d483c3078415e82c3123d0b6e00f8019037d0aae280850f11ad09fe2348ab884231dd42ee84390956057c243871482d736c459b414d8bc238a2094c36705260e62029c6f100a605ac2418129029a037406a8731055609fc108833f086a0d3a155c27f067e10d439b834316be0d3a0a6c12900a605ac241814d04fe0f1c21a838e84ff122c31181110a8a1c320a6c12900a6161c0a686af07e610d4245414d80a6161c35785830252165c18e8dd301da122a094c16b00a61bc4094814d0422037406a8731055601641a98d6104fd0aae02986f1029a037406a87310252165c0428dc90b7a21cc696427f8b2e01641ac83e704fa1622108c0dd01aa1cc42cb831507d208442c483c51b92016413e414d829a014c37884830252111c0b5840104fe0b1c16d865d1ace004c68c427f9b920aac13f8c3c855710041f18663114e054e0a98d84829b053402986f1063a0aac1c78585080d0e3e2cb85890b960fc2155c3e511f9053602986f10906161c2008315029a04a43788ad3071d04a6029859702d6120c094840b081e0f9c1f683eb0b121724713800d1ac20aac1b6440f80a605ac241840f0a7611c43558315072612bc247cd6106a5103e02986f1081604a421a816b0906165c0a6836d001a16241f183e50cc6103c2b18281009e2bbc1a9440f80a6165c1b6800d02d6394c696440b8de2014c26584c90d86120c14084ef13ca3612094c053056a04a40b584830816103c1f4844d889a0d62207c5971b1e16240a68a028817014c15a81290906165c024814d06da00342c4827f080f101c68a427f863a00c41ac41298de2014c0b58483099604a43a186a70bba174c13f8568880f076c5e5440185320fd21e8c82f0a1e227a1cdc5dd1c650aae1a984af072507f618e81fd06b108f62cb8d150b1100be18e8359005e0fda0fec02f07e505a60278352829b151419e8169029a13d20b4c5450801043619c83d1047902c6473842511d1014e0b584830b5602c4029810d0a8a0cf435384f50252103c222410d816204342458052821b0cfc0b481db00a602c40b58483021a13d439f85991bb6123c04281fd1ca606cc2a0805916be0d4a0fec33f09ea076c71e81fd0a82101c455410d821a014a0b4c05301620aac0b4849085570cfc27c810d867e03b420788ab0e61014e058816b090616ac086844500a6151419e86a7025213d2029c0b10b560434222848302d61bc415581db02520e6c241816b1bf227942b184f50672014c2cc81b300420ebe0bd8d8480a7097c02981be87372bbc027835685570a04155838f9b921b22155c483016216ac08686f1055605ac2228599071e16f434f40538b32005c00a805300960d621c7c583099213b41ab834f115612bc01980590a7602a42b485d316320e3a155c4830de205ac08684f70ac609fe13f8e5301d606cc398427f81e62ebc6d7412989e213bc1ab88ab1c96158a086c48302d60cfc076810d010e0d0c2a283af0ac6132439888951b7e157c2e9836f06323842086c48302d6043409481db0de20aac277827f08160e6a1dcc4af06a50e6e07680ef07360b7c04585c90b9a2d7c0068d230bb60db2155c599067e076c0768df901820084077808b00a61a620fece3d0b9e07f213fc33f1d8216042c288ab0a8104a6241816b021a03bc421410d867e09fc1a18545075e158c26584c90252043444a427f8b7a03b439f8599058e1c8c15581db004209fc0fe83b91a450aae19f80ed09f21cc4077808b00a60aaa13fc0ef04fe27942b18baf139902c6241816b0bb21d5437880b10df213bc2a28aef092635f437a85990eb9124e2a282c70f0a124a37cc0b10f2e1be23aec75d03f91bd65af800d06a612bc37a438d80320e32058c48302d617643aa86f10bea151442280b11c521784371cd85016e348a058c0b10dc615746d74797890605ac2ec86f1058e1e063c082db0e9d1e063348dde8ebb34b405f808507a200641798e3a8eaf1b8c258475589061dd40b585d913ca158c29e8e530de21d3e07980b71b09176619f843906ae0d3c2ec88ab0cfa00cc0138059079a03040548e1310291d0e2c384c90d860fc239ac53b01491c562fa808b1d96158a361c0dd0d851c362fa8087183d0586140866902c11c0622c845f14911bc60b5873e8d9717d436546ad8c962f1233ec5f50a76049c12a867c82d705ac252c1d9067e03b447d8055055700fc1a9416b890612940ec86ad0d4e1acc0b5899112221bc44c3898d0f5e1c043a582ab107a02bc4c2470183b21a9c37886b30bea211403186f99afa0a02378c2ab0de21ec421489a28de3108421787b28d6709642ae462d88de05f45b742ab8bea18c4088862282d7120c0ec86a7094a162c71a82d30d6630b412c8bf11d860b6c0b58ce1055638a455b84550c591ace02b86c88d4f151419e84fa894b1a9c35681d9130e129435989888d4f1a9c14987da8d4f399c0ec842505261acc3ee44838d4e14042858aab0d4e120c353850b17121ab44c946d9867e2d8c0eb80ed0042015401f83548da711fc5a446cf8a6e08a2361c0d5004102be1df80ae8d6711fc1e1828105a626b2356c1d90d861aca353caa50d5a1a9c28888d48d4f26ec35386c3835a069c16385990b7a07641d08c370e622532356caa50a22235435686b583b2) (ReplayFast.packedGroup 6 0x4862888509155502c600280530986048402980050162130c18d8353067a07f42a584f683fb02c402984c3163e17240ed823d03721cfa0eec8070a221e52058c00500a607f418f80b100b20d24043854b1b2502c62d58053000a02a422280b109861654172869f00a616540fe831f09860c3400280a9016216ac22282e50b12076c05f802081632c9c28881dd016107f602980050152130c2d5844506b204860188059009e2f2427b40a9867e36540ed8169014f03b4624407b868e0cc2002c05300f606d4002807b0d661cfa03dc053015206bc02980050a7202a4089872f03fa16bc29c8b8d00da16ac076801d002a1cbc12e87750bea165452283a7075a05cc2f3807b1a2e029c6458961091a378415b81210606097c23289591819097e2d58d17121614a45a0412182420a02053c5ab1a2e162c3a580e309fa11a4053800106ea101c033871d125a369c23f890f05261e8a0fec25d0a72044c1c8808b81d6022a054c0530a7202a4002877511461cba054c0530a72001439785f504be02a46ba873f0b2a3144261830d1a7604a43fb84b10b9617841d7412988720c1a002c0530a7207f40cf8113002a001418d8d150252034c47f412980a6001429c81fd063606bc0d58113002a067c68a8a09003a0ffc076866901d60fd42f08b3f108604860fc804f0ac60b9c1a9400580a607f40d581fd00a614e40cf8113003a0484356836900a614e40fe8113003a16ac002848b06de0c4c2228097002a04a468b8d071a120de464e802d06650e2e29c81ca824307f402981ab0b5e014c0fe81af0b560da4029853903fa044c00285ab088a005403f8183024213f21b4c0530a7207f40e5c0ed0225029e0e587890926029a189c0530a7207f42d580050b2a3144261839103b21a6c0c6836904fa1a7a0fec05306260e2c59a84c70e7e06e40fe438b80a61cfc29c81b9034a104400e870507150cce03d808706650e2e39f8053036a06e42d5800500fe0c4c0c18483088a14e40d28411071612b4090c669024112b61f5877d0a121e1a241c0530a721cfc0dc81a501da1046624885b0819101e34985b707c224521c5c09f0a12101c1c584310f25101e215864c87172c0428488e8862716ac029853918a21cfc1868d3b031a28240768445012e0b9412bc0bf12bd06361a4804f1b29001629c83170ed2095c2628005035606c4089818d082232e4189834f01da0e8a189c3170ed200140d881ab04ae13140c684110626101a0c6c539071606341c983a70ba62e2a002c257098a0c5c3b48539000a06e40da8483095e10447028d611971120e1c5818d112a37ea208c0770f7a248a002c3170822101c1ac834f095e0012203c4070889104630b831307fd101e12b84c50b06161c2ca80ed08222a4470243ff816e00ec06f43eb852a209a0fec85b016e03ac56981df108502966b9817a80a7029402983eb03f9014e052805303fa0e0428082ab8fc60a4c4c741fd814a07f41558053090611ac2fa8623087e057c71582539d86191a052c48303fa0aac02986b304a6029427783ff0b56162c5508a73126201e45318a8108ca14dc1df89bb178a0b3c06186531546303c36e871f0a46101a1ffc05309060aac0fe80a509de094c2fa86cb0e5a26ec29d846f0bea0b3c3088d37180a13c2052c253090607f415586b3095a02942d58a7310da24c403c87e114c62a041618537015d029633e853b014a10741ad8a7310da1f845408a8d019211fc1ff44ad84a6120c0fe82ab0d6610e433e84ac8ad320445c884aa895b162c539886d12621f84531842f08ce03241618537181e0f04546425384a6120c02981fd095a13bc2808a7514ca2a0c18280410d2e180432c8aa889e3000c3ab4253890607f429d85f50e5a014c15584ad0a021acc3f18293131e166469b82e903fe2fb44ec825289df11bc2fa84390956121c31644ed88ca21fa256c501090607f415586b300a629d443789330a6a0b0c2568a83084202bc3f144ad80a6140424181fd05561acc49982c30a6a119c21c867d0fc6299421780c9060a0742249c52906ba3ae2242c6cb0a76217c052440f809e0d52205c931080f0aec518440192660aec51943e78746390a066c2c1019a0cba164c431084a200a11fcd73185107f611f8a97059208fc15587e103fa2a041f383eb9b8e0e044c643e788fa10c44368d8b0d721b4c54641fd83fa11cc52580db137507f63508a63086a0f1c3f08431030621b41498171131a069c498806703f90b2611f8a97059208fc5398dc7131a0b1c41f42c9847e243411f8a97047e0aac2c587e1146229cc149845f131a069c49882bb05922f140618a8d0782303c1e2c70915450b265188a730fc221b41648a8c847f1404029823f15310e3e18584ac847f140415580530b161f8c218823f14ea0e3c541847d0526263c0d38381126621bc29a8171058612121c7c0530a021f8c21883c5055508fe02985010fc608fc149898f058e28ec547423f8a02014c54c823f071d0f8e29a8be8847f140415580530b161f8c21883e3150611f4149898f034e0e04499886f03c214d411f43e38fc610c41e2c4350d420f1c5328293131e069c1c08933030621bc033817103fb32440fe807e871f1404029809f0a020aac029858b0fc628cc53a845f071e21bc149898f034e2f1449980c30a6a0aec60783c1151d)) (q (ReplayFast.packedGroup 6 0xdd600284ad13f10d266a186ba85d314ec3508471062a0f9c355418d874622620a1c003000a050c2848421031908461ba8826838321bc16189328287235c14589f8827720cc2f440038286000c1c08406816b0aec5174041867e10d41e382451495000e0a180050006165429c876907222eb4186836b00821cbc007827d03821232020c0030ed204ea001c407000a058c00281430082101c05a80050286000c22a8211158a17d4174884508ee0d2400385eb0e3a1984021c0430f810d261468115822a27ba108c5f5102208440bec54502f90106020813b910e000a020c0410286166c0098003000a0ea44fb834902750fa619c834e86d3067435643498bd21c7436386db06d104ee50d845f141d01060a180050026000c1d489f508be0a42001c143027611bc2fa80050082165429c839117061dd44228ddd0006178c0e0c2cf0c05010600281430276101c0fa80b5038217d40b182e9108a11dc0208307051a0cf63e782bb0f3d010655b858b0afa1a547008833000e0a344f889ed008227ba174c545067a0f420e0c439038102d62cc85f50a761b2c3968d3705d2151416e884516be20140018339016907d600281f513a5070619f81d70d5a054e00e83cd00d104ee2d7813b0382054c5d68303035e16ac0028bb9159a275424b89cf06920bf41ae87f282a7050c009800502a60ea418341538286162c0e08ab7002616cc30085b51a3616b400285e91066050c009800505220ea44f6873d13f504ee0a1801302760b3c0a98bad061a1c120a9c54b02a50f462b18ddd09f507060a1876903810da61b483030cb10da629d8cb906b614620e0c013000a0ea40e0830793c60aec48b41c1802600144fb89e313f6245c08ec2070239054e0a9828b0a52233446c88d3188222c20a9c0050b16131c26f851309b6176c5fe82bb0afa15e42d7899e8287101c2cc815308aa050c18381c10bea111c21f86230826057c12a817f1c561c542e4805706b20d5c1f486e48383054c22a83070382272a1a3c50508c611a4502430782a60014114c229051a1e0c23387d88453213423389ee8287054c22a8407028628240e082290c4635d42e74229937e143c114846308c220a2114c9bf0a1e0f4423488e0838314ec27b414382a600140a187690451050e0a980050b56050c0e084670a1e233211ec46708ca21f2114c307051608f20a9c4070c2206bc00285ab0286054c1ba82c30ab1054e3088bad063e101c29c81a5082200140a98229058e250c05c8ad28453162c3088a090ed22eb418185af080e06bc00285ab068e1224329871d02862b142f4836903e608a20a9c61102a6101a329c6930b6e365c48a42298b1617cc3d0828b12aa08a44f64153835e2eb418f8539034a104472980b702a51936146884c8bb317644944647867e075c42b8b3e8c23101c002816303c200142c582a10b6a197c2ff86110542278c4fb89fb122e12ec103851a8c5b0a340034611851a010e3f2879f00861f3a2edc5db1232149c48d45db8a5614d450e43a9851a1f643ef87e50f3e31043e74163858e058c1d445d99452010c53b43c5944e010c53342a185420f122e7c599087e188c23584130e5e00bc33780d50b920d641f48dd28a9700142a585f28b0336146d78d208a97143c419452985162312289c005117a143c4f44505909e118442944138bea188c223846b02be1abc61981110826161c4cb44f7862a1aac1c98bb3091d13c66ab8658860f0c1c500846910a10c1e2338465109d08f61838467047913be5f7868d15fd137e00289190a1e22ba189c31506261aaa26dc005141a143c46044c7800a287428788c28963167c2d08a12895b0a343f144838a8a158a226c85717ed112e2a1839688430a3445f4407800a180a201c9311546081c51843ff858624c21e7c937057628da066c46701990d1e0d28bad098616541a1834705ba2d7c2c483cf00950d1e2de8bad007e130c2ca8346875f0b1c6f2816382c6359a1bac2c311610da62f985e8869322a44e743478ce2324a199c5f50e590c4622c8a8c8277001409d430f86222fea0fec2b9118906363c885090fc502a618d89c70e4901ee1e580a880a711846ff826e800b014c03d81af031a001428281fd131d0016029807b035e00144c9818d852606340fe85050fc5095e2328a6483fb01ec002805303bb076459d8e311b2906360028b88824304845828461157d048622f87488177205c58284310ff102c6261869a815306c40cf802080f7014c058807b01522dd418d843f089902a62358c4300a501ee002807b024207f203dc73f000a014c03d85c90bbe257c054825709b605a419c876680f70ccc28888cd000a014c39f81b9034a104405483330a220774261840d061a06343b481b500f61c1443c836f02ee285c18181a5098616544af80bb077a0c3a199c053000a1cfc05484c3081a0c343b48303036a137c26783330b1607cc14a87050f521fac367878a8667166c47a88eb0a26077447883c108b22f3c36b847f0d22370c20186a30d62112a198c31702e60c4e6b0834e84af130c6ca84f7067a152a0eec1dd11ce10a43c941dd884210bc0ee407b80a602c400282570b8e172c03d82e484af095c029407b80f612c2183c8df08d220aa11ec465105102c600280b1024208f212fcd850bc2154211ec005016207f646d850511ad) (q (ReplayFast.packedGroup 6 0x1e0c161879e87d321341618916878b24ac1618866870b2a6c53b82371509056601982b70006069c0ac81d783c209241e281d707090f160ec8d85050203443fe4385870a06bc2054249926a0aec51a415982b204d420e8ad3033a06b468a86c306162e6a0acc033056e1e040d385c3000609241f481af078a016c5628a7315020efc0ac43e987020f160d781a70066000c10083e7056e1e041c2424980660adc3c081a700060f14124806307d22b142d886fd0d4a06bc15b8a6314e6359c0848bf915190fa60d78aa2849300cc15b878100060fa41248ac505c224a41618864878b2edc0d38033078a0fa60d783e6878b00cc0d3820100060e165628c94868f1b1c6d4424990c60b0c4934201926a0b0c43841d78b56075c1c0807883af075c15e8dd908521e0a0ebc7cf085228aa08fca35057a21c208ac7df08be1f6201ec671007a0c9a019c1a7035e080401940f3906614d43d0404184921c92019c0f30b32047c02081150b7a18940198ab7068e16f409a81a30c123a7a019c11f01e601040194115808203cc08f85f5000600cc08a86cb026a15140eb860b08ee21141144115956e0d1c5628003026a16c437e8661070a04521a3c003026a0d1a1c2c5d908ca0e12019c5f5067e10e41a783570066015c29d846d024e057c6a743a98b320f1c61980b301aa2052020c11f01e601041894385878a249a189c3810489075e00181d6848b11ac2fa843f0c4612ac7158110823f047c1228313002608a2189c245023e0ea41c242458b56047c18982c7048a0d7e3238096862709142d5890d05da14d41f4411f823e0e0443541d785420d1a08fc163023e03cc001858b048a152c0eb85b3091e18046d489fa823f047c122c2a100060ed208fc3c701e616640eb811f058e11320ebc41d06262ada08fc41d0006162c2d9848f0c0227ec4fb8ae706060912079c55903b20a040b3811f045a16640018dad0996075c079869f003602fc25b83f306be166c5638aa487e711543a1841d0b3616c437e86c707e62a92265c55903b20a040b38dad023e08b42cc8003099615441af869f096e162c38985b30b3e18042698b2a8aa3075c2ac44cb8ab2076414081671b5a047c11680031796132c0eb874f01e6178400a80b70e86154420e83030e2635642cf8b2a8ab3047c60b44d18b3203b44e844999606118c44643f3896e132426584d10d86328a1d7c45708c6225a120c86d08ba2a3208fc11f0403075c0ec828102ce1d3c16382de83af2d8c0768c368277107425a8096823f0fcc10085ab023e045c09d8241032f018c4fb413b826a018c55a4117859e0cfc0d68d67075e045c0cb88fa823f080400185ab023e04ec12081d70f4234720ebc00313f62b142d582410b621bf436d89e30cea27da09dc951158a000c09a85b10df6346c2d6813a823f08042ac85af0402156424c843905ba000c08f862d19f9047e19f81d70432000c2e7811f085e116440645cf85ba253c2178459000e1f4c3d2820719b5126619f81d704320b7400183850932336c3ce883305aa16b451a4559840208b41f4848f0ab227ea2d7c9ef08b227ca24cc8cb093227241038700893312641038a3d08ae28fa1c2c9d708be0e1224cc4991605130626087d88b5b168464a43f384020fcc2bcc2c70d110fce100822907e50cae1958a6c87e70fcc100822d000616ac24789fb0ab22b1412087128ab3000c2c58b8506062f644fb448f8b1616d432f828d00850fce100822d0e820fa62c585b70dfa000c1d4848f18cd0d1e562871284030e0410082b503021c9215ac19d04930c7418586c31a2a1aba100c22d0b32000c2c5834703b20ad4140843502ce1d3c6d68d2d01e617842c380d507ea0c0c18a834d0402092426b8557137e304a1a3c003068e08b42768ac510d61c4a1a3c41d068e0ad60ec828102ce36b45e584cb056a1d3c2f08742856b040c4a482b4868f08b40ce841d068e0c0c1f483f3035a34521f4c3e90d850fde22a83ef0a520fda122c33f078e09145bb4347883a15641a384ed0a950d1e2c58579068e1bcc50d84310f9515e62c5828d13961bcc3f245599b1e0124294c3c90d8514460098ce28a1730744c64421943203c2203c0130815000e203800500061444294850b08421e3a285c1af000a000c285852913ed010623580408a971ee440042e388e60b8a294c0030a52142c55a44c188561302294c407035e000c28889c48a330c241b4451381ea15ec1e58dd48007000c00289fd051a000c3f344ed878e10d4020833f0bc209146c244df886a0ad21afc35f15e210bc4034033804e04a421c833f09be00ca247c48f085610c43e1414382862aec276450f8a1e223423288808a1f119c2348abc8a0b263c160886e87731a8423883150d560e4c1d183b889ef1b0c6c241f5867e23ea001c003080e13dc0fa45018dc205aa0fac1b503e913de00181a7080d137e179806889b70d5c1ac8339064d131e6dd820089630d7449644ad835e180a0d1c1a31572116c57b427f97862a5a11ec23d04fd125e2ce84b0891f1f1c2178a0a8137026c23d8b2285c7036c52540898a7634dc522855f01120e9c171800c891314ec184848f1971104e28088b68823228c3ba43ff94ea10bc3f1427f84fe22220a1cabb1115000e0a18003035e101a001c00306e90f9e1ff886c86eb00141ba850115c9) (ReplayFast.packedGroup 6 0x12cc0b785ea84d7295450f8b6504d6186a312cc4116c9186e52a8bfd12dd17662ec89528c3305bc2f443a1874203d2308c16f1815181e23382908c0720943ea8bbd0f550e6e0c1839a85870b0c43a43758fd20dd438c45fb80ee15622a9c5530b5f05c454f456b8006008c2d744c78ad6131a0e9c1d30dc515666048552873716342368bdc85f70cfc1a941d3833a06b40e980419a2a01020e9c1ad033a074c2fd82fb03fe36143618d1506160e6c1f744139066104c2b24355897216b217dcd850b321b0c68a830b0ab20bec1aa45fb9b0a10d42bd41d39b0a074c2f1c0d501e9074e0e98d850bb7035461b830b066e0d3a0e9c1a702c610d422081a705ba07842458003031615942598bb11856074a2eccb1517fa290a2e7c0030ac9171600189eb0b5f1f543e6826b0006001c3d587d5103e20942c68bfc8b5b16346b645a18fba11ec3ef456b810a098a157c8570cfe0aba2a9c64d10e9125e6648553199911e6416832e8137026c23c41d382de380a055c1d30f1a125c40787cd0ff602ac3ea45458a220d7c00884370e3a1b1c34985b70a8a0aec52c4559886a0c2c19b83548aab1b1c21d45458a8a155421d881e8aab151421d8b4316a61cec586440f867219c420784f8884310840604551860a2c5a2a2cb47184a2c420b5c16b0a6214bc296894082d705ac4b6853715b905ae29985351289026e0b5809b09fe1b820b5c09b09fe05aa288c5310a6a2d9a17dc33907460bec03e85888a130e8c178834e89a325e45b68a5916ba28946208b168983068435640e18b9617240068b5f01c1074e30c81d310c107160e28d84895b30a4345802089330bc427b4497901211fc407409181223692070c39306d9006600e801901c1123e2fd8da887a72904103894a868b081c4a9434188ce116444e433d88fa2c4a195c4ff0972043a189c5f516de057c36a424f849e297c22e886283f707ec4324311862229ca07cc0f90e250c1e530830514e10b8e2608431085e29c20fec1fd11710a9e24c845f08ce2282150cbb515510a2e37f833c82b3119c0ac4287984a2a32127c46908b621a20cbc4cb0856010a0acc45910d1045e1038a2a816b25641954089861e34ea021c0b5125d000e4ab80430f82010c044842f13de022421884290086000c4f8811713e9000e04484310852010c00189f113ea27dc2fc86a1060627b430689f2824f11dc093404380860a340ac82a70f3e1f643c183f30a56119c0cb8603049e123a0cbc043051a1e0c0ac87d908ce0a9c1f98003133a1f82021c28d02b20a9c04480030f3e14ac3018197059e00cc1ff81af0fc236a43628d1b0cbe17fc291804282b3056430181af032d056614682a700061f8415082e302b217e41818ae70d8a0a2c1438d1b0cbe17fc3c887af008600cc16385230fc5056617182a7051a1e7c3018197070205643c187e300be180c10f8313182d0b8e153828d0f3e022400187df084a1f6c35087d708c22b6c3d7838107e62672153c603034e065a151c7390019022615187c10546022414a88be854702240cb424f858e06945698b3f03721a120f7ce3703dd08a606c80d310b506ee385880b0011065e14589c4811306ec4fd84ad0111045e2358c42811306ec24b80890c0600cc48b89f7109a0fa44fc834108ba27ca044c603035e06ec04481170c0600cc0cb891713fa27e411489e2822f02240dd81e30006087463387030df6181c68d87450e8e093c4fe4089854611bc30182cf022e000c2fa8089068a10e462940898376045c30182a3054e17d438389ef006627e42ce89f700060b8404489ec854f180c0d381bb00c606bc4fb42a38c0606bc0dd849700260c1c15186030066245c4fa89ef13f227dc22f83408547180c1718116849f14941538d1d1b4e093c2aa41bb83762542052c0a501c102b615180ad0ff10df64948a7914ea061c51441bb895a06ea114c20706f906ee55a84d1092e06ec001822882ff17d41a484391022057c0bf42298a4e0f4c146822907e60ed2268cab5092e1684031828d0f3e1f3c00386768953249c15d8a26892f069c30141bb929e180c0d385a1022e000c150828d156a06ec25483f3092e01842fc44978c361f7a0ddc06109a1053607b81bb0af6056c0a68d84822f045c24b80030b621bf42848603035e27ec3638da913ed142608b8497000616c437e8603051a1f941a381af156913460c08636895319343c1446d977e2a5a226c5110e95063e292818e888714b431543b785e6110a187c4c5061d0d7e2c585c4867b16342be41798a6605e207cc56b01f1053e22f814e82cb16640b242ed8b0e1d420c7c509031d075e23283b6822f00cc30140db86e2149c5df84a8818b17d438d4033806616ac0ac81a7022e031420e81d703c2036c17684cb057610ac51740db81b636da0ebc033056e11b40eb85ab06bd075e2368599078e1132062c117034e00cc2e182b70006134400982490702031208bc1a702b200cc0eb84d10e0e045c265842f0679045e236811689a3069c0ac8033056e0784236864683af069c0ac80330b860adc00181d703c2092438380c5899606bc2058da9192a1b342b880c4899724a415d8a2883af05640eb846d8b7a13420ebc033034e056415b864682b300cc15b8003034e05640eb43c5878a10a41f9415982b2069c0098033056e1e041f4828d07e7))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc0a98c37045e30a20ffc0030046107453d857f0bd107c616385ce82b7026c00f82c705ba0b3416782b7062a0c6c276816b000615944f5839b0c21026e00f85d51af6007c2ef81af058e0b7416682cf0bc20adc04d815b000615241168565186207c45d9818903fe0ddc315860683ff10fc42e851283e3056c2a4801f058e0b7400181d38aca0b346368277042632cc07e860282bf057c272415b8136007c2ef81af058e0b3416785e10b9a0adc2cc8003045a15940e2814706be06740d6815b176606241bb85b70e3a186421c833f03a612b20adc01f035a178416382cd038a051c001809b059e089c055c56505ba215c07b808502b617ec055409b803e06bc16382dd059a0b3c2f082b70136000c2a4822d0aca30c4016810f90ba178c0a3402d80061594011810f0b6e2ffc01640f3808a0a440798341082603e42b241d38bda1dda04dc01f059e17840e282c7059a051c2ef81af0006008c268835f0aca08b415b86110ad6060c19f85b30c020cbc16e85cd0b3206740d684ad05f6026c25b8bb30b5a13541c9849714d616bc1828890838b09dc00f417d81ba0a720b7c5670041058e42b8558828f06041fa409989e2181a015c4cd0811007e2cc81d3005611bc00f8099018a058a04cc02b0b32007c00185f505ba02640a580e90aca09440ff872c8133361400f81ad034e02640a3802b046206bc0e983810b32000c2b2819d05ba030c068815103fe1cbc2e48369022219c41a7841d02de0d7c2b289e1021e20b454a83dd0d22346c3b585ee82a3094408883530ce226041ab411185f2008204ccd8503a6034400f83810056051c0d681af034e0b742fa846f0b3202640a884ab09b604440ff848282a3074c2cc802b003e0b740d3814701a202642378003046215940d681af02fa07fc12881f102a20f44177898082fb05f42b1415183a60d4c19c8368813311bc04c8e29054612320a3c02b003e074c23781c51021043e58a84cb1622300c4a9409988de38a43fb809918a9007e00f82af15a501a619b84390c59007e0e98369003a03d4001802b0462159416e80690a92007c21c81a719fe08643018105038a333a034c1a700d206bc1d040f1857628e204dc1f909f62f24131406983a63614068842106d100ae0e9802b034e004a021c28714e500ae0e98369034e00ac0d780e903a60b74034802b003e0864021809b00060e0435d83d3064e043c17783090c7e24fc16e8d0319ba326c67a80f1005a138460582231271043e0e980690056000c1c082dd0086007c10c809b021e12240ff8562821f0b741e98327065e24fc6788cdd188e03c42d1826a81370e040608097088a33fa021c1d300d200ac00183810aca0a440d789b71b0619ac079841d05aa36140618407083a221c320402d94ae25cc5b48b5718822882015c02d061201a401681d3034e010c087830f05ba3afc681802b0136122c680402b861e000c16e83370cd600ac3334121897213a45d584d2821f000c2b2801d0cd603d2015ccf502a233746788381065e0fe401583011b0a0bb4061841d06e500ae1c38011086e33ec64d871d0056088c41c40f1962a0d14521404380d20ce4110402d834e0b7401682ef035e010c19b81d300d20cd4087838100060484078814706c109ae18284a91815051e1a584c70922051a090c2dd1a05043e0e9838100d20a4416a8299034e22dc1c0883304d613fc090810e84d70a44419826b021d0a66211800684d7117c1838d04821f0dfc0874043867200b601682dd008600342cc867081e324fc66084d1065e13fc200862a805b074c1c08069035e0884078836103a6069c034822106a600741c081af01e219ac0164221899213d2078c0030aca0d7c49f82dd19e2069c66184d1039209aa021c06905fe010c27a866b0a12069c178806905fe010c27a8353035e007433581d3070200b620e802c8087074c1c0835b00d206bc07881a7008503c617f84f48087000c2b2835f127e288c268826b0c56010c1248c69152900b6245888705ba00b407880c3021e340c0a3c09b1a01043e0b58833052222dc16a84b90c82043c27f83ce821f190408784a881e30a640a3406983a60da40e9806901e20b74006859905f103c617b836880d3074c034822101e214ec28c8cb8865f295450f896f161a18945a941d18b660744606860107ad0c9e2df89770c0d03c650c81d306d2007407842218ebe03a40e9836905e20e041d38353069e11142a7804f07f501a603480e9035e0b74697800d03a60e04110803f064e009c17985490b32374a110cd85035a0344110816909f21522110c7310a9101a60d381d3065e0e04697857100aa00b4271819d035e07fc013832705e6000c10c8565044201a404b422185ba0de46728c9904423362271c57103a60cbc6978381009e138c04b82ed06020da2271c1af07020da416e8573000615946798cef19fa33542718cc28ae7132427c4571865e0d5a1bcc2dd0f4233dc67c8c9906f2249a197c1a7083a074c1c081af06be3614001813d0186159449f8407181615c42b9832f0bb1101e2038545899609241d284a887a716341e943738a8a0dca16ac9f105aa28aa316c309069d181e001856504d50d06303804483f70d0457e845d112105660ac81fa8c57000c2c685650b6a346c5f9862a87a7163c60083d3161118ae0018aac8c37) (ReplayFast.packedGroup 6 0x10a014c579002f01a4014807f002d01166e48280802f018403480290b32005c5e280d1186e00ae29d8309066e32e456a85c719a5005e03080690052000c002853b0b320d2400b814d0b32050a00bc017063201540228353041600aa0a6c07707260c246a380db8b3236142e6823f186d0186034802900fe018204fc0dd0d021b0a030c13500d200a429d80610bea1dd42428a451a6e0e9c2f34061805201a429d8003000a16ac22280450b360d2404f818300c2036c668409f978a034461b8309069e0e8c65c406183c201dc1da8455054e13bc0308b1c8053000c0148381013e0f1c0348ab703c205ac0a6841d0252035410b800502fe05f422a885d061630da0bec58b0b6618040be417f830611b42018cc682fb00144ce8bb5104210c45aa416b88d605fa0adcdad001905361c08005030610d4668846d06e2166c1da8a4f08aa30e204fc06900520e0412280030052027c20e838103c22adc002854b029a12e40ce81ad0b5a0fdc68a80390251027e0018029070207840028ab7049e0ed2014c599000606740d68029013e2f14061815b083a01a40b5846f06d205d42fa8811066e079c12a834f0b9219c20b5c00502f9056e55b800502b605ac2a2840a82b7001455b81c0813f000c01481ad156e0014034859903c2027c0bf81438b9617840528d84813f050c43b809e828705ac287823d02b6050a014c003000a04d42cd8ab7032e00a420541978b362adc38981a3005316c437e86930d8e32545da8b2f15c200a4587412b8bea177c2f0812a82fb2adc443817d032e027a0becab7080e05ae0b5871280570cdc015409f813e0d54486416b8ade16742d68aa082571dd45228e2b075a38a200cc1cf014a006400a84cd025501fe1c082e880d300cc034816b00fe10741e3812904ee067406a85990d8605f424c807d009505f61e3841d0b320fbc2e581f082d706b40ce807f00d2107468a8129007201a40d6819d1a2a01fc20e800302521b0c123816b07020f140028b9b07ee152c2d684b9029904a61258d848177035406e8599004219c40be4069806601fc20e8599026a01a42de823f186e19c40f84069800601fc09a8129178a035c0ce81d3017601a448640bb800601fc09a8129178a067406b81d303fe01a405d41ff800601fc0948135178a067406b81d30392027c034c06906d107260e481c70eb5074e00281d30b860f3c2058401049212a4247821f0961074e20e8005045a07fc0d1817503a611dc0f341ff933607fa094c003000a01fc116812903c205640ffc5ad09720ffa0f8c2f9069d074e0b5858b0b6e0ffc0e8c71d1cb1054e20a84aa80ff00cc03f838102a607161638ad3033a03f20a9c00300fe0e04002822d02a609042cd81c482bf10fc31887f702bd060674584d280ff00cc001807f178a030c0c080050087018c63386fd0d26010a0e2c5b1192a1bf436382a0830308b4001800503020c442cd85b1192a1bf43638bb5168a116458741c183822cc40d141c184ae2be20c0c00502a7054c37e8cbf0b622a84200856f0b59054e3638153079e102c21d840080ff00cc1168003000a056403f859d03820ed203fc5b100fe1c4a038c0711c5d058e25c84ea82b7167464a41538b1616da0a8c37d14ed05361648a98825329cc21787e082333964590871c821f30941f08305159d0406161893881e703cc0cc80fd967e02ac08c40f39aba39dc08c40f18fd216bc43a40ab842a39da04dcab1043e24e204cc70b0606110a03fc6fd0c9e0f9c2aa81c080af01d4184849e808b0c64692403986161b0a016c51112f214b44b7401f81e224e2001c09b003e0b3416785e10baa177c03f81af00061cb412e802d0259009e0138c5d0202329a016c85f13c9009e07e80fb18c1000e04d80450072009c001854701e9000e0228039004e01fc00f82c705ba0b3416785e10baa0adc2cc802d0006015c0ce81ad02a1000e01c801f059e01fc16382cd056e000a01cc07f0136114c00f85e1038a292c2ef82cf021e02640c18045059a00e416382dd03020fc420e816306ce0dd204cc1f1003d011603f809b003e17542ef89e515aa0eac522402d808a0a442b28007085e0324079400380060d7c193802c80ff026c03f801f059e17842ef872f062610e40a6407f8156007c2ea8d7b059a0b3c16382b700fe0c0c0018023035e0d7c2b5832f064e02645ad8b15085a074203fc01f059e060c2ea8d7b0156026c16382dd059a178415b81af06be071400183270aca0cbc011857d10ae18f40d6807f0e5a1ef458e407f800601fc5358c09115a1cf444840ab803e17546bd809b058e0b7416682cf0bc2177c15b8a0909da000c2b2810f073602ac193831513d616dc38e861a821f1cbc21f83128157007c2f0810e8137026c00f82c705ba0b3c2f085d502a608c402b80ab000615240e940ab803e17542f082cf0136054c02b8231059a0b1c0ad800304ee06b409480aa80af015c1a6815e82b70ad404d4153803e17546bd801f058e0b7416682cf056e054c0ad80030a92062c2b28c310059056e0a9801f059e060c04d82c705ba0b3415b8315063605ac0ad80030a9217142a98cce82b7104c2b28007139620cc145828d18ce10c44fa4153835e056c00f82cf0006008c16382cd0316026c18181f10b9a0adc2cc835f065e16e42be85b70c3e18f438e8611067e)) (q (ReplayFast.packedGroup 6 0xb8453b416f859a1b8a01cc435078e00ec27b803903ce0cdc6ad8350828f03440dd41459a220a540b787de804b00943714137899e14b424e412f80060e740e482aa813316ac2cd806d073a0aac09a82e10b62345c37e86c70131042e368871d028d03e60f782c101f103660d4819b0121028600d81d50ffd02461c780a080e71c942ad85850b0e0f2c1e480d90cae2f2a024c43f00060c546c7804900e6127a03ac07505a211d45dd809102890396537845714e1024605c80e480ff16ec31c862f0b6e1c74085813700fe0aa4240812f02ae0b5c048419783ca1d6a0c7c59b192905fe5da854d0d8905f646a82950fc105e64c382c110cd048e0918c6682df10943ed416b9cce262a0afc7af0862262a0aac3eb0f05053618283de82631c74374820912d503fe08280ff0261051e72c83fd0eb1050e6d085ad060615dc4e0855a827b10bc1da413b8792091a086c33f021902be21180ae827302743414137857a0baa096c5a506c504ae232817882372d044c8411188de1aa46ae410f8b621bf437d86db1a360ed415b85c117a61dbc291850481fb161c11488fe81b7268c06789a681ab0c7c18683da817b0a543f287e3031e1f9a055c4270645016e02d88dc814b167c196409d80061664347409b933a2ac2043c5390e5d003e257800f0475020625382ac80b7016c55940778cca36a2030cd550dbd005e00b8b6480b7093449c40438bca2aca01ec2cd034213da005c00b116a14dc47140358cde12d200bcb690a062412005c5310a5e22ca001c00b002e0b1c0018d85016e0e0a019cb07060a2b5a00cc0b70ffd005e00586b50005002e00b8361002e10f400b85990016000c5e280d701a206743ff804f1af6171c08886988017000c01a800b002e06bc2cc8d7b0b8e0062005c0170066166406a80dd0ffe07546bd83610b8e0fb40054035802e00ae6138d84802f00ac0d781a70066005c01a8087005500d602d8aa6805700cc2cc8035007a0674021802b0d59010e00b8061034e010a01ec061006600d400b8003034e2f140d780c3018e020401e8097003e01dc53d403d978a034401e87fe81032acc49c8aa7155a28e4558843b040e1992021c1af14f62a5422c804280ef004423c4061870200d6019859900c200d40d7819d035a1b8c2e680aa806b018401a81a703c2005c0198077018606bc1af80c7090a008c04b857d0b6a1a54351809b014a11e404e4077806600d40d38d85035a17842ea853b0abe350c03b812d074e02f2030c1a701b600d201ec1f9066500d60d38017007a018401a403d835e020201ac035035e005c0d38080806b00f413b819d006606bc06e8471002e15240d380fd0ba2057c01a40fd802e01042fb848b0966315c1cb408183f6010a01ec081002e069c0d7802d03c200f2040c033062a0202055c23f0155036e1748032815717842ef854100423a1417a8388814b22444498237114902765798afd167a2c1a04dca43148e08dc529400b82de002a040c471028d01fe22e815480c31a84019403d86be2a9c0fd8ab31aae277a01acbb1008500ce2cc803300c216f45698bb706d2069c0d780d1006a000c01e82f9159205a43ff40358066018456981af034e0da45db85bd0b3200d401e82f9002610e41a74035802e01840d381af023600cc56980c3176e16f41678599026e359c009813900fe00d430485f50275018603083610b3200cc00181af178a0e0406b80d1033a018421e87ff009e35ec2e3803d02220d4a034cdd71bc20512030c1a700662f1406181af156e0e0400b801f06be0184040893f0b72187c04d8369066e2ccc034409b883a29ec0878aa68103007c55b846f0872020403485f5060612ac20c834e80c300cc1c081af002e1fa40d38bc50186018404e809a80c3005c01981af07022f1423780a500c22b045b740a58066005c0d381af07022f14061841d0137007c55b89e108f229ea034c01f156e2784034408193c20202019c033010f069c0e24061818600d2019c0330cd6021c030809a810f018400b83770066069c0f085991b0a177c2ea85cd033a06bc0d6811b154e08fc06d804b0a820cdc25b80fd0b5a2b54043406180660f1c21a85db025100ce2cc8061006606bc0558d7b0b8e175405280151a4502ae4b380338066018404dc2770dc500ce00b81a7027a01845d380c301ba00ca030cd850baa35ec0d381af156e36140f0801700c202ac1af8377025612cc04d85b703a2330a07ecab703c201a2055cd8500c2005c0d381af156e06b40ce81e104be0c0c095809b93d601a6553858d00d1018600b81a7035e0182040c35f0b6618045538081198610ec04d4033833a0104019409b8aa22baa043ccc315b213fc2a840818b7216cc30f860109aa15d425c83df162101fe4f08b0d15be2cb440f8b6516c22d0c1ae8c23097a1a5c34886150d46147c2908bf880d3355c26a865909722da201ac035156500ce0c189eb020200ca030c24f0085015627f8aac80872acc553809b155900ce0198938806b2a9c03c8aad14d60cac53d403390ea29ac0788080802f069c00b4029872600d403b8389010e2c2a00bc1af006600a400b8ad3058e067403480fd058e06740558137002617d4645848704a500a600b82c7033a2b4c014838101f900a60018017058e2b4c6b380c300d200142d58029026e004c09c85f50276) (ReplayFast.packedGroup 6 0x28e42de88730ce213340cc81e905960442039c003004a12ec1e3846b0d6624e4039811c814302cc61981d9016e07d2024c01500be17e418180251566012455680550b46110c3628d1b0bfa03645f940498092017a048c5f50c460954223405f80be00945448ab10a4e16942c685d7097d017e02f801480e716fc103851b0dba26541348ad080bf000c0128a9508ba116c27e8d17062a01ca00ac025002a017c0088aad153e16342d18ab10a4e12fc03fc47b1529018e293858d0b662acc02a865080bf018c0128003002a2ab402f858d0d42345c558807d89262a52031c02500062a2400a806300be2a7c3bc847d00fa14cc68b86ab062a0d6c1d18a95069e0f0c689841d0ec501f60128a9f151211f42c684be80c700940018015153e1634559852d00aa018c65886a11a2e0ecc6104063804a0054559852d153e16346588a890c3a2ab202fc0251961015602a8ab2802b129400a40498206252426f401583b2005414082d3004a004455885270b1a017a00ac025002a2ac429381d90b1a16d468d828105a6012202fc5b51a3601265448e2d153d00565b180a108aa005468a8021016e0fd418a8732802b076400a87fe808f116454a402f877e1d943204025804a0014023800300fa055401782951162084429a8049119a119c09e4049804a011c001807d005e0a54108815500c6001402485f90606234404888d8809300940238003005e0a54458853500fa08440aa859b000a233c214871308ba2342017c047000601f40aa8063092a166c01280050b1a133c3cf87290e4e0fcc29a802f009216043ec82c708ce1f3c1da8d590b5a0f641ea857700fe1f72024c5f90606017c6ac402f804a1e7c29a800302aa166c2d5802f00f20122017c00307e6133c23580a5083a36bc01780bb80a21ffa052c79f0a6a166c002805f0e25024622e826680fb011c0018025000a133c1c08bc5018600ec028828105a601f414a88cd11a210bc091407d88a20d1c3f24063808e000c012800500c6055403e86fd18ce024414a843111a502463ef83f30fca118c4ce407d8b1a01f414a88b107c6234a03ec58d0f3e0f8c3ef4063808e000c0128005099e0e045e280c30076014414082d305c6319c38c86fd0b421a4c14a88cd184a2342023c025000a133c03e80470e96018c04880a500da1a1c29a83b5085e02f43d740a5816630cc06f801b038502462d584fd08d2119c68b86a100d9018e2d5804709fa00943a5807d000a1a1c29a8063012201b403c80f90f5e02bc4c34091804a1a1c29a874b000a1634048857d0caa18f40a180e48123009434385350e96001407689870b3e1c4a031c5ab008e13f422e89a0808f0094002858d0d0e14d4023806d0176018c21787af057e15f42d68d590caa15dc1ec827480c702ec01286870a6a00141da806319c5011e023807d000a16ac2fc830313421a8468b860d0235011e0128687000a16ac05d804700da01e40768987077e05040524047817601f42d582b1008e1074039831d01420242072c7af0852261a023c0250d0e001407687af130e296c37e867b12fa0b2c02389a0817702ec0368459134102ee03e85ab056201cc18a8d1708b6268203ec07d004a1a1c0b585ab09fa118c00280bb02be02f656d811a8177009434385350b5613f4231874b000a0e7a03ec00500fa0b8c0b580e5134101f6012868700fa02f4087815f057e02ea087c9a102d6001407240ed8a6a0afc1cf40e588f6182a05ec07d02d616ac23086a11a2d02ee002895d0606099c08d409992c60392024c025000a056464a8201073d0096024802501760b340d0887b0076051c37140258092000c28b8099034221ec01d80ed02ea10e40f380ef090e00945d7855c804b01242cd80bb0132000c0028025033a02f41ff81c911b503b602480030a2e166c05d80050b56069a05dc0990092027e0d0887b0076010204cc0490006027c2a185170bba172416681a110f600ec2cc80ed070213dc68a81550132107405d409f8092068443d809f0702034408780ec801f082c10d800e821f00ec0dd40ed8092000c00281a2813f01242cd80ed02de060c2d582cd034221ec0018599000a13dc04f841d192a0dc45f5838d08960ee42fb40ed8092000c0028517034601240018155059a068443d803b0b3213dc68a80990072051204cc4690a66166c0028c67192a0e7c37e811f0d8e2f1c15040498b560ac4024809901da042e21c86d881db02642d582b10d6604ba04cc0490b560ac404c8b63011b03b4046409982d60014155809900da10ac65f87030c1e16740028d1d01b3071c0b14099855616ac0248435078e0ac4002819b0352079c23b8119023501260248135000a04fa024c04900fa16ac1588b63014210fc0d4808d1a2a02dc6ea40498b3601f42d582b1000a1acc1ce852d009201b409a809909fa119c087404980fa16ac15886b3073a14b415584b9000a0364024818081b301f421f85ab01b20ac2024c07d0b560ac4359839d0a5a12e400284fd0092345c2348bb50d8e042c0bc85ac80fb001403e813f831e046a069cb6301420b4423981a90042034c051407d958605aa006c5f50a7a0b340d0859901de17e4235813f09321c6c16f800c804b10e40d081b310f605d402081e7004a03b424386ad00ae05941b6807c834f01e40ce41a38b36145c171819d992a))) (q (q (ReplayFast.packedGroup 6 0x3c016843301660f1c619846b002a039426782db013a2dc42e3803504f900b60728015099e034a011c05b04c2040a00fc8f3015e23b200bc2811bc235f4714400f81ca007c16681a1036621ec0118175005a01bc2cc8015004a005c007802f01a2192c0e68815178e0fec1a185cb009e23740f98279046a01a4070400f81ca008c016801f0a7a0b340d985990342005c43d8175002a00bc068864b102a2f1c007402f805e03940b7801e802f039400f81a1036621ec01180c300de005401284cf005e05bc0198043002e1e6c47c88ed085a0e940a388e480670fe45588da90d9a187c36285ff0a4e1fa453d8a9f155a10b439d85a3189a0e941068120805f039400f82cd034221ec01180150071008e01180e5003e0b340d0887b00de16640128019009e00bc222809705ca1b8c32581cd081d00be1c080e68047008c0378025005e0394037802507022ac46d486cd0c521fa454f8a89015621d2011c025002a01bc02f401f81ca005426782db0066007c5e2864b03220a04077801305bd007e00f8025002a01bc49c853501ca163426781010136008c2c082c7054a084c2dd8633007a060c3cd8ca9106223b446489050192081c652409b80de00940808033002a24e4072809b058e2b4c0798872813714d42c68bb10b7618cc01e88dc8067005407284cf014200ca02fc8dd0087140c556403d83e628e41128ab0803f01bc0728015004a133c01e8381178a035c028828105a6004400980c7003e29742d6871d00bd00f603780250202026a019c06f004a04042c689390a6a1fa454f8a8901e22ec42138b7a805b03940378599002a009426785f7007a010c1c08bc500762acc01684c10066141c28680c107f61c8c47c88f714323854027847b067500ce2cc84c1079a0684167838100661c8c5e385c9001d00ce2a48c59186a19c468281c9188d00b62678051037e064c0ca802d1276141a016c0ef0502016c267802d0bee155c26b86b705be1b9c084832500660ec454a404380de00540128043007a039400a80ed10f60b340d080390dc503b600a802500de098402d80f881cf006402785990d86122c259833b071900f601e806f002a039a01ec0e500de0094076810b01ca03ec43d8019059a013c43d859904160e3401e86e281372ec404d410b80de005401280b68207152467640b79566237405b8aac81f701bc00a802500b6098400a84cf1b5e01bc0128d49096633aa07cc18301e2332a076c381005f025c222802e81cf009402140e580de005415840d988be0efc2d2847d01b10026385800906060d6c17e406f846201ba069c0d310f60684023408d930a0a3c3ec406f811a0264037408d80de0394046887b0076068468a8381193e272a072c0e5002a01da072c36100de117c00a8441119a26141478114816f14b405b406f802a01bc046887b059a06844b3866b008e1b8c06fcd7b0b8e19ac43d8593039a13042c4869f05e60ce40b4406f92ce005403b806f130a0d84335841d130e0efc2d2847d0f5e036606c80fb188a08da06cc3bf094608e435e40cb96f603ec32040b78a1a3b6437581970aad01be05b828f002a03a427380770cd61f6c2d2847d00de1f9205bc01500ee03a426784f3119a19ac467879101963b145d181fd05a60582046c967011a005405b40d39b5e02ee37687fe816f0d84267843d01420296613858081432f1406b80d10175023600a84cf037901fe763890880ef234c4c5828f0fbd01560e7804783be006200ac003004a005402380e917c61acc0128003002a011c074876d17c6028451c8ab104b22a7c03b8aad00fe015203bc0e90119015625d8e590e3a1b6c3b982030566312c0848d1701ce2a52023c01500060094023876d156201dc02a8e3502ce0b4c0858a890cd2169435b8203077501de0128047002a2ac403b808d80062f8c5b1808d000638d41698a9f17c61db454480d316d629ea03bc025000601560508a39155a015403b40a185722652023c2310006011c4c98015008e2a7413989670cd629e43a68a8680ef170415b817f178201da023c015014202dc02380a51c6a0b4c14d821d0006078c012827b0f5e0a5c4c5865b058a05c44b3866b130a2ea44c340a58006264405b866b02c20b4c052898e808f005415b80d91af638d42e98167008e370433586490145011e71a82d31af6174c1b0841d056e000c4b3866b008e2c9405a89ad02f1036606c82d301be072454c40df84e6259c33581c914ea2e8c54140d98cd6058205bc0030ede0adc6bd85d312ce19ac02340a589fe2fcc328872081430054001844c80bf15bc25d8d770bd500be24584b31a19005600a866b002a08c400a80e90006133c4b38361083a026402f849b005d017e2c6813701422a2c53f805f14e102862dc861f0b6e1c745928c3f04de03ec53e873b14d9018e53f8a711d8a262a024ca7701960e12023c6690006028c05b8ac1127900be2c687d90fca1f6c3d784bb0b4a00ba00ac0a1004a000c0248a7b002a16340238ab10a4e018c5568a9508b210e405240bd824a0532052c5a3092612fc0938d1680c7005408580a0808f009455880a5008e018a052c4390d36040c19f85871292106a050c0251512012453d8ab1152a149c2c6805e80e72a5402fc5a508fe0572024c01500060094267859700be10cc61985f9156201242fa80a100e6) (ReplayFast.packedGroup 6 0x1bec68d87030c1e1bf436d86870562078c13d870f1cb2055c014811a8043000401e86870b56166c00689bb0b2a001400880410042345c29b80250a72258404883290c6a01b2012c03d0d0e16ac0108d170a6e0014008800d1376010463386fb1a360ac4054802500da0aac2328e59076a0afc0a04021807a00344dd8011004217d40248769074605ca010c03d001a26ec29f80110082000423785ab05620e740128317055601c408d4001802200f400689bb0d0e16ac0108d170a6e1d2c00284fd08d20ed4033858b0b7618bc07f8e1705621ebc05480e303de0002020c5ab056202a409a4021807a16ac00689bb05620044020839d00420ccc39a86cb04ba0e9c0454041804600f400689bb002216ac27e874b0d0e166c15880050a621c4c23380a900d9008e01e800d137616ac1588011083a008c0208134807b00f401f80108087233c4c3828f0fb500fe11882b0807b00f401f80b1007e004401e823117c602a43bd8a7b15622ab40208d1708ca01f2020c439066100fe01e80430a7200fc0208112807f00f40218539002217d401f82310ef62f8c0898775151229ec00e83bf05ce012468b8ab10c4e2a52024c539062e2b52021c01104622a2449c8ab30a6200fc53d877b17c601ca01fc03d0152004201ec011001a08c455340138ed2004a012c595007d004e0b9853f062e06340c440118022004c1584011802200940b54029853e0134014809509b9009601e80250a72072c0214041803a16541c8876909860dac39580eb02b50096021803d004a004422a845f188601b2012c0110b36010c01e800503ba0094226814f009229e40208a748093310c2ee81ca80870044021800512e2261a021c0110526010c3ed40418b160102021c425000a11f43054041876a16dc098403d802200ce00689ba802300440098a9e8053061c026820505b100460088029071600ca008c013132a00a4009803317c614e42c88a891272169423e803d175a2ab4558852b109212fc029835b00221aac68b403d9512164418b831b1a2e025c53d80110a6e09c2014c02900262652014c03d002600b40588013007a00b40c5859117c62acc49c8aad156200a451c8cb10b6e16cc38e86150a46177c0e54029897a0afc2988591030e081c36e8c1b0caa00a201cc31b007100f600989950b2200cc0098be30b2a2a2455989390a6200f4556803f83b2130c59d808f0d3d00f6029861d1a2e118c008831709fa00e607e89da8043067c0d8830f004100de01b851c806b0f044548d3306060d92019c013005b0034553402988c2115c0088a2d159e2de419080fd018621cc1218a50804704ec03d8ba0802b12845d28e588027164c006802d089219ac6bd85d10b8e004c261802318a1004e006802d089219ac6bd85c7089a17542e98361083a184c07484e7005214c403b80150b26004c05d402f811a2332016c66b01d200540168d7b0ba2044c2ea85d3014603ac32440138132004a012c7170e21004e012816d1a3e162425b8013005e0e64019858f0ada2c4c4d14033932212fc60d85a3122500be2c885b30c2a16e430f802f02a201240658c1b022e24aa017c7e30c3a1f6a012c025073230fc251858f0d7229d468d80da804b1644012402d81d20034285822d005a19ac0068a811c6a140468585a505a6380c2c8898c805b19ac00680e9152e08b42858967001e09fc540861d154100563358015153a1d2c4b38741005a018c3ef402d8a6214944b2402980fe22c2011c6f700ba1a7a00ac66b00461d2c0c1802d002a038c014802f0e2e0dc2017c48b164a32aa014c77f0a6202b200acd7b0ba6174400a8177064200a430b402d86c210744b38741005a181432285150b4a16e431080b5080900b6012858f0ada164419e89a2804b2c9461f401586c235ec2e88d9b002a1032011c74b045a19ac0068361083a2a5c1d7846d0306122c2808be7187d005e2a48cac802b164c1f28588801f163c2c889a8801b003c0728599002a133c00680170046009426083cd0e462f1c07785c708de1bbc0354025978a073406b80d10b320b6c0c98051050203bc6d680ef072a1b0420a86b70266024a011c00f01ca008c166809f0dc5008e00b800d001e03940378015004a133c0118581056e177c2ea85cd0bc200b401b803f006500b62cc802f0271008e2358c3307520f1c21985c7006a0b6c5b8827c802f003c072806f002a0094267801707022f1406880d7014206840618021089e2ac402b8a7b13c2008a00bc0e5002e0b3437180e5002e06cc006887b0032076c020800e802f01bc01280e5001e166400a84cf0202005c2c085df0b9a2ac453d8daf0ffe01740288037031200b2019ca7b15620e4c016c1d714d5008e05e8a6a803f1e6c00f8830802f039400a84cf002e361400c80dd00a1005e007801501ca166426785cd04ee36bc3ff805d0ab5003600780e500de166400a8025001a0e041678bc508de035c06180230342005c02180b71b56077c10582811b9619e200bc9030392241c06281df002d008e072806f0b32005401284cf0046014414088dd00862ac453d802d0b7a36444538560805b133c09c814b077a04ac535400d802a0394007802d0b32133c006816f0b0217542e685e105b60184017c5870b321b040a940238a0e008a006c01501ca003c016806f004a00bc00680b6805f)) (q (ReplayFast.packedGroup 6 0x4c3f387e108fa0efc29680cd0f06005415f879f001200b200ac0350059004600e8029003e026401280190056107400180050042004c01187e10fae0c144f38d96801b000c006400b804a008a003c0210fc50016010803700361f5a000c00501d200141b080010882004a000c0050006002c3d780010fc2005c01b800706c2107413980190cd600440114007800a007400c8003000e14b43d7859106c210743368026800f00c404c4001800600dc00587af0b2200340008015003a00642d380070fc600ec01e802f08c2026423187d700721e0a01ec5250fc900ee001800d00161ebc15f81ab0f3d00be002861d004f19ac0114007800a06ac3cf853100061ebc15f84c31af617442068591000e302c18d8098800f001400187af0356130c6bd85d1081a067c2c882d3000e19ac30980d50046026423e803a802308dc1df86910d3a11f42d4400b8042000e00080050cd6000c01e82dc8007004401380030f2215ec00540278002000c01e802e8017002c0a48026807b2b4c16382ae80770fcc25f4015802a006201bc0210fcd00ce6bd800480471f6c0088023004100c64b38004805f00442f9402d805a00843ee402d800600444684013802600843ec401380062334008c01103c600046ce40118022001401881e300020164042866b01ed00460c28013002200ac00b828903c60984115823300023a540034013830a00ac0f18001002500ae0748004801b0034010c00501d2006400b8285000a19ac4c3847d005600b45898021077a327c4c2402d802e0a14002802d0cd6261a016c019002e0a144c989830766125412d847d005a0f0c4c4402d884e0192015c41d00530d8400240238006233a008c01118d607ac66b401f8882001200dc3b30033007400089b1003200744c54019803a1f7c0018017003a06da00bc01d000227d400d800506c2007c213800101b211044f74015800a008c00f8001002e041400a8019000225ec002847d0b4a00a430989ee80531d846fb40158002007c00b8105002a0e044f7802501b227c2012c66b0009005e00b801b800a000400cc66b13e1005e0028023003e0004213847d0b4a128c35e86430c2618ec4f74015800a184c00b8023003e00044f689ef109a163c0648171002a06d44bd81ab0505005642683e9002a245a00bc025061e0014011800113de163c00b897b036a02241f489170036323c25b8d7b13f600642f8891d1836081c4f14017800a000400f884d02e200944f780c9003a060c13680e3191e130c0748016804b184c002402388ae00044f9401f80021f0200ec23100090036000801c800b0034002401d85061eba00ccad3058e34ec05c8b3e802b14dc754400d80060032007c58d001d004e3a98264802307b40fb8c64801b0004040400b81ee03d404286be800b1dc4000c001000a0034008800b034a17240538c50801b0004002800b001a000c00885830076069400a8013014e367a00ac059009e372c14040138a92083a008c00100160014006803b034a0054339400d8b3236140d281b90b9a00542a0400b800a0004001800d0cd6008a002c0010006002c0028011036a2eb400985bd0b8e389c5af88a71705004e0058011098600042cc8005175a0694395804a800b004c0008003002206d4130800b0032013c00e85c7041609e46bd8004803b130c2cc81db12be05ec29483b7021a0d4a002c00500b5004e0008d850016004426188fd034a177c62880bf1891004600080110016000c050800d01be008a008c00d00020044009816f0006029401140138016000400c81db001a000c01185990d860e342e38d8c8023003400080030056008a005c0010006002c5e280d10175002e0008011001606940018046801700b40008d850bc200440dc81a5004a0074014800b0626021a005cd850bc217542ef8ad3036a000c009800b062e00ca005c0790a2e0784017800b0a5e14dc14a87a88027004c00f4033831200dc25a40299a2a04a200ec02d00020044012841d0039007e49c805b14d629ec2c786cf10e9002e0f0800b005e007a00ecd850bbe06d456981e1000602ec014801d09b2004c70b836f00661044043403384c215240bb802f00b629ac6748ce706f6325a017c00502aa0ed42348516805b00040088025005a11140dc8ad3000600a426c835900b2013c0224029800636142e68599005100b60dc81a50636097a012c01100020094001861300a900a6376869e804b00ac000401180220002011c17d154d004600180d280030044000803e8023000403b82b1002219ac3098043005e00861df841f067900562628106802300040068448800300040d58033000206ac0068aa70cd600040d58033002206ac0004011802203a40164011800206ac0088231001a105a008c0010356003420b8025000200344b38361152e2a9413f841d004200440b683b314c601d43854011801a16ac54b8a81004611f4096801505a60042012c001035600344dd8a97150211b41d78021004710742138361103d00860068a810b4a2a5c23e808309460b4c35c8d1b019e004671a8aa0800300f4008800d137600042378021004617d429c872f087215a43ba4023807a16ac158800d1376008405882ab0d0e00142c58011073a008c68b8439015201b408d854908ca26846878493085e0afc3d74023807a16ac002802318ce) (q (ReplayFast.packedGroup 1 0xac0108007006e0064480803d0c39000601580030ed2001400040098006008400880030052007c007801d0132009400c80330ba200ac20e87af0046) (ReplayFast.packedGroup 0 0xe800d0012002c0d580010052007c04c8003089a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31726 : (runProg 6 (evenMask 217) (s31726,get4 s31726 0) p31726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h55 h63 h64 h69 h75 h76 h82 h87 h89 h96 h100 h104 h109 h116 h117 h123 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31726 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4870 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5454,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2206,Z6457,Z2206,Z2206⟩,Z3326⟩,⟨⟨(R u7 Z316 7),(R Z5008 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z5619 u32 32) u96 96),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨(R u63 Z2415 63),(R Z6896 u104 104),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3663⟩,⟨⟨(R u28 Z563 28),Z5184,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1706,Z5769,Z1706,Z1706⟩,⟨Z2668,(R Z7795 u55 55),Z2668,Z2668⟩,Z3861⟩,⟨⟨(R Z806 u76 76),Z5335,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1949,Z5984,Z1949,Z1949⟩,(R u121 Z2952 121),(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4894 u76 76) u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1079,Z5501,Z1079,Z1079⟩,⟨Z2245,Z6572,Z2245,Z2245⟩,Z3386⟩,⟨⟨(R u71 Z361 71),(R Z5038 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1458,(R (R Z5638 u32 32) u96 96),Z1458,Z1458⟩,⟨(R Z2475 u64 64),Z7064,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3722⟩,⟨⟨Z653,Z5224,Z653,Z653⟩,⟨Z1755,Z5796,Z1755,Z1755⟩,(R (R Z2745 u55 55) u61 61),Z3884⟩,⟨⟨(R u82 Z895 82),Z5371,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R u7 Z1995 7),Z6052,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3022 57),(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4944 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),Z5545,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2282 100),(R Z6648 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3506⟩,⟨⟨(R u65 Z431 65),Z5092,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1519 62),Z5715,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u57 Z2525 57),Z7303,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3763⟩,⟨⟨Z700,Z5262,Z700,Z700⟩,⟨Z1805,(R Z5825 u109 109),Z1805,Z1805⟩,(R u126 Z2816 126),(R (R Z4261 u32 32) u96 96)⟩,⟨⟨(R u82 Z914 82),(R Z5392 u109 109),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u57 Z2089 57),Z6244,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 Z3192 62),(R (R (R Z4800 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4977,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5601 u32 32) u96 96),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u62 Z2362 62),Z6784,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3591⟩,⟨⟨(R Z488 u76 76),Z5141,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R Z5743 u117 117),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨Z2621,Z7675,Z2621,Z2621⟩,Z3808⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5290 u109 109),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1888,Z5855,Z1888,Z1888⟩,(R Z2926 u116 116),(R Z4521 u109 109)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5415,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2162,Z6324,Z2162,Z2162⟩,(R u126 Z3209 126),(R (R (R Z4832 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4874 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1038,(R Z5465 u109 109),Z1038,Z1038⟩,⟨Z2217,Z6472,Z2217,Z2217⟩,Z3337⟩,⟨⟨(R u71 Z331 71),Z5015,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1402 28),(R (R Z5623 u32 32) u96 96),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2434,(R Z6900 u55 55),Z2434,Z2434⟩,Z3689⟩,⟨⟨Z599,(R (R Z5195 u32 32) u96 96),Z599,Z599⟩,⟨(R u100 Z1739 100),(R Z5775 u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2675,(R Z7843 u104 104),Z2675,Z2675⟩,Z3868⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z5344 u32 32) u96 96) u109 109),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1971 u104 104),Z6008,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R u121 (R Z2964 u89 89) 121) u123 123),(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4910,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1102 u18 18),(R (R Z5511 u32 32) u96 96),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2252,Z6588,Z2252,Z2252⟩,Z3443⟩,⟨⟨(R u71 Z366 71),Z5044,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1470 u61 61),(R (R (R Z5643 u32 32) u96 96) u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2487,Z7078,Z2487,Z2487⟩,Z3738⟩,⟨⟨Z660,(R (R Z5237 u32 32) u96 96),Z660,Z660⟩,⟨Z1765,Z5800,Z1765,Z1765⟩,(R u62 Z2780 62),(R (R (R Z3999 u32 32) u76 76) u96 96)⟩,⟨⟨(R u82 Z902 82),Z5376,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u71 Z2021 71),Z6080,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3034 57),(R Z4781 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4948 u117 117),Z158,Z158⟩,⟨Z1182,(R Z5559 u109 109),Z1182,Z1182⟩,⟨Z2310,(R Z6668 u116 116),Z2310,Z2310⟩,Z3531⟩,⟨⟨Z453,Z5113,Z453,Z453⟩,⟨(R u126 Z1535 126),(R Z5726 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2547 121),Z7435,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3778⟩,⟨⟨Z704,Z5270,Z704,Z704⟩,⟨(R u100 Z1848 100),(R (R Z5832 u109 109) u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z4369 u32 32) u96 96)⟩,⟨⟨Z921,Z5397,Z921,Z921⟩,⟨(R u121 Z2117 121),Z6264,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3197 126),(R Z4807 u76 76)⟩⟩,⟨⟨⟨Z270,(R (R (R Z4983 u32 32) u96 96) u109 109),Z270,Z270⟩,⟨(R u57 Z1242 57),(R (R Z5605 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2368 62),(R Z6837 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3609⟩,⟨⟨(R Z492 u76 76),Z5150,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u1 Z1666 1),(R Z5748 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u55 55),(R Z7722 u55 55),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3827⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5296,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5864 u117 117),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R (R Z2930 u104 104) u116 116),(R Z4607 u117 117)⟩,⟨⟨Z977,Z5425,Z977,Z977⟩,⟨Z2171,Z6340,Z2171,Z2171⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R (R Z4836 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4883 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1054,Z5471,Z1054,Z1054⟩,⟨(R u75 Z2224 75),(R Z6488 u116 116),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3355⟩,⟨⟨(R u7 Z336 7),Z5019,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1409 28),(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2452 u127 127),Z6942,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3707⟩,⟨⟨Z623,Z5202,Z623,Z623⟩,⟨Z1744,Z5781,Z1744,Z1744⟩,Z2684,Z3876⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1975,(R Z6024 u116 116),Z1975,Z1975⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R Z4755 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4919,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1109 82),(R (R Z5515 u32 32) u96 96),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2261,(R Z6597 u55 55),Z2261,Z2261⟩,Z3454⟩,⟨⟨(R u1 Z392 1),(R (R Z5060 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1497,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1497,Z1497⟩,⟨(R Z2504 u104 104),Z7141,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3753⟩,⟨⟨Z678,(R (R Z5241 u32 32) u96 96),Z678,Z678⟩,⟨(R Z1790 u36 36),Z5809,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u62 Z2787 62),Z4215⟩,⟨⟨(R u82 Z906 82),Z5380,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2038,Z6108,Z2038,Z2038⟩,(R Z3092 u64 64),(R Z4789 u76 76)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4956,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1205,(R Z5564 u109 109),Z1205,Z1205⟩,⟨(R Z2320 u61 61),(R (R Z6688 u55 55) u104 104),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3550⟩,⟨⟨Z472,(R (R (R Z5119 u32 32) u96 96) u109 109),Z472,Z472⟩,⟨(R u126 Z1546 126),Z5732,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2581,(R Z7484 u116 116),Z2581,Z2581⟩,Z3786⟩,⟨⟨(R u7 Z714 7),Z5274,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5840,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,Z2878,(R (R (R Z4437 u32 32) u96 96) u109 109)⟩,⟨⟨Z942,Z5401,Z942,Z942⟩,⟨(R Z2131 u109 109),Z6284,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u126 Z3201 126),(R Z4816 u76 76)⟩⟩,⟨⟨⟨Z291,(R (R (R Z4987 u32 32) u96 96) u117 117),Z291,Z291⟩,⟨(R u28 Z1291 28),(R (R Z5610 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u126 Z2391 126),Z6886,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3620⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),Z5162,(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,⟨(R u65 Z1692 65),Z5758,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,(R Z7775 u55 55),Z2655,Z2655⟩,Z3833⟩,⟨⟨Z771,(R Z5303 u117 117),Z771,Z771⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z5918,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,(R u57 Z2940 57),(R Z4659 u117 117)⟩,⟨⟨(R u28 Z987 28),(R (R Z5434 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2185,Z6408,Z2185,Z2185⟩,(R u126 Z3301 126),(R Z4861 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4887 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5483 u109 109),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u75 Z2233 75),(R Z6516 u104 104),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3380⟩,⟨⟨(R u7 Z341 7),(R (R Z5032 u109 109) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5633 u32 32) u96 96),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2456,Z7005,Z2456,Z2456⟩,Z3713⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5216,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u100 Z1751 100),(R Z5790 u109 109),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R (R Z2740 u55 55) u61 61),Z3880⟩,⟨⟨(R u65 Z856 65),Z5366,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1984 7),Z6032,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4765 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4933 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1121 82),(R (R Z5519 u32 32) u96 96),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u100 Z2273 100),(R Z6628 u55 55),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3472⟩,⟨⟨(R u65 Z418 65),(R (R Z5075 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1507 62),Z5711,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u57 Z2509 57),(R Z7158 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3758⟩,⟨⟨Z685,(R (R Z5245 u32 32) u96 96),Z685,Z685⟩,⟨(R u100 Z1794 100),(R Z5818 u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u126 Z2809 126),Z4231⟩,⟨⟨(R u82 Z910 82),(R Z5386 u117 117),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z2054,(R Z6152 u104 104),Z2054,Z2054⟩,(R (R (R Z3121 u92 92) u116 116) u123 123),(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4969,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨Z1221,Z5584,Z1221,Z1221⟩,⟨(R u62 Z2354 62),(R (R Z6712 u55 55) u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3570⟩,⟨⟨Z484,(R (R (R Z5123 u32 32) u96 96) u117 117),Z484,Z484⟩,⟨(R Z1574 u32 32),Z5738,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u82 Z2596 82),Z7656,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3801⟩,⟨⟨(R u71 Z733 71),Z5279,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5847 u117 117),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R (R Z2902 u55 55) u64 64),(R (R Z4447 u32 32) u96 96)⟩,⟨⟨Z952,(R Z5408 u117 117),Z952,Z952⟩,⟨Z2151,Z6304,Z2151,Z2151⟩,(R u126 Z3205 126),(R (R (R Z4828 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z5004 u109 109),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1337 u89 89) u92 92),(R (R Z5614 u32 32) u96 96),(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨Z2402,Z6892,Z2402,Z2402⟩,Z3645⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z5176,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u65 Z1700 65),(R Z5763 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7787 u104 104),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3854⟩,⟨⟨(R Z783 u32 32),Z5310,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1928,Z5960,Z1928,Z1928⟩,(R u57 Z2947 57),(R Z4713 u117 117)⟩,⟨⟨(R u82 Z997 82),(R (R Z5438 u32 32) u96 96),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z2189,(R Z6432 u104 104),Z2189,Z2189⟩,Z3317,(R Z4865 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4871 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R Z5456 u109 109),Z1023,Z1023⟩,⟨Z2210,Z6460,Z2210,Z2210⟩,Z3328⟩,⟨⟨(R u7 Z317 7),Z5010,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1396 28),(R (R Z5620 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u63 Z2418 63),Z6897,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3670⟩,⟨⟨Z564,Z5185,Z564,Z564⟩,⟨Z1712,(R Z5770 u117 117),Z1712,Z1712⟩,⟨Z2670,(R (R Z7796 u55 55) u116 116),Z2670,Z2670⟩,Z3862⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z5341 u32 32) u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1955,Z5988,Z1955,Z1955⟩,(R u121 Z2958 121),(R (R (R Z4738 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z35,(R (R Z4898 u76 76) u117 117),Z35,Z35⟩,⟨Z1084,(R Z5503 u117 117),Z1084,Z1084⟩,⟨Z2246,Z6576,Z2246,Z2246⟩,Z3388⟩,⟨⟨(R u71 Z362 71),Z5039,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1461,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1461,Z1461⟩,⟨(R Z2477 u64 64),(R Z7067 u55 55),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3733⟩,⟨⟨Z654,(R Z5227 u109 109),Z654,Z654⟩,⟨Z1756,Z5797,Z1756,Z1756⟩,Z2772,Z3885⟩,⟨⟨(R u82 Z897 82),Z5373,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u71 Z2016 71),Z6056,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4775 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4945,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),Z5549,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2285 100),(R Z6652 u55 55),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3519⟩,⟨⟨Z440,(R Z5098 u117 117),Z440,Z440⟩,⟨(R u62 Z1520 62),(R Z5717 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2535 121),Z7366,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3764⟩,⟨⟨Z701,(R Z5264 u117 117),Z701,Z701⟩,⟨Z1808,(R Z5826 u109 109),Z1808,Z1808⟩,(R u126 Z2818 126),(R (R Z4263 u32 32) u96 96)⟩,⟨⟨(R u82 Z915 82),(R (R Z5393 u109 109) u117 117),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R u57 Z2095 57),Z6248,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 Z3193 62),(R Z4803 u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z4980 u32 32) u96 96),Z247,Z247⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5602 u32 32) u96 96),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u62 Z2364 62),Z6807,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3595⟩,⟨⟨(R Z489 u76 76),Z5145,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1605 u87 87) u127 127),Z5744,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2623,(R Z7679 u104 104),Z2623,Z2623⟩,Z3809⟩,⟨⟨(R u71 Z745 71),Z5292,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1893,(R Z5857 u117 117),Z1893,Z1893⟩,(R (R Z2927 u104 104) u116 116),(R Z4539 u117 117)⟩,⟨⟨Z970,(R (R Z5418 u32 32) u96 96),Z970,Z970⟩,⟨Z2163,Z6328,Z2163,Z2163⟩,(R u126 Z3210 126),(R (R (R Z4833 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4876 u76 76) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1044,Z5466,Z1044,Z1044⟩,⟨(R u75 Z2219 75),(R Z6476 u104 104),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3341⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z5016,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R u28 Z1403 28),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6923,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3691⟩,⟨⟨Z609,Z5197,Z609,Z609⟩,⟨(R u100 Z1740 100),Z5776,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2677,(R (R Z7845 u55 55) u104 104),Z2677,Z2677⟩,Z3873⟩,⟨⟨Z811,(R (R Z5345 u32 32) u96 96),Z811,Z811⟩,⟨(R Z1972 u104 104),(R Z6012 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4911,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1103 82),(R (R Z5512 u32 32) u96 96),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2254,Z6589,Z2254,Z2254⟩,Z3445⟩,⟨⟨(R u71 Z368 71),(R Z5051 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1487,(R (R Z5644 u32 32) u96 96),Z1487,Z1487⟩,⟨(R Z2501 u104 104),Z7079,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3739⟩,⟨⟨Z663,(R (R Z5238 u32 32) u96 96),Z663,Z663⟩,⟨(R Z1787 u36 36),Z5804,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u62 Z2781 62),(R (R Z4035 u76 76) u117 117)⟩,⟨⟨(R u82 Z903 82),Z5377,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u71 Z2022 71),(R Z6084 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3071,(R Z4782 u76 76)⟩⟩,⟨⟨⟨Z162,Z4949,Z162,Z162⟩,⟨Z1189,(R Z5561 u109 109),Z1189,Z1189⟩,⟨(R Z2316 u61 61),(R Z6672 u55 55),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3533⟩,⟨⟨Z456,(R (R Z5116 u32 32) u96 96),Z456,Z456⟩,⟨(R u126 Z1536 126),(R Z5727 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2548 121),(R Z7442 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3780⟩,⟨⟨Z705,Z5271,Z705,Z705⟩,⟨(R u100 Z1853 100),(R (R Z5833 u109 109) u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),Z4393⟩,⟨⟨Z938,Z5398,Z938,Z938⟩,⟨(R u121 Z2119 121),Z6268,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3198 126),(R (R Z4809 u76 76) u117 117)⟩⟩,⟨⟨⟨Z287,(R (R Z4984 u32 32) u96 96),Z287,Z287⟩,⟨(R u57 Z1248 57),(R (R Z5606 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2386 126),(R Z6854 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3610⟩,⟨⟨(R u75 Z531 75),Z5154,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u1 Z1672 1),Z5750,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u55 55),(R Z7730 u116 116),(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3828⟩,⟨⟨(R u71 Z751 71),(R Z5299 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5866,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u57 Z2933 57),(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R u28 Z978 28),(R Z5427 u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2175,(R Z6344 u116 116),Z2175,Z2175⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4856 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4884 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5476,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2226,(R Z6492 u55 55),Z2226,Z2226⟩,Z3359⟩,⟨⟨(R u7 Z338 7),Z5027,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1410 28),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6976,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3708⟩,⟨⟨Z625,Z5203,Z625,Z625⟩,⟨Z1746,(R Z5783 u117 117),Z1746,Z1746⟩,(R Z2689 u36 36),Z3877⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5349 u32 32) u96 96),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1976 u104 104),(R Z6028 u55 55),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4758 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4921,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1113 82),(R (R Z5516 u32 32) u96 96),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z2269,(R Z6600 u55 55),Z2269,Z2269⟩,Z3456⟩,⟨⟨(R u1 Z404 1),Z5062,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1498 u89 89),(R (R Z5650 u32 32) u96 96),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R Z2505 u104 104),(R Z7144 u55 55),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3754⟩,⟨⟨Z679,(R (R Z5242 u32 32) u96 96),Z679,Z679⟩,⟨Z1791,(R Z5811 u117 117),Z1791,Z1791⟩,(R u62 Z2789 62),Z4219⟩,⟨⟨(R u82 Z907 82),(R Z5382 u109 109),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z2044,Z6112,Z2044,Z2044⟩,(R (R Z3118 u116 116) u123 123),(R Z4790 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4959,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1206 u32 32),Z5570,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2321 u61 61),(R Z6696 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3551⟩,⟨⟨Z473,(R (R Z5120 u32 32) u96 96),Z473,Z473⟩,⟨Z1553,(R Z5734 u117 117),Z1553,Z1553⟩,⟨(R Z2582 u18 18),(R Z7586 u116 116),(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3787⟩,⟨⟨(R u7 Z719 7),Z5275,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5841,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,Z2897,(R (R (R Z4439 u32 32) u96 96) u109 109)⟩,⟨⟨Z943,(R Z5404 u117 117),Z943,Z943⟩,⟨Z2136,(R Z6288 u116 116),Z2136,Z2136⟩,(R u126 Z3202 126),(R (R Z4818 u76 76) u109 109)⟩⟩,⟨⟨⟨Z292,(R (R Z4988 u32 32) u96 96),Z292,Z292⟩,⟨(R u28 Z1300 28),(R (R Z5611 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u126 Z2393 126),Z6888,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3632⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u76 76),Z5163,(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76)⟩,⟨(R u65 Z1694 65),Z5759,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z7778,Z2658,Z2658⟩,Z3835⟩,⟨⟨Z773,Z5305,Z773,Z773⟩,⟨Z1924,Z5926,Z1924,Z1924⟩,(R u57 Z2941 57),(R Z4679 u117 117)⟩,⟨⟨(R u28 Z988 28),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2186,Z6416,Z2186,Z2186⟩,(R u126 Z3302 126),(R Z4862 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4890 u76 76) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5490 u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R Z2236 u123 123),Z6524,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3382⟩,⟨⟨(R u7 Z342 7),(R Z5033 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1447,(R (R (R Z5634 u32 32) u96 96) u117 117),Z1447,Z1447⟩,⟨Z2459,(R Z7008 u55 55),Z2459,Z2459⟩,Z3715⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z5218 u117 117),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u100 Z1752 100),(R Z5791 u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R Z2741 u55 55) u61 61),Z3881⟩,⟨⟨(R u82 Z891 82),Z5367,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R u7 Z1986 7),Z6040,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4766 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4935,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1126,(R Z5534 u109 109),Z1126,Z1126⟩,⟨Z2274,Z6632,Z2274,Z2274⟩,Z3498⟩,⟨⟨(R u65 Z422 65),(R Z5080 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1509 62),Z5712,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2512 57),Z7159,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3759⟩,⟨⟨Z689,Z5258,Z689,Z689⟩,⟨(R u100 Z1796 100),(R (R Z5819 u109 109) u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u126 Z2812 126),(R Z4239 u117 117)⟩,⟨⟨(R u82 Z911 82),Z5388,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R Z2055 u36 36),Z6160,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R Z3123 u92 92) u116 116),(R Z4794 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4971 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1224,(R (R Z5598 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u62 Z2356 62),Z6713,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3582⟩,⟨⟨Z485,(R (R Z5124 u32 32) u96 96),Z485,Z485⟩,⟨Z1591,(R Z5739 u117 117),Z1591,Z1591⟩,⟨(R u82 Z2605 82),(R Z7658 u116 116),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3803⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z5283,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1871,(R Z5848 u117 117),Z1871,Z1871⟩,Z2908,(R (R (R Z4455 u32 32) u96 96) u117 117)⟩,⟨⟨Z958,Z5410,Z958,Z958⟩,⟨Z2157,Z6308,Z2157,Z2157⟩,(R u126 Z3206 126),(R (R (R Z4829 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5005,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1341,(R (R Z5615 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u63 Z2404 63),Z6893,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3649⟩,⟨⟨(R u28 Z558 28),Z5178,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u65 Z1701 65),(R (R Z5764 u109 109) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2664 u116 116) u123 123),(R (R Z7790 u55 55) u104 104),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3858⟩,⟨⟨Z788,(R (R Z5314 u32 32) u96 96),Z788,Z788⟩,⟨Z1931,Z5968,Z1931,Z1931⟩,(R (R u57 Z2948 57) u61 61),(R Z4715 u117 117)⟩,⟨⟨(R u82 Z999 82),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2190,Z6440,Z2190,Z2190⟩,Z3318,(R Z4866 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4872 u76 76) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1027,Z5457,Z1027,Z1027⟩,⟨(R Z2212 u11 11),Z6464,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3333⟩,⟨⟨(R u71 Z320 71),(R Z5013 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1397 28),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2423,Z6898,Z2423,Z2423⟩,Z3675⟩,⟨⟨(R u28 Z565 28),(R Z5188 u117 117),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1729,Z5771,Z1729,Z1729⟩,⟨Z2671,(R (R Z7817 u55 55) u116 116),Z2671,Z2671⟩,Z3863⟩,⟨⟨(R Z808 u96 96),(R (R Z5342 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1957,Z5996,Z1957,Z1957⟩,(R u121 Z2959 121),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4899 u76 76) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1098 u18 18),Z5506,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2248,Z6580,Z2248,Z2248⟩,Z3390⟩,⟨⟨(R u71 Z363 71),Z5040,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1464,(R (R Z5640 u32 32) u96 96),Z1464,Z1464⟩,⟨(R Z2478 u64 64),Z7070,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3735⟩,⟨⟨Z657,Z5233,Z657,Z657⟩,⟨Z1757,(R Z5798 u117 117),Z1757,Z1757⟩,(R u62 Z2774 62),(R Z3983 u76 76)⟩,⟨⟨(R u82 Z899 82),(R Z5374 u109 109),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R u71 Z2018 71),Z6068,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4776 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4946,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5551 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2291 u76 76),(R Z6656 u104 104),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3522⟩,⟨⟨Z450,(R (R Z5102 u32 32) u96 96),Z450,Z450⟩,⟨(R Z1521 u32 32),Z5718,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u121 Z2541 121),Z7428,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3775⟩,⟨⟨Z702,Z5265,Z702,Z702⟩,⟨(R Z1817 u67 67),(R (R Z5828 u109 109) u117 117),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2857,(R (R Z4317 u32 32) u96 96)⟩,⟨⟨(R u82 Z916 82),(R Z5394 u109 109),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u57 Z2102 57),Z6252,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4804 u76 76)⟩⟩,⟨⟨⟨Z263,(R (R Z4981 u32 32) u96 96),Z263,Z263⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5603 u32 32) u96 96),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u62 Z2365 62),Z6809,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3596⟩,⟨⟨(R Z490 u76 76),Z5146,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1659,Z5745,Z1659,Z1659⟩,⟨Z2629,Z7701,Z2629,Z2629⟩,Z3823⟩,⟨⟨(R u71 Z746 71),(R Z5294 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1897,(R Z5858 u117 117),Z1897,Z1897⟩,(R Z2928 u104 104),Z4543⟩,⟨⟨(R u28 Z975 28),Z5420,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2164,(R Z6332 u104 104),Z2164,Z2164⟩,(R u63 Z3230 63),(R (R (R (R Z4834 u32 32) u76 76) u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1047,Z5467,Z1047,Z1047⟩,⟨Z2220,Z6480,Z2220,Z2220⟩,Z3351⟩,⟨⟨Z334,(R Z5017 u117 117),Z334,Z334⟩,⟨(R u28 Z1404 28),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6928,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3694⟩,⟨⟨Z620,Z5198,Z620,Z620⟩,⟨(R u100 Z1741 100),Z5777,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2679,(R Z7849 u116 116),Z2679,Z2679⟩,Z3874⟩,⟨⟨(R u1 Z823 1),(R (R Z5346 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1973 u104 104),Z6016,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4913 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1105,Z1105⟩,⟨Z2255,Z6592,Z2255,Z2255⟩,Z3446⟩,⟨⟨(R Z386 u104 104),(R Z5052 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1495 u89 89),(R (R Z5645 u32 32) u96 96),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R Z2502 u104 104),(R Z7081 u55 55),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3741⟩,⟨⟨Z675,(R (R (R Z5239 u32 32) u96 96) u109 109),Z675,Z675⟩,⟨(R Z1788 u36 36),Z5805,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u62 Z2783 62),(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R u82 Z904 82),(R Z5378 u117 117),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R u71 Z2023 71),Z6092,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u28 Z3080 28),(R Z4785 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4953 u32 32) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1195,(R (R Z5562 u109 109) u117 117),Z1195,Z1195⟩,⟨(R Z2318 u61 61),(R Z6680 u104 104),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3534⟩,⟨⟨Z459,(R (R Z5117 u32 32) u96 96),Z459,Z459⟩,⟨(R u126 Z1544 126),(R (R Z5728 u109 109) u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2556 u117 117),(R Z7456 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3782⟩,⟨⟨(R u7 Z707 7),Z5272,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1859 100),Z5838,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R Z2876 u87 87) u127 127),(R (R Z4427 u32 32) u96 96)⟩,⟨⟨Z940,(R Z5399 u117 117),Z940,Z940⟩,⟨(R u121 Z2123 121),Z6272,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3199 126),(R Z4811 u76 76)⟩⟩,⟨⟨⟨Z288,(R (R Z4985 u32 32) u96 96),Z288,Z288⟩,⟨Z1288,(R (R Z5608 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u126 Z2388 126),(R Z6855 u55 55),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3611⟩,⟨⟨(R u75 Z535 75),Z5155,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u1 Z1677 1),Z5754,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2651,(R (R Z7732 u55 55) u116 116),Z2651,Z2651⟩,Z3829⟩,⟨⟨Z758,Z5300,Z758,Z758⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z5869 u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,(R u57 Z2936 57),(R Z4639 u109 109)⟩,⟨⟨(R u28 Z979 28),(R (R Z5432 u32 32) u96 96),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2177,(R Z6348 u55 55),Z2177,Z2177⟩,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z4859 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4885 u76 76) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5479,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u75 Z2228 75),Z6500,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3372⟩,⟨⟨(R u7 Z339 7),(R Z5029 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1414 28),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2454,(R Z6981 u55 55),Z2454,Z2454⟩,Z3710⟩,⟨⟨Z628,(R Z5204 u117 117),Z628,Z628⟩,⟨(R u100 Z1749 100),(R Z5784 u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2729,Z3878⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5350 u32 32) u96 96),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1977,Z6029,Z1977,Z1977⟩,(R u126 (R u121 Z2996 121) 126),(R Z4759 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4924 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1114 82),(R (R (R Z5517 u32 32) u96 96) u117 117),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u100 Z2270 100),Z6604,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3458⟩,⟨⟨(R u1 Z405 1),Z5070,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1499 u89 89),(R Z5709 u109 109),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R Z2506 u104 104),Z7148,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3755⟩,⟨⟨Z680,(R (R (R Z5243 u32 32) u96 96) u117 117),Z680,Z680⟩,⟨(R u100 Z1792 100),(R Z5812 u117 117),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u62 Z2790 62),(R Z4223 u109 109)⟩,⟨⟨(R u82 Z908 82),Z5383,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R Z2052 u36 36),Z6124,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R (R Z3119 u92 92) u116 116) u123 123),(R (R Z4791 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z4966 u32 32) u96 96),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1207 u32 32),Z5575,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2348,(R Z6704 u116 116),Z2348,Z2348⟩,Z3566⟩,⟨⟨Z476,(R (R Z5121 u32 32) u96 96),Z476,Z476⟩,⟨(R u63 Z1566 63),Z5735,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2585 u18 18),Z7601,(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3789⟩,⟨⟨(R u7 Z720 7),(R Z5277 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5843 u117 117),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R (R Z2899 u55 55) u64 64),(R (R Z4441 u32 32) u96 96)⟩,⟨⟨Z945,Z5405,Z945,Z945⟩,⟨Z2138,(R Z6292 u55 55),Z2138,Z2138⟩,(R u126 Z3203 126),(R Z4824 u76 76)⟩⟩,⟨⟨⟨Z293,(R (R Z4989 u32 32) u96 96),Z293,Z293⟩,⟨(R Z1313 u18 18),(R (R Z5612 u32 32) u96 96),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R u126 Z2394 126),Z6889,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3642⟩,⟨⟨(R (R u75 (R Z543 u67 67) 75) u76 76),(R Z5169 u109 109),(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R u75 (R Z543 u67 67) 75) u76 76)⟩,⟨(R u65 Z1695 65),(R Z5761 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7781 u55 55),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3837⟩,⟨⟨Z776,(R Z5307 u117 117),Z776,Z776⟩,⟨Z1925,(R Z5934 u104 104),Z1925,Z1925⟩,(R u57 Z2945 57),Z4683⟩,⟨⟨Z989,(R (R Z5436 u32 32) u96 96),Z989,Z989⟩,⟨Z2187,Z6424,Z2187,Z2187⟩,(R u126 Z3304 126),(R Z4863 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4891 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z5495 u117 117),Z1076,Z1076⟩,⟨Z2242,(R Z6528 u116 116),Z2242,Z2242⟩,Z3384⟩,⟨⟨(R u7 Z343 7),(R Z5034 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1449,(R (R Z5635 u32 32) u96 96),Z1449,Z1449⟩,⟨Z2463,Z7031,Z2463,Z2463⟩,Z3716⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5219,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u100 Z1753 100),(R (R Z5792 u109 109) u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2743 u55 55) u61 61),Z3882⟩,⟨⟨(R u82 Z892 82),Z5368,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R u7 Z1990 7),Z6041,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3020 57),(R Z4768 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4939 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z5543 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2276 100),(R Z6636 u104 104),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3501⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z5088,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u62 Z1510 62),(R Z5713 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2518 57),(R Z7163 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3760⟩,⟨⟨Z692,(R Z5260 u109 109),Z692,Z692⟩,⟨(R u100 Z1797 100),(R Z5821 u109 109),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u126 Z2813 126),Z4243⟩,⟨⟨(R u82 Z912 82),(R Z5390 u109 109),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z2083,(R Z6168 u55 55),Z2083,Z2083⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4795 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4972,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1227,(R (R Z5599 u32 32) u96 96),Z1227,Z1227⟩,⟨(R u62 Z2358 62),Z6739,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3585⟩,⟨⟨Z486,(R (R Z5125 u32 32) u96 96),Z486,Z486⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z5740,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R Z2607 u116 116),(R Z7659 u55 55),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3805⟩,⟨⟨(R u71 Z739 71),(R Z5286 u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1879,Z5850,Z1879,Z1879⟩,Z2913,(R (R Z4457 u32 32) u96 96)⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R Z5412 u117 117),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z2159,Z6313,Z2159,Z2159⟩,(R u126 Z3207 126),(R (R (R (R Z4830 u32 32) u76 76) u96 96) u109 109)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5006,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u28 Z1346 28),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u63 Z2407 63),Z6894,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3651⟩,⟨⟨(R u28 Z560 28),Z5180,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1703 65),(R Z5766 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2665 u123 123),(R Z7792 u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3859⟩,⟨⟨Z799,(R (R Z5327 u32 32) u96 96),Z799,Z799⟩,⟨Z1937,Z5972,Z1937,Z1937⟩,(R u121 Z2950 121),(R Z4733 u76 76)⟩,⟨⟨Z1002,(R (R Z5440 u32 32) u96 96),Z1002,Z1002⟩,⟨Z2194,(R Z6448 u55 55),Z2194,Z2194⟩,Z3322,(R (R Z4868 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4873 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,Z5464,Z1032,Z1032⟩,⟨Z2216,Z6468,Z2216,Z2216⟩,Z3335⟩,⟨⟨(R u71 Z322 71),Z5014,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1398 28),(R (R Z5622 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2432,(R Z6899 u116 116),Z2432,Z2432⟩,Z3677⟩,⟨⟨(R u28 Z566 28),Z5190,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1735 u36 36),Z5772,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2673,Z7837,Z2673,Z2673⟩,Z3866⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z5343 u32 32) u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1960,Z6004,Z1960,Z1960⟩,(R u121 Z2961 121),(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4908 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1101 u18 18),(R (R Z5510 u32 32) u96 96),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2249,(R Z6584 u104 104),Z2249,Z2249⟩,Z3441⟩,⟨⟨(R u71 Z365 71),(R Z5043 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1469 u61 61),(R (R Z5641 u32 32) u96 96),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2480 u64 64),Z7073,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3737⟩,⟨⟨Z658,(R (R Z5236 u32 32) u96 96),Z658,Z658⟩,⟨Z1763,Z5799,Z1763,Z1763⟩,(R u62 Z2777 62),(R (R (R Z3997 u32 32) u76 76) u96 96)⟩,⟨⟨(R u82 Z901 82),Z5375,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u71 Z2019 71),Z6076,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4777 u76 76)⟩⟩,⟨⟨⟨Z141,Z4947,Z141,Z141⟩,⟨(R u7 Z1146 7),Z5557,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2306,Z6664,Z2306,Z2306⟩,Z3527⟩,⟨⟨Z452,(R Z5107 u109 109),Z452,Z452⟩,⟨(R u126 Z1533 126),(R Z5725 u109 109),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2542 121),(R Z7432 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3776⟩,⟨⟨Z703,Z5266,Z703,Z703⟩,⟨(R u100 Z1846 100),(R Z5830 u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R Z2872 u117 117) u127 127),(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z917,(R Z5395 u109 109),Z917,Z917⟩,⟨(R u121 Z2112 121),Z6260,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3195 126),(R Z4806 u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z4982 u32 32) u96 96),Z267,Z267⟩,⟨(R u57 Z1239 57),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2367 62),(R Z6816 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3599⟩,⟨⟨Z491,Z5148,Z491,Z491⟩,⟨(R u1 Z1663 1),(R Z5747 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2633,(R Z7711 u55 55),Z2633,Z2633⟩,Z3826⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5295,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1898,Z5860,Z1898,Z1898⟩,(R (R Z2929 u104 104) u116 116),(R Z4575 u117 117)⟩,⟨⟨Z976,(R Z5423 u109 109),Z976,Z976⟩,⟨Z2166,Z6337,Z2166,Z2166⟩,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R (R Z4835 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4881 u76 76) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1049,(R Z5469 u117 117),Z1049,Z1049⟩,⟨(R u75 Z2222 75),Z6484,(R u75 Z2222 75),(R u75 Z2222 75)⟩,Z3353⟩,⟨⟨(R u7 Z335 7),Z5018,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1408 28),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6937,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3696⟩,⟨⟨Z621,Z5199,Z621,Z621⟩,⟨Z1743,(R Z5779 u117 117),Z1743,Z1743⟩,⟨Z2681,(R (R Z7851 u55 55) u116 116),Z2681,Z2681⟩,Z3875⟩,⟨⟨(R u1 Z828 1),(R (R Z5347 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1974 u104 104),Z6020,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4753 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4914,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1108 82),(R (R Z5514 u32 32) u96 96),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2258,(R Z6596 u116 116),Z2258,Z2258⟩,Z3449⟩,⟨⟨Z387,Z5058,Z387,Z387⟩,⟨(R Z1496 u89 89),(R (R (R Z5647 u32 32) u96 96) u117 117),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2503,Z7124,Z2503,Z2503⟩,Z3752⟩,⟨⟨Z677,(R (R Z5240 u32 32) u96 96),Z677,Z677⟩,⟨(R Z1789 u36 36),(R Z5807 u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u62 Z2786 62),Z4211⟩,⟨⟨(R u82 Z905 82),Z5379,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R Z2024 u104 104),(R Z6100 u55 55),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u28 Z3091 28),(R (R (R Z4786 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4955,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1203 u32 32),(R Z5563 u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2319 u61 61),(R (R Z6684 u104 104) u116 116),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3545⟩,⟨⟨Z460,(R (R Z5118 u32 32) u96 96),Z460,Z460⟩,⟨(R u126 Z1545 126),(R Z5730 u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2560,(R Z7460 u55 55),Z2560,Z2560⟩,Z3784⟩,⟨⟨(R u7 Z713 7),(R Z5273 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5839 u117 117),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨Z941,Z5400,Z941,Z941⟩,⟨(R u121 Z2125 121),(R Z6276 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3200 126),(R (R (R Z4813 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z289,(R (R Z4986 u32 32) u96 96),Z289,Z289⟩,⟨(R u28 Z1289 28),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u126 Z2390 126),Z6885,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3613⟩,⟨⟨(R u75 Z538 75),Z5158,(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u65 Z1689 65),(R Z5757 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,Z7772,Z2652,Z2652⟩,Z3830⟩,⟨⟨Z765,Z5301,Z765,Z765⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5894,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u57 Z2939 57),Z4651⟩,⟨⟨Z980,(R (R Z5433 u32 32) u96 96),Z980,Z980⟩,⟨Z2183,Z6404,Z2183,Z2183⟩,(R u63 (R (R Z3237 u55 55) u61 61) 63),(R (R Z4860 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4886 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5481 u109 109),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u75 Z2230 75),Z6508,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3373⟩,⟨⟨(R u7 Z340 7),(R Z5030 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u28 Z1416 28) u32 32),(R (R Z5632 u32 32) u96 96),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨Z2455,(R Z6991 u55 55),Z2455,Z2455⟩,Z3712⟩,⟨⟨Z631,(R (R Z5209 u32 32) u96 96),Z631,Z631⟩,⟨(R u100 Z1750 100),Z5786,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2738,Z3879⟩,⟨⟨(R u65 Z849 65),(R Z5365 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1981 7),Z6030,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4761 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4927,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1119 82),(R (R Z5518 u32 32) u96 96),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2271,Z6620,Z2271,Z2271⟩,Z3469⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z5071,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1500,Z5710,Z1500,Z1500⟩,⟨Z2507,Z7154,Z2507,Z2507⟩,Z3756⟩,⟨⟨Z683,(R (R Z5244 u32 32) u96 96),Z683,Z683⟩,⟨(R u100 Z1793 100),(R Z5817 u109 109),(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u62 Z2792 62),Z4227⟩,⟨⟨(R u82 Z909 82),Z5384,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z2053 u36 36),Z6136,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R Z3120 u92 92) u123 123),(R Z4792 u76 76)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4968,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1220,Z5579,Z1220,Z1220⟩,⟨(R u62 Z2351 62),(R Z6708 u55 55),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3568⟩,⟨⟨Z483,(R (R Z5122 u32 32) u96 96),Z483,Z483⟩,⟨(R u63 Z1568 63),Z5736,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2586 u18 18),(R Z7603 u116 116),(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3793⟩,⟨⟨(R u7 Z725 7),Z5278,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5845,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,(R (R Z2900 u55 55) u64 64),(R (R Z4443 u32 32) u96 96)⟩,⟨⟨Z947,Z5406,Z947,Z947⟩,⟨Z2145,Z6300,Z2145,Z2145⟩,(R u126 Z3204 126),(R (R (R Z4827 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5002,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u82 Z1331 82),(R (R (R Z5613 u32 32) u96 96) u117 117),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2401,Z6890,Z2401,Z2401⟩,Z3644⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u76 76),(R Z5170 u109 109),(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R u75 (R Z544 u67 67) 75) u76 76)⟩,⟨(R u65 Z1698 65),(R Z5762 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2661 u116 116) u123 123),Z7783,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3839⟩,⟨⟨(R Z779 u32 32),(R Z5308 u117 117),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1926,Z5956,Z1926,Z1926⟩,(R u57 Z2946 57),(R Z4711 u117 117)⟩,⟨⟨(R u28 Z990 28),(R (R Z5437 u32 32) u96 96),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2188,Z6428,Z2188,Z2188⟩,(R (R Z3315 u96 96) u127 127),(R (R Z4864 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4892 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1078,Z5497,Z1078,Z1078⟩,⟨Z2243,(R Z6532 u55 55),Z2243,Z2243⟩,Z3385⟩,⟨⟨(R u7 Z344 7),Z5036,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1455,(R (R Z5636 u32 32) u96 96),Z1455,Z1455⟩,⟨Z2472,Z7059,Z2472,Z2472⟩,Z3719⟩,⟨⟨Z652,(R (R Z5222 u32 32) u96 96),Z652,Z652⟩,⟨(R u100 Z1754 100),(R Z5794 u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2744 u61 61),Z3883⟩,⟨⟨(R u82 Z894 82),(R Z5369 u117 117),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R u7 Z1992 7),Z6044,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3021 57),(R (R (R Z4771 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4942,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1135 7),Z5544,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2279 100),Z6644,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3505⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z5089 u32 32) u96 96),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u62 Z1518 62),Z5714,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 Z2524 57),Z7298,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3762⟩,⟨⟨Z699,Z5261,Z699,Z699⟩,⟨(R u100 Z1799 100),(R (R Z5824 u109 109) u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u126 Z2815 126),Z4247⟩,⟨⟨(R u82 Z913 82),(R Z5391 u109 109),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u57 Z2086 57),Z6236,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 Z3191 62),(R Z4796 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4975 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R (R Z5600 u32 32) u96 96) u109 109),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u62 Z2360 62),Z6744,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3589⟩,⟨⟨(R Z487 u76 76),Z5138,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z5741,(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨Z2613,(R Z7673 u104 104),Z2613,Z2613⟩,Z3806⟩,⟨⟨(R u71 Z740 71),(R (R Z5288 u109 109) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1885,Z5854,Z1885,Z1885⟩,(R (R Z2925 u104 104) u116 116),(R (R Z4459 u32 32) u96 96)⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R Z5413 u117 117),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z2161,Z6316,Z2161,Z2161⟩,(R u126 Z3208 126),(R (R (R Z4831 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5007,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u75 Z1384 75),(R (R Z5618 u32 32) u96 96),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u63 Z2413 63),Z6895,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3661⟩,⟨⟨(R u28 Z562 28),Z5181,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1704 65),Z5768,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2667,(R Z7793 u55 55),Z2667,Z2667⟩,Z3860⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5330,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1948,Z5980,Z1948,Z1948⟩,(R u121 Z2951 121),(R Z4734 u76 76)⟩,⟨⟨(R u82 Z1008 82),(R (R Z5441 u32 32) u96 96),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z2200,Z6452,Z2200,Z2200⟩,Z3323,(R Z4869 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31726 ok31726)
