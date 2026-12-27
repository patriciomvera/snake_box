import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s41548 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 93464394285078) (lf 57349)) (node (lf 88859811120685952419553286) (lf 94566456066088) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344237589254090412032012) (lf 981896877409255500) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503584176538449985582) (lf 134703463465030) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 110511187435657) (lf 119855827861544) (lf 828755801064947750) (lf 110511187435657)) (node (lf 35737416605737) (lf 136347898544168) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586323) (lf 1103463281693196296) (lf 14698586323) (lf 14698586323)) (node (lf 2105565) (lf 630578720528236552) (lf 2105565) (lf 2105565))) (node (node (lf 5436088337) (lf 1008916276754251848) (lf 1071971072872398928) (lf 5436088337)) (node (lf 106115691372719) (lf 8043645207327418089526) (lf 106115691372719) (lf 106115691372719)) (node (lf 9224371956933029609626) (lf 138001058529300) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326231) (lf 855758701897170952) (lf 3326231) (lf 3326231))) (node (node (lf 14698111123) (lf 7379472332187444281368) (lf 14698111123) (lf 14698111123)) (node (lf 8412634141899923931268) (lf 918839884214009920) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789635) (lf 134702925594656) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 909808493555531796) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1138821) (lf 3219847) (lf 936857579513495574) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 1008911876090232872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 9150566961834990714964) (lf 5436465227) (lf 5436465227)) (node (lf 203417570787410) (lf 1103496270666399806) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 9887652990688889487364) (lf 8456044555) (lf 855775194571587622) (lf 9887652990688889487364)) (node (lf 100067571941522) (lf 8486367059599694495788) (lf 100067571941522) (lf 100067571941522)) (node (lf 12544200349672429731860) (lf 1103486371437723656) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 17249018049) (lf 74768938352648) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013707411) (lf 1117009264881107028) (lf 999906875724726340) (lf 12013707411)) (node (lf 141300197744825) (lf 7822338321638029361206) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832804045) (lf 137999849668630) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 1071931485487562760) (lf 3211559) (lf 3211559))) (node (node (lf 2214846487) (lf 819738703521300504) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453701) (lf 8486511185782886891584) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400242012121219110) (lf 1130500274633703462) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178833) (lf 7231871355800711905300) (lf 3178833) (lf 3178833)))) (node (node (node (lf 872488965) (lf 9060024331) (lf 1071957876719599642) (lf 872488965)) (node (lf 97318390292621) (lf 981896874993221672) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1008926170412744794) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056518695862450) (lf 1103492972668338246) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 253963) (lf 94565113888775) (lf 936842186887659562) (lf 253963)) (node (lf 1107989974220161190) (lf 918828890439909420) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16510599366) (lf 1103463281961631756) (lf 16510599366) (lf 16510599366)) (node (lf 3416479) (lf 101164196823048) (lf 3416479) (lf 3416479))) (node (node (lf 954846693886673028) (lf 123154363039840) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13624713411) (lf 8412697182392592056374) (lf 13624713411) (lf 13624713411)) (node (lf 15101321423) (lf 16442392598) (lf 15101321423) (lf 15101321423)) (node (lf 3375413) (lf 7010456379322219577356) (lf 3375413) (lf 3375413))) (node (node (lf 53330676293649) (lf 8412634115505134338072) (lf 53330676293649) (lf 53330676293649)) (node (lf 114912455614601) (lf 918844283602698312) (lf 114912455614601) (lf 114912455614601)) (node (lf 16711999689) (lf 1130534359494672422) (lf 16711999689) (lf 16711999689)) (node (lf 3359067) (lf 7674701299961603538964) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 1026904286984699928) (lf 104465953177632) (lf 1105927)) (node (lf 7449468967) (lf 119853881704488) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573321) (lf 9150621011627589025888) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023607) (lf 1130534362313244752) (lf 2023607) (lf 2023607))) (node (node (lf 1302663) (lf 954868683179196480) (lf 999895880608448560) (lf 1302663)) (node (lf 12953559213) (lf 1008900881645305900) (lf 12953559213) (lf 12953559213)) (node (lf 51133398278171) (lf 1130517865075179532) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326221) (lf 8781397851398063046664) (lf 3326221) (lf 3326221))) (node (node (lf 48929945329673) (lf 136348502573176) (lf 48929945329673) (lf 48929945329673)) (node (lf 97926090784102505085681668) (lf 1035927978309894198) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944727638820388896) (lf 1130512368456482842) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522875) (lf 792710506137124876) (lf 3522875) (lf 3522875))) (node (node (lf 368675) (lf 9150611964845915668504) (lf 368675) (lf 368675)) (node (lf 120410282221763) (lf 1026930674659786824) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355929156955920744490) (lf 138001058758704) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3375461) (lf 891797393312530454) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548869) (lf 3391859) (lf 108863999754262) (lf 548869)) (node (lf 1035923583015338118) (lf 954863182198259752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 1008918475173527628) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105583) (lf 134704134553680) (lf 2105583) (lf 2105583))) (node (node (lf 900803497552822404) (lf 125353386082344) (lf 7231916401692590342182) (lf 900803497552822404)) (node (lf 11215908654132681342992) (lf 7822239236948668891180) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728707) (lf 1103466580228128776) (lf 1728707) (lf 1728707)) (node (lf 1810621) (lf 666607513789169672) (lf 1810621) (lf 1810621))) (node (node (lf 14026940557) (lf 109960223342664) (lf 7305793463174249873470) (lf 14026940557)) (node (lf 105565935550622) (lf 864791191127326774) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241869909) (lf 1130514567077117972) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 7674728314962298044424) (lf 3244315) (lf 3244315))) (node (node (lf 12684845197) (lf 8486276976612030644248) (lf 12684845197) (lf 12684845197)) (node (lf 1630279) (lf 8265096213702441074752) (lf 1630279) (lf 1630279)) (node (lf 1035953273856082082) (lf 134703462531104) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342663) (lf 7674539170375017906196) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1138823) (lf 3441021) (lf 114355115524118) (lf 1138823)) (node (lf 95669055742090) (lf 1116998268757737512) (lf 95669055742090) (lf 95669055742090)) (node (lf 5302214727) (lf 9150593983432754987092) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 1130525565012131902) (lf 2007251) (lf 2007251))) (node (node (lf 11611021453) (lf 900814492534374444) (lf 7674737338654227218470) (lf 11611021453)) (node (lf 65425170161687) (lf 7822320301741961707564) (lf 65425170161687) (lf 65425170161687)) (node (lf 121510330671253) (lf 1103490769484300296) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 855758700152012808) (lf 3162371) (lf 3162371))) (node (node (lf 945853788618653843) (lf 1008926169741606923) (lf 999907975236354118) (lf 945853788618653843)) (node (lf 1153027620231151800) (lf 8486421108292781178934) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 53332690034767) (lf 16443179030) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162411) (lf 7231790286609372577804) (lf 3162411) (lf 3162411))) (node (node (lf 4228112411) (lf 8265006119719660945432) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 8486529200181396406336) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007335) (lf 1103489671985922086) (lf 15504007335) (lf 15504007335)) (node (lf 3293521) (lf 747678907909849108) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409392645) (lf 83565568262155) (lf 7674737332057157451802) (lf 1409392645)) (node (lf 846773498580123788) (lf 1117004865827602472) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8781650092566125297862) (lf 1026940568922259546) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 134703462678598) (lf 2023543) (lf 2023543))) (node (node (lf 385055) (lf 94566456066059) (lf 891813893100847152) (lf 385055)) (node (lf 136902151184537) (lf 8486457131592242069548) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332287332377) (lf 134699569905676) (lf 53332287332377) (lf 53332287332377)) (node (lf 3383707) (lf 909801896485847048) (lf 3383707) (lf 3383707))) (node (node (lf 10256632912558071889926) (lf 1117018059967332363) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 14161600707) (lf 981884782781349942) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926708908190) (lf 134700509429786) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506485) (lf 891789696731185164) (lf 3506485) (lf 3506485))) (node (node (lf 87046201075363972919787536) (lf 954846691000483864) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13490495625) (lf 954873079279550536) (lf 13490495625) (lf 13490495625)) (node (lf 136354878750920) (lf 1130507971483648042) (lf 136354878750920) (lf 136354878750920)) (node (lf 3490139) (lf 882786896731209748) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581639) (lf 1116976279532273688) (lf 122058139484192) (lf 581639)) (node (lf 12819243183) (lf 123152416636968) (lf 12819243183) (lf 12819243183)) (node (lf 14027432137) (lf 1117015861346893920) (lf 14027432137) (lf 14027432137)) (node (lf 206716307161176) (lf 138004682096728) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695903) (lf 1026926277217255488) (lf 936853188446388286) (lf 1695903)) (node (lf 4362592311) (lf 1026915280154820652) (lf 4362592311) (lf 4362592311)) (node (lf 50033349713947) (lf 1103512759985618956) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 7231916385199915925512) (lf 3260687) (lf 3260687))) (node (node (lf 101165338624136) (lf 900803493189976088) (lf 101165338624136) (lf 101165338624136)) (node (lf 125907840311491) (lf 7822320312737077985344) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709958095056) (lf 1130517866014703642) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375425) (lf 7453340366678639755276) (lf 3375425) (lf 3375425))) (node (node (lf 335877) (lf 1116976278928293912) (lf 335877) (lf 335877)) (node (lf 981897982156300426) (lf 109959619362888) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315742765) (lf 1130512369932877872) (lf 7315742765) (lf 7315742765)) (node (lf 3506533) (lf 12348293142) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 155659) (lf 3375481) (lf 130854232637462) (lf 155659)) (node (lf 3288670247) (lf 1035927976698888232) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301381) (lf 1026932873683042380) (lf 121510062301381) (lf 121510062301381)) (node (lf 2105553) (lf 134705074077790) (lf 2105553) (lf 2105553))) (node (node (lf 221195) (lf 126450682626059) (lf 882806693175001126) (lf 221195)) (node (lf 12953460911) (lf 9150404810258172526636) (lf 12953460911) (lf 12953460911)) (node (lf 48933972369429) (lf 1103473177297993736) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826975096895) (lf 7231790284410349322248) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 936845489248239752) (lf 981896874993221643) (lf 891817185730150462) (lf 936845489248239752)) (node (lf 1581121) (lf 7822320307239519846454) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 137998642118676) (lf 6241820749) (lf 6241820749)) (node (lf 3244321) (lf 7674737322161552801800) (lf 3244321) (lf 3244321))) (node (node (lf 103364428988556) (lf 7379517368183718068248) (lf 103364428988556) (lf 103364428988556)) (node (lf 12027736546106405347334) (lf 954868682575216704) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1603340847750594628) (lf 138002668584992) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3195211) (lf 891794094777696276) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 3359103) (lf 828753601236353050) (lf 1204363)) (node (lf 3288703019) (lf 981894675969933352) (lf 3288703019) (lf 3288703019)) (node (lf 7449731143) (lf 9150611997831264501844) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 1103492972534120516) (lf 2023635) (lf 2023635))) (node (node (lf 13758472325) (lf 981879286095626284) (lf 1071947978161979430) (lf 13758472325)) (node (lf 105015777091763) (lf 9150485875051465343020) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002017000365523092) (lf 1103496267042521096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227907) (lf 74772696449032) (lf 3227907) (lf 3227907))) (node (node (lf 5704425477) (lf 1035947767908483083) (lf 1071971067906162768) (lf 5704425477)) (node (lf 1597507) (lf 8043735279319965663286) (lf 1597507) (lf 1597507)) (node (lf 69825364451407) (lf 134703328296982) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309867) (lf 765688905285681164) (lf 3309867) (lf 3309867))) (node (node (lf 6375858207) (lf 7822320290746845429784) (lf 6375858207) (lf 6375858207)) (node (lf 48933166948361) (lf 9150620994035402981440) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 1103492970520854566) (lf 15503777959) (lf 15503777959)) (node (lf 3375445) (lf 765693306419363860) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630683653) (lf 819738704125280280) (lf 882796790993436704) (lf 4630683653)) (node (lf 3288719403) (lf 1026937269984591912) (lf 3288719403) (lf 3288719403)) (node (lf 53331750363153) (lf 1035947769519194202) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800679) (lf 1130517869235929162) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 954863185621057590) (lf 7305766433879904206896) (lf 1187979)) (node (lf 136351858475160) (lf 8265123224305089069100) (lf 136351858475160) (lf 136351858475160)) (node (lf 66526963769417) (lf 1130496974353940492) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 6494001586253917896712) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768341) (lf 1117019159478976523) (lf 18143619768341) (lf 18143619768341)) (node (lf 8338874188302428700867) (lf 9150593966940080570422) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018385) (lf 1103475377529241626) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424567) (lf 7305658327697637818380) (lf 3424567) (lf 3424567))) (node (node (lf 2886000675) (lf 8486484142194890063896) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 9150566955237920948296) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930564976683) (lf 1130514568553513002) (lf 59930564976683) (lf 59930564976683)) (node (lf 3244383) (lf 891794095985967124) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1122313) (lf 94560953106443) (lf 936856480001851424) (lf 1122313)) (node (lf 16040452267) (lf 125351439925288) (lf 16040452267) (lf 16040452267)) (node (lf 15101206729) (lf 1117018059967381604) (lf 15101206729) (lf 15101206729)) (node (lf 1153058410315284664) (lf 630578716770140168) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1140957193) (lf 105560230330379) (lf 107764488273988) (lf 1140957193)) (node (lf 35738356211759) (lf 9150620983040286703660) (lf 35738356211759) (lf 35738356211759)) (node (lf 12765561280206010400794) (lf 1130488178797658132) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195157) (lf 855785093397463048) (lf 3195157) (lf 3195157))) (node (node (lf 12349284488) (lf 1008889885857480728) (lf 12349284488) (lf 12349284488)) (node (lf 125908377215173) (lf 8486403099391829803072) (lf 125908377215173) (lf 125908377215173)) (node (lf 140752589652176) (lf 1130534358689366042) (lf 140752589652176) (lf 140752589652176)) (node (lf 3522881) (lf 8191264172823892541452) (lf 3522881) (lf 3522881))) (node (node (lf 10773348923201055637508) (lf 918828887084204072) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 44535388921925) (lf 8412670172889455689804) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 1130517867491098672) (lf 1957999) (lf 1957999)) (node (lf 3457383) (lf 5905842198) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548883) (lf 3473785) (lf 891820483057057814) (lf 548883)) (node (lf 1400875) (lf 900825483422728232) (lf 1400875) (lf 1400875)) (node (lf 990906280989769868) (lf 1117004866230616140) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140753461969072) (lf 1130511271360757822) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1269899) (lf 9329000488) (lf 101166210547750) (lf 1269899)) (node (lf 12953460881) (lf 7822284272944942678060) (lf 12953460881) (lf 12953460881)) (node (lf 51133264076821) (lf 1103478674856214536) (lf 51133264076821) (lf 51133264076821)) (node (lf 1720444884563509310) (lf 666607517547266056) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5570207763) (lf 112159515033676) (lf 891820484265033796) (lf 5570207763)) (node (lf 1441187619047604256) (lf 8486403093894271664182) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1810651) (lf 134700509380630) (lf 1810651) (lf 1810651)) (node (lf 3195173) (lf 909801897425715208) (lf 3195173) (lf 3195173))) (node (node (lf 990895282450497676) (lf 8264961083723387158552) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 15503777987) (lf 981890278997311552) (lf 15503777987) (lf 15503777987)) (node (lf 61029808365607) (lf 138004682096672) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375437) (lf 1071938082556870676) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597587) (lf 3473791) (lf 855785094605422618) (lf 1597587)) (node (lf 7315234859) (lf 109958276907048) (lf 7315234859) (lf 7315234859)) (node (lf 14966989007) (lf 1117009263874359380) (lf 14966989007) (lf 14966989007)) (node (lf 2056371) (lf 138001863344196) (lf 2056371) (lf 2056371))) (node (node (lf 139271) (lf 1026915279751708679) (lf 855777393594843178) (lf 139271)) (node (lf 9076653869361651925158) (lf 8265060173910305767468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254830104774) (lf 1103503963624030216) (lf 135254830104774) (lf 135254830104774)) (node (lf 3293443) (lf 693629115311538184) (lf 3293443) (lf 3293443))) (node (node (lf 14295408787) (lf 119856096591962) (lf 14295408787) (lf 14295408787)) (node (lf 5033746499) (lf 954863183674900534) (lf 5033746499) (lf 5033746499)) (node (lf 12913288357932668928030) (lf 134703730999318) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211569) (lf 909804095509020684) (lf 3211569) (lf 3211569))) (node (node (lf 122058542669978) (lf 900803495471939608) (lf 122058542669978) (lf 122058542669978)) (node (lf 114912455614661) (lf 1116998269160849472) (lf 114912455614661) (lf 114912455614661)) (node (lf 16711999717) (lf 134701315194918) (lf 16711999717) (lf 16711999717)) (node (lf 3490133) (lf 7674638249566820237332) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221568645) (lf 918817895927611416) (lf 891806189405683744) (lf 13221568645)) (node (lf 3154468903) (lf 116556688949288) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502259728) (lf 8486529217773582450784) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040055) (lf 1130534361910591562) (lf 2040055) (lf 2040055))) (node (node (lf 1695889) (lf 100064618856502) (lf 7453376415266868084784) (lf 1695889)) (node (lf 21072691242) (lf 9150566939844758159404) (lf 21072691242) (lf 21072691242)) (node (lf 12691792317210304249880) (lf 1103490769752735756) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195149) (lf 7305658325498614562824) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233367) (lf 136347495776267) (lf 48930482233367) (lf 48930482233367)) (node (lf 46734412161093) (lf 9150611981338590085174) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 138001058578458) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391803) (lf 7453250294686092181516) (lf 3391803) (lf 3391803))) (node (node (lf 12013887651) (lf 1008889886529028120) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 1008916276150272072) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 58830516477995) (lf 138000118513706) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408225) (lf 8781587009179482718228) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79791760533807327459983364) (lf 105557411561483) (lf 108857557303328) (lf 79791760533807327459983364)) (node (lf 8781505959783715651750) (lf 1117019159478976552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 126452293779558) (lf 6107603027) (lf 6107603027)) (node (lf 2105595) (lf 7231754255613330292744) (lf 2105595) (lf 2105595))) (node (node (lf 2214731785) (lf 105561572507659) (lf 1071965575314260038) (lf 2214731785)) (node (lf 8523341879) (lf 1116987274044571692) (lf 8523341879) (lf 8523341879)) (node (lf 122610245001371) (lf 1130494775867523092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 1071957875511640072) (lf 3211543) (lf 3211543))) (node (node (lf 6107127827) (lf 1116976278524985368) (lf 6107127827) (lf 6107127827)) (node (lf 125907840311429) (lf 7822338327135587500096) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778806339) (lf 138000118136864) (lf 6778806339) (lf 6778806339)) (node (lf 3227973) (lf 792714901499068436) (lf 3227973) (lf 3227973))) (node (node (lf 56628540153895) (lf 1026915279751708712) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551710789) (lf 8265123241897275113548) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438324271) (lf 1130534360165761072) (lf 69826438324271) (lf 69826438324271)) (node (lf 3457387) (lf 891803990382395414) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 90117) (lf 3342703) (lf 891809487940616214) (lf 90117)) (node (lf 88859811120685952352403462) (lf 864791188308672552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947084) (lf 8412724216084984234060) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584176538181550126) (lf 138001998348358) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 684626317392527492) (lf 123154362794024) (lf 7305676356389798494246) (lf 684626317392527492)) (node (lf 35737416572945) (lf 7084369473998944649260) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916739) (lf 1130484879457419272) (lf 14295916739) (lf 14295916739)) (node (lf 2105533) (lf 8781280757807751200776) (lf 2105533) (lf 2105533))) (node (node (lf 5436219409) (lf 1026930675263766600) (lf 122058139484248) (lf 5436219409)) (node (lf 106115691372703) (lf 8265006136212335362102) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224362949183415074970) (lf 1130507970007253012) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408153) (lf 8191210127429340741640) (lf 3408153) (lf 3408153))) (node (node (lf 981871590588432522) (lf 7822194189957278826520) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670170696942895236) (lf 9150503900445091135552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789603) (lf 138001460477984) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 936830091722407956) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204357) (lf 3375485) (lf 108857557303318) (lf 1204357)) (node (lf 96218878664867) (lf 1026926274868150312) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465223) (lf 981901275455766612) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 1130517868430622782) (lf 2023669) (lf 2023669))) (node (node (lf 9887797105876965343236) (lf 819749693805658123) (lf 7305793449980110340134) (lf 9887797105876965343236)) (node (lf 2523156) (lf 864785693569187884) (lf 2523156) (lf 2523156)) (node (lf 12544182333624451366932) (lf 1130507969201946632) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2105569) (lf 747672307484508168) (lf 2105569) (lf 2105569))) (node (node (lf 14161191059) (lf 116557293273172) (lf 1071964470836396100) (lf 14161191059)) (node (lf 106115557171377) (lf 8043699250522946633782) (lf 106115557171377) (lf 106115557171377)) (node (lf 1810645) (lf 134701583253526) (lf 1810645) (lf 1810645)) (node (lf 3227943) (lf 8781650052977196253192) (lf 3227943) (lf 3227943))) (node (node (lf 4228128799) (lf 7379562404179991855128) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964805) (lf 1008911876761583680) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400238163494748198) (lf 134702523793446) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211601) (lf 7305658332095684329492) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409359877) (lf 112159246352395) (lf 7453340374375221149722) (lf 1409359877)) (node (lf 103915728511117) (lf 1008918473160097832) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 9150593986731289870426) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 1130514570432561222) (lf 2040053) (lf 2040053))) (node (node (lf 385035) (lf 94567060553772) (lf 999892582073565226) (lf 385035)) (node (lf 106115288719513) (lf 8043735273822407524396) (lf 106115288719513) (lf 106115288719513)) (node (lf 135254830104774) (lf 134699569823756) (lf 135254830104774) (lf 135254830104774)) (node (lf 3449251) (lf 855758700152094728) (lf 3449251) (lf 3449251))) (node (node (lf 30238247673875) (lf 1035953267681312868) (lf 30238247673875) (lf 30238247673875)) (node (lf 14161584323) (lf 8486484158687564480566) (lf 14161584323) (lf 14161584323)) (node (lf 15101321375) (lf 16845045782) (lf 15101321375) (lf 15101321375)) (node (lf 3391797) (lf 7453178237092054122508) (lf 3391797) (lf 3391797))) (node (node (lf 10625612834976808763408) (lf 8043735262827291246616) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13490512009) (lf 8043735289215570313288) (lf 13490512009) (lf 13490512009)) (node (lf 2040037) (lf 1130500274902138922) (lf 2040037) (lf 2040037)) (node (lf 3391835) (lf 855765298966937620) (lf 3391835) (lf 3391835)))) (node (node (node (lf 73735) (lf 1026904284635267083) (lf 108863999754272) (lf 73735)) (node (lf 7449600047) (lf 1117012562409111592) (lf 7449600047) (lf 7449600047)) (node (lf 14027448521) (lf 1035951068054077536) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 134705073340504) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 981890277923356683) (lf 1071953475720118320) (lf 1433735)) (node (lf 1581245) (lf 9150593961442522431532) (lf 1581245) (lf 1581245)) (node (lf 51133398212635) (lf 134699570364428) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162383) (lf 6494019600652427411464) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233353) (lf 774702701744554008) (lf 48930482233353) (lf 48930482233353)) (node (lf 112713432342723) (lf 1116992771199942710) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025212113) (lf 1103492969715548186) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277119) (lf 855785093665898508) (lf 3277119) (lf 3277119))) (node (node (lf 827427) (lf 1026904286380720152) (lf 827427) (lf 827427)) (node (lf 120410416439491) (lf 9150620998433449492552) (lf 120410416439491) (lf 120410416439491)) (node (lf 13355938164155175485482) (lf 1130507971886301232) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391845) (lf 999883785980035094) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 155655) (lf 3424627) (lf 111063023042582) (lf 155655)) (node (lf 1035927981061849222) (lf 981884780365135912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301387) (lf 8486529206778466173004) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958097) (lf 138002669437008) (lf 1958097) (lf 1958097))) (node (node (lf 900803498022609030) (lf 125351036780555) (lf 7305703377987562766374) (lf 900803498022609030)) (node (lf 11215908654132681310224) (lf 8264961094718503436332) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728659) (lf 1130488177992351752) (lf 1728659) (lf 1728659)) (node (lf 1153058959936684220) (lf 6124985639985762959368) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 11879456905) (lf 1117002667811340360) (lf 7674728344649111994430) (lf 11879456905)) (node (lf 105565935485086) (lf 9150449851752004452406) (lf 105565935485086) (lf 105565935485086)) (node (lf 6241869901) (lf 1103496267847827476) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 882780299661443080) (lf 3277083) (lf 3277083))) (node (node (lf 14832328845) (lf 774702705905336344) (lf 14832328845) (lf 14832328845)) (node (lf 56630151028807) (lf 8412670166292385923136) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 138001997414432) (lf 1876069) (lf 1876069)) (node (lf 3408201) (lf 765693303332274196) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1204359) (lf 3473789) (lf 130849266401302) (lf 1204359)) (node (lf 94569476931722) (lf 105561572507688) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989323) (lf 1008922873220038740) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 1130534361105285182) (lf 2007219) (lf 2007219))) (node (node (lf 13758505101) (lf 954857684640038923) (lf 891803991590617126) (lf 13758505101)) (node (lf 1396180759832092710) (lf 8043681230626878980140) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 1098999269653364932) (lf 1130512367248523272) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3187075) (lf 882780298318888968) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 1008926172627337306) (lf 1071965570348023878) (lf 1220629)) (node (lf 1153027620231151792) (lf 918834386655871030) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 69825498701915) (lf 16845832214) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 7305577262904345001996) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 8412580072309605793816) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 1026926275271098432) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 1130511269750145062) (lf 16040911047) (lf 16040911047)) (node (lf 3342673) (lf 8781397857995132813332) (lf 3342673) (lf 3342673)))) (node (node (node (lf 106501) (lf 774702707851493400) (lf 1071941381092212762) (lf 106501)) (node (lf 103365704237196) (lf 112158642372648) (lf 103365704237196) (lf 103365704237196)) (node (lf 1712209) (lf 9150612001129799385178) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 1130525565549002822) (lf 8523817079) (lf 8523817079))) (node (node (lf 647199) (lf 864791193073483830) (lf 101166881636400) (lf 647199)) (node (lf 105565532897432) (lf 954857686116761644) (lf 105565532897432) (lf 105565532897432)) (node (lf 66526426865737) (lf 137998104789004) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 936823494652723208) (lf 3178761) (lf 3178761))) (node (node (lf 10256632915856673923078) (lf 1117018061242564708) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 15235342531) (lf 8412724203990356328502) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 137999044313114) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 909804095509102604) (lf 3522869) (lf 3522869))) (node (node (lf 1335331) (lf 9150539907251877609496) (lf 1335331) (lf 1335331)) (node (lf 14027399305) (lf 9150539933640156676168) (lf 14027399305) (lf 14027399305)) (node (lf 61030211084363) (lf 1130511270018580522) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539291) (lf 8781532965983954173972) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122439) (lf 83571944439832) (lf 130854232637472) (lf 1122439)) (node (lf 16040468655) (lf 1117015860944044072) (lf 16040468655) (lf 16040468655)) (node (lf 15101206733) (lf 1035953265735155812) (lf 15101206733) (lf 15101206733)) (node (lf 25233924184) (lf 1130534363252768862) (lf 25233924184) (lf 25233924184))) (node (node (lf 1695919) (lf 1035933476472012864) (lf 104465953390654) (lf 1695919)) (node (lf 4362592303) (lf 9150611975841031946284) (lf 4362592303) (lf 4362592303)) (node (lf 12765570287955625001034) (lf 1130534357749841932) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293455) (lf 7305703361494888349704) (lf 3293455) (lf 3293455))) (node (node (lf 10268868744) (lf 918817891967893528) (lf 10268868744) (lf 10268868744)) (node (lf 125908377182403) (lf 8043681241621995257920) (lf 125908377182403) (lf 125908377182403)) (node (lf 140752589668572) (lf 134700509888538) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408193) (lf 882782498684698636) (lf 3408193) (lf 3408193))) (node (node (lf 827433) (lf 819749693805658152) (lf 827433) (lf 827433)) (node (lf 981896882577490058) (lf 1117002667207360584) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315693645) (lf 1103492971191943216) (lf 7315693645) (lf 7315693645)) (node (lf 3359079) (lf 104457765650454) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286731) (lf 3408249) (lf 891817184522125334) (lf 286731)) (node (lf 2751782921) (lf 100062672109608) (lf 2751782921) (lf 2751782921)) (node (lf 114912724033677) (lf 1035940072937799756) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105521) (lf 138003608961118) (lf 2105521) (lf 2105521))) (node (node (lf 352267) (lf 7113867271) (lf 891813892429758502) (lf 352267)) (node (lf 106114751766673) (lf 819749698637578284) (lf 106114751766673) (lf 106114751766673)) (node (lf 51132995625029) (lf 1130494775062216712) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826438225983) (lf 7305577260705321746440) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1204243) (lf 981896878281670732) (lf 936853182003937342) (lf 1204243)) (node (lf 35738356162593) (lf 8043681236124437119030) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305051) (lf 1130525562193559572) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 891787498916200456) (lf 3277089) (lf 3277089))) (node (node (lf 120956615032972) (lf 7527091320773662916632) (lf 120956615032972) (lf 120956615032972)) (node (lf 12027736546106338197510) (lf 8265123235300205346880) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789637) (lf 16442392608) (lf 15369789637) (lf 15369789637)) (node (lf 3260747) (lf 909808493555613716) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335435) (lf 3383707) (lf 7674611231267590848538) (lf 1335435)) (node (lf 26941055131661) (lf 1008916274136809512) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1026937271729553492) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 1130514570298343492) (lf 2023603) (lf 2023603))) (node (node (lf 13758734477) (lf 1008900883591462956) (lf 792726998811541546) (lf 13758734477)) (node (lf 105015777091751) (lf 900814491930394668) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653250196) (lf 1130517864806744072) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3252619) (lf 999873890375352328) (lf 3252619) (lf 3252619))) (node (node (lf 10182981044251920580612) (lf 119856096428122) (lf 1071978764487606360) (lf 10182981044251920580612)) (node (lf 4765294659) (lf 8265096208204882935862) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451359) (lf 138001863180310) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326251) (lf 792710503452557324) (lf 3326251) (lf 3326251))) (node (node (lf 12819095707) (lf 8043681219631762702360) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852041) (lf 1035933475868033088) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143297191) (lf 1130514568285077542) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391829) (lf 7231916391796985692180) (lf 3391829) (lf 3391829)))) (node (node (node (lf 565253) (lf 864774695634010119) (lf 891803990382395424) (lf 565253)) (node (lf 3288719399) (lf 1035944469373550632) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 1117012562409242714) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800631) (lf 134703731114058) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187975) (lf 1035927978913873974) (lf 855780692129726512) (lf 1187975)) (node (lf 1116998273120780440) (lf 8412697176895033917484) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332287234073) (lf 1130500272888872972) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293449) (lf 828753600028393480) (lf 3293449) (lf 3293449))) (node (node (lf 13745439023113) (lf 1117019160754192486) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 1008906380545622070) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 1130496975293464602) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473719) (lf 7453232280287582666764) (lf 3473719) (lf 3473719))) (node (node (lf 11476983971) (lf 981868288764755992) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 981894678385999944) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076801099) (lf 1103496269324222506) (lf 61030076801099) (lf 61030076801099)) (node (lf 3277151) (lf 8191246162823429537812) (lf 3277151) (lf 3277151)))) (node (node (node (lf 22541666230281) (lf 94567328481320) (lf 107758045659168) (lf 22541666230281)) (node (lf 12819226791) (lf 1117018059967332392) (lf 12819226791) (lf 12819226791)) (node (lf 123709085524113) (lf 125352782151780) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056411) (lf 6124949611188743929864) (lf 2056411) (lf 2056411))) (node (node (lf 2214731789) (lf 105562445267008) (lf 936857586492899398) (lf 2214731789)) (node (lf 69823350956087) (lf 1035922480751755308) (lf 69823350956087) (lf 69823350956087)) (node (lf 12765570287405265141786) (lf 134700106776596) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227925) (lf 891813890416492552) (lf 3227925) (lf 3227925))) (node (node (lf 101165338624136) (lf 1026904284635398168) (lf 101165338624136) (lf 101165338624136)) (node (lf 117111478853765) (lf 900825485704495168) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859683) (lf 134701314785312) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 8781559983183671934988) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 954857684640038952) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 954875278302806092) (lf 51132727140427) (lf 51132727140427)) (node (lf 69826438324327) (lf 134701986283568) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359083) (lf 792724797103849494) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548899) (lf 3506553) (lf 909834881834975254) (lf 548899)) (node (lf 7181017131) (lf 918839882200645672) (lf 7181017131) (lf 7181017131)) (node (lf 990904631520952460) (lf 8265123246295321624660) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974947) (lf 1130512370872401982) (lf 974947) (lf 974947))) (node (node (lf 1400971) (lf 136348502523944) (lf 999900283486847014) (lf 1400971)) (node (lf 864788446912544912) (lf 8043645201829859950636) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972254741) (lf 1130500272620437512) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884026638398) (lf 8191020976244990836744) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1812127763) (lf 112158642372619) (lf 8191246189211708604484) (lf 1812127763)) (node (lf 175926222913568) (lf 900819988146356278) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101305045) (lf 137999044263958) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 8191264170624869285896) (lf 3227941) (lf 3227941))) (node (node (lf 120958896734348) (lf 8412535036313332006936) (lf 120958896734348) (lf 120958896734348)) (node (lf 15503843527) (lf 9150566950839874437184) (lf 15503843527) (lf 15503843527)) (node (lf 65428391780391) (lf 1103475378334548006) (lf 65428391780391) (lf 65428391780391)) (node (lf 3391821) (lf 6272640663966070390804) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597603) (lf 3506559) (lf 909828290133966874) (lf 1597603)) (node (lf 3288702989) (lf 1117002666804314152) (lf 3288702989) (lf 3288702989)) (node (lf 16040730831) (lf 116556689129556) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 1130525565414785092) (lf 1859795) (lf 1859795))) (node (node (lf 253969) (lf 1026915282100977708) (lf 7674737340853250474026) (lf 253969)) (node (lf 1107989974287311026) (lf 8412634126500250615852) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14899888326) (lf 1130525561388253192) (lf 14899888326) (lf 14899888326)) (node (lf 3318163) (lf 8191047997842755108872) (lf 3318163) (lf 3318163))) (node (node (lf 10268876933) (lf 1026943869403299936) (lf 10268876933) (lf 10268876933)) (node (lf 5570650179) (lf 9150539923744552026166) (lf 5570650179) (lf 5570650179)) (node (lf 12913288357382577569822) (lf 138002265882646) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244337) (lf 936825693675896844) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293663) (lf 9150485864056349065240) (lf 53330676293663) (lf 53330676293663)) (node (lf 13490512069) (lf 8412634141893413404744) (lf 13490512069) (lf 13490512069)) (node (lf 15504023753) (lf 137999850078246) (lf 15504023753) (lf 15504023753)) (node (lf 3178841) (lf 8781442893991406600212) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10000375941) (lf 954846692946640920) (lf 93464394285088) (lf 10000375941)) (node (lf 4228243499) (lf 1008926169741606952) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632368042000) (lf 1026943867457142880) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16712130743) (lf 134704133767248) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 100064014286859) (lf 7674737344151785357360) (lf 1302667)) (node (lf 21072691226) (lf 981879285223211052) (lf 21072691226) (lf 21072691226)) (node (lf 1794139) (lf 1130512367516958732) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 7453232278088559411208) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346057) (lf 136348770959466) (lf 48929945346057) (lf 48929945346057)) (node (lf 55530505183301) (lf 1026920779055136822) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517712) (lf 1103486372645683226) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440955) (lf 765688908372852748) (lf 3440955) (lf 3440955))) (node (node (lf 15235113123) (lf 9150593950447406153752) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 8486529204579442917448) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164705535475786) (lf 1130525563669954602) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3440993) (lf 999880487445659668) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760605864921497911300) (lf 109960223064104) (lf 111056580591648) (lf 79791760605864921497911300)) (node (lf 1450033) (lf 126452293746728) (lf 1450033) (lf 1450033)) (node (lf 5704933443) (lf 136347898544234) (lf 5704933443) (lf 5704933443)) (node (lf 2056413) (lf 7305541231908302716936) (lf 2056413) (lf 2056413))) (node (node (lf 3288473609) (lf 918844284206678088) (lf 111063023157322) (lf 3288473609)) (node (lf 8523341871) (lf 7379562420672666271798) (lf 8523341871) (lf 8523341871)) (node (lf 120410684874907) (lf 1130496974890811412) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 7231979435594699227144) (lf 3227927) (lf 3227927))) (node (node (lf 10404368998033136959498) (lf 83571339755544) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377182341) (lf 8043699256020504772672) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181492323) (lf 138000520839200) (lf 7181492323) (lf 7181492323)) (node (lf 3260741) (lf 101165002047508) (lf 3260741) (lf 3260741))) (node (node (lf 88858040197222780681601030) (lf 1035922479140667432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 8412697194487219961932) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291535) (lf 134702926594110) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539307) (lf 91265370996758) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 96762929217558) (lf 155653)) (node (lf 127005875298467) (lf 900819985864507432) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939107644646129676) (lf 1008918473831350348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911055) (lf 134703731900490) (lf 16040911055) (lf 16040911055))) (node (node (lf 7379382255801213173892) (lf 123151745089547) (lf 765703202024013862) (lf 7379382255801213173892)) (node (lf 91880723694654925561987088) (lf 7379517379178834346028) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916691) (lf 134699301388296) (lf 14295916691) (lf 14295916691)) (node (lf 2007261) (lf 666607513118081032) (lf 2007261) (lf 2007261))) (node (node (lf 9731940489) (lf 1035937874518523976) (lf 130854232637528) (lf 9731940489)) (node (lf 864796144030826654) (lf 8412580088802280210486) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810525) (lf 1103489670777962516) (lf 1810525) (lf 1810525)) (node (lf 3162395) (lf 7305793433487435923464) (lf 3162395) (lf 3162395))) (node (node (lf 10403094669) (lf 8043555118842196099096) (lf 10403094669) (lf 10403094669)) (node (lf 8412670172895966150788) (lf 918839885556187200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007363) (lf 134703328296992) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 81369766215700) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335429) (lf 3391869) (lf 999907975236206614) (lf 1335429)) (node (lf 783720904639398026) (lf 1035933474257109032) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 8412724220483030745172) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 134702925807678) (lf 2056437) (lf 2056437))) (node (node (lf 81000834017446539126980612) (lf 819749699509993516) (lf 882796792335859750) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 9150449846254446313516) (lf 1499191) (lf 1499191)) (node (lf 12544200349672429617172) (lf 1103489669972656136) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2105537) (lf 792708304429301768) (lf 2105537) (lf 2105537))) (node (node (lf 12013756563) (lf 116556688949259) (lf 936857580050448454) (lf 12013756563)) (node (lf 141300197695665) (lf 8265060179407863906358) (lf 141300197695665) (lf 141300197695665)) (node (lf 1810637) (lf 138000118136854) (lf 1810637) (lf 1810637)) (node (lf 3260711) (lf 6124985642184786214924) (lf 3260711) (lf 3260711))) (node (node (lf 6375612447) (lf 7822284261949826400280) (lf 6375612447) (lf 6375612447)) (node (lf 40136939708425) (lf 9150593972437638709312) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400242012120989734) (lf 138001058676774) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3244369) (lf 7453232284685629177876) (lf 3244369) (lf 3244369)))) (node (node (node (lf 73733) (lf 123154362793995) (lf 855768597501820954) (lf 73733)) (node (lf 103365905588394) (lf 1026932871938015272) (lf 103365905588394) (lf 103365905588394)) (node (lf 16040714439) (lf 1008926171754922074) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 1103496271203270726) (lf 2007269) (lf 2007269))) (node (node (lf 647179) (lf 1116987274648551468) (lf 1071950177185234986) (lf 647179)) (node (lf 136902151184567) (lf 8265096202707324796972) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287332425) (lf 137998104707084) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 882780298318970888) (lf 3514795) (lf 3514795))) (node (node (lf 84022336846697872777953286) (lf 1035953265466703883) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235326147) (lf 981884781439172662) (lf 15235326147) (lf 15235326147)) (node (lf 14967070927) (lf 138003608223766) (lf 14967070927) (lf 14967070927)) (node (lf 3424565) (lf 8191048000041778364428) (lf 3424565) (lf 3424565))) (node (node (lf 10625756950164884619280) (lf 8265096191712208519192) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14027399365) (lf 8265096218100487585864) (lf 14027399365) (lf 14027399365)) (node (lf 1876169) (lf 134702523826218) (lf 1876169) (lf 1876169)) (node (lf 3440987) (lf 7305793440084505690132) (lf 3440987) (lf 3440987)))) (node (node (node (lf 188423) (lf 1035911486239457304) (lf 114361557975072) (lf 188423)) (node (lf 11879702699) (lf 119855223881768) (lf 11879702699) (lf 11879702699)) (node (lf 15101206735) (lf 1117015860944126048) (lf 15101206735) (lf 15101206735)) (node (lf 206716307161176) (lf 138003608223832) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695879) (lf 1008911876090232839) (lf 891817192172601406) (lf 1695879)) (node (lf 1548461) (lf 1008900882987483180) (lf 1548461) (lf 1548461)) (node (lf 52232909905995) (lf 137998105247756) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211535) (lf 765686709349597192) (lf 3211535) (lf 3211535))) (node (node (lf 10330573015638421438472) (lf 819738698689347608) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 117111478853827) (lf 100064014712886) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345490641) (lf 1130514567479771162) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309887) (lf 909828289194442764) (lf 3309887) (lf 3309887))) (node (node (lf 368681) (lf 1116976278525526040) (lf 368681) (lf 368681)) (node (lf 8043708269824413548682) (lf 1035937873914544200) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742821) (lf 1103489672657010736) (lf 7315742821) (lf 7315742821)) (node (lf 3424613) (lf 91262015504406) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286727) (lf 3506547) (lf 12348751894) (lf 286727)) (node (lf 1035927981531652230) (lf 1008906378532012072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724082829) (lf 1026932872340865100) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958065) (lf 16443179096) (lf 1958065) (lf 1958065))) (node (node (lf 1138699) (lf 126450682626055) (lf 792724799788285990) (lf 1138699)) (node (lf 106114751783085) (lf 8412535047308448284716) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 134699301470216) (lf 14698569875) (lf 14698569875)) (node (lf 69826975227999) (lf 6493920521460625080328) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14026940553) (lf 109960223506504) (lf 882809986475393086) (lf 14026940553)) (node (lf 864796144030826654) (lf 864791192469504054) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321749) (lf 1130517865612050452) (lf 6510321749) (lf 6510321749)) (node (lf 3178785) (lf 8781532959386884407304) (lf 3178785) (lf 3178785))) (node (node (lf 12684796045) (lf 774702707247513624) (lf 12684796045) (lf 12684796045)) (node (lf 12027628456416746422278) (lf 954868681233039424) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 59930162520133) (lf 138002265882656) (lf 59930162520133) (lf 59930162520133)) (node (lf 3457353) (lf 792714901499150356) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335431) (lf 3506557) (lf 747682203089240090) (lf 1335431)) (node (lf 95668988559498) (lf 918844280247222312) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731147) (lf 8486529211176512684116) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 1103490773510832196) (lf 2056439) (lf 2056439))) (node (node (lf 112711552868493) (lf 954857688331354156) (lf 936839987864404006) (lf 112711552868493)) (node (lf 1396180759832092694) (lf 8265042159511796252716) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 1098999269653364884) (lf 1103492968507588616) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195139) (lf 891787497707847688) (lf 3195139) (lf 3195139))) (node (node (lf 5704425491) (lf 1026940568519524363) (lf 999910174259609674) (lf 5704425491)) (node (lf 1153027620231119024) (lf 9150503894947532996662) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 69825498701903) (lf 134702925594646) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244331) (lf 7453151215494289850380) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 864774698452910104) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852101) (lf 9150611986836148224064) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 1103490771497566246) (lf 16040911015) (lf 16040911015)) (node (lf 3277139) (lf 6494019607249497178132) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630618117) (lf 774702701744422923) (lf 792724797103849504) (lf 4630618117)) (node (lf 103365905588364) (lf 981901273039798312) (lf 103365905588364) (lf 103365905588364)) (node (lf 53331750412361) (lf 1026940570264436826) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147495) (lf 1103512763877933126) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 864791188308672523) (lf 999900284157935664) (lf 647215)) (node (lf 136352328261814) (lf 9150539918246993887276) (lf 136352328261814) (lf 136352328261814)) (node (lf 48933972287513) (lf 1103473177566429196) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 74772696530952) (lf 3211529) (lf 3211529))) (node (node (lf 10256632915856606773254) (lf 125352782102539) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161633475) (lf 8486511180285328752694) (lf 14161633475) (lf 14161633475)) (node (lf 53332690051161) (lf 1103473178505953306) (lf 53332690051161) (lf 53332690051161)) (node (lf 3359031) (lf 828753600296828940) (lf 3359031) (lf 3359031))) (node (node (lf 319523) (lf 8265123213309972791320) (lf 319523) (lf 319523)) (node (lf 936859236700815496) (lf 954873080621727816) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 61030211084331) (lf 1130512369530224682) (lf 61030211084331) (lf 61030211084331)) (node (lf 3162463) (lf 7453376399873705295892) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1368199) (lf 94560953106439) (lf 104459510726688) (lf 1368199)) (node (lf 11745452199) (lf 123153758814248) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 9150621013826612281444) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130745) (lf 5460866824533992112136) (lf 16712130745) (lf 16712130745))) (node (node (lf 7600842271574581133446) (lf 1035933474257109003) (lf 999903583229689918) (lf 7600842271574581133446)) (node (lf 4362592287) (lf 1026915281496997932) (lf 4362592287) (lf 4362592287)) (node (lf 12765570287955625000986) (lf 134700106694676) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326223) (lf 792708307113869320) (lf 3326223) (lf 3326223))) (node (node (lf 12349284500) (lf 954846689523728408) (lf 12349284500) (lf 12349284500)) (node (lf 117111747322053) (lf 8265042170506912530496) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942032) (lf 137999044771866) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440961) (lf 7453376395475658784780) (lf 3440961) (lf 3440961))) (node (node (lf 368645) (lf 864785690750451752) (lf 368645) (lf 368645)) (node (lf 981897982089117834) (lf 8043735291414593568844) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315693613) (lf 1130514568956166192) (lf 7315693613) (lf 7315693613)) (node (lf 3408231) (lf 108856349032470) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548875) (lf 3424633) (lf 104459510726678) (lf 548875)) (node (lf 26940786663433) (lf 1116992771199516712) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301325) (lf 1117004865827848268) (lf 121510062301325) (lf 121510062301325)) (node (lf 1712305) (lf 134706147819630) (lf 1712305) (lf 1712305))) (node (node (lf 614411) (lf 9060565032) (lf 909828290939273254) (lf 614411)) (node (lf 12953460909) (lf 7379562415175108132908) (lf 12953460909) (lf 12953460909)) (node (lf 51132995624981) (lf 1103475376321282056) (lf 51132995624981) (lf 51132995624981)) (node (lf 1720444884563640414) (lf 7453151213295266594824) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1543675923) (lf 1008918476045942860) (lf 999903577189843006) (lf 1543675923)) (node (lf 175926223028272) (lf 8265042165009354391606) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832853205) (lf 1103512760522489876) (lf 14832853205) (lf 14832853205)) (node (lf 3293473) (lf 8781541966586139164680) (lf 3293473) (lf 3293473))) (node (node (lf 120958896783508) (lf 7822239225953552613400) (lf 120958896783508) (lf 120958896783508)) (node (lf 13893181639) (lf 8412697187890150195264) (lf 13893181639) (lf 13893181639)) (node (lf 134155788370116) (lf 16845045792) (lf 134155788370116) (lf 134155788370116)) (node (lf 3293515) (lf 936830091722489876) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597579) (lf 3408255) (lf 765696604954247194) (lf 1597579)) (node (lf 59926672416811) (lf 1026930672914726952) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027448523) (lf 9150621005030519259220) (lf 14027448523) (lf 14027448523)) (node (lf 2056419) (lf 1103496271069052996) (lf 2056419) (lf 2056419))) (node (node (lf 7527046280383705464964) (lf 1008900880973791243) (lf 855785095679164458) (lf 7527046280383705464964)) (node (lf 135802505339063) (lf 7822338316140471222316) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967005383) (lf 134699301928968) (lf 14967005383) (lf 14967005383)) (node (lf 3260675) (lf 1071931485487022088) (lf 3260675) (lf 3260675))) (node (node (lf 10268876947) (lf 119855828156506) (lf 10268876947) (lf 10268876947)) (node (lf 5033730115) (lf 8412670160794827784246) (lf 5033730115) (lf 5033730115)) (node (lf 12913153249393756454942) (lf 134703462531094) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457325) (lf 882782497342144524) (lf 3457325) (lf 3457325))) (node (node (lf 14966579355) (lf 8265042148516679974936) (lf 14966579355) (lf 14966579355)) (node (lf 12101460473106039095364) (lf 1116998268758081600) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 9076870067985174806694) (lf 1103496269055787046) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424597) (lf 7305703368091958116372) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 864774700399067160) (lf 936839987327189024) (lf 9463472261)) (node (lf 4228259887) (lf 116555346772008) (lf 4228259887) (lf 4228259887)) (node (lf 12396576851988690042896) (lf 119855224012890) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798647) (lf 138002265997386) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 1116992772206690358) (lf 7305793455477668479024) (lf 1302673)) (node (lf 136352328261784) (lf 8486484153190006341676) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526963769369) (lf 134702523580428) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 7010510420318724866056) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346069) (lf 126452897923174) (lf 48929945346069) (lf 48929945346069)) (node (lf 42336097181763) (lf 8486529194683838267446) (lf 42336097181763) (lf 42336097181763)) (node (lf 53332689952801) (lf 1130500273828397082) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 747674509863337996) (lf 3522871) (lf 3522871))) (node (node (lf 12013854883) (lf 8412724187497681911832) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 8412724213885960978504) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801067) (lf 1130517867088445482) (lf 61030076801067) (lf 61030076801067)) (node (lf 3318163) (lf 8781541973183208931348) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926082057) (lf 100064618266664) (lf 909835981346619424) (lf 40134926082057)) (node (lf 16040452263) (lf 125352782102568) (lf 16040452263) (lf 16040452263)) (node (lf 8265082710607389065360) (lf 1117018060370149476) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 893021) (lf 6272523563778688778248) (lf 893021) (lf 893021))) (node (node (lf 3288473613) (lf 1116998269764829248) (lf 108863999901766) (lf 3288473613)) (node (lf 69823350956079) (lf 1116987273641803820) (lf 69823350956079) (lf 69823350956079)) (node (lf 121510733373595) (lf 137998641659924) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277077) (lf 101164197281800) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 1035911484024356888) (lf 1269787) (lf 1269787)) (node (lf 125908377247941) (lf 9150485886046581620800) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 137999849668640) (lf 6913040483) (lf 6913040483)) (node (lf 3178821) (lf 81366008119316) (lf 3178821) (lf 3178821))) (node (node (lf 30239321546787) (lf 981879282806915112) (lf 30239321546787) (lf 30239321546787)) (node (lf 59928820162635) (lf 9150539935839179931724) (lf 59928820162635) (lf 59928820162635)) (node (lf 61030076833871) (lf 138000521166896) (lf 61030076833871) (lf 61030076833871)) (node (lf 3391851) (lf 101166210138134) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 936856480001851414) (lf 77978150488493595035746308)) (node (lf 7181033515) (lf 954868679756480552) (lf 7181033515) (lf 7181033515)) (node (lf 990906280989720716) (lf 8412697198885266473044) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 974931) (lf 1103492972131467326) (lf 974931) (lf 974931))) (node (node (lf 1663115) (lf 136348770959400) (lf 1071957877524906022) (lf 1663115)) (node (lf 12282388643) (lf 8265006130714777223212) (lf 12282388643) (lf 12282388643)) (node (lf 51132995510293) (lf 134702523547656) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105593) (lf 8781316786604770230280) (lf 2105593) (lf 2105593))) (node (node (lf 5570224147) (lf 1008922873824018516) (lf 8781541999571487998020) (lf 5570224147)) (node (lf 106115691421881) (lf 9150485880549023481910) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101305037) (lf 16844587030) (lf 15101305037) (lf 15101305037)) (node (lf 3309861) (lf 936823495189987336) (lf 3309861) (lf 3309861))) (node (node (lf 1302559) (lf 819738702179123224) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 981890280339488832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 1130496976098770982) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 6494001592850987663380) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 101165405241370) (lf 7158066364012550996100)) (node (lf 7315267629) (lf 109959619084328) (lf 7315267629) (lf 7315267629)) (node (lf 13893198023) (lf 1117009264277127252) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 1103512763743715396) (lf 1859763) (lf 1859763))) (node (node (lf 385041) (lf 1026915282369413164) (lf 891806190613872682) (lf 385041)) (node (lf 1107986675685277862) (lf 918828889097732140) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16510599378) (lf 1103512759717183496) (lf 16510599378) (lf 16510599378)) (node (lf 3326211) (lf 747672307484590088) (lf 3326211) (lf 3326211))) (node (node (lf 14295441557) (lf 1035951066443415563) (lf 14295441557) (lf 14295441557)) (node (lf 6644392003) (lf 954863185017077814) (lf 6644392003) (lf 6644392003)) (node (lf 15101321435) (lf 134704133701654) (lf 15101321435) (lf 15101321435)) (node (lf 3260721) (lf 76971719704588) (lf 3260721) (lf 3260721))) (node (node (lf 35736342700049) (lf 900803496814116888) (lf 35736342700049) (lf 35736342700049)) (node (lf 110514274869385) (lf 918844282260521032) (lf 110514274869385) (lf 110514274869385)) (node (lf 2040039) (lf 1130525563401519142) (lf 2040039) (lf 2040039)) (node (lf 3227993) (lf 891813891221798932) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221601413) (lf 981868287690473479) (lf 891809487940616224) (lf 13221601413)) (node (lf 7449468971) (lf 1026940568519524392) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 9150612004428334268512) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023655) (lf 1130525566220091472) (lf 2023655) (lf 2023655))) (node (node (lf 1433739) (lf 900825483422728199) (lf 891809489148756016) (lf 1433739)) (node (lf 172627486654490) (lf 8412724198492798189612) (lf 172627486654490) (lf 172627486654490)) (node (lf 52233044189259) (lf 1130514566540247052) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260685) (lf 747672310840082440) (lf 3260685) (lf 3260685))) (node (node (lf 18143619751945) (lf 9060728938) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042054213) (lf 1035927976967716918) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517664) (lf 1130507970409906202) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3473723) (lf 7010555458514021908492) (lf 3473723) (lf 3473723))) (node (node (lf 1017911383730471075) (lf 8486529178191163850776) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 113813212455107) (lf 1026930673317609544) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355938164705535475754) (lf 1103512761998884906) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3490145) (lf 747682203089190934) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760605869320014209030) (lf 112159246352424) (lf 114355115524128) (lf 79791760605869320014209030)) (node (lf 35737416622125) (lf 136347495776296) (lf 35737416622125) (lf 35737416622125)) (node (lf 12470404363979179180050) (lf 1103458883646619656) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2056381) (lf 7453115184498247565320) (lf 2056381) (lf 2056381))) (node (node (lf 5435957257) (lf 954873077803057159) (lf 114361558040656) (lf 5435957257)) (node (lf 69823216672799) (lf 7527136373262611120182) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224371956933029675210) (lf 1130500273425743892) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277079) (lf 7305766411889671651336) (lf 3277079) (lf 3277079))) (node (node (lf 10671579283) (lf 6715389545532692463640) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172896167502018) (lf 8265060184905422045248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913024067) (lf 16443179040) (lf 6913024067) (lf 6913024067)) (node (lf 3342661) (lf 855765297221779476) (lf 3342661) (lf 3342661))) (node (node (lf 88859811084653856798556166) (lf 94565113888808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 981896876067078220) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291503) (lf 138001461477438) (lf 69826438291503) (lf 69826438291503)) (node (lf 3244399) (lf 792726996127137814) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 104465953177622) (lf 286725)) (node (lf 819750800901554310) (lf 918834384642424872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114897932) (lf 9150593979034708475980) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407076245678) (lf 138002266783818) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 900799099506311300) (lf 125351036780551) (lf 828759099599880230) (lf 900799099506311300)) (node (lf 11215841098488869093392) (lf 7527091331768779194412) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794259) (lf 137997836271624) (lf 1794259) (lf 1794259)) (node (lf 2007229) (lf 5682263782215928414216) (lf 2007229) (lf 2007229))) (node (node (lf 11879456909) (lf 1035937872303685643) (lf 1071978769453793374) (lf 11879456909)) (node (lf 105565935550638) (lf 8486367065097252634678) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510321755) (lf 1130512368053829652) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 7453367386077380771848) (lf 3195163) (lf 3195163))) (node (node (lf 12684845205) (lf 8412490000317058220056) (lf 12684845205) (lf 12684845205)) (node (lf 8412670172896167501956) (lf 8043735284817523802176) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007331) (lf 138001863180320) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 1071938082556788756) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597573) (lf 3416479) (lf 936859778536783894) (lf 1597573)) (node (lf 783720904639398026) (lf 105560230330408) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 1008922871877861460) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 138001460691006) (lf 2007267) (lf 2007267))) (node (node (lf 9887797121270329483268) (lf 864785690750451723) (lf 8781532975879558823974) (lf 9887797121270329483268)) (node (lf 34638307581975) (lf 864785694911365164) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 1130511267736879112) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248821441) (lf 101164196741128) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161240211) (lf 1008926169741606919) (lf 8191291226307494019142) (lf 14161240211)) (node (lf 869299194305118384) (lf 8412634131997808754742) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1826911) (lf 138000520839190) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 6272559594774731063308) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 8043645190834743672856) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 1008911878103760960) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007367) (lf 1130507971215212582) (lf 15504007367) (lf 15504007367)) (node (lf 3260753) (lf 7674593213570546450452) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630585349) (lf 83571943735320) (lf 8191210137324945391642) (lf 4630585349)) (node (lf 96768634470540) (lf 112157300195368) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040845519) (lf 8486529214475047567450) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 1130517868967493702) (lf 2007253) (lf 2007253))) (node (node (lf 253959) (lf 1116987274916986924) (lf 855785096081817648) (lf 253959)) (node (lf 136901614297241) (lf 8412670155297269645356) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526963769429) (lf 1130488178260787212) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 891787497707929608) (lf 3547567) (lf 3547567))) (node (node (lf 10256524826167014998022) (lf 1117018060974129252) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13624729795) (lf 9150566945342316298294) (lf 13624729795) (lf 13624729795)) (node (lf 14967070879) (lf 138004682096662) (lf 14967070879) (lf 14967070879)) (node (lf 3473717) (lf 8781343810401557757964) (lf 3473717) (lf 3473717))) (node (node (lf 10625756967207516225552) (lf 8412670144302153367576) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 114912455598217) (lf 8412670170690432434248) (lf 114912455598217) (lf 114912455598217)) (node (lf 2040009) (lf 138001058709546) (lf 2040009) (lf 2040009)) (node (lf 3473755) (lf 7453367392674450538516) (lf 3473755) (lf 3473755)))) (node (node (node (lf 319495) (lf 83569997447179) (lf 12348751904) (lf 319495)) (node (lf 11879702695) (lf 1026943867054456872) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556937) (lf 123153758896224) (lf 123709085556937) (lf 123709085556937)) (node (lf 25233924214) (lf 134706147213400) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433759) (lf 1008911876090232843) (lf 909831590682116158) (lf 1433759)) (node (lf 1564735) (lf 8486529189186280128556) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 1130525561656688652) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 828759097586614280) (lf 3244303) (lf 3244303))) (node (node (lf 101715094446217) (lf 864774695634141208) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111747289283) (lf 1116992771602710582) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564942032) (lf 1103496268250480666) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 7305766414088694906892) (lf 3350935) (lf 3350935))) (node (node (lf 6778363945) (lf 83571340296216) (lf 6778363945) (lf 6778363945)) (node (lf 927853687049044106) (lf 1117002666804592712) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742797) (lf 1103490772168654896) (lf 7315742797) (lf 7315742797)) (node (lf 3457381) (lf 96760244731926) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548871) (lf 3252619) (lf 122058139484182) (lf 548871)) (node (lf 8486322024707295297670) (lf 1026920777309929512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 9150611993433217990732) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040730801) (lf 16845832280) (lf 16040730801) (lf 16040730801))) (node (node (lf 106507) (lf 126452897726504) (lf 855785095410728998) (lf 106507)) (node (lf 11879702701) (lf 819749697295401004) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 137997836353544) (lf 1744981) (lf 1744981)) (node (lf 69826975227967) (lf 828743704423596040) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14027202705) (lf 954875280517398604) (lf 7674737351848366751806) (lf 14027202705)) (node (lf 105015575691422) (lf 7527172402059630149686) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510321741) (lf 134700107235348) (lf 6510321741) (lf 6510321741)) (node (lf 3211553) (lf 7453376393276635529224) (lf 3211553) (lf 3211553))) (node (node (lf 14832279693) (lf 7084369463003828371480) (lf 14832279693) (lf 14832279693)) (node (lf 98531217785703672605851654) (lf 9150539929242110165056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693667) (lf 134704133701664) (lf 7315693667) (lf 7315693667)) (node (lf 3490121) (lf 101165002129428) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597575) (lf 3539325) (lf 765696601867157530) (lf 1597575)) (node (lf 1417261) (lf 954873077803057192) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1026937270387376212) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 1130512371275055172) (lf 2023651) (lf 2023651))) (node (node (lf 11610988677) (lf 981879282806915079) (lf 999890383050309670) (lf 11610988677)) (node (lf 1396180759362191382) (lf 8412616112101741101100) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1098995421161226388) (lf 1130514566271811592) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3219847) (lf 936823494652641288) (lf 3219847) (lf 3219847))) (node (node (lf 5704458261) (lf 1035947770123173978) (lf 999913472794493008) (lf 5704458261)) (node (lf 1153027620096901296) (lf 918834387998048310) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 69825498701855) (lf 138001460477974) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260715) (lf 8781316788803793485836) (lf 3260715) (lf 3260715))) (node (node (lf 6375596055) (lf 864774699795087384) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 1026926276613275712) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 1130512369261789222) (lf 16577781959) (lf 16577781959)) (node (lf 3342675) (lf 7231889370199221420052) (lf 3342675) (lf 3342675)))) (node (node (node (lf 172037) (lf 774702708119928856) (lf 101166210138144) (lf 172037)) (node (lf 1433647) (lf 1008922871206674472) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 1035947768177016922) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147447) (lf 1130534361642156102) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 900819990092513334) (lf 1071957878195994672) (lf 81605370723245044590002182)) (node (lf 1116998273120780440) (lf 954857687458938924) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66526426865689) (lf 1130494775330652172) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227913) (lf 1071931485487104008) (lf 3227913) (lf 3227913))) (node (node (lf 1253401) (lf 1117019160485757030) (lf 1253401) (lf 1253401)) (node (lf 15235375299) (lf 1008906379203444790) (lf 15235375299) (lf 15235375299)) (node (lf 53332690051105) (lf 1130494776270176282) (lf 53332690051105) (lf 53332690051105)) (node (lf 3408183) (lf 7231871351402665394188) (lf 3408183) (lf 3408183))) (node (node (lf 352291) (lf 8412697165899917639704) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 8412697192288196706376) (lf 1663051) (lf 1663051)) (node (lf 59930565173291) (lf 1103492970789290026) (lf 59930565173291) (lf 59930565173291)) (node (lf 3211615) (lf 7674737328758622568468) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1630343) (lf 94567060045864) (lf 891820483057057824) (lf 1630343)) (node (lf 12819226795) (lf 1035953265466703912) (lf 12819226795) (lf 12819226795)) (node (lf 14027432081) (lf 1035953267077333092) (lf 14027432081) (lf 14027432081)) (node (lf 17249018041) (lf 630578716099051528) (lf 17249018041) (lf 17249018041))) (node (node (lf 1187857) (lf 105560230330375) (lf 1071961177267748926) (lf 1187857)) (node (lf 8523358271) (lf 1035922479409578028) (lf 8523358271) (lf 8523358271)) (node (lf 12765570287955624935450) (lf 137998641578004) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178773) (lf 8781442887394336833544) (lf 3178773) (lf 3178773))) (node (node (lf 101165338624136) (lf 981868287690604568) (lf 101165338624136) (lf 101165338624136)) (node (lf 125907840344261) (lf 8412616123096857378880) (lf 125907840344261) (lf 125907840344261)) (node (lf 140752589668560) (lf 1130525562596212762) (lf 140752589668560) (lf 140752589668560)) (node (lf 3506497) (lf 7674737324360576057356) (lf 3506497) (lf 3506497))) (node (node (lf 827437) (lf 900814488306286632) (lf 827437) (lf 827437)) (node (lf 1679437) (lf 8265096220299510841420) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 1103496269726875696) (lf 7315497005) (lf 7315497005)) (node (lf 3424615) (lf 114354578259990) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 999903577189629974) (lf 286739)) (node (lf 3288670217) (lf 100064014286888) (lf 3288670217) (lf 3288670217)) (node (lf 990906280989769924) (lf 112158642618444) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17248690353) (lf 138004682702958) (lf 17248690353) (lf 17248690353))) (node (node (lf 1155211) (lf 7113867275) (lf 936849888703545382) (lf 1155211)) (node (lf 11879686289) (lf 7527136367765052981292) (lf 11879686289) (lf 11879686289)) (node (lf 51133264076869) (lf 1130496974085505032) (lf 51133264076869) (lf 51133264076869)) (node (lf 1720444884563640382) (lf 7674512142180183867400) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1812111379) (lf 1035940071326973963) (lf 7674737355146901635140) (lf 1812111379)) (node (lf 175926223028256) (lf 8412616117599299239990) (lf 175926223028256) (lf 175926223028256)) (node (lf 14832853197) (lf 1130534358286712852) (lf 14832853197) (lf 14832853197)) (node (lf 3326241) (lf 7674755336560062316552) (lf 3326241) (lf 3326241))) (node (node (lf 120958896783500) (lf 8043600154838469885976) (lf 120958896783500) (lf 120958896783500)) (node (lf 15503794375) (lf 8486484164185122619456) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 138003608223776) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 81369766297620) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335443) (lf 3441023) (lf 8191120065332397817882) (lf 1335443)) (node (lf 3020251149) (lf 1035937872303685672) (lf 3020251149) (lf 3020251149)) (node (lf 14027448519) (lf 1035944470984310868) (lf 14027448519) (lf 14027448519)) (node (lf 2056403) (lf 134703328460868) (lf 2056403) (lf 2056403))) (node (node (lf 139275) (lf 1008900883859898412) (lf 101166478983210) (lf 139275)) (node (lf 855785096552530086) (lf 8043699245025388494892) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16577716423) (lf 137997836812296) (lf 16577716423) (lf 16577716423)) (node (lf 3285391) (lf 693629111553441800) (lf 3285391) (lf 3285391))) (node (node (lf 117108257235091) (lf 119855223881739) (lf 117108257235091) (lf 117108257235091)) (node (lf 5570601027) (lf 8486457137089800208438) (lf 5570601027) (lf 5570601027)) (node (lf 105785658228184424664121374) (lf 138001997414422) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178801) (lf 891789696731103244) (lf 3178801) (lf 3178801))) (node (node (lf 14966841503) (lf 8412616101106624823320) (lf 14966841503) (lf 14966841503)) (node (lf 12101460473106039078920) (lf 105561572851776) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1892581) (lf 1130517866820010022) (lf 1892581) (lf 1892581)) (node (lf 3473749) (lf 7453277320681902964756) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000343173) (lf 900803497418096664) (lf 91265370996768) (lf 10000343173)) (node (lf 7449485359) (lf 1117009263874179112) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502292496) (lf 1117012562812010586) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130791) (lf 1130525565817438282) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 1116992772475125814) (lf 882802289893998640) (lf 1433745)) (node (lf 4228210715) (lf 981879283881033772) (lf 4228210715) (lf 4228210715)) (node (lf 66526426767385) (lf 1130507969470382092) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 7231871349203642138632) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768329) (lf 126452293746699) (lf 18143619768329) (lf 18143619768329)) (node (lf 46734143692867) (lf 1026920777712959542) (lf 46734143692867) (lf 46734143692867)) (node (lf 53332555800609) (lf 134702523695130) (lf 53332555800609) (lf 53332555800609)) (node (lf 3359035) (lf 7010528436916257636364) (lf 3359035) (lf 3359035))) (node (node (lf 15235080355) (lf 8486511163792654336024) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 9150593976835685220424) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 134701583630378) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375457) (lf 8781559987581718446100) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79790579942186610048679940) (lf 105562176487464) (lf 936857579513495584) (lf 79790579942186610048679940)) (node (lf 16040583343) (lf 126450951569448) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1117019159479009382) (lf 1728595) (lf 1728595)) (node (lf 25502253148) (lf 6493884492663606050824) (lf 25502253148) (lf 25502253148))) (node (node (lf 5435957261) (lf 105562176995392) (lf 999907981276201030) (lf 5435957261)) (node (lf 4228309039) (lf 94566456573996) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066907) (lf 1103473178103300116) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 999900281473581064) (lf 3162391) (lf 3162391))) (node (node (lf 6107160603) (lf 83569997578264) (lf 6107160603) (lf 6107160603)) (node (lf 117111747289221) (lf 900825487046672448) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181475939) (lf 134701583253536) (lf 7181475939) (lf 7181475939)) (node (lf 3195205) (lf 765693303332192276) (lf 3195205) (lf 3195205))) (node (node (lf 30239724216359) (lf 1008900880973791272) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 954875279644983372) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324303) (lf 1130525564072607792) (lf 69826438324303) (lf 69826438324303)) (node (lf 3441003) (lf 882796790993436694) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 107758045659158) (lf 1106053)) (node (lf 7181000739) (lf 981890277923356712) (lf 7181000739) (lf 7181000739)) (node (lf 1695823) (lf 981901274113589332) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 1130514569895690302) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 9060728872) (lf 7305766428382346068006) (lf 1155085)) (node (lf 12282388627) (lf 8412580083304722071596) (lf 12282388627) (lf 12282388627)) (node (lf 12544200349672429731908) (lf 138001058430984) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17249018081) (lf 693629111150755848) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403094675) (lf 1035944469373550603) (lf 936856480538820676) (lf 10403094675)) (node (lf 106115691389105) (lf 900819989488533558) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843421) (lf 134701314785302) (lf 1843421) (lf 1843421)) (node (lf 3162407) (lf 999873890375893000) (lf 3162407) (lf 3162407))) (node (node (lf 2214846491) (lf 9150404799263056248856) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 8412724209487914467392) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219142) (lf 1103478676869480486) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490125) (lf 828753600833699860) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1089541) (lf 83571943604235) (lf 999900282681540634) (lf 1089541)) (node (lf 11068532859376786292748) (lf 954875276826345512) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14966972619) (lf 8412724223781565628506) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 1130534361507938372) (lf 1728691) (lf 1728691))) (node (node (lf 647185) (lf 1035922479140667403) (lf 909820589123387434) (lf 647185)) (node (lf 1107989974287311014) (lf 9150503889449974857772) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16510501062) (lf 1130534357481406472) (lf 16510501062) (lf 16510501062)) (node (lf 3350935) (lf 792708304429383688) (lf 3350935) (lf 3350935))) (node (node (lf 14295408773) (lf 1117015861950873696) (lf 14295408773) (lf 14295408773)) (node (lf 13356277955) (lf 8265123229802647207990) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195727) (lf 138002668584982) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309873) (lf 6272586616372495335436) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293657) (lf 8043699234030272217112) (lf 53330676293657) (lf 53330676293657)) (node (lf 14027399367) (lf 9150503904843137646664) (lf 14027399367) (lf 14027399367)) (node (lf 1892553) (lf 1103512761730449446) (lf 1892553) (lf 1892553)) (node (lf 3277145) (lf 101165002588180) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221666949) (lf 1008889888475185176) (lf 96762929217568) (lf 13221666949)) (node (lf 4228243495) (lf 1035947767908483112) (lf 4228243495) (lf 4228243495)) (node (lf 14027448525) (lf 1026943868799320160) (lf 14027448525) (lf 14027448525)) (node (lf 16577781943) (lf 1103512764549021776) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 900825487650652224) (lf 8781541988576371720240) (lf 1695883)) (node (lf 21072527386) (lf 8486511174787770613804) (lf 21072527386) (lf 21072527386)) (node (lf 52233044189211) (lf 1103496267310956556) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293453) (lf 8191102041038283653128) (lf 3293453) (lf 3293453))) (node (node (lf 48930482233365) (lf 8456585227) (lf 48930482233365) (lf 48930482233365)) (node (lf 55531042086981) (lf 9150620988537844842550) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738332016672) (lf 1130511268944838682) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3506491) (lf 7305703363693911605260) (lf 3506491) (lf 3506491))) (node (node (lf 335907) (lf 1026904285038542872) (lf 335907) (lf 335907)) (node (lf 120410416455883) (lf 9150611991234194735176) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355938164705535279146) (lf 1130534359763107882) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3514795) (lf 855768595756695574) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187370117) (lf 116557292929064) (lf 130849266401312) (lf 110511187370117)) (node (lf 35737416622121) (lf 8456585256) (lf 35737416622121) (lf 35737416622121)) (node (lf 1745107) (lf 1130480481410842632) (lf 1745107) (lf 1745107)) (node (lf 2105589) (lf 7674476113383164837896) (lf 2105589) (lf 2105589))) (node (node (lf 3288604689) (lf 954873081225707592) (lf 999913478834339920) (lf 3288604689)) (node (lf 96114251527134608588390430) (lf 7822284278442500816950) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9224371956933029675162) (lf 134702523645972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293463) (lf 7674701293364533772296) (lf 3293463) (lf 3293463))) (node (node (lf 14698143899) (lf 7084324427007554584600) (lf 14698143899) (lf 14698143899)) (node (lf 7822338331541218279556) (lf 8412634137495366893632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913024035) (lf 16845832224) (lf 6913024035) (lf 6913024035)) (node (lf 3162439) (lf 891794094777614356) (lf 3162439) (lf 3162439))) (node (node (lf 88859811120682653817520134) (lf 1116987273641295912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939109294114947140) (lf 9150566957436944203852) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503516619794991923246) (lf 134703329247300) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3285391) (lf 891806189405683734) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p41548 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c361c8210de104de90b8e17063e37e436181370422370490882b3061d485e361921106151b0e90b86c2a42304dc13982691b8208446fc46c38ce622c44579225244e377c31b862d01aa06dc0d98e6b1a8e35c408d92110d8548e64198806a46f0c7c70b52278136489a91ac40d07d145ee04e917aa46707ec916c6bb0e4d485e33986370c5a485a09bc6730c6e18b44fa8137242f06dc0d98e6b1ae2139c361ce59043f4634261413793fa21cc9138ddf043a087c36181370bca15dc43688710ce627d4500922505ce485c183830b054a09cc1348dc11bf207ec39186b30dce48b4067923181fe3662917c055010548b690783d30d36176c915c8350feb209c3fa52179c2e0c444fe8873244e377c10e886d10e2489418f8d991bf203fc90f841f242d48a639380cf0d761baa913c26f045148966cc92238342351a063c0c9018e48860e881faa43f0a1490ec0cf0e6e486e40f86e2a43319cc08182850e6e1aac37180cf0842108c90652178ce603fc14287370e7a1aac35b86e30e26033c9078e6b242b1524909c54b038d48466b88d99241e024433e867b0ce6139c56b821d02f6065c0ca87070e16016c05a86af0d6e0fbc372879307aa033c19a81011c7e104c730520f8ce610bc215920d9c9e463472c520b81c2038c1875209861e06dc903c6370c5a12f2902c1670329480e06a80d7061d48060358088a3ff035c08591fd865e0c2a8f4c64b23861a5a361d1e90b861b0c57a51f980de0cfc8f346c3a3d217147348ab115f216dc57886510af647e441b86c30fde167c1d583a7074632fc7308e3f23f701648b051f995f20b9c34b51f7820a021a8fac65123e71a5c8f8c8310d9247be4118676a3db19cc8f5c099030547a617386370c5a44f457b91e9156616ec579857b0c9a199c40886c90fd6167c1c484bea3d339a426b84cb131a46cc567513d8c9644f28f3c6370c5a0e7422184bc826f0b9c576813715d6192c34b88310d92204457691a98c96199a2e0c6370c5a12fa09bcaed05ce04dc184869b10621b243b486790c5a18948e686711cd22a7c1638317130e05646a343098c6e18b429384bc826f04dc8f3830915d504de3398ad315da2b742958e6b036e04dc0758548861319ec33c8309061e06dc2b54309860e2a3406b827304d237046fc91a91b8222ec2e089f9042a385c65f82c901150c1e18480e7060d479e5468aed05ce194c89e51e584ee181c8f1c0e90615478633082c3053a0aea3aac64706da14842554137836e04dc18746c78d8e1d528efc2db23af1d5c36488110ccd46be8d7875683af07540eb8640a3370b8c292919a8d8b12843dc86690d8a206a8e2d1bf238720c436491c4826f04dc5758add23ae131c26a91c3158d475e8eb91c915d947763268664a3b712848ecc7b90d8a1d2415151d785ce149c40886c910622bb48eac64b0d31468e8d18756a3a7204c8e8c8270e85471e40a86c30eda0c528e2c8110cc904de32d8643117622f429391c7158e11fc8e282c7097e19c422186790d0212ac256805f07760cfc09b85af23970a7401e51c5a3962b748e68a9f238a261c2698aaf08fe473454f865b0c860b9c18b84bf0ed60eec36084af0e86473e09582a2a3972b748e68a9f238a11fc32182e7062e1dac3b786c10d8a1d0c3ee82a30aba04ac28284aca38f196c32182e715ba473c8e5812f238d473e32d86430992471a8e5c50d239a2a7c32d86430a4e474425091cb10621b243eb91cea3a314348e68a9f0cb6190c3d986c10fb2473e2ae81bf238f471c4c351cd8cb6190c35082c50ce1472e293861d0d322bb28e4c64b0cd1471e163869d0ce147160df91c3a366261a8e0c6c90ed146fe3298698a37b06fc18b51bb8d921da418b51b9862e0ab48dbc7690e9b20cc3a651b58ab61ecc41387d8a367191c23f8523027a12b28d8c831235f20cc3a051ad8a461a2a8bec2a30cee45f43a251ab87320d428d4cae703f227e28d3c1f90555202e40586208f6b205c3da51a58f921f7c3af47b18f621f0641987c0a34720cc40851a18d861d44156519f902e1d128cec299052203b28cdc0ab032d454631a862722a14666171868a844b09bc112519784da089a8cac55b102a205c3ed51938ca60bcc1555191804600e41bf4f6b9ed608ec86b518f80d6042c0415169868e45a28c6c09d087a0d1c1f6518b850e462638f881f0e6d461e170868aa30b1ffc37e518380de10f42d7c39d0b4f169c2d78640a303037c072803ca2ff19dc3f2917d902e20a225dc65d097601bc21e839ca2f710fc1f65179888e03b28bbc51d083145d6317863b09791f3640f87cca2e7147420e517180d645be1e58086a2db01ac1e48086a2d7207c3d05169813a10f41f244c1898218c425d51678aca158c3455165995e139c65d515b813a0d048ad5163886e01bc1dc833f07394586035810d078e021a8afc06b086e0f041ce515d80d604341e38084a2b7102421a83e4a2b319dc18a8825104e1daa8abc64f09aa19a28aac52505ca1a2a8a9c6370c52454617185250d15453e28583d10bce13ac33b87c1229b20cc411514b84e208a28a4c8130fc7209c3f151478c6e18a48a2c51d0d15450e28583d109e1450628384eca27f118423980eca27b199c34b8811227720cc41851398c9e19a289bc483090a00f289ac2e905b1083e0e9826d041d) (ReplayFast.packedGroup 6 0x3d411d8286a5bb19f433d805500ae066294dc0410d7601ec0fe86cb00361aac3bf838ea46b10d491a4787885a10c472146bf8f12033c35f86ec8d771c7c39386ab0d761b2c3c3929aa5b71b9c06752d9819e1b8c37386ab0d661b2c3c1929ba53601ea96bc80f0f054b562a484b8a5a7019c0348daea5a3072c11652cf83a207f2966c59d259148d604b867324694b2e33e86790c7218b415e832f060d4b2619c8392a58f47b413792c5806e08b2961c26f04594b066bd81a11a4d4ad6339842d086249b66f6918d1bd134068c68e4a8d831b04911922724da34046e352a78df60512945c1130236492c6a94d01826e1b04936827300da19f433c8093256a0cbc183830b054a03540ce81b7036634ac6bf928b254e053c0a8808300ae340295fc11b25494af603b800502894aee0818427253d4ae636c92b790421ce295ac6c124da3782959c05701054ac604e843501d949b6139867d0cf60acc936830ea55f4aac06752a5a54a033a956c80f0df54a2e12b8d2b1afe3564032811b01fe051494592ab8df64aa640786e6a54f327c032825701f635fc6ac928b02ae046c952c6e9254746140a252a1819e1b9c35986fb02994a7e06786eb05121cfe35d873ea53b4a746b781af1a354a760d381ab1a894a6e004838ea53302440498d52a523040c07d8cb28d8309cc33e86790d824a42947cd53034e349270bc81f0ded1b06360827300da035470b820704120acc947929780aa491e2df80869c2f04dc139809725121b0470b825d012606cc0db819d01aa19f41228673248e35ec6aa8d271bee10cc94a8c9b00aa02d494b9253020237c42068ded0bae139c530525380ca494a94bc06d029e020a94ac065008a03e40ab929380ee497e067921ba4361b2a923c13704e6025c94486c11c2e073c0d981b7033a03a433e824500da08c4923925f012e19cc05c80ff02064a546c892351b19497e12e809324be1cdc35586e3251734ac70980650866033a92fc25d050d491e15982069c2f09cc03682070566371a360c67d04e6025c9448245026e19ec3398025006e00ec92586c125260354074819d036e02d41f6819507de385c01b924b0396009433e8273251209140368093251601949238d551bee37b408d843309ce175c1ec925f02f51c2e3ff870aa48f085c11892951c0e491c657529584ba024c339842d0bae2b5c110872b0d5e1b9406780ff1a96139c6cb52938cfa09cc33c929186160c3c159832ea51f378410b8c9ea51719f41399289048a4a2c18782b31a554a2e01b924b007619cc07481b707da349c68d8d3b1a8a08c42eb84e715ad385e70b8d248d8319f413980972512091409b86c105660814935928b0436371a946c67d0cf203548fe528ba4d6009404b86790c6a189430c8109016a104c2ca81ef14e149ae4fe8a010be627ea360c037249600ec012867d04e6025c944824503e619cc173830724060c3c18880b501d206740db83ef07da1b046938d251a3a351468d8d3b04ae024c07f843309ce08c4457921e8d8319f412280651c2e49ac2eb86c1142549ae12e80931bda363472b823101fe10cc90f46c18ce6175c4fe8a6114fe194c155874f0d821d6416d84e7046237da70bcd791b86354c6ed8dd101fe095c048811b0866139c00741378cfa04dc9358097015a09cc70b82452513074c1164e17815a1adc70b528787720e0235bc31f05660c1a056d26b015a18dc3168dc10d6e084c65f806b250b0154941c087244b0f0c25f46b7a44a1ada91bc2a5062249ca918d18905091ade6e081cd00ce49ac04b80ad026e48c46fc82690482377c04982590d6e48dc187830b054a0c7c0fd8723101e482c37380ed083e033a91bc13724d609046ef82590126019c0db8e6b241e033c37386b30e46488415292368d6f370409b926b246237e41208ddf04b236640e680ad01f232fc02a92810366351c6b8811b0d6e48de91b83068d6f01ac03382a503f61c9404186b7029e1bf40a2528184d218e4316927f861e0c2c93ec31f057948c66e081cd24d6025c09b822f0cfa09ec122826f045a00dc9258d71012249f4918927aa4fb09bc9358097045a00b4056841f241e03b40db8e6aa4f7094c03380cf243e1b9c18886b3060e1c8c15281faa4f30c441528306a42f485c38f5277834e051293ac6ab0dee051a939c285231207ea938c81f0e3d49be0358082a4d719f433d926b24db06cc0cb526b826e488c1349237061549a64108706a4cf053c0e152238cfa0932056c1370cfa035406b830b0526093409b80d501ae0c2c1498df90622480c06c80d1045e19f433c8673015a042408283e91cc236641978cbf1cb2488c1598063012a370412982152431499640f877ea4c7108c03481ab019e498637386b30f060e323c9c8210dc9003e0bd87070e161abc35b86e50f26033c00783d4826f04dc70b525f8e161ffc3c9525d8d56496e38681c4a46748cc37551ff8cfa19e48ff5259861603b4188841f24af070c0679249a4361c32905c6390c5a01b415e920a826f492409b8df9063e0c2c92ac0d5053504de9138ddf046204da929c11b24a3033c927c6e7249b1acc37d8146a49706cc8f65249826e489c6ef8269046237e2923c167010549160338157042a05140fd92438dfa49063ff8724a47f19f433d8194a47b051403b923b8dee485e40f86caa423)) (q (ReplayFast.packedGroup 6 0x29fc4498433085a1a6430e84f29127095c44b889324394d761889352a6b72bdc1778aa2a6b30b049a95357863e35629aacaf705f22a3a9a9d35305d20be45db535396ca0bbc584535190e24d3e18a91c1a3821d5a9a6c679269311ac30c531d9c3e10b471551ff813247fa935c1b3061d47fe1158229006e039c8f651fd8082010c66b81851a0521c617c82da90db055c0a98cf4906320cc41891d48de31bc441086cc818f0b9c33980c723fa04dc12b9349140227d44fe887110da49ac98e85f713fe192c2df91ff23be05dc97d921ca633354c2eb8d64a3ff482c33e867b23fe4c64043534984f647f436080c7042236928ffc0d523fd47f6063827b0cfa19e413b934923f945968b28c8a8a6705dc2998d6ea69309dc063827b0c5a18dc07481b70c0e4d2c965534784a2094c6ce5337888e1522945c0651bb64a2c0d7814ca6370ce400e40c784f6031c046827726364cdc9a4923f269a0acc9a3808980ae02229a6c0c704f6023498d9337269209dc97a9227253219cc183830f062203a40db86070b5a34846ce93131b7a0194128929f260f10bc2159306a69716cc261534984f6023413b81b324960c3c01182b301124d1e10b8c92a66f4c6c13d80c7011a09dc4b19337247e06cc925830f00460acc0448d211aea055c64953378cfa19ec9a2933700b6065a9a2c11f24954cde13d80c7011a09dc98d808925f604ac43688710ce627d450085f105ce0a8c3a587410ee620cc41e875705b20b6c1288177243a14c434d531b84f6031c99b808ca5ef16b430340c78cfa19ec97b8277018e4c6c0b3933f268706cc0ca534185920b1c183531b818e4bdc13b931b011301ac041808901b216fc303533784ee4cda063d2f704ee031c99bd337267f0c3c161830aa66f09dc316863701d206dc303817d8b56130a063d22702fa492c94c92f725f6031c99b821124f54cf6303841f253d4cde64b8d791a4a08540ab8962a4f709dc129806703a249ec20f86070b2e462c967417da5ee09dc97d80c7244e4cf407486070b2e00c401c867301d20fb412981f300ce05f494c821113ea27f490e83d3266d4cf601c803125ee09dc97d80c704a607cc03392270ce60c2c188821113ea27f4438921f083e0f4c30383ed0b2e4cde9728dd0818f4bdc13b8253244e067405d9335061e0c2c1528311042248c406352f784f64bdc97a819d23da00e404c8673266e04dc9138679266a175c99c83ed267710d430c53399b1a068469d5337842227f297ad2f51a36067c68e53359af20684692532d8b6a463497252f784224bda951d2a300ce1ba439280cf0bf6080a97bd32d026e094c0f980670ce618d4316926b13fa21c42da85f7231a487497b80ff0bae36323c9c221019e1e4c3954729903e1ca2996c21114014c46355867923ee186295dc105010547de035810d0796022a359c431085a109c20f806b25fa1e1c66e8e51078201548fb46aba57604dc04686ab0d6610b421892f28d6704dc04692bb0d5603fc3598c970126084499546b3813609bc114822d045e00dc0e58211249649ec0488c8a8d5703fc10a86ab013609bc114822d244600b401b803b24961acc99780911092055c68d46b38ce6107c213842d08660fb47288e57021206dc07646ab842a03fc033932d0d66107c213842d08624cc498886ab0d964ccc69d815712f617dc4bb53338ce6463497e8d370082055c03b53318ce637448c68dcca65b024c42481571a491ace10a80ff00ce095c06786e30dce1aac35986cb0e464cac692815700ee25ec4bb80070be607f2995c06704ae033c37386b30e461b8c355873726554aee0468067026e095c36086730c6a18b495d92fb191e08549968d8d231a16d46c584310b3a224453b932f1af2086c90e532d80ce095c04a842d019e1b8c37386ab0d661cdc391932d1af24cbe04d826f045208b411781cb24f54cb6033825726574884152830706220a2a994c67307d24bf41f7804101454c9e0339221040216746e652a9a5524882992c80f0e454c8e08d92a0a643349467d8c97263f054c0a2531d8b7a49aa95dc06b00ce095c98d808301aa035c082810d0616488c6658d910622489c04792bb046635e298dc67d0cf64c6601180552496065a98bc711262b203c367531180ce095c371871f019e10b421892f3042a4b3c2fa85fb14fd4bce3398caf231a32aa963c067042a4bca046c6c1011a4c4c6909311034235d2046c08d0122024c6a78d9d03664b1a989c0ff1ae94c463608d2100ca04dc9848257019e1b9c35986fb1aea4c440ac8dbaa6234c04987c065028d4c362eb8db2a617055c0e153098ce610b421893079b6646346d752a180ca4a82980c11302364c02982c103019d4c0e4198756a52303ec07a9291246a31fa980d24b1a9d4bfe074830ea5fb19cc04e918d07d2336c2068e46a5f703fc07d8c8ea5f3474c33352f7a44e03fc6bc52f58342069c6a552b78e564adc14352f3808601da978cdb30b3a390a95cd2b901494bbe41086d8a43b487414352ed854a4882975c6731a9e35942ce918d1ac145363108677229a201a91cd1f10d311b2636488310d311f8631092390fc11abe04a80670dca1b9c35786b30e0e1c8c0fe801702f54ba6410872aa5534aa439152e780ce4b3a972cdb3195e4b3c07d918aa5c7067c06780a325c31b8c40f86d6a5bf) (q (ReplayFast.packedGroup 6 0x208c152938e90cf19cc4e989e71b06365c295869313b237846cc472f904633c49a882c50622018c04482a5046a19cc8f68113023e21b44f3886713a627949bf938f19ea4d943978144a6cb06bc0d6936523a94e4e41a9391904e1d62397c0430dee1bf440f87ff0dde1cbc09985092352204c41388250eb219dc16d82df0472077c17d8220a71f018c07c81a1038605149c2d2ad0e214dfe6789351011221b443389e7046a347407c937f042e349a9bfc0891a3a02644118311046a18e4316831f058234bc13381a305f6077c0f29289038634949c2871290db47b408f886ca6a333c404488230cfa18e43168679065e0aec9a2935110db21b4677936382ba34729a8c6390c5a022441182bb241609a415e924b006e082417389e705b61d5c4198811235216f44f24cf1846a33c49bf89ad247f477c10b8314a3bf4d8c3b54cf180e2350a044c823046a19f433c91df1aaa4d446a58089191608546ac8d4f056635741958d1b02ae4dfa044d35123be48fc678867900d6015c04180d7021a022430c5351846a48fc67891df1aaa4d4410b8c8aa6a3059c6ac51dfa47e33c4411867b0ce618e431686790c6e477c03580570216021c041816705764d4418183091ade12fc1ca83c12681477e8ef8c8aa71b1eac9c5c7670dc14e26365881f0dee052a8efcd6d2712477a9a8c62d0c6e09a49a8830aa3bf477c6b647318e624e1e3ea86dea3bf018c022938723be01e40ad8d1aa3bf1b3c40787a50c2a18346b48d71084e477c22c538781fa4e1a9c4c3b3270f18546b453858ffe1cbc1105383825606529c0c5310ed94dfe4f382ef135948fe095923ea6fb0acc195537b83a609b41165355874a357a411c23526aa208a9bcc549088612fa9bbc267040d4dd633393738cee204c4138824a6e3070c926d24d0e214d5633c867d26a60b9c195937103ca4d529b8c29526a54dbe2d884c2a437033c90d8078a6db07ac5ab536b80aa066a9b4d1ed26cf06d49034d439a8636566ca8d1d02c6321a6cac15b02b2323a6a1cd431b2a055c65b536185461d2c3b9881d23514be697c82a2a6bf19f433c816706514ace06a80e12565477e2ac8d4a9bc319f433d86790656183c2b6489988f2133c28486c491270c7c18348239126208c6f0889923be06cc187826f16120c7c11a867d048a079454751df96120c7c11a920904e609dc8ef91d6a6a306dc25e48999bc20b6c3ab883310224d4444c8b62a6a346a45b248939bfa34bc4118de116122d9416d875710661d0440882a323522d8c164889313394d36926872ca68315c42a451df8cfa19ec6aa821519164bd49029310a3af02346d047c3904e1f0a6f0cde1061246fc41a88270eb221c26f0cde118f6193c8ef4de190462edc11a82db0eae20cc3a091d71bfa35640d9830f04e609a46d282111bc1475e33d86250c6e0b244f382a3025604bc2568c3a904708d441182db0eae1d844198773102220f48e991d7268207ac2e18c72a6830b6c3ad88170ea208d49a882112325475e63d8309237d474e3278666912705446c1482390462d8c44982daa37708840a292ad0e59224e5b2864b23ad208e11a81eb0b862d5a334d1bb0ead14c640b8814846b29fc33e867b0cf208d417382ef05f2289c509832b06520b141618a7d12ee192c298882311260a8c3a58773103a19a426a84d714d228e444ac4710ae1224e4bb88950cfa19ec3128637025604bc0ae8a550962066c02e81070106321a411c2c312ee208c279d1d309e514c653f823505f2284c33e867905ce0bbc5138329058619cc530867b1a9634742988cf5023e47b40da935f1b2d14c64bb867d0cf6189431b812b025e054c52a8c8f0962066c02c9340846b19f433d82350a62352c9a2924b1a3a33d4011819b2682224c9b05341912a25dc95d8153191d224e11a8a7f268229f432591de8a6308d453f867b0cf214c44bb9361268229f432582db0eae1d844198773102220f433491d50aa6149c9a64531829e14c411a88950cfa19ec449812b02ba346c643924b0046225e95d819a9127346c9a28cee8a6308d4298897702b205446b693451a211ece41387b28a6308d44498311060e0a9453f81a10ce6298444b86390c5a4d9c185824f04e60af416382db14fa1d5c3b0864b10661dcc3a08769107a0a8c18a8699022a03fc29853678ce6298453f867b0cf206cc0db935f1add224e11a8a2711264d869b09365906a4d8e413875905b54d863398a6114fe19ec33c889914fa4754293935f8a564d362b58a689133189431686790ce1224e16d8757113220cc53e8741268225dc279c151054508d633e86791b0634bc11a827b09e6289c1948893059229f416d889994fe1d5c41988111046284c32991de912722544bb815702a2328c681810b2565208e16282c314fa25dc32581590cd113ce9a782da846b360c6ae8d2f034219cc5308a7f112e19f433c832b1bc6289c07f84f3045e09f48ff8dc9046608d466b81851a06045416d87570ec220cc3b98823107a19dc44c85070a1617c4534934d148d13ce6f180ff1aba34bc0d0867314c229fc44b867d13fa224c6e4824904a20614681811505b61d842798773107a226634b869b0ca614c629892a0912729fc44c86390c5a086416e87610ee620f42798e2b0d2e09c432992890582284a279c7610ee620f43e5867314c2) (ReplayFast.packedGroup 6 0x1c3437d930b028a0c441898005022a37dc689829b030a08bc0508ce6a6df1fac0da8ddb01264e8c6cb815701d2036c33993071cae46341f68e4b0682108c2188e3b1cba39ac02383a5246a339c3078715046637da983c0e901ce10a42168e4b1cd61b662d9860685e30bc40da82a503e636f43f58ddb02ea01cc07480e701c2036c3398207007633bc1f68e6b0bae395a178d3a303e606cc0ce80e901ce036c031867326de25746d38d7502ae4c1c9e193c11b3a47fc116822f00760fb46d9809505e2208436c80a1199e48fc6d0831304aa085c90f42f18dca1c3c06782f103854f060f993070366369c4ae817500e6067407480e700c6024c12d80cf0dce203c3c193c11b66175c6e086070b2e4b242d58daea78701040218ccf030a33e29e0c1f3260e03a406d80630ce646341f68daf06620d041c683a51b554c1e3399306a41f10cc677920ea77f098c6ef53bd8bae183c6cc53a586260a2a9b7c2a5036a039c070862d0c6e4dbc10653a3836a35149d181b31a5e07cc69087eb1a4a096c68e80f9033a018c04980cf0dd61f54400817500e603a407380e101b619cc6778d470bae34ec1f6803b274a4eee2cb8208a757155422c53a58d26180a994c0b3049533be07480e725ed07ce0da81b3033a039c0318cef265234746978d4501f2097c9d181f3274a033c373880f0e46084c9a5c0e701b648840fd92d11a4907ce0d993291a5e097c68e80f919de18e431681f30582018c33e86790656349c10a8313119a4eaa994c07126524d2c9c4c0f925f635ea9a5c21319de06d40ce80e901b6018c9c4825f247a1d640ab8cf51b2e0614665808f27724d2c39353b981ce036c91081fb276f4b446bc523d80c64af43ea872703f6005c003923ca65333bc0da819d01ce036c03182132712097c9db93291b2e055c95e87d50e4e48840fd92d11bb54af603186d30dfe4af29dbc2132712097c677819d01ce018c07c80f11996061491f8cf51af2054c08a922124860512994c2132712097c677819d01d2039c03193290ffe1ba439281fb0402004c2cb80cf0c0e4ed6219920ea653084c9c48cef036618e431681f305824ebc9948a16a71333bc0d9819d00c647f46c180f902ae4e2403b53b38ce60bbc5a453b19b1a46346c553af8dfa06749d6c06302ae052a994c6930c1a3662985c19d261533be6778213265149260679249039133be0d980630cfa19e468e8d2f01f2097c677832b273a085418993ab05f223e29d5cd1d036634bc18981b51a8a4e8c0ce93a9819e1b8c40f8737051533be0da8d45274606cc697825f1a3a03e40ba8073033a03a407380db00c619cc9d280cf0dc6207c36b8cef198a010405180a107de08bc1f491ff1a7634941fb85d7274f34fc3078d4699df06d46a293a3036634bc12f8d1d01f2067403180e7274a033c371881f0d960614677804302ba084c03b53a58126023c692923f19894e8e339842b085e34ec8c68d36a65306cc0738063054e47f46c180f902ae01dc36586cd103e208437186f70db24ca4061825304b2378c6e491ff247e08bc0508cd6a65306cc6c18157033a018c99493a19a0604540a3539f8856033a994c1b31b0603e40da8e29033a03a406d8063030a335c04780cf0856109421793291c3d4e766f182a71a4d4e6e134926aa7334ab4384539782ae35fa9cacd7126ff0b5c6ef536587da37b23bcc80f0ef14d8e1328d9ca6a31d9c3c4528985820b4291fc097048208a28ddd2e1019d45ae37280ce9bc3033c678c45922d61b8a4aec0f91ae923c608a8d2090cf370c40ac2d71bc51fae04d937a8ecb041c14d475982a64d8a3abd31703851d1608d874382ae4e3a38ac06301e2028403c8529a62a1b6a18dc11b028908d60d98269061507a633e867b04ce0a6c06a810723da047c0cd4073863607a44118073011201c429482c7058608d45da82ef247d0c6e11a8823011201c4039852903d246a440a88170eda204c41387590e8607940ef82170586053c03182a3063603e438a872f85de0c5238ac8f105be0b6c12d822103461cac410870f03850c6e41182a51a3a0c6c08a88f105be0b6c9b2825b237507a603980710e5e07a411a8823011201c4039852905862edc91f867d0e821d1441988170eae1db416f831b043209ec140935b049216960c2816a83d308d4411808900e201cc29482c3176e0b1c63d923f034603e417586390c5a1c5416081f312ba257c0a78063013219f433981e903be07940f5935b18e61d9441987570fd60b7c10c8221048a1cb43958267101e208436786e50b6e171403c80cf041231e420f803b071619341ce83ed0f0e16923b2c7410e5f0a8c095816a8e2b0acc0d9933f042e084c1348da08a5318e43168169268a0aea039c0630112026441182a5046a19cc31c862d19e20c4439780e701d206740d981b505824a2443380731bc231544af935102ae34bc6a28d2504b60bfc3b287d50dd61c540678529038d4d4603180991b06365c6bc825b05fe1d949a5c7d50dd61b7c0678425085610bc9948d8c9bc306cc0da80e901ce18b431b8de11b06365c34989e51b3137860d981b501d2039c316863702ae34bc6a286931a8e27969a5860690cf022439781b50366208c6789351058a0c4433989e713a62794433937f1a5e3514295869313b237846a3537f93ce4dfc08a9360a6ff)))) (q (q (ReplayFast.packedGroup 6 0x36729dcd2991aa6074444953b18b5637a29d3c60d1aa94e269c4826104c6369a9c4cdc104be38aa680cd011cad4e1e1178286a6671b2c9c346df8bae1b7a920c2d71b0548a616b8d78811b02349034893a45207f236fc3db050b00640bd408d811a3484109808d1a4206dc6978d1d0c7218b4160828506264d740ff8d2724821b7c0f98d1b0122097c07c819d01d2018c44987270faa1bac36980cf07a6109c21893331a75224e12f82e903f50a160468d210dbe07cc68d8091036e34bc12f8d1d01f218e431682c1033a03a407380630ce60a140fe85972712181c6938d470b3a34dc8c68d3b085a033c371881f0dae224a9c4c6df03e6346c0488d1d01f234bc0ce80630cfa19e413d832b26a64d946a385f527111b7e07380db039607441168d24850b018c04681b71a5e07cc68d8d211a3a03e4142825f0e3e207c39b86df05164e7236fc08d03e6346c0db8d2f0e4e1f5436f889391264d2e16b8d24a48318346a3489383e6346c0488d1d01f2039c06d8229247e08bc4ae8cc4850b024412f819d01d2039c06d867326961c9c38f87d5103e1bac39b80cf05ae34941168229007608bc1f682851a76349c2168421274d0bae339842d08624ec2046c08d05d6224c92053b7845e08a29d9d1890401490604692411b054ea62eb8dc8a713098403180fb27514d9612980e901ce181c2cb81fd231346241455241811a4ebc6cb936505d607cc6a5821324824e2412982591af635e414a9226a71307cc6a58091033a03a407380db00c635fc18f8d7b01f64e246cc86070b2e0a2c39d880f0e4607f496793b6a71335ec219932f265635e29b2c08d03e64d949d793891a954ebe0db8d82a7130bac109808d26ca365c18892411b054e1e1ce839f00f5202641388090c41490608d82eb011a039c031867b0ce60c1c15292411b1a139c9c3825304b209846bd8d791b3248fc665860f1b2210641fb8a40a70f018c08d819d27721c9c3ea86ff029949060ce80e901ce036c33983ed007608b40a68d790dfa09649209220a6cb0bac046889383e6224c6a55301a70e1c9a93ac2ef142d483e16b8dda91270a9c12f819d00c601c46a1831b0dfa1ffc392821327710bae0468d7483ff0ba49d9417d8ce62c0417c8b9c811b0bac90781ff011a05f415288931b4905f6175920f03fe4c043a1408da41e06dc17581ff01d2039c6d0808d0c0e18b431b817c83ff06dc0ab80f903e6067407480db00c619cc0ff927527121c44389880f0ffe1ac436786fb0dd24ebc03b821503ee07d46aa8df70122046c067801d08560cc49b253af82ae0674031938f800a051a9c4c15701f206740e1527583fe0a940ab80f903e6067403188931ab2046c93a875883ff1d140ff475980c6084c3ac520f85d6055c0f9920f271e4e246ae538fa71e06740ab920f01f2097c109923ca71f483c0f982eb02ae353c9c4c11b271d483e175920f2712369a9d1d3150e754e269c48ccf03e6353c175815701f2067407380db03861c4c17b82d70ffe367439e8229247e08bc6d0821705094e260f98d4f01220bac0ab80f9033a039c06d81c30e260b5c3ff8d9d0dba4dbe114930b845e2572907c1f302ae03e40ce8063054e357408d937085d70c44175930b241d49d693a86caa61707cc1528307054e357408d815701f20674031930b249b49340e2530b8cfa19ec0f98197054a0c1c1538d5d0236055c0ce8063028e1bdc40f86cb2616389c1cf854b01d203542ac8e23076211d42098e18a617055c07c92bd80c6011403c520f86220bac152830705d2369a4aec041014107fe0ab80f903e6067407480e700c6084c0e6923d257a09843ea8d710e4e07fa478c15701f20854129923c83ff07fc178c5970c0d0bae175867d0cf607cc0cb806302ae0674178831b0dee207c365821302ae03e40318759808a01da178c15701f207cc0ce80e7042648f412982591aaa48fc6a942eb8cfa19ec0f9819702ae03e40ce80e901b6018c3398d4f0122046c18d86f70dfa1bec40f87ff101e1b2c374870902f60bac6d9918d07d248d42078daf1b6e36ac1d4804700f10bae048819d0c7218b42738dbd036e0b046d3935d05d60f4c06741f3833a03a407380db0ce606cc0da81f327460bc43ac895d1b4e36f46ba93c3278236748ff822d045e00ec1f68db3012a23c41898da1275e48fc3ff8ccf0dba0282478c157278625740e1938f0e2623c43ff8cf90dba06144f2c0a1199d1d660da87eb2616087c9078758843f19cc31686370126025410f8dd08eb31fac0da81b3033a018c3ac8dc91af203e44f2936f019d27963f580e901ce18b431b826313ca377a9b7d3a30fd635e40ab936e8eb34e8c0d9819d00c64ef49c4875902ae360c9e3825b0082033c371881f0dae08dc0505389a77a0bc49d181b3033a018c9c4800523fa051412d92aea77b01c407c92fb01e24ef46bd538980e24f149c481b3278a4f240ce806326de033a9e4c25b04a2378a9e2c1b50366067407480e700c618b431b93c5277a4dbc067825b04ba2794715536f85e24e8c0ce806326de1b9a9e3cccb030a33d29dec17500e603e407e8d91199648d49de8d8ca78b08dc07882f12746067403180a10db64dbe40786fb02954c2e3f582f1274606d40d9819d01aa039c0318e291b2e376c07c81570126096c9b780cf0dc61b9c40f880f0dae) (q (ReplayFast.packedGroup 6 0x5e404693bb1c3e09dc187830b054a0c443a18d8ca7b3139c33982d727ce00b4014802f01c6039411693d8a6370244046867d05ae376c04d937b04e208a4a00822d1b7a395c0e5825f0426011498d8e5d0876501a98dc06301fa108444980cf0b2e1b943038821088a1ab498d8e4a8157023405580eca46748cc06753ed88de03b29f3c4e702ee0244046867d05ae4f9c9d7809b26f609c4114822d0396500472193ed086e501e076860f280b04241265401813609c4116803b0ce611041f653ed80c6390c7288db3088a03f4212825f0426181c2cb8892a7cf0b5c0bb860b085e139c048808d0cf619cc0f9809d08820fa41f6803b06620d0420e809f27ce4fb4367827104594fb6048926381fa0ea493153e7849e0954076822d020e370a0f9c0631b1a374472880f901364dec1d48db30373097c0678213008a1b9c98a807a811b07cc0dc80fb01e203f40468d55198e35a491a860f27d94f6e36c8de90c1e391a9e3c6151bd94f1667392351cb9490667592351cc134ce7148e2319ae139c9e346cf9bb633446ea84e7246a3742046c1b901f603e40468d7b0d9e1adc6bf46cf837203e404687eb248235e20dcc08d03e603a407386731a6606e46b0918d0db24fb20dcc1b91a6607cc04687eb2532067407480e700c619cc36781b727fa4f14a00918d27b64f9c38388210dca501406753e782f6046c16b8d2ea7b7039c074808d1a6606dc9fe81f30fd64a640ce806327ea4f9c06753c581ce03a404686cf0db25002367c08d0fd64f6c9e280e701d234cc9fe813704ba1b3c9fcc6b71b8d4f6e9e2808d0d9e34cc9ed81b903e61fac94c819d00c6033ca0386b7026e07cc04687eb2532067403180cf0dca20843c881b90ce6502ca06918d27f2006408d83db1a754fe66bf81f3011a1fac94c819d00c6033c373880f0df64fe2a06cd331c05502e04694098fd6371aa03c6e510421e443839299033a19cc0bd8019280e0b5c70d8e2b231a0f6c70f54078dd21ffc3e98dc91af2376c6ef86930a6e154c6ec46ed8dda033a9ddcd4509ce34ea0dccd33011a03a40738673037206dc9fe93bb27fe50048c686d9280b0b5c98e54039a8e10b469d5401836e34cc04687eb27ed4ffe3f58dcd0db24fd29fed3fd04b6097470d86d91c554ff63f58dc91b9a1b649df53bb83e602343f59299033a018c06781b927ce1b9c40786fb036e06740bc82d72776360a9f3c6e7101e1bec371881f0e1a06dc04687eb27ce37229fbcdcd05ae386a358c80f0d614fd6998842d1bbd49e69df93fc837334cc36781f3011a1fac94c819d00c64ebc9ed81b927ea04dc12e80cf0dc61b9c40f880f0e1a1bec9fb8d4524f2365a9fbc08d0fd634cc9d781f303724fd409b825d0d9e4f6c94c819d0ce6139c9ff918d1b1a4fdc69d53ff9a6607cc04687eb253206746c58d3727ef055c92953f58d9e02340f981b90d6e34cc07480e70db2380a9edc0e901ce19cc9ed93b51c964c1c9e753db8db2183c72584251c8d4836339920ca7ab19cc70d8e29231a139c70f53afa662139c6ed4d3383e602343f59299033a018c9e293db1a6635c46a993f704ba033a699d3f527b64f140f9808d0fd64a640ce80631a664ebc06793ff27c54ebe9fa86cf03e602343f59299033a1b94410870702f6046c9ea8d2e9a674fd49ed93c503e602343f59299033a018c0bc8d33019e4ebc9ffc1b727fb372412e8e2aa75f02343f581f3033a03a406d80630ce606e409b825d1af234946ed84e727de374437e83ed0ffe0cc41a08785071a0e946e54d33a7ea0674373880f0df634cc0db93af27774fbc6974d338dce203c37d86e3103e1c34367808d03e6067403181b90d6e35fc699927982ae070c93c831a9a674f6c04680e901ce038406d86731a8a139c69d83ed27760d0469953fb87da4eec1a08e18a7f34fbc695453b8d2614ea9fac08d278a07cc3f5929927b6067403193bf019e4fd49fbd3db278a02340f980e901ce038406d867327da0fb49dd83411abd4fd60f9808d0fd64a649ed819d00c64f149df80cf0dce203c37d86e3103e1c3416b93e7a7ce35e29f9c3ef07d14fc60a98146a7df018c0ab8146a7db02343f581f327d701cc9f4d3191ae10f6e2eb83daa7cf07cc04687eb1aa606740318d2502ae0c6c17481c2a77f096c9df53e58a4e4f8e1c493e18c5a18dc26153bb8dce203c3c183310076018c1d293bb071d4f7e33e867b032d4f761528206a7b74f1404687eb03e610c46b88ddf026e0b5c71553d987da37426f0c5551bc14f5e35b8e12a7ab1adc6954cefa62a1e92367c08d0d9e4f546f18cef0d814f560f986cf1aaa02349e9c7eb05ae370a367c08d19de1b3a96cc06325b14f4635f83908d9f1b3c6cc806303e6023436786c10fd64f046c19299033a03a406d867327a235e42eb82eb019e1b9c407878305ae35948c683ed1ac24d56198834126aa0e32154c2a922994f469148088a6474c8c69253cfa31a395a953c80f254d1b3e04687eb0cfa19e49e286c106564f0412286cea79b055c18d47878f0e393c2148e588d9f07cc04687eb2532067403186cf02ae058c6978dd904624f32367c08d0fd61b3a9e6c31305ae4d6c94f8aa70bee35c2367c063008a085c03b86cf101e1cec14393a5046237229e5c6e3019d4f1e91a8e1ea78b33bc04653c1a79209546e453bd85ae) (ReplayFast.packedGroup 6 0x203c37d93871b77018c690811b028e056c6dd53878136098c03180cf0dce203c37d86e3103e1cdc173943701c650ec6fa821528464e1c11554238dce203c39186e3103e1b2c031803b039607f42cb91e7073e508a6fac063273a37d4693815b029550ee04d86e7101e1c8c371881f0e6e098c0318de9042a50e4117822b039607ec1538d36a873098c14354378136023433d86730cf208a411794370886152498d8570a86f1b8c40f873704c637a4a14c215050d279613180910352018c06786e7101e1c8c3c1838913ca36cc9788ded042a07f400d839293cb024403180cf0dce203c3c1833913ca50a41c654358dc6207c3658063008a085c03d9429875636ea4f2c33900c6033c373880f0f0650a24aec09b0122018c06780ab011a09942cd8229045a08bc01681cb13ca2574a19c67b0ce619e4221854901da043c2b8495d8dc6207c36b809112ba336a4f2c09100c6033c371881f0dae01144f280630b3a084c44953d784c602440d493d6a86302ac71d82e70c7218b46ef8e5901364dec6e0943107a60b046a3935d02360a9c3a18d98a863377c04d937b1b820b9c9c481a9012214cc6a3542f8dce203c3918ddf01364dec6e082e72712018c10981cd03f60a9c6a34e3b888e38eca16c27525ed38ee22381a90c1a4fb471d9415266636746ec8dc31a4a056c10a942b854e48f2a0ad40f1c8610843058e46a81f10a4211860b1ca14fb612a825f1b4138ee30684470352024403180cf0dce203c3c187231c764fb46e6923f04e20bc29f6c4470352024499993d79b3a14cc692533384e216ac303523f80c636bc6e68de9013609c41168215039607f271dc44700c607cc19c8393071a165c1d5860704e237620f9c60b03e514ce08d82a7254102ae33980ab266614cc8c68e4b1c7648fc16b8e29281e4f1673593d704ba10c4048806303a24fb42ce942b112548fe07880fd278938ee05593331cd619cc299918d1c9610c404e80911bb64dec6de82610b3a48fc9858e29035238ea91fd3331bb614cc07d941504ca37da71dc09d26f636f471d8673231a392c91f92d9285708546fb4e3b8ce6463472583a5075238ec8ad8e5ca47f19cc8c68e4b013a023413281b91a660ea472e4533a66614cc07d8df701fa185472e459b84ca48fa299c0ab266639ac72b842d0b3638a49858ddb0bae14cc9ebcdbd27ae1b02299c0ab266639ac9858ddb012205d49f68df7042a29fc299932aa7db023413493ed06154c2e048808d00c6026c9bd826f1b7a08b4187826103960a9410981fb0e4e1f54375940f019d166e999859b0fd6483a2cdd333241e4ccc6de80ab1cd610b404881a900c6098c06784e309d24c2c6fb82150b3550a62ce83928b37026c131921d045e08ac0e588930b36166411e914ca617026c371881f0dae4ccc0488265247e08a49858ce6a7e708cc9f95427819e1b8c40f87a10dce203c3c1809d0ce60ea422a83ef071a0cc41f5542581f236429f9d3f32821508e022807aa84334cc6c8541f9c360c2c18f8e029a6702743398d32a83b0d04083841c9a6710d40878d3307d94cce3399333231a4f82715c1371c554a2e37d808d061e0a949458d24a83719e430c541780c637047278df91c7e085402383a500f5505604e808d01de03ec07880fd0d9e08b401680ed086a37c491f8ce0a8230104052533389ce02ac9da81ab0122396499994111ba2505470f827304d24f1ca0d541589ce5044a09c2d71ba1504605593b5012206ac999824f00c6139c1328ded01f6033c371881f0d9603749bd8db3042a39641378e1f0d26504c301859725e2458c719804700f60ec472a4603819e1bac3ea88010c054f1e07c8d8ca66702ac2738e592666374412e9413276a06ac04880632822033c07d93c6a823139c9998dd1035602340319414a66702ac2738e59276a06ac048941728224ccaa0bc0fb01e237b491f8cdca82702ac2738e59276a06ac0488e5101fa504ca0b8dd105ae387c1398269283736cc6f69419842a4caaa0bc67904ca1862a09c4e71ca203f40558e59276a06ac048808d00c6504c9998dd104ba033ca0ac6e7101e1bec16b8e1f061e0a949dd93cd1b194cce031809b26f608b46d9802d0076072c13080cf042601143718893103e165c99992f0a827139c72880fd015639649da81ab012202340318449071250446e8825d019e1b9c407872305ae4f54187830b054a504c6d982b31c0d504e0319221042a381c18f8deca823037c05584e71cb24ed40d58091011a018c9bd822d1b66072c13080cf04261b9c407872303f60a9418793bb054e387a9ecc09d088219cc9ec540f833e365a8c4c2152311502e21080630672502aa06c06328170ea41c75405815209328c4d18924414fb618f8e128373018c9bd81b91b794916046830f054a37b42d682511b6607449228d8ca7cf467418f920aa7b30fb401793d8a637026c116802d26354f66339809d27da0fa298dc67d013608a4a0280eca4c7018c1d48390815705dc0bc80ab24c6038c13b931b1c51498e6a2808d24c638a4187830b054a0c443a18d96a4c70b5c98d8ddb005a00a41164d33805e03b2055c60b27b2024433d867327ce027422083e907da0cc41a0841d013e02ac12782771a66498c9ea40aba7ce0274339844107d219ec1f68341083a00bc05554078462031a9f3d3d909ce))) (q (ReplayFast.packedGroup 6 0x19cc21284211a0106e60dc81f301560234306938928ae02440d48063019e4f4416b8673231a01bc37487ff0fa61b944108791035202ac048808d285e339c34985370aa251446ec54578ce6392c7278693126a0b5c6e6945184ca5142a29c063019e1b8c40f86cb00f6001c4495451813608a49c5c29701d906e60f980ab0122018c33980df01d6107c0dc8e291c3606ac8c684451c3e4e2471580cf0dc61b9440f88210dae1cac3c88e650012006c19d833d271637242eb8c5504420f6434685ef07e645329c5c59b0452335c11783f7014939961ed83d51b920fdc2cd8cd699cf395c6ed83d50b360fdc67341b983e6018c055938b083e02440d49389019e482c9c786e90ffe1f4c0dc83b30352107c29d8e64a83f36f429d8dc083734f44339918d0dd21ffc3e986e510421e4490581a9083e037c05580910a7606e472b83db1bb54f4637288210e0e06a4142c0ab01220a129c7c0ab0ce6392c6d78e4f0d26084c532538b8352107c07580df012211042228e431b5e097c06786e30dca207c41086d70f224b2c1ea800905ae4cfe6e6859b0452336c11780a4a5970fdc66d859b05ae37324f2c0630012084c03d41f38122018c21183a903e618349c492cb1c5206ac4f252cb83e618349c483a90846024403181a913cb033c373880f0f062792667cd9d0b36333a905c2d7285d27961c4838d07220cc419c944525e239620f9c3a90846024403181f31c52369c0d5860d1c564e242ce93d08f13335c2cd8dc883e7108c0488063035207cc9c480cf0dce203c3c186e510421c1c0d483a9084602ac0488063050a0e320f9c441035203ac06f83a90846024403186ab019e096c12f81f31b3a0ce42cd8229071a333c117878907ee4e2ca0846ab80c61b9c4078783071a05de0d4809106720b5c0f940ab811a02ac4f2817701de03e407d80f101fa360c6bd8ccb04d20c2c04b8d91063e10e4a0f417782ee1aac905945d04e64bdc360520b8d5619cc055808d02ee15240ba867d0cf6514c087946128811aae33980ab011a05dc2a4854b02ea01c4a2c85f128a2482c6d585c1231a4bd49658d4323ae1aac17592b52806046c47893ef054a1bdc183881f06224cae38681c88d5717c40488063019e1b8c373881f101e1b2c38686fb0d5609bc99f8215265601dc9c78d24a67f35ec693811b27dd1aae046807106164cfc18886ab039235ea905d451015602340bb81750cfa19eca2b8269021e0c2c18f920b28c703b4a30c097032d5146a2c85f1289227943398e1b28a2463498e5459a8b251240bb89e51c561834a2e945f1b6e37c412993b2a8bf182c715545d815627940bb8673011a15242a580711c4e360c6ca819f1a5e046c9f7945ba4ba1bdaa2cc44b015602340bb9456a8a34e24a2854578ce651562a494538cf619e42b8545193ca0244031944f9a5e389c08d81a702b649429d9c08d00c609dc185830f0c0e0c4415285970b564ec46d782152765513606786e30dce207c40786cb0f0601e4a25c00907194fe613a93f88eff0ea4211806327f209dc3bf838d06620ce4a228e1ea8930e242e0544782ea4bd29fcc4230c0e165c9fc542184d25082a22c673287f02741f6541fa41603b29fcc3910eff1dfc705c81f12bb1e8422c4177815619e421c84470c32023407589e50156110ca0f80ab088e10e433c8619011a03ac4f280ab087205dc711830b063e382a0bcc3a900c64fe20bbc0ab087e03ac4f2808d02f205dc70f830f06160a941888d8d0e8634ea0bbc41f0122279405584471c56257412e806302ee033c373880f0f060ea49fcc339071925760558447087219e44ae86189b57095c1308da092bb27944ae87eb27f237224aec9e5083e03ac048808d02ee50fc6d5895d0b363724185831f1b8d25764f280ab088e38ac20f8cd112ba333aa1fc9e50156111c715843f083e37446d9895d84c225726d5c04106720fdc05186db101e1e0c6d549e593ca03e407d80f11af60b5ca1f54438872110c723544180da099c076543f9af2166c665543b99c2166c6ea4ceb9bbe166c67549e585ae2792a1cc427285a4832a18c3af08a5505e04e867307da0d0401783e904ce34cc076810722e51b6613a86d8a70f4c5c0e452fd80c6351c08d814702b639a295cc0630b2e224c10a93b08a6706a40488532a483110c2238e4e9c5f10e42238e609b57018c9c349e5835202ac048867313ca0f3c04e918d087e0fa41f683ef00760d046d5942326f65004116822b04ca08bc920920d1b5e37a47178427042a011c97e92b928714906339918d0862108c71f9241282e011c29480a4a8470f3c0ba867d0cf64cc42118dd527b348d40cb4dab8ce610fc04e83ed06820cc401d918d05ce018c9ec937b280208b49c48265019e1b8c373881f101e1b2c3c194171b5650ec6d74dab80c60e341c983a50b3a36aa9ecc673011a10fc2a4854b013a0fb41a0833107d20fbc1e780632662372ca1183a50efe1e0c40f880f0f421b9c22980cf1baa093c9ec93be93cb06a4055808d1c7650c44f284310f0e10b49fa806f01364deca019309054e36344788ded04ca50ca4f2d43104c606a40488063019e1b9c40786fb13ca1faca1ecd250236051c0ad8dd8a86f1fac19c942380c60e341d58dd8a70f0ea41c649e5a862098c0d493d712ba279405581a904c6024403180cf0dce) (q (ReplayFast.packedGroup 6 0x5e433c83f30c3102b69c48dab01591aae07580df045a08a40e5822f24e514de9a3833b84b236820dcc3a902f2024403193ed0d56033a0bcc0ab011a19cc13d817900da099c0dc841f06761d149ff93db276a0b5c715842d0a6e043c07689390bee24ca3a2c33b083e099c1c48429085e14dc699860f0f0d14de3398e5d1ca2505c2a4433b883e19cc21184270842339c90685490db2505c72141b9a88e0cec0bc82670fd601b413d809102ea0234031867d0cf651240dc830b061e0c441528cf127b604dc3a2825d019e1b9c40786fb0a6e043ca3147459af21d146924cf18122018c346853b04ba033c373880f0df614dc21b8e648a6f018c6c893cd1a7d06e6a24833b02f2099c3f5806d04f602ac048808d00c624ac9ed93fd019e1b9c40786fb0a6e388c715810f1a6606e4076492b8d1a0b5c71184371c3514ee29d8e61086e393a346cdd5086e373229dc43b088a391a19ec2d71ba90ceea23833d089605e413387eb011a19ec339867906760c3c152853b285a04dc9a0809100c6376c6bf825d255d14ee29d833b02f20234133830f054a0c2c35b82e7067a112c3f580ab0cf619cc33c85271b8e15b471586d91256362a29dc33b02f2023419e809100c619cc1d4868d27ca14ec09b93c504ba1524067854b19e114ee35b920b1c250cee19e817904ce01b40558091011a018c339853b27fa033c373880f0df60ceca1685371c5638a470d918d286606e60dc8e1e8a6f1fac16b806328790cee0488063067a05e4133853b27fa033c37288210f221fac05586730c1a14dc6e48e2b1c36463419d8e1e8a770cf40bc87eb0156024404680630ce614ec3069279019e1b944108791259637247158e2925a21524a0b8e1ea59705e43f5808d0ce6483c2a4941705ae4b2a905c3a9011a018c33985490a964fe229dc33d02f2099c3f5806d0156024403186730c1a49e406786e510421e4429b8dc91c564b4470f809d27f514de37487ff0fa605e43f580ab24161a4c29b82d70aaa35e219ec17904ce1fac046833d061e1adca2382a50a76380c6e381369ccb34dc9e68d8a9aff018c6bf8d969b8f02440318dc704ba033c373880f0df634ac9cb831a9c071114701453b867a05e40468267061e0a94a2387eb0122018c1d483f3026e4f9429d843f0d1a097406786e7101e1e0c37d8e64a5a30ce41ed4e65871a006419c814d1a751a360bc86b7281114ee9e28dda87e718dc316838907b3111c261433da5a20cf40d4927f0886386a19ed2d102f21fac6ca9279015602440318673019e1b9441087910a76372470d8e2b231a110c70f8e290677175c7328c5507b20cec19e868d07e60fd48a6453b82f21fac6ca92790122018c06786e90ffe1f4c96880ab241614ec16b8ddb08863732968d2d125b306a40d38d2ea5a305e43f58d9524f202ac0488063019e4f9437288210f224b447148e2b087e387c19c8e64a5a305e43f58d9524f2024403180cf27ca0b5c3f58ddb087e4b2e373880f0f061faca1b8dd0a4ff06a40d58e2885f7112c33d86790aaa15b417d4d95888a111c9f042fb8ce63114620821d05f637226bfd3cd1a8905de373880f0f06502ca0681771c3d05e604686390c5a05e4134927e9257155449593e6989f4c2c6ed4935811a09a4185831f1afd06e6339809b275224ca0bcc1790372185471141b982f202ac04686730c7218b40d481b9083e24d42a4860d0a96313c6ec918d0582500c0ff8d9526120a9c5a485f71689365603892fd1cd21bdc6ca8d99103e4caa6ecc1750cfa19ec3c393d91c8d313e0468175071210c43c38e611a6609949ca4935883e19cc30693b51cd610c421693cf28ad06e60d4809100c618349c480cf0dce203c37d8dbb037205e449a81a90122018c04680ab0c1a4e2406786e3103e1c3433985490a9601c431c862d0a660b0468e8d4303fe07225cbc163038924d605586730c6a18b406f80eb0872110c223843f1c5e510c6db8e510b6a16746278c510bae0bbc9eb8b97125f0a5411441b982f202ac04686731bb218340dc8dbd1b6e3704349810f126a24e407682d726c506e60d4809100c605e46ec860d2712033c37487ff0fa624bc0dc82d700de02349658e5d1bb6043c14252cb835202ac29d492f8156023433986350c5a16d4a2b920b0b3a24bc62882d70d2651446ed4dd9835205e4048806301be03ac3069389019e1b8c40f86d71bb24e3c21b82d71baa4dbca1d4dd98352024403180cf0dd21ffc3e980ab0c6a18b41c485b5283e06a40488063019e1b9c407872301d6037c05586730372167462882d705f21a4c6ed92d1040506e60d4809100c6482c0674179837205e404880630c1a4e24a274d018f022796410879082f305e40dcc423084e1084306920c82f306e4225808d0cf619cc33c817926810a1604d826501d907ce04e83e882f306a40dc809100c6110c223843f2712033c373880f0f0607cc6d781791b6507ce04881a900c6033c37288210f221b8c40f86d7087e110c07580df015607cc1d492411c864b2c1ec83d50bae002499f41f3812206a403180cf0dca20843c886e3103e1b2c2238443087e02ac0f98e43259627941ea41f385ae02440d48063019e50bc2ce821325b106e6055809100c619cc0f98ce7037238a470d81ab231a387c30693891c56033c37288210e0e1e441428e6499cf) (ReplayFast.packedGroup 6 0x33c373880f0f06498a52fc25f1b3924e604c81830056047c499c93301d924d69f88d0c9267041c0cd4815a4ca1b2a36fc0ab011a19cc6ae8dc903ff02640ff43db815602343398d6103fe373219dc0ab011a19cc6b28dd103ff4b140c141b9835a06c46a2417980c6025435f940a815702ac07c80fb1af605e405580f9126905e605580fb01f235ec05580fb01e203f430a8df11c460b5ca1d417781f603e46bd40cd81fa5092055c0ab011a05e40dc841f019a07fc0bb81370d821d1452f8431261224e49fa8215126505de305817902ee06e40ff833b083e032c05580910ce637c4a168db7042a49ec10d8a60867717c4173841f011a0ceca2f83da83ff1b7c16b81b903fe05dc339931d1c5646342188dd883ff182c40a86de82fb07fc0be46df837205dc0bc80ab0cfa19cc31c862d0cf21b7c3a28c4f086210b49fa809b26f6376419582eb231a0b0470f8cd7862605f2627c67d0ce619e47158ddf01364dec6e0832b1b3208541898a1e94bf06e40bb86731cc210c42168dd9231a39423a2d2b51bf11b7e0dc86af1b921b7c99883cf085638ec6ed46dfa846503a357c41f28024ccca0a433b9be2370c138931a837305e4055874503721b7c09b86c1015a1abc19d893380c601c433986350c5a299453085f30436175c9968a5e8d5f05e40dc86df0d8202b409b874502ee02ac0488175011a018c33986350c5a0f6c49989391b3a08545328a610be6297c2da838926624a3c35780ce926705dc3a281b907b605e436f86c1015a04dc0488063087224cc06781ab189d24ce04681b901d60c3c152830b062205dc3a283db086e10e40bc86df0d8202b4373880f25161aaca1a8dae8d57018c10a86aa87b7375413783da8dbf06e43a28177011a09dc18786df04a2182c15280911a7e046c0d392a08f2309dc18782a506160c44383c06323111b7e0dc82770e8a05dc30583db811a0c3c152830b0622018c6ea809b26f6489c1168db7045e072c10a825324e506e63a2817901560244031867325b206e43f593c1019e1b9441087070f220f6c4998cd705ae38ac70d918d0dbe387a66bc93307b605dc96c809100c61d140bc81b90fd64f0406786e510421e44371881f0dae02ac3398d7f1c4638ac9688e1f013a48d421a93f319ad35fe16b893383721fac6e492d90e8a05e49e080ab0cfa19e44998ce783fe0cac0be49338fd60244152932287b705dc0dc827512660b5c1ed8e22926709d43f58dd507b710ec97b41b982ee4b643a280ab0122018c33981b92712033c37286e71042203c3c887231266339c16b8e231c36369c715918d042a387c96783db0b2e0cd48b18e1899e34c346e04ce7926605dc96c809100c606e49c480cf0dc6207c365874519e2388c70d8da71b92085467391631c32011c03d83b11c4d339e04d859719cd33c696c809100c606e49c480cf0dce203c37d8dbb25b2024403181b92712033c371881f0e6e1d140558673042a2994177828a92674b64048806303724e2406786e7101e1c8c3a2893305ae369c71582150b3a4b3a499c1b927124b643a2809100c624cc6d38dc91c56085404d859d19cf224c5e8c1cb045608bc90e493383724b6404880632712033c3a29435015606e43168635071216d496c809100c64e2406786e7101e1c8c371881f0e6e1d1410a893301364874145822f03fe08ac15281cb03f524ce1c486731bbe4c9c2ce82f918a106e60dc860b102b05dc16b8e228373182c3a281771b6e3754711825f013609c411682290352072c11781b88e8b05dc0bc80ab011a19cc6f888150e8a37e43608da1126637a41f984371272370c2eb821314c124e6137931a92671b046d08df90ce618d431683890b3a16d41098a5e902b05e404880631bc606a43a28df904c6033c373880f0df64f4c6f181a91bea36823a2c17902ee182c6f8417782f219cc0bb841f019a108c213842119ce4834a1c93b30e8a463470f82d71c751d1621384230842483470d8e4328020b5ca1143f38ce649b20bbc44b02f219e40bb8618867708548eb42f1845237220dcc09100c6033c373880f0e4602ac10a921f03f60a940ff417782ee02340dc8277061e0bc4a1682b31c050bc60bc82f106764ecc9a38253266636ba19dc08d04ee0c3c152809100c6111c2228daf1c96085412981ab265e033c9548dcc85e337a422293330db24ecc19d8dc2837305dc0dc87eb285a11149fb41b9a5b205dc0dc82f10122018c1f98e1b1b4e4ccc10a82531b9208c490e43f385ae05e4048806302ee06e412a80cf0dce203c39182f107e637343a2806f0b560e7c1d7839d067e372a1f9c2712666181c2cb923e85e302ac048806301be03ac223844524fe36bc70d825f042a033c37186e7103e203c39b8723243a0a2c11781ff04520a949108dcc837305e46f484452666219a0bbc44b02f219e430c83f3075202ac33985f102ee0b9c13b86070b7e16f45e9913d17a105de1f9942d011a19cc0bb81a924fe15242a5877e82ef0ea40bc809100c605dc9e480cf0dc61b9c40f880f0d961e0c0dc82d71b4e0854a25807a837305e440a417782f206e40bb93ed04a6369a0bbc1b907e60ea40488063019e1d14a00827105e205da3a2c09100c6033c373880f0e461b8c40f87370d9636746e4821500f6001c0fd82e9051506e60bc8de31b8650040dc43f38896))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac039872706761fac6fa872706761fac1ed8673013202340c1811f022605240bb80ab00e6341c9df944900c601c433e86791272483469d8d091ba2054c0498bd1019e17dc19582eb062605ac4d74bd180c6493a49cc72706761fac1ed8673013202340c1811f022605240bb80ab00e6341c9df806300e219f433c80951ada24e4067842d07a6345c0a9832b1b3205ac18989a6927302ac03987eb1ada018c373880f0df624e42eb8cfa92731b9c40786fb00c6365219dc68d02921c9ca24938917a219cc04c808d0306047c0bb833b1c060fca19dc72727120524a248bd1013205dc339808d030600dc089811f067602ac03989390432339c3a2842d07a6313a673d1ff012a19cc04c808d0306047c089817700c6033c37186e7103e203c36586fb19ce34cc9e18d2119f2054c10b80769a67025403180cf0dc6207c39b822f2851339e0318d2719fa37646d049398ce602640468183023e044c01c802b127234ca5e8c0ab1ae20f6c6aa8d651a9e02542168ce7042a03ec04d80ab00c6033c373880f0e46346c1538bd103f536ae18981c29b2b4fc468b4cfba7e233ea6b6cdc71a8d341e6f68dc30bae37e219dc0eb045a0cea673c1a31a951c9e6ca942d0d1a05246ca94491ada026404681770ce6060c08f8dab04e2044c9f680630e4e36746908cf91b66024c0a981470dfa1ffc3748ce7019d1c9e6ca8673011a481c2a48149289235b404c8177030600ac08f811300724fb433d86790e4e341c10a8cf1112a0e72683cded1bd24e746938095073a4a8423884211be11c9e6ca8673011a0524a248d6d013205dc0c1811f1b5609c408993ed00c6165c68382151c264b3c04981d10e4e4ae43ea86ff19ce34ec71dc2a70299339e31c862d0582052405580730cfa19e41e98ce69a0f05249d84cf19a6e33c46834daba7da181c2d593b11b5e1a3469b8dab1a0d384e67d8cf11a4935b69f680ab1aaa353c07d82151a3635b40d682a702b648f2272c4e509ba4532701cdb31a7634246d5c21519e30a9c0a9923c8d1b06b40d18d1c837319cc04c808d0306047c6e18cfb1a4a06e46ce43e9a7924f046e141b982a64b1a0a4c0ab00e6023403186730c1a05246ae8d2f1c5602640c191fd0072047c68181530372024c12e85d71c3e46341f68e1b083e10d421f80cd1c4638a41d481af243506e60a486df04ca37220a4c60d011a19ec33981b902921fac133853b1c260f6c225809d07d20fb4a0e9440829306e4055808d0ce651240a4809d231a0fb46b0803903050526a24860d271206e40558073011a018c339868d0132060c29d802b0072044c08f82651a6636ac2eb8db31c8634ec68481d1054e010c0a98e5502921bdc37e881f0ffe1bbc39281330406126c2cb8cf11c6536ae6e88d25035a24e2699c0631a8e345c6ef8dc11c9e06b4153804302a607447018e690dee1bf440f87ff0dde1c9409982030936165c71f8cf187760e7249cc673013202340c1811f022602ac0398063012a10b42eb8d9d19f634940a982a7028a1bf43ff86e9019e03e46bc468d815602346b083db00de514229dc67d0cf619cc49c43db81564faa0dcc60d015601cc046867301d60f6c67881b91b561fac9df8d330a761a342eb8e3b1c8610dc7284d3381d6039430687eb1c2619cc06f808d030600dc0898cf1083e0e249bb82a5089234cc0668d3f1baa024c95044498c2a1122732cd250e8635e2709c0ab00e602346b48d711a664c626d5c0ab07b633c40dc80eb01be1834039808d0ce64e249f1853b1b56060c01b8113023e08b434685d71c2638ee8c68d331c8d384e19d80cd086e390a6d5cd69086e3582678c0eb01be02ac039808d0ce610e4717843f1ad239440c185d7006e08b46ea43db883e03ac07280df0c1a0234031867301fa33c41ed81b91c261fac9df8dab030600dc089811f041238ec1e7918d266234dc683809302a6033c9bb86e7054a4a9a71dc44b0b621122709ccf107b606e430693891c250f6e07580e501be02ac039808d248250cc21f83db0bae390a709c0fd083e03ac06f808d00c619cc6d58183006e044c08f822d06760f3c8c693311b5e34dc6838093054e054c952433b883e02ac03980630676024c06786e7101e1bec70185d71b6634ec6ec8d089c07018c6a38d171bb2370219dc41f01d6037c0318071067636746928095054e033c95593209b5703f420f80eb01be02ac03980630ce635846b8918d263235942cd8229012a331c11780cf008a0fdc97080a499e303ac07280df0c1a02ac039808d0ce636ac0c18037023e08b49df8cf10412165c9f1843f1bea0ea407e841f01d6037c0318179067634ec68480930086054c90d4cf181d6037c339808d030600dc116811f022602ac03986390c5a0b049f1843f19e237d60d68d471a76371e2eb8d2499e34efc07e841f015601cc0318dc71b76024c06786e7101e1bec67880630b3a351c68b8dd9854e4c7a6e3c3890c5a18d42da80fd083e03ac06f806302f239646d9833b1a7634240e88093054e054c9518b609b77377c2ce8d9c9b5703f420f80ab00e6018c6b882631b561fac94c9319087e06e4a134dab815635c413183a901fa107c0398d4f0b3a36ac98c843f1afd36ae05580630b36331c109929a9aff02ac6b88d4f0b3a0e2431686350b6a098c07e841f00c606e46b7869312ae) (q (ReplayFast.packedGroup 6 0x18340a4833b0b8201bc16b8ca31c3e38ac08585d7026e05dc2a483f30ae105de0398ca3071201bc9ea817707e70f041f6d2dd010d04de221813687b7139c9dd82a71b790cee30681490c7218b416080ab00e6325c6e48dd11b3a34946ef806b02160a9c216821d07120cec29983db078235e40798cd100aa021a1edc6730886515219dc6731bb64ebc3498b48843b377c33986350c5a37342da8dbb16862d845ae84e909c61a3c2e985cb229906e634884e482ef38a46c1867b0ce619e42b68e230aaa31020a4d3e9011104de2248389086e04dc16b8e1e826f19e433d856d026e0b5c71441378ce6139c49582d71b0638ac2aa85d71881033671181011b0502b60398c8f020232ca055c0ab04b609646d340ab94be3722046c5550a6901ce0468149015a01cc139830b061e0c4415280ab019a4bd40bb843f0a7503360558073043a0522055c14900e60234139830f05660c2c33e8679065e02ac0a48073011a09cc18782a506160c443f5853b07e605dc2238136815701cc3f580ad253a33c41ed40738292023433980cd013a01cc0c1803907da03ac21f830b061e0c44152817680e7033404e833b015a02ec0648149015602343398d4f1aaa01cc6a9826f06160c3c1168311054a00ec35583ec80e70cec0558d551a9e085433980cd231a35841e780ad019602ec064814900e6018c31a862d037204dc2da92eb043627ec96792230d7648d41d48d68837302b405d80c9029202343c840cd8292023433980cd0132060c01b92c3019a05240dc83f3026d14de3ff86f487e702b40558073266a175c99c41b98292023419d80ad0176032417386730be209dc185830f06220a9499a92c102ee111ca2f85492766152c3bf87071b6d05de3398099011a060c08980ad02ee1d0c0d78d9682ef34740d28d44819b0cec05680bb01920524055808d00c6353c6aa8215019a026c913826f045a08bc185830f039648da066c0ab015a02ec0648149011a0f6c3c88d52815b05240668177015a06e410ec9390d8106e60a480cd02ee02b40468273061e0a9418583110fd6027433981b903061a3429d81130882399412e813683730234066814902ee14dc05641778292023407c80fd284205da056c0cd013a0234339833b0372060c01c83ed01d6107c22080ad0dbd06e6066833b0ce646340a480ab00c618d43168d4f1ac2355410a82530e4e04dc2da84310b3a4ee4448932e819b05240558073011a19cc0dc87eb04e60c2c1878311054a087406693c707e602640c181770226183c73285d7026d08760a481b904e61fac2fa867310da026404681830226052418782a506160c440558073043a3992436c0ab00e608746a945f5829206e40468273061e0acc185867d0cf217d4197868d8ce602640468183022600dc0a48273061e0a9418583110fd601b4031853b10da399406c841f01264964067868d1a3917d60a481b9011a14de139830f056602ac6ac41b9829218e431681b907e605dc11ac23524fa4e6a1f9c0f90156352a0dcc149011a19cc31c862d0372093c185830f06220a941f9809903060af401b8113063e08b429b8e6487e70524046824f061602ac6a7825326ae35520dcc149011a19cc1f98099030600dc96181b906760524055807300c601c449a81371a0e10c421693090bea4cc410a821b25c924d60dc841f0ce60fcc04c808d0306044c0a4833b04ee181c185830f06220a9473293b30852491469d41b987e6052436f826f0372024c04a8dd0837302ac039833b02920fcc36f826f04ee341c09b8063019e1b8c40f86cb0372175ca0c8db28dbf19cc04c808d0306044c01b814900c60c2c187822d06220a944368e650126033c37186e7103e203c38686fb0386051468e43f38676052417380ab1aaa35946a783f3085a1084a2f8d6887e708540558d65012a05240468063019e4cbc37383db1aa6203c13b872325da0c3a19dc149011a4a020a4c0ab011a018c3398149067635746978099030605dc01b80390226047c1f98e1f231a0fb41f58e1b01d6107c2208435087e0fbc36f822d24f238a404981af126a033a1f9c0ab067634bc6ae8673013202340c1811f1a06054c089802b006e05240bb8073012a0fcc6d387eb1b920fa42eb8e2b04ea313c67381af1c5233c6223942c99cf018c34680ce989f107c21486d91c351a3603186e7101e1bec9ee814487e70cec69783f30342360a1f9c1490676378c0558d2f1aba19cc04c808d0306047c681815302ee4b1c365881f0dee044c03181468677052419d83f30fd60fa449c868d0ce6463404e80ab011a18b431b8ce7189e3582673c673231a0274046862d0c6e313c673493580c61b8c373881f101e1e8437d8cf1126a34fa678c3a908a9339e05580631aaa4a646b880fb0862033c373880f0f06339c9aa944499cf19e499d4939888250b21f9c68d02924fb4339833b231a02741e780ab011a24e41f98d611b5e03ec0c18215023e33c249cc149067619cc8c6809d011a18b431b8939189f060c01c83ed17a310fc2614939a7da1c9c1e780ab00c635c46aa8d4f25d610c407d8215127251141a08d5f074a514c35d801303f924e60558435087e35fc6b447278ce64634055808d00c61104a00944500720d048f68d5f1aaa35846a79299008e0e9407d821500f61b2c40f86e3019e108c3058d688677) (ReplayFast.packedGroup 6 0xa9c108927507b50aa611786390c5a0b040be84e309d24fb40d4809109ca0c4c07f935307a61b3c2e985cb0d66348415483da8d9f3704359c0670efd139631c862d058205f42748da11bf24e741ed935d229e0bbc0598b2e87b705f427184e909ca4d4a175c6390c5a0b0433c867d06564fb4433922902fa03fc9a983d31ada4dfc2eb85331b3909e633c867d014a0cac36f82791bed087605281cb27da06a404880730ce608746578db31bda39646c68067062603fca0982eb1cae4f7c04f83db0a92484c38987ff0dd21acc06743db883e1e22175cd8d035202449da80cf0dc6207c38681c70aa6395210ec679014a072c9f681a9012201cc33d8673043a1b3c36f93df07b635d46478d9900d60154082872300ce0bac04d80eb087208a46c8822f0206084490e44e58ba6172c2728b0c87b74fb40d480910ce60c4c07f87451b824c241ed854924261c4c3ff86e9019e019469043db8cf20f6a3a2c0ff062606a4048867300ce1d1421680cf0dc6207c38692150f13019c04d80eb045208bc3bfc211243d1d1603380ff062606a404886730e8a15249098711101e1bec6a3811b1c751d16033809b01d638bc114822f0422486236fc6790cfa029419581cb27be1b7c3bf874504f236f23bfc6790cfa0cac31c862d0f12365a3a2c10500aa19e433e832b0e8a06a404880ff00ce4fb421680cf0dce203c3c186790cfa0cac13c806b10da1dfca0d486d885a019c9668e4a8e8b18e43168e6b09ce1d0a36fc0730ce632fc647916519760c4c3498b9c8d9f19e433e832b27da06a404880730cf619cc64d8da11af61d146fc806b04f237dc3678055020a1b7c391c5490ae21bd63bf85c08dbf019c0398c9b00d610e42218df11bd21ac419c859d0dce203c3c18087073e0e3a367ccd301e614cc69346ab813619f4126822884f318e43168788843b19e405281cb04f208741f9806b27be025c08280ed07b710e430c421d85ae1aaa0e5c6cf04e2026c114822f014a4fb40d48091039636cc6f68d8d00ce084418980ff0d5e487a0e5c0a50d9e026c138822d039600b4012821d01aa03a430383db248e01cc6498c8f25f60844033831326c90f6e016802500e6491c64d421d8cfa026c1388229045a09340e5802d045e4fb40d4809100e61abc10e844701da04144368c9a843b19e433e832b27da06a4048867b0ce61bd4436810501da10ec222856d25a60f6c6db8d75043a36f21edc09103524fb436f86e7101e1c8c33c867d065618e431682c102fa0f6c10881fa90db01cc6498c8f25f608440338313243d1bd6039867b0ce619e464d8d7b1bee041427380ed087615b46f8855517260bbc62246cf8dea03a4073860701aa0384367477f8782021a367c3f3252e4f7a355c6790cfa029419586cf0d551bd6a0993bd014a1bd403386cf05ae19cc21d85490a9619e433e832b27da370c6bc831301fe21b431c862d0efd21b60d480910c7218b40e387130ffe1ba406783d326b11e4637480ce8d9f02949ef82d70d9d1e26273877f858205f2367c09f0cf219f4195844b0c7218b46e18d790d9e1d0e1608cd68e4f108498246f5814a19f433d86730cf20cac37a844726811bd616b86aa8dbf1ac46f88d911cba03fc9cf46b18842033c08181011af51aae33c867b0ada19cc6e18d791bb6375410ec31309ce15545c940a5814a036c073819d043a35746b28d4f012a019c12f86ab029235c42cd8229045a10b4663822f004a012c358833b01e6352a358c07319160fec1fb8d5f22c235a2355c27b274d087605286b1043a01cc3558ca28d6319f433d853b014a08741f986ab81aa03849ef80550d1d1a36039867d0cf60b5c29d8c968beb1a4c2aa8c44843b029410e8073194619f433d8dfd032a059c959453b8b36065a10ec62d014a183431a85b501ce036c31c821d1b66396497882c11a760a9c5b082d705de37444978b06843b1834316863905824f7c04f859b043a14ec16b8cce8a770a9c9a5421d85ae08721f9c07305ae325a09bc1012541029603981370136099411680a519161a4409b809b04ca08b40168073014a322c08580ed0c1a35c46a78d651aba166c33d86390c6a18b42da8d610b3a0b0468d82a70a762d8420c8693087235ba052c137013609941168073014a328c3488137043202943c4804b1b4e019c306931d1c56387c048809b04ca08b40e58e1b06721674697811b003a1ab4410878125910296048860d026e026c132822d005a08a4117859b0352029434685f507e51a46085802d004a1a3e1e1808687e701cc1f98cae8d1b043c21b80ec8beb04dc04d8265045a00b40528025021603b41ca808687e701cc65f842d1926019c1f940a58c1a4e2409b809b04ca08b4016859b0c7218b43c382c127c211240528db31a76394466e80f70a65029633d859b0832026c1328229045e08b4048862d0c6a16d43c392d30396086405285f50d1a333c6db83f701ee012c9718d748d1b19ec20c82a71a7e331469b83f70b3a0be460945f58b36086429d868d199e17d46db453b8ce614ec5a1468d8b3a391c66d85f587ee2cac2f98b2e8a772d741e88b28814b02446a38e6119d6393c08d80a489cb1a3c8a64449821e10e407640a58672012c1fb80f7014a007435886da87e701cc6498cb318fe097c02583f701ee0cee8dd80a4826f01cc33d86730cf2))) (q (ReplayFast.packedGroup 6 0x207c3d084e5036a0c2408a8cfd1a1a3444689855108a603fc67a44e587b60264339818302260c221a8c0950d62033c6f880ff1b210c260d686e30dce207c407870d0df605141538da11aea4c4c6d542ff9a3a349c0d182fb81fe0c4c92b41e989c601ac33e867b112d033608f8167256647b2056c17d02ea208c1e9809527da0f6c0398c9b25f6321c64781ad0626033c371881f0e1a499c16540a5822a05440a24083814a02240568e1f1bfa01b41338083043a0c24714408382ea34bc0398ca309c601b4085808302ce340c08a8e27010e0e7c6c181a100ca1fac6e48e23019a10842ac81e910464ddc2eb80371c5647b404680e927f2386a0f4c14f00ca0a940a28e0b0ded02b605287eb00da02240ba867d0c7218b433c80ad06520aec0f4882326ee092c17d8025030a05b495d40ad814a01b4044862d0c6e02b49bb803723da06d425e42fb814a1fac0398caf0293325c30685d7197d02b605280ad0216138c036862d0c6e4a0a056c2a5014a099c3f5806d011201cc6578c8f190e325c04a81a300ca096c3068cbf085a175c056821d19761a4c0a481e9176e08bc30087fd1002200c40787d50ece1bec3758733019e08840de8017028905262eb842d04b601cc6438065191e068c04a82c30292279c067815101e6320c0c28c7e843b02640da8448815b01cc3f58c970bae10b412d8c8700ca323c0d1809504ce01b405680cf0dca2084395814903d208bc0e7822082931ba43ff87630dca2084356825b00e6321c0328c8f0346025415280990ce60c4417f8693197606d4a1981831956044c08f83391906073c027801c815701cc64f40a58112029470f80731946138c085806b0cfa19ec04180ab0b36066c0b38dfc815701cc65184e300d6042c04180951b0605d469781a107b618e431682c1104602ac6e485d71c56183c71180cd0842033c373880f0df637f40a781a100e6328c0b393a0814b022431c862d05820294271860d2712042c0358175104619f433d808701060e7c0a782fb23fe166c117819b26be059c0be814908d208720a4c1491c0d0bee04486390c5a0b0405282fb0c6a18e40ee806b0216138c0418087013218d431b868f079205b41a8811f0079138e02b867d0cf64daa17dc0a505f6059c085806b0c5a18dc942867d0cf6066a10ece0707a234ac271821c829302540a444e3854e369210ec21d15f90bee085806b0cfa19ec041922f00ae066a0a4c2fb02fa0f6c1e983d11a5606b406781490dc6001440f833b0f42115467043ed8b8e0b321edc06500ce34820a4c0cf0dc61b9c40f880f0f421bec22a8145054e36da052c175104602640398673192632bc6478c8700ce097c04a81a3054e183465f842d0bae325c8ff859b04ca08b41178c7f006e03cc025833b23da0f440da8b490d2632ea044c0890fd602940a483db0fd635746a581a31aa6096c6aa80ff062635540468d6100d209d43f58d53253208c42d6933c87b7029404487eb0c1a0522052c08900da01cc1ed8ca3014a04341f680730796328a1edc08900da0f6c052810d25ba1bd21f9c421085a3982052c0a52836022404685c0814b18540528e1f01121fac6e4860d1c56175c0398ca30216360c036867b0cf2388c9ef8055010e0f247138571082e38642ac83f11809029605280890fd6504a052c0a501120f6c1f982d704ce1fac036862d0c6e35e40808dd509c612fa1f9c61507e5138e21c810b0cf60f04043802100aa0164a19841b0a8611d21f9c0890fd64a6430683db03520b5c1f94397872e12fa1f9c7eb24f2099c0368ddf1baa10b41f98dcd0d2216c410443f3821601a419c80cf0dce203c3c1838d0fd601b41cf83a1010e01646e543db8fd60fca19ec8210dca033c30a80ac85f70bec6c880f719950bee08080f319c10bc633e867b02ef481491740a581121fac94c80730c5a18dc93f80a51946387c6e48e290216139c1788e2b0bae05dc25c42f19c5210ac6c187eb0c1e023471180cd1c360bec2aa80690553033c37487ff0fa614d2052c0890fd6504c044860d0d1a1fac33e867b014a065c085806d00aa45ba052c33d241e19e433d856d0ce6139c16b8ddf0bea35e2046c4450db102260468d4f00ce359404a80a51aba4fb46aa867d0cf20cac6a581a301fe02246b8842d019e1b8c40f8737055102266ae8d4f011218e431682f107a61d0a178c09501fe068c0338313253e08bc1788d530136452a178c21b01110aa610893a4839701648ae408d8396029470f80911b06067c046931d1bc6360c07f8da700ce094c06786e510421cac7158073194601aca0d810d07960bc40438dc900420aa2178c25303a2175c118822085530434035867d0796021c0128055049a08aa046cde31b0603fc6d3825300ce02342238211039a0aa406d80e70c0e165c0fe871f103e1cdc143822f04620bc2175c2710c0d0aa607f819f0ce615242a58e271a5e046c0ac924c84f30f0425f40a78476029a046c60b1b06067c0488de301fe019c1298e290856033c37487ff0fa6139c0468e22843b0bbc59741cb839602949f681a9012219f431c862d0cf20cac10e80db01ce09e46d98ded1cb23634033831301fe0b0469d9353054e2c3416b85f71ba24edc94f4279843a039c06d86790cfa029419581cb0c7218b413c852705820bac11486ab055235d46bd8d991a3a) (q (ReplayFast.packedGroup 6 0x282392c725230a05323dcc1570c490afe33082c0856f0adc31982be8f5f010405047ad8356494a007c095001d0cee047833a8f57019c449479f81e64b8a2d7c06f0b5d05e621481788e0f094c38346bb80d21aea3cec1a1252912ee25d84bc8f370d1c8c1479781fa50c23c7c4252755087e293821e8f1b09549d2453384be14ca38ac08f0e291e2613d93108f0f01bc8f340a5834202923c1c06b252d1dfe03592468d1f01bc347477d83424fba3bbc1a111e11dce04794108ee301cc8b2476781ae4a3203dc06300f501de031807680f3018c03c407d80c601f20fdc06703f50886049822082f702440bd438f80d20e3a050c08f01410f5e04a83d6871b01a41c6439380d20e4a1c8c0690721080e033820283fb019c0fe420180ce08020a6c0650299052e032814a828b01940a243d5812a0f52051c08f01451d8e40b880a8ec3205c3f74751902e1d423abc8170fc91ae641386b88e97209c3cd4745901e1ef238dc80f0e351bce40786f28e87207c9e5468d903e1a3239bc7730ee11cd63b987608e571dcc3a547278fbe1f72391c7df0f911c7e3ef87b88e3b1f7c3cf47198fbe1e3a389c8050ff11c1640287f08dfb20143ce46fb900a1e3237bc8050fcd1ac641986b08deb20cc3f9447d8ece11f2375c7670f551ba63b3877c8dcf1f5440046e58faa1c72356c7ff0d591b8e3ff87be8dbf1ffc389469190421a4236cc8210eed1b3e41087188cef20bc33b46bd905a19da35cc8250ced1ad641586768d6720a433b4621901a1882358c8070c4111f63d7847c8d5b1eb423e401d8d7a0072355c6b900391aa635a801c8d231ab400e468d8d520072178c0f900c60bc2338c26f0459189608d806524ed17d6082805524dd1766a0a87868ba701b49bb45d18136465a112c09b04490f9604e83e4816b025c05a420780da081a1f3c09d07cd0fae04e83ea841701b4105420980da0822106c06d041908b604d822c844f026c1134229813608a2115c09b045512b632384ac89ff19cc27f45018ce61402281c6730a0513f633984fc873b01bc1ce408580d60212045c06b0115165632285948967191c25944af8c8e12ba255c647095512c632384b0810f01ac04345cb8c8619c2044c3cf011116b603992f2841f01b4107459b80e632fa29dc073197513a60398cb689cb01cc659443b80e632ba1f9c07319550fa60398ca687a701cc64d435180e6325a19ec07319250cb60398c8e864f01cc643431b80e6320a184c07318fd0bfe0398c8a85f701cc65142f18eae01da11ac8050e6907a607d92c683a30b8412241938c121a2a0c8c1930d1206420dcc211050d060e07f8daa82fb06a403382a7063505de08d8065269905262a484870a05051e1968683064d04de84a82a72015022604186390c5a08d4044808304d24822044c0890c5a18e415e40cf8ece1e5a044c67d0cf614ec0418269063e0c2c06a80e10cfa19ec044817727bd0226044808304d20c7c18581b701aa4bd41ed809500e6324c65d8c97085609640e8829b045e088419e872a811319f433d853b0111033640f8704811302249ef808304d20c7c18580d501c20bc2044c0730291020e044808301564da408f816d03d102b604780f50476012c05040838106022403980ad0fd60fa409b8d2f1946387c6c18de300ca0684066809501fe340c08a81511c4e033c0da814724a1033e0448d2f1b06340c0a880831bc603fc70f809500e6328c27181a100ca1fac1f4806d013219f433d819b02fa0414711808722c20f041cf82fb1c32386c067833524c104de041808900e604dc6578ded1b1a033407f83131a76342408a8073195e07a40a780651b1a4ce49b84137810602b43f586790cfa0cac04481b9019a4d9c09b414788564c1a09bc089010619e433e832b0fd60fa40dc81e9029e0bfc0d6806509c601b404c867b0ce6060c0cd8113020a021c1cf82fb026e051c37e87ff0dd21e141a891610782361c6c5833507190bee036841f01da09d41f983c10f0d04de04480830cf219f419587eb07d206e40f4814f05fe06b4032809505f601b404484e30cfa19ec0cd8105010e19cc04c8183022600dc032809501061fac1f481750c5a18dc67e81371a0e208c15280a50dfa12fc3ff83c10dd20d4209bc06d04ea03b4103843b054a04dc6f842ff812a020c3f583e90cf219f41958d1d1a4e0c4c18482ff0852500c0468d3686131fac03488ef1a6e02346b641b980e6326c97d8c87191e06b418981b9190604540a88073190e01949b841b980e6325c64d867d0ce6061408f8c7f049247b4119935b153606d455385d10bb206e465d40ad8106022403980ad1a5e328c70f8de309c6033433d86371c4e360c68181511b4e094c0398ca300d606841ed867d0c5a066c082808702fa09e4711417d81fe0254393855924ba1b8a056c08907b618e431682c10cf219f4041832b00e619ec3128637015a32bc6d98ded2672363469d84e3019a0a9c07f831303d23424052814f0dee12b472a881f15fe1c3424d81c91c6615648b08e50815b022431c862d058219e433e8083065605f49f6817510460f6c04a83d3015a03340f4814f05fe06b418480d501de139406743098112020c31c862d058219e433e832b02fa05d441183d3015a03340f4814f09c601ac1e88087073e0f2c1ed93ed012a0bfc0d683510dc6) (ReplayFast.packedGroup 6 0x297a70cc67f0cf2076e0ec81db0c81384e17287c68d1b019c0e6868c99670cfc6594e0b885a0ce42ce83929c070f9ca1f85171a7d37e607a80ff1ce137de0ad814a9beb041c12080b49be3194434b4831906220426f4d1490ccd378e9b9913899e333c41c64ddf8d3e19646ecc2cb0b95375603784c0902b108c1d488150721373602083f70145372e2eb83d69b9309a414d47bd84661ef40f44dc78e4e1af26e1c0fd084236da414c0511051370604d826f01d936f613982069b771bcc09946f18762126c03c86f10265049609291ea8f7b1ef43664db780ca49426d9c5850cbe19026d5c335066643626c1c251039e08c41104403887a100a699c1a1255e052a692c1b304de0c123edc50d0fb6156a690d19f0ed9339617c91c492af1494059819a92a309a4187493d927a0cba4a2d13b0d2924f62248570926307e4847491f8a3e15aa48bc6a10d15241e28d868a91db146c2554235846a36ac2e38950917f120425548918c862242201c347073908d66c1823488031d5c3fb4387816609321bec37d004e0e1a11ac917120e100c48f8235127a348417284c5080236ac4a88643011e22fc3cc88ec917f241c201891f046a24f469082e5098a100445f4917920e100c48f8401046a24f42628d2105ca24c41ac89171b562544321808f016623b2498c9070806247c11a893d1a420b9426284011b5625443218e39112123b66728890917f36ac4a88643012a3954448c69d0d151f1e08480b48f330174207834106fd08d64838403123e10046d589510c86024404a869f0f96344449886730d1608d417288bf0bde245c11fc46b0ae108d66d58951120e100c48f809501221f2c6888931046a08fc48b44058e3e1af211fc659090e14f466984b907c20f7c1ce4235880219cc11a8095011e0d642028d6f0f3108d633a8dab12a21a7c321808f01261a2c1728d3305c622fc3ae88ed046a08fc14088908803100428f893c880314146928505012a023c3e386fd128a24c428b8917089e0d6420049458f8a1ed426285051b56254423c849f06ba2512201cdab12a2255c0488095011e36bc4988d910a0a148428d8917127a113c27787c70dfa100c2f589458b8625126d7c515090212b26d5cd8b102646a44ab4d138bca344a30fc7b30fc6164430f849e9b4f12042584da185de0b7237ac5e923de1bd42ef4d9d8cc2130a6ccc47f095d225635188949b2f149c34a4d9585e60ab26c8c47f0959362e9c88d329b0f0dd42ca4d83825635fe699875b233e0a8a6bdc6a30d1535e63e28d758a62199a6b7d3031a6535b629384fe9ad3198425e4d5f88fe148c25544ef8a5613ba6aec26f0615356640986649aab1a9434547db8fb21f6c3d98531094218743324d4b827e12c26a3c44b0ab5351626384a10256066a69fc48709fd34ee147938a8f971f2c69bc7351a67024404982de9a5f11ac2b64d118a123442695d381062d349e09e84ac9a4b024404a85230a3224c4688891e9a4322fc0f288909a3b47bc98182de9a371bf43e34d13812a024c6894d17a6e61992689c5770bc1344623c84f09a1b09bc9354d09812a10b43a14d078a4a466c1719462801f067c08d84e7001d340e28b850299fb07cca1f834122e533ee67e81a719f533f667e8fdf035e411a67ec1ad035206c47f14cfb835606a480b4781a5de1e021c7c38f102b205403d4cf98092019407980a1014a1b5e70b86d699eb147c0cd4cf1902a01e2675cce721ba0ec486a4ce7874a0eac86b4ce19ee616747b6456f8ade3b240788f4a8adf03e40798e7c8a8b151424384fc8ad315bc3408568968702845a181c499b7042c02c916c99af06b4153814499a7121c289853d09f91f7611887dc999f0244033825f035248ca1a5c2430d150d261a583490c8105f6153817d248607ea09bc13721cd332e21b839c998f0504662c523032d32fe23f84aa997711e42754cb7839a1d6490b81fa99670eec1ce4caf884a1d0a191c3230d1532ae29480a2994f0ecc03c8ca38daa1bac22c4c9f8c261a2a64dc10b1047015c4114c978a0e1aca649c25d25b5323e07584749917148434546178c2e1a2a224c269036e1122643c1b716191cb60e782210e5a07c23aac47f0ea9320e2ac845298ff0b941254c4f8b2e0e72620c1c501462d0e977870e9653144433b4b0d84ee45e257ec6f30db505de0bb8220819b03340bd473181fe01243984a5f8cee1cd416c4939a35e0b6249ac3fd014524be08691708e6308cc398492b9c2e2012478c559038923be98791850d51225e21b84749127063c0c6881690db0a942e182cc80fb01f43f7c7ef0d95219e1d9855900fa20ce36886df03890c86190868a905f00241c6482d8aa607149c2930e905701540829170904f04044134829893604ca413c559104b1d0c92d482382ce49ba410d30f273205ea300c6e70c01207e29b86a8902f1844345480f854a0c12406d31500f5202e19f839c900f1ac43a04805834e046c987480380920282400c33f07760e0a3ffc27706191ff618882cc8ff34ab43be47f386220c123f8c19f00860bc23f7ce170ef91f9e084841301691f9619f83828e63028439882208fbf4ab498747dd84a2073c95b82208fab19dc39b8316868b0d141a186408c4b01dc91d86248fa71d343a0472d8e361cb23e4c6bd0e4e156a3dfc71d0d791c8639087bda5de)))) (q (q (ReplayFast.packedGroup 6 0xf54035806f1e251afe059841c8a671afc1c943d588a2113c22683a7075249e435286090c263acc29988d309b601b403580611dbe3a8c7708ed109f2095c76d809506720f5406786ed03423af2469c48709b601ac46984f91e42340478c48d381c60384037806b1e46130c2ce86610cba0c344a288d29a030ce47058d0107a93aee335881122763ae617791d48a67114422683a7075249e434086a50c123acc69f80e101c601b40358eb11dba3e3c75c86610a660c347804eb381ca0384036806b00c200bc2a48edf1d663c8c13092851d7602440d386ed26a250fc7058f1aa4f349e403583a107520e9c7855253834e494a942c0e1005647aa93cc02f003e0e7c94283830b6e19141bf83a9074e4a0c07280e100da01ac93c8eb11dba3bd47c785490cc2145c345928f1e020a9c469887524b608443068eeca51f038c070928aa50b0ea41d3806b24f24a1477a528d863a0b32942c647250648cc07280e11f1e15243308daf0a2a4a14345528b863a0c32942c2e3027a0b3a941c0e501c201ac33985490a75466646281ef128d2bf67f1866a871f1a948cc401b81462bf409940078036001c1c7528185e643b2747c06b1d1d49fe2839238a4fb1b2c932838c8f031e04051527b8426493a93cc06f00d63c7c1d49128a4ef01bc1d4902302ae41e293ac50d093d49ce18582b6a4db170c1c152638b8e170c93148e983d623a2935c06f00da01ac76c9267842e422a49dc1eb1275498e0f58902a4c3171c43d525d8422084c776525b80de01ac790859d1e2549669d18286a47f4964922923ea4b3217c42b9245098a216a7c7c0e501c201bc7c78548a48f170c92352578c2a3bb2928c6592489493e036806b1dba49367fd815720ad491e42381eb10c14916037924188fe12fa91fd23f099a1324480523f923a134c47f4eb580de01ac7568eb51d4a48f62ce923b8422223a91bc1511d9948ce6ea80e501c201bc2a486591f1f121c25f4f7b9f1e01ac753cef502b23a9a747cf7b24663a3c03581511d4d48ce7bd8f8f80d63b027bdcf8f02ae05747bd4f8f9f1e054c7f447258e4a080a917ceaf02a23a5a781c02b003e05024a2c06b1d660a9c78147d7928a1f5a914c2f3237e488618a921b8e6e20f24abc2e512ad48664808857037e237a90ac15702ba3e0a909c5230a4a0dfa907c5190d154836037806b20123bcc0ab9062a41701bc03582131de54326037806b1de6085486452098d0e092a004c6d10f0a0ea41c6800900f11eae12987aa8d771aec0fe51b9834e06a48dc52078c7618fc0ee520586660e8c1c651fd839a09840fe480d901a1e928fac055020a02128f3c4450739476e20791d786820f928e2c25701ea4b6a27bc4f723d51e561eb85ff0dce1e528ddc489069e19028d7c51707be1512410c1a70236054441051a1820a021a8cfc1bf233734ac3355197a32e190289fc5671baa44fa8cbc441069e0f9a8c4c17505b5461e017801f0d4615c444a846b0701460e0f781e5111145e640987e30b2145c62f783fea2df11fc8b6c6610c8133162f58cc4a2cb1a9c8c3516180ae48028aed0e70545455e1ae90d98aee164280ec61d23b53cee28f856c9e6b121c27e8d078806130a662c35b0b21256e2ed922b0d29101e35a86fd080d243e283852b09d522c617280b30491227684090950bae4272014c6550af64532010c029121e22c4010889c92a7143417c8a5e913b231c06e803312b6086c103809b113a33142db895303f24202662c89d118e079c4a5490f804238ba46bc09d0132146428048b7916e3cec1f88f34916f0fdc1fd901c916300a40108e2f11ad22b623385708e93188406fc71f093d00a6014874881b7149420c402981be037406d8029012e026417181970322341c282812b05461cac33b85ef121d2296171884f812e02646624749914a1d24456864f05c6391c45888b68e93229404b8099109e148c3a4484f8a46213c04b809905c6391c0cc88b70256455c7f1c8131cd74744151474985c604f40cc402180423f8c3a48e6b21b1452e151872b103a199286cc8a50c9e0b8c72390d9116e22b4458c50d098e199440987b3012e02640cb81910a3204ac80588b0a1cf1bdc3a350d9812e02642918199027a0b42723c2e31c8d411e23f83978cba0e5a7aec51b1b211d2601087491fc5246617c913c922b08dc1188f5c9227037406d809d061e020a487c5e912311d2617180df01ba036c014809701320b447238191032e341c095813d0a0a146415187490e561c7c8238915121e402c489402185920b8c01050478bde19da80bc4c9201711e425045df8436177a7efc09d013214547ef4fe39cd6231c0f2889c998f04ac0c84021812e00c40108099198e06427efc4810a053db604b8099032d3d2e02080769ce31a7471d4e6b85c239a604b809b04953996389875c9cc31ad437b85909cb3193c72c4e5da34220da72bce570559396615686651caf1b1c40e4e558a5613b2728c09d0132393e24385028fa7193c15187d30559245648a84c7121d392e17183289c8f025c04c851f032d390e81e90b705ae43aa71fc0970132064271dc6590b9538e63b188369c670b8414a832e880b101424f4e2f8cb21a842e54e2984da074c1044e2780ba02d2711ca51147e0d6c5174e1f88fe12ac25e84bf088632ca70dc5e90be647d252fc5e90436) (q (ReplayFast.packedGroup 6 0x3b4c77a81711ef638ec43588690c9646a4265881110b644ec46286950b3a2192299c40b063637542af8e970a660e7c2b285630b8201bc0358739129e3a7478b8e7b074639e24a7c06f00da01ac017801f1d2a0e0478b8e7b1ce6185430585b71cee48f474147398a660e7c037806d00d60184017801f011e1ce476c8ea31d7a0e8c30a860b02b206840798ed71da23b841c082570862170c699823b054a1ff494f47398a660e7c037806b005e007c6fc83810b16253c76380f30c2a3bac0e6804b042208ec12981f1050e1b3c39c494f873e007c017838106fe185430585b70b863ad4767894f09ae04f44324ecf811e01ac030838b0b3a3b3c77781a101e6094c108823b243937e6037806b0c2a182c6fc8ee91e0a16747864ee980de01ac1d18f231dd537e6037806b0c2a182c6fc8ee907463baa6fcc09f011e01bc035806104a637e47918f051d563b147868159034210c46db8f0300320e4a791c06b013e37e403783a3009a3ab47638159034208ec5a145338aca158c2e0806f00da01ac0308f13196a3ac476e8ecd03423c5c740808f01e63c8c78583330c2a182c776925b1e42094c21885329e4701ac1cf806d1dba00bc00f83810c2a182c2db8eed24b648ea78bc01f1c261a2a74ec06f00d632d465483a319491eae10887aa9d3711fc47645c180de170274bc46b08153a56017801f0c8e19141c14411805e007c20884a906fd3a4ea0383509d2300ac00f864702810226044843a9cff3c5c1fd8e7e9d1714248054e6da0ca0ea4831479fa0de0ea4838456f8a4232fa205c55f246624fc9b0894086370c6c037806b1d26102c7e783b31fa111364198758881701ac037831b1d263f4c1cf840b1fa20ec47e2802f003e3d7429e879e8817157c18d806b00de3a4c0368fa30c2a3a447da431b889a0e942af839f1cda3a2c2b7806b0636102a748c21511053a2e1d4806d1f4e3a1e10988829cdb0e7c22683a507560ea47ed8f5d00da14f47368f831f4e4a147ca8f8901f2485408d87ef0eb139b6017801f1f921e7e1bf8413250a0642226c06b1d3611349198e99074e0e8c7458e970f3e3a42226c55f00d63a6c226806b1d3a0e9c1d18e971d223a2c3cf885f09ae24fa3cfc06b073e0184017801f0a7a3d748ad837f1d123a541f78413250a02542148e6d0f3e3a1a74ec06b1d313a2e035806d1d1609841298e9d0c1a3a32440c6650e331ac4408455f80d6152c2af88810e323a62781c78525ae461496d8011261d1c662a587189103152c91980e501c201bc26884c5124213042a487191b5d1e7e025879e8fb718ec31784be8e330394069839f0abe220423a8225250648cc3ed8f030c8e148440b8cbf06a60dd4172871923311f6e2af88810c2a0894919813d0fb6134426289208fb701b40358edd1dda08443ed471989a219ac1db871910352206112923300d6220478e4f1b89f247aa6d3c0910f3d157e2af83ab15fa369a76fc5750b213b6e12f942a9b4f157c1d58225246601b444d87ff8426085c85686152119157e3ff923311020894919806f00da4494855860b0c2a44ac86e8261042a226c037806d2156449430a90dd042a03ec81180e301c219ac40c881b0df61c9c1da855f008e055c0d0877728560a9417887f32221231632e92449103134426284d3124204f443447ff844a0e7c91980e501a601bc3ff8fcf08ea182c7ea888109a2131449088c38a423642440c06f1f9e18547da80fb1186220434484151e56093411d88c4910301bc7e786151f6a01b47d182151101230e022806d00de3e8c13083ef1efe3f3c030866b10361c9c2af815703421d6436586cd1a124bbc7e680a3081a3caa440c89b0cd6206440d86fb0e4e0ed42ad83530a1a141c43f8da711011ffe112839f25060e941d5856f081601b47d38f832466084c3ff8fb91082226c335860d10363f64393843104c21e742af47ff80da3e9c10980451f0648cc3ff8311113619ac40d87270abe48540d082f08fff01b47d3825301f607341098f8301c23e5490a81a10eee1d64a1582a50d963f0493887ff03fa16747ec456f805e007c323864507063412205c0e501a611d4305856f00da3e847e5859d04c210c41f780e3005a102c7e383390f2a175c1168fae881701b47d086151f66085407d8fcb04c20fbc071802d0816103440b8f2905ca089c7d7823325ce4c043b9456f87de185420484130822205c46182e50add230e0368f9d1e4a0b944614eb3834240b2461c06d1f563e94071802d044e3e6c11985d7118515be030856f1f0e3eec7cc8fd71e5e03ec10a825302ae068404a842900824a4a2b7c06b00c210c476d856f1f263e047db8f2d02ae068410a808f00823aca76dc59d04c210c40718061005a025419c87950bae089c7bb8f271f5a3e2c02080f1042a055c0d08eb380ee4c548e247db91361f6c43f48d380de01b484986152191089646983b324ee0892705c6450d1534060ab8f84928b01bc7f681531f21114628b9284889b01ac0b543d58c961a52112c8d3075e0ecc1ea844d08a20e7c91982248487090c14d422580de00bc00f911920f208941c18945070108960379023034201b4855802d0b16084c0228759039a1b2c3668e170d9e1df40a581f100220a9c117879d2222096411290bc928b49141ba865d0b91234e1ea806f00d6234c2ac8ec691a7) (ReplayFast.packedGroup 6 0x4474345825f054e109c28f92a5044a21123f7c06f00d60fcc1cf806d005e007c6d687ef21451fce037806b07e600bc00f8d3520321fbe9098c9e8f7b057402181a10f1b084c1784451876a335c039806f20420574228806f00da3b448544451822a1fba191c7ef03d1090e66b807302ba090c1da86890d0615b42a580f9008601bc191845100ee1b4436f81c50342067c7f0445185c60b9407180d30f190c8e29e9284860b0bbc6fc4243876a1ef422880730256064422886890d0e335c037806b07e601cc182822511063b841918242860b057407c804301c60384037806d2152408482481a104260bc43128311054a0a9c182910e88a3335c037818908a23dbc112806d00de3a1c7a847bd876a335c039815d025601bc03590f302d2089442f445180e606242288cd702ba010c3f9822500da01bc85480e301a600b417282e3044e42ec3de829b21b51ef60ae80f900861ef23f9c1a101f2038c0698b43106608bc171878d85363b82228c06f20423cdc11280e300de00b41728227116608dc7ff43b581c6038403783b50342068c804901308a20c741854451876a068403781a5204a067c7f08d3500d60fcc8b3806f1a6a01ac1f9839f01ca034c23a8451102d0ed666b8073073e03940698ec708ea1e343f983b5108214943fc48418256203e342819a876b0394069839f08ea05740378061081a10543fc8d351c82025430a860b1bce393421683b48ff301bc03583f3102d1fce07280d3073e11d466b806f00d60fcc039806d1b5a1fcc7a88415102d1fce037806d1ff2045407280d308ea0fbc02187f88f1b0e7c07280d31d8e11d41f78cd700e6057407c804301c60384037806d00c2210476786150f1a3fe47a8908b1cf6070c36d831106264ab484f880f01491e3630a821302ba03e402180e301c201bc03080770d961b343698e1725de1cfc73d8f371ebe02943c6825305160a943f98f668ff339ec3fc86da90830394069839f1d8e11d466b807302ba03e402188d30da21b7c0e18311008603e40ae88d30d96104c206812b01c601bc036806b005a090c7708841108e255c0b4886f044e36ac13e886d0462420a436c15d01f2460c4368cb69b5701bc036908b2006435408a8dab0d19090e07180d304853b86109926a91a71a24343806f00d60fcc07180d300ee234c770832304853b1e66b80731d8e1c4498a815d00de01b47748ff9022a1f7a774c15d1da303e43ac4ecf99ae01cc0ae80f900861c4498a80770e1e4bbc037806b07e61a1c3448ecf014208bc4698ed11dc31d649354ed181c6034c191829a9d9f01bc0368f5103d218547af4ec78a96335c039815d01f2071266bc06f00d601cc7798cd71e2508962aa82249d6b012473dc0f30145335e1cf8eb5091e00bc00f806f00d6126c782837f098a3ab40aa81150a4a3b3c035806f1cf604ac763819b01e6335a767c39f005e007c1bf852500da01bc0358ed91d5a32a41f9879908263c3c788809508420c947758253020636dc0d08ec69d6b01ac0378ead02aa04ac0b5885b1d3b148c6c8491d923a13444904565805e007c28d856499af01ac0378ead034204540368ed901c6038403081c50e224ab40528cd7054a4a2c77e401b809203cc00d4e978c7612c23bbc2a70eed20ce0ab88329d071974261434b8e6e0c52192c0e301a60c8c14d861306950c8e19283228ddb1bb437584569ce707340fd4ceb843644d2673c06f129f18ec31784c28f1718fc2afc633098501ce03985338a4e3752205c0e301c21a9c18643b581f6085412987431b6e1b2c0028076863739141d78e2c80e70e7c18d840b0a661a8c1da83a9074a0eac2af80730e7318542b8455f8e7244842b1911e80e7102c3518571081614cc1da807307560e9407180e100da157c83990f1203e429467380f902ae06843bb821504a650ac152928b2219157e18d840b0a660ed41d5807300da157c8028ffb042a0b940c68f3d047621ba2afc533076a0eac2af806d0f16423482f80f902ae0684226478b8a660ed41d5855f00da03ec3c59057249e06840228217106720cc03b478b8a660ed410a82531d2e0eac1cf802f003e0e0430585b7111e21041c5859d0f3a41fa039c39f074a0eac3c586a300e51e2e74a8e3680e701cc34543b58636102c29986a3073e01bc1da878b07620ecc4a791168f1701bc1cf9125075e253c88c441184b24b9a1dac53300de1044811907902ae03e403690ab0abe0ed488c80470f1601dc10a861519d51e2e037902320f206840ab80f910650ed6208844b06a60ed4735878a882301ac2088171241a234c4234e1f842632da208c5330762102c18d84110ac60e7c017801f08d639cc7418e9d230e0dfc2db85c3059a198470f4e9d81c60384037806d20de40648518777054e0a9418291089d0701cc037806d1d0641bc80c90a31c5a1ddc1538817063a4422741c0731d2a0e3a739c60b0c2a01cc037806d1bce33ac845900320ba437c40b918702b603e40d082610b86084c65b942b054a4a3486844118d460e7c037912907620ecc88d9127082215aa299c40b06360e7c037806b0a663a0c7898f11075a39cc7824e8380d60e7c7418f1d074239cc7854e8380d60e7c1d383a31e1239ce351894e9bf320c48d4494f8ae21ce6017801f0952159628e837e8a67102c6ea806f00da01ac2b285331de6))) (q (ReplayFast.packedGroup 6 0x1ca79bc4cb17a5178e2bd86510bc53cbe17791a923460b62796d1a51a213cae38f87e89e5311041388f27845a00eca1f4e959d2a20da792c48b00793c8e3258d750fed3c5e409866a921f11e44874d7988f2243c3258d789e1f122c32047b188f234443d8849e9e07122c6ce4ef3891604a2777c52b1bf13ba6632852b18a515b6351856c9dc3188c3454ed1898e1292767c02d01c608b2743c2930499245e32189168bc73a1c2f14831906219922f1c57b0be6178a763c59d02061582757cfe322713aae69591389d2b14c48d44e878ec61fda740c295106539ee1bc841c9cdf1ae4726c813235134ce0328d329c8313142638bde97cf13142638be691ff018447f4e338c96345a6f3d3730cd5371e1668e0c9b5b170464f4dab8b820e3a3cac42d0f29362626a919e99cb194c6724b4381e62d0a416c1a51059219e07e886690bf03f442f47ef81f21fba004c0fd001135c62438d68972f03e45cb481581fa20520bec25f02f91cc6128873082f303f40bc470781f61c1a436c09710d9029e02580a69acb142480b4d618bca455a6a9c64722dd24d607b893489df141c27747f182ba1fc23c7c1010f1d1c5602087148f7b06d43de46bf8a4a1afa6a7c6a51c6534d617991be8f0704143c140a580ca0292347c10b0d1d1dce07887728ecf041c3b3493f812219cc04a8d65231a35840498d530fd6353ca008d710c6a18b449f4127836a049a3cfc5a90f3d335e34f8e3a996f01548d04b0d859238ba4a2c44704e203b249fc59d0b6a08d248ec53d0acd234e133820c802b5134001801519e1230e00a838c8d7718fc15e4007800e1aea459c44710fb06dc2a4486f8cc20af227bc35f06ba28b2093c12709ed21b603581051619217e1d9855908b1212e921814a83f7073412f81fa908b27a403a8a809087144c420c48109fd0cee07b8427067520fe2c3803c8acb192c2b248338d4a18623ffc5ab23cd17460e985d08ff3049c27d91ea8fe7084c93347ef834e055ca2d87b88f7b10fc27c85488f57147c1728d7a8f3f18bc31386350c76075c38cc26704111b9602c83c901090d562f58590848719342ba91790ccd07a62ba80738e32199a030c06d00c207a4039824307563fec03583a9205218548028215025605ac7f8815d108d090e035832702560e7c75883a707463abc75583550c2a39bc75282431baa01ac7588c85064e04ac8b3816b1d42057c11d82e510951b3e292819a8d1b142423c849e844b204c2848479044915968e186948ac307343d5445182563d72205d22d03f90ed66e38560871706841da43578a4a106a1aace9506a908963d9849e80c307a403083ab00e6054c1d4812b00da01ac3ff816b108d01860f48073025601ac03083a707460894784835704870e7c07280e100de00bc00f84c104860dfc6d7854886af07a403083a3074e01ac1128f0900e60554095839f06ae0e2c017801f1eba49b21c5c06b025605ac434435780c201ac03981550256132c7ae816b10b508960398061044a07a2121c8c32466247426284cb127d08960aa812b073e01bc035816b09821704121853d044a3a541aa9285198d090e42f923309a221a2112c3a3025601b40358d991dae216c26588690b7a21942ce860b1e190186039811503d204ac1cf806b06ae3b340b581a100c2108c1c584291e3a21949878f19118a1be4121885b25de3c2c1ac805110b239ec2068e8080c30d5c0358073025605ac41f8ecd00da3b7403082a5054e3c04228806b00e604ac0b58ecd03d20e7c78e83a1044a3c2c42f8565081615c2228c1a100da01ac76e81150c2a3bb412983b581fe36da030c83f034201ac08a8061076a4a9408080ff24ae3c721dac06d00d63b7412982611dda1834790435780d648dc039435581ca034c00f841308ea384c35185650d150c9637281f08647068408a930e863706940e24243805e007c113c40922b636bc1bf41e999ae01cc037806d0486418c82981e920ba089c18d821301a601bc6c4806b07e60e7c072832510fa147c23a8883089e41da18dc06f1b1201ac1f985250649089e0378fed022a01b4829812b128a010c1cf8061005e007c7a4808f01e2089c36d80a307de1d640e686cd0d221b0c1aa813320de123c1bf422780de3d24078806d20a604ac4a293150eb107a6039824319ae01bc7f6811502562514036905303d21b2c36686cf0d864bbc07d8043073e04cc247822720ee0c6c837835906ae028c7a4868d012a210c2069074863701bc017801f06fe0fbc20980a31e91089e036806f20a608541cf80e3005e007c016844b075e1e7c1c1858b039a07c41178231044e4162121ccd700de0ed4121831b034240841d990228637335c039815d00de01b418d90a92042436c08a83228637335c039815d01f2010c11281c50e224c5477080768487335c07c8073008601bc0368451044a090c84990090342482c419424388a2089466b83b3075e090c039815d01f2010c095839f01c6034c037802f003e1fcc08a81a106360c7c0e2871105361bcc4ab8133091e0dfc88c42258a96089218dc24319ae11441d787ef00e60e7c3f9811502ba03e4021831b091e04cc29b86d10eb10c6e1cf807319ae11441d783b504861fbc3f981150f7a0c440d0815d01f201bc03583f30256038c0698061005e007c14d860d0c26255c1bf831b2212) (q (ReplayFast.packedGroup 6 0x9a4186532b85e60c52993c353048511b61af846c9fdb07bc7f65323906e3d42990c51f11211f063e091ee97ff2ffc284850b17e92ffe610851117fd2efe293856c88db0d745df445d88da1174076531f8a4612b298ec57b0bb94c6e352832aa63317a473751d38e5620748e953138a122cfa8d5c36723554c46352919d065d4c3641f84ac8f23109c12e8790a60f4c1c56751438a16450a41fc12b22f916162c2883ea6171bac38b48318c9620c2984c50d14994c1e56d847911022a4a3b1c6530ec54c162f685e515e93cae795868c8fef1fdc97648818c9e2202980c5ed0bca2b2a80cd01918554bf605886ce9fff07bc7ff511183d6444297bc50d0a0e308a3ebc44f17a515763eb855ca5e7143484152f18be62a82976c5770bb94bae16385caa5cf14342838c1ca5cb13141ae868ca5c746f4690cd2105454b860fc85a0a5bb0f441ff52d983ca28d255ecfd115794b4e9bc84bca5a306540cb92cf80b60502966c4d317954b2e0748474a59310fc0f951a5a34a3c8a963c3cf06a6105a61ac5b718691f063e084eca58b0d6422784c50f8b46d434647b58f8a1ed434652c380ba06626b2c12f23b235921dac44f07694b0628c8890a57f149444852bb887e0f9a95cc5270ab54ade0ba8194a56b079453152af956e38ca60dc7c31ca92fe629384c097db4aac73747b797f22fb237ec47907a213141ac844f093e0ffc37e87b6950f2a1c2f785e7151d2a1e59585e9150d2ff68ca866497e72fcc2f785e715952fce5f985e915692fb65fe850f0a0e2fb25fecbef0a16306a55bcbfd0bce17a455b4e5588f23952955d2ab0bce17a455c52ab980a17bc57052a98a562a6a951d2a313754a9e26384cb099e26d273dc525016239ea951c4c9099a2f5a94ecc2b09a22f3294dcb51098a2c7294cc64f05554a5e6328e1b18c14a56286850918852da65b48b88a51f293c0f28ac4a51b0a0418a528b988611e46144b6989a22da2942cb3309962c524edc50d0a122e4a4e5ccb702d126ee4ed89bb098a272a941c5071c3549e603088569da3143476847b18a121ec293bd00d21323bd486590670eee43aa936c64b0c9e19345b045818b021652933c09f080d496e070854919cd445683691130aaa445292bc099012e066291ed06d222a428478081a50899352e6a5841aa477142c55c5237826648440e25143a3de1f048a1522b86ea48861a083e6982f305c2f385e91581305e57b85ef182d45c62279170a4271354268920ba36626f28eac065257d0ed626983b4a38f135426891b3137147168e285e70bd22afa8e2caf50bde30525fecad70bde2ff28cfc477233d470e9108696a34b46a473788112276137481151a19ea20bcc910519fa39e12c2278c17509e1307e2868507183d2bbe1218aeea3330d041f551878c96193c5b251838a1e141c5fd517f83de07ac4fb5179a2f2142c2838c06a2f3310c2878bfea2df197c2c38640a2af07bc0f589fea29301d40b2512b8d4a3cea893cb4b0a0e2d02890c44f0ab52df68908b7d0a162e4a890c5070a1e2dea88dcc030a1630fa888c1ef13e944368a48664a1e7017c1c050f195ca07945364c138c96193460950df83ca299a804c5e52011437607f85608aaf0bcc86e85570a9a0c5c90d91bea1bb0bcc89c8f851022153c89d91bea1b7317c2878c10a1ab0bcc6fc50d185e64562864c28122b142f62f98fd3245637c285dcc230a162fda856c5e70bca2fc2854c34f07d5427e59885071665420e5618507158941fe0f79002a0f3471c33350718bd241c283bc5f104f6186283ac3531bd317946f490d8a0e33f4c9159022a0df17b435c40df81be1fa2832c1ef03d627b282ec5090a222fea82cd17f21b1414e2f5835f0809412641a9022a05b14242888c009e473c8c7e950298bd21af2812c64d1a2d408e2f986510d29408623c8404a03f0d7c30f501d88d21afa5fcc5090a2214345fc50198a1214346225017825e3eea809c4c7169540262f48a9e9a5f1474697500383ca2942252d1d909493ffe0f58a009ff300942e94fed83d627ca1dac1bf07693f8e13d91589fb70d3c7ed4fe18c9a199a7edcfcd07cd3f6622585f10c313f5e2638d169fab1ad43898fd29fa317947e84fcd81d603647e64fd38af617cc2ed47578d661d5c1aa4c0d821e0a6a55ecc0d0bda17ac55e4c0d95d217bc6064fd18bd2179c55d4fcf82563eea7e6c29b1f653f2e77085b4869f0d3c1a085949f9316542e2837e919f01844674fc784f609127e2c4c71f753f062f385e516fd3eee80e914a9f73084418a4fb78bce17946014fb58bce17946074fb3886a110430c4faf886a0f9a7d6c5eb04853eae1a3843d07cd3e9e59882f318453e965a4913918ad3e8e23c80729f3b192c3288c6c9f3701844804f998a42102421a84ab09061204a1f4f93813a44dc25584ad068204e401e4f919f222f5426b89d49f23134426a89b69a9750fc22f841c86ef14841bb8d4a922f0b8448b47f78fee1d5c86c4eab85d23aaa7c5c06112193e26030890a9f0f018446f4f8585e63aaa7c1c06112113e0601b8039045a03aca1f4f2781ce03a47934f7f82ea0b7a7bdc039004e05027bbc61304990dbe1b786be9edf04bc1514f67825e22627afc4c71a8a19aa7a8c65305e61a5a7a4c12b02ea06626a2c52510261ecc6a24f3d8cba16d2039c57b0c9a) (ReplayFast.packedGroup 6 0xfac21f848109fe0614256400785ca32dc3228007002a35ec0c9c2d5015504de29184810a0606146d74015826e005400382e5196e148c32282d50156327a09bc2e5048a3b3c00a836b000e01740598193012e19142c9813704464d5209bc2e50a4602a40598137102e11d48f18082826f0b941228619026e19e411681d91c52148c65b8d5308fe0c1c1698e191b2206145a992770eee33ec66788670d263b6c77c815b2021219e863908f20c23bc4108816310cd2d4e2918d910256149c25b8179108a2d4c9b08ba496a70c141778b5118c224c45354845908a0bbc5a98ba785f22c2a5a9ce95238e13442f98b70908b43a42ac9060826f08b433c81d91c52148c0598cb71aa611fc18382d31c32192425681850a062d4c5d38777026e484c2a98beb108a3b025d3d0ff17092d4e23f85230a0612dc0bc813724262fac112c4d313d104de5a98225026d26ee84d90f7201e441a00ac00700ba02cc0c982e5196e19141bf803b13761f5c1228015045a35ec13780828faf0a3c309820901121a2a00ac9bb00ba02cc1bf803b01520b941228015043208b433c861101ce03ac137805d01660dfc1a1833f23220d4c05982e50fae2e9c0c28c67829213025d3c19502ea47ac16a935d0a4e2e9c5b48f2f03512e9e87f8b488faf02cc1728ba7030a140c3db87d6974f3bdc0ca49bb80ba02cc1bf803b01520b9465b86810a0a146428f818b002a09ec147861504120d0c19f83530fae26ec2938d9d09720c1c169864902f2333c5b481a90aa241e4179928493770d0c19f9357174d06a695189bb259a30a20bcd0fd21f6426487590f51dea441481e82610b3a06a40bc47d7a53a1f5c2938d9d05a643f487d90670aaa089200ac2450c32323c1164007a3660b940038245051e01740598cb70c8a0dfc01d82090c260224345818f00292e9e5d38b69173a47725d3c30524522cb25d0cba30be62e82003c05d0166001c075822d007646cc1bf4b8597722e145d38bb70a1e179c68b4c4585de1a649c982dc800f46cc003422598ce30241e88c44800f38a4120821900ba02cc0c980a905ca0d4c65b864506fe464401d833f068608b4073824f04de020c6bd84750c321a0411280070a06061400a4b9d8aca37e417c8b5f961217cc5834b49902a2ed45d28bb11706408c28785e723e120565a491a8802b32dc0b54007a3d6152400a8b69102a36741668b9d199e1a4c219800721c920565b48f1e802b053c40a8b5f22420b3400a90390d26410200acccf084a02440d58ec7213a43e477c90cf00ce0e9c07d8014999f440434990e896bf36745af82cd0d2610cc87290e9000f431c84780071de1205689082cd102a441c2fd8ccea01f167440a4f1fa26643848969129215e3c7c897842d000f16741088006844b02cc10c82250a063bde0ba8ef6880f113c2034ef7a53a3bdc80750698a1a143c5fb500f98ce30ac60485e726c53bde77b8c7b187a30642f38fa58a1a347277bc66b1693204c9c882de844b4a742a482251b3a2d22003c0fb000d2d263db929d1692204c9988fa518f62fac61e8c1918d21bf62f386fc8eef403c84d90cd1dee43b43bb90689db7427477c9011219e43bc10880fb1db53b1e34990e521d2431c763908ea6b3085c1088ed290af01847c4890111be215c6c4c2ef1b113e4e2918f92928305fc0ca419385ca4d64322827105d608b4074844100763574041819306fd248e4918961098e25020c9c52303254d562919137007a04e42564a17942e28aa8eec7b723ba2e9294ed36526aa4a72890cd69098212241ce444da1963efc84c906722063bd487e815d01fe15542264c0182d60b523ebc7d70cd62fac62b8c3d18324b1463447d79026206c3d987270fae1a345e68bf7224230aa3ebcc4518021f5c2ad529b8166036a5cecb5f17392cee94d8b3a96d32da45ba8b8f098a2e925b4cb690996131c5b6536597d630f42628c68a6ab132c2638bd896bf4a045af883527224d9489a8b3a96bf3d449aa865116bd4d969c887b30d1a44d45a3535585de1a5a940c2ef23d12d269c887b316921a3489a8b3c969344d45a451dda6ce4d525ced36526ce2c069b491c910261ecc3468919160108965dc8bb317222e7411291dca1ff43ac865831320cd40fe17782d89dcf421c1098ee6999f4a046674a17a26a285a667cef721da426c81f90cd01f6084c0e68cce902b3bdc84d90f721fe01141098814a6d3246457f493992720a8a9b3cb9b0a562e929b2c7b726c92cb65a38b2d16762c749628b50a6cb3a549aa8ba482471d4441b41218242048c32053638a2234729afd1eb03214d7628c84fca6b707e48c953598c1a09129abc661097d4d565c18b9b171e4b145ba535385de37c29a8c64d17654d3653581f918c135ee28f8d7aa4e70384939534b891a13fa9a3cbff205a3a5674a83d49e6f3cdc61150bb85e647a2816d02d21754d0600f802f00d601bc1c283cca67f192c6f484971cdd0f768bb8cfd07ba45ea99ecab309ae4cee8d9898c9307260c26584cf1301260e55484d7130526e699d84cb099e26e299dcbc909ae272299ccb8709962daa3e0c4790a121f02662c577198922a603088a88bc308642f040078752001a2f0c3cf0bc14cd606b80d506194cce16a82bc8bb715dc2ed5331a4da1992591c5090a222c8a1a5c28106954cbe2858d16a65b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8bc56149bb85de4a348e082dc8237001c1178353196e027c08d8307059a26ec1ba8e2701ae083470c84071616370e70d82f905de280a585c00713760dd41178e2701ae08a2203ca6d147a292c2f784069377046c1668307000e0d4c4dd8dc31c362c0658082ef1e062c2c5d2895317692c0661a87e70a4e1a4c77b8b009c3742d411890c69b870b3494e8e429377046c1668307000e32dc10c8e291c3226ec6e18a1514ae29ac17c850d05b2431c39a823d0ced370e1668cb71c52386410c89bb060e49dc61ac49f16d12c069408b0093774a7450b8a810eb614c4998411b8236025c02e8007045e0dd471380d30b260dac64f808313752e4e0f28a808c4b12049ae44078a1e101a1a1c1e51441046e003822f0686189408d8273061603a40db839d0981046e02e8007045e0d0c312809700da1cb42c9813706a632dc08d45d183ca287208dc0830c8a19843208477090e046c5b4929d093e17445c99295252e2f8e2628be71c362f8a5c9cc35187230a49418c208ba30bbc5b4449f8c960bbc797823120f1046e11785d11c860d1416a814f1f46127c08d8f211e05046e3358b9310261ecc3e1811a893f434c11890b88237098c24f81ad0122046c16b90bf2182370c7724fa3a00208c48024f21a52a10142f48f0f83ca29f2781c2ef171d127e349849f1df30bbc5d0449fa282127a5c9c66b10261ecc89e85651df24a3c34682ef17253be6295849fa4ea0bbc5c343459dce127c63d83451879127e335849f10253b9e97b9018893f1ecc24f86b90bd230ea312c03b06d2082406b8e2686870d0c04b805d000e164c1178c9f016a0da409b8ee70c8a08bc46f92270c493b9e33c91e50c31327e06b80d506150d0e02e83430a4a0da422648df91fe3e2c03088df120a24047c1850d05de386a226c0970cc2113416a855f0e5a0ae2226ccb7057e169431f8e4f08990d162f484048687191402e837f01060d0c3308344868701741bf8343067e327a721d0cb046242da64fc633097d2e760f2821b14f9205674a83051742205411c81e51c66143c50d426b843631ea0eac22f0cd6206c39390f103ca41a42ad844f149504861779078800f32dc003805d0242041c05a840f0536099c044826504d209ac07580e701c60da41ba8525026e19142c986130d1606240c6857103a9189639681dd007a198478741d5873a103c29281490a02017465b809703aa00f40ee829d059a2e740b9862483ab3c0c1668b9d03aa189676d8624973b2be457b8acf15b63e8c5794aa9955a131c5544121800e04843cc840f1c4e03649154ac39c4e034c02e809713771cb46a949b1937615923f3c30517391cb614e8c9e8abf01b4071927282d318244d8868a8243001c09b81690c321a0c351812083573c0c8e58d52826f01743f3412182d2001c7738593196e19142c581370a4a104c6c383690c3219e43968121196e169477b855f060e0b340d58b69253a42c48d483051022333c3a6855113ee2b7c9ad8a8a83570c1c31281aa8abf053c1528d69224211dc07580e91df20c2c2af90b12352204c8e893830545256e177913c824332dc2d281208e5b0b5476d90b71dea432c87d910504ba011410b85d70e59189688290eb05de256a2afc62512b60bbc8898f0121a6411480a8103008a157a312d0e31e42412c815804501f6157e10b8624824301741a98cb70abe0b540ca8edb0282390c0908661060d157e72785270abe113423b8ef915862da418290b195622b8c2628acc95872b0c80889bb860a256a2afc2cd02e1113633092d3097e03a41ce41d5826a122c2af8128826f05a400388a91dce164c02e80971c4e1f1c06b80d501b2186465986790d0226ec1b5813726aa152401b91eb032a129c226820d03aa354a67dd33d15f126ee71380d701aa0c2c06c805d0f8e32dc1bf919100760d0c10490af26ba47ac0ca812b21624a7467d82cd1376333c2a8936115c542c60bc8d9d059942be65b85270292088c2d28eda84474104111895b060a2bd42f98af092b74bc455142238aca2bd455f8af107ea2b8c8e2857b0ca2088c4ad504195ca2be45798c1720d240920b4c0071dce164c02e86450c12182c80780b50a4a361c1b4857123ce05a422384c0a0730b340b94ac3a022192c2b28665227a204c3d98ac305de2a72561d2f30a56127c561501195ea2bc45718acd0af61944979874882d3479c02e900f016a149430380e704ea09dc041868b031206340a488a900ba32dc04b8169007a481c226c55f03b906ae57c8af715e615ec98341699e060b340b48edb207a440c0d5844ca01f035c06c86069dcf164c003805d0452035c13880b50826361c30c86a3045203ac65986450452035c13780eb01ce08ac2e88ee69e3f0b54166814f054a3c7c3498f0121a6445407d923c9e3f438c79090b12262040c70f4ef995f22bdc0398af29dcf017405a85251dce130277bc48726b93b9e0418cb70a920524243818503b619840b582cd24ee3b6e4c181a89d8f2b8c2958ad89c334d647734cfb8cc20dfc19f84b8993f0a7c01e4b85887211d25a9c06110f526c68f2808290cf10e4260483b907626c426a8bc49077133c26389b48eef111c0a480e70c0d0fd634a869b0ca20bbc5d8422390761c9c89d850f0ab60fd48f741d9970a4d445dc40158c3a127a003c0b3000e1e641a085232456) (q (ReplayFast.packedGroup 6 0x14943cf88ff1c6605d45f98fcf03212ade822904a91ff1e7c8d48e3310262fcc60d8ab68f3f31e43cf87f184d6314a3cfc79f0a560be4596479f85f22d1a37ec6fd1f2e340474c4767852a093237ec5e31d6205747f845e382a2054c76645d998f62fac60c86fd18ad04861e885e2800f001c352864505c60484291868b0ce618d46c390a9000e1a9432282e30a461a2c04186350b2a01746c385d91a9e1d9c05a45d9800e1a9432282e30a461a2c65b843b012a020c31a859506d616dc188831f07a64bec749822f048a3b1c7148fe3067a4bd41ed878704a6176494f426ba38a31e429592390ca2297c63b4121800e0b8c2db902b0a32147c292818f031609ac02e837f00763b1c09b81211c4d09ae28285b70d4a0c4465b85950b063b1c135832f0f3e05cc47f8fbf207a426477a87f120cd3b1e3528295048a19c4195426b8a0a32dc115826b063e1a94763861902122e148ba4ec784ee3cda135c6a506220cac3cf816b04d623fe94e8edb11fe06a2135cfb120723b1c60b8de704d53b1e72a904b173a31e272ad0452352204c3e1864b1a2e2fcc55b82d71ca931e655f8ad9159a3b1c63c4c5594ae315453e504b95c607945355045a55638ca81cd0451e02428483687f11f853ec681a8ee5210a416c7d887f184261fc2815c5b70d4a0b8c322868b0c6a40ac2ca4e93a44e3a4a815c62d0c6e47e425f500f8bae0882800c787097d3f8e01d80370ce647ac92580e91f4b51140414f378c0e22cc79b434d869a0f927c7c4471e6f11142604121820e403c4194007800e357c09046098a4622fa0b4c6090c1a05a43458fb328893c7e94284d1174d31e69628ab08b0322a45a9928d1f0d0f668168f370d72204c333861d182619348a78c788243001c09083d90d46147c2db85710b02009c66587db0b293476351891e87eb47bc89d83f50be218641778fe2986b149c2b54ad795ae17cc56a4bd1a352207439b85a5862a08c4797458188d61f1a2a2cf8f1ba90f661ec8d1d090e4a7428c86730b02048400385b7196e19142ca862f1e3e2f4427e85030a8a151c2d28c35215d3c7e2438f1e9e4709dc3034f219f06088a68ec0070b6e04841ec85810c8a165431d85831a3a3c7e7908f1e91bf237c4544f1f8a3219cc28184170312205a68ecd1d0c5e18ec7918d079a0e4d7217ad0ff05aa3c7c0a780bd05ea445491e4f238a32149c95d8503044605d47918f829f37110c1ce4f839692205410d8bb49e470c148e28b9d1376295c7d28a6a9a3b18bc31d80971f163474058803d0302340c790c4030fb5347668e8bd188062f441f34d1da082146427e85030a4e05d47908c1718d209ac8348d1c9e43075408d4e6da18a1a4c861426b84d62be2629ca5f18a530d661a81a89b2b194c6ca4ce785d22d9a5afd29d16bd2d965b487b723ba192c31e822303ca345c2f78a1a8c7b2d940f28611a5522a721ecc0070b2a160409085b71f060f6432280070b2a18d405885830b0216dc04b8611102e06240c6863d0c7604a467346118c5e18ec73643d9800e16dc09085810b2a18bc31d8f23000e16dc09085810b2a3e0c317863b07b23e6c3088f209f3718643418f9b073a1f6a7cdc0d901d202d4011805b23d606527c1c62f0c761a042928f211e47041c80c829a9e430f6430c8109170a332c25c43d9a3ce0f6430380e725a939b620b840322f612e25afcee72082305c6f38b9296132a6454e8d7915352a1e17783168bbf14648d487e71026149c9c8935d09fe0f3c0ba85df10e22d7a2efd1a910261fd448c8a871612177c5414e4387c2105a47fd319137123ee2f48f228faf2a949b38bb520e22ec2246ce6d1d810486003864505ca04846bd86350b29048680085830c5e18f431d8581015e02cc04b87d716d23c84090848d1c863e3c01e4121a53a160c317863b0b6e4064116864b05ca091413d81208faf40042c18581015e02cc04b87d7091a00f47c58f8311fe01847c488fb1f36179c2868e3299cf460492d803c8faf02cc2c0900107d6160c317863b015e0b942db8cb70c8a40ac12287d7031e062c31e863b012e412c6738f892071339e31e863b19ce3e1c81c4ce78c7a18ec182852719ce40e2825c0971f1640e6094803ca05708b480cc0e701d615241ce84b8891b14642465001800e16527d1c52706093c8665b80971f1206a401e85a5026a3bca246c48d0302390c781d2bb0a05390e28c935d09fe0f9c0c091808b03001c2c04e1b82fe13fa6e1cfb303e531565318a3b0dfa2922600c0611c3221ea5d3cb11162a131c58e4b65944214ac50f40078b6e001a226c65f0e5a19020bcc2ef174d046e5e68be917ca2f6428685e9204a2faa003c007045e04dc02e8cb70c8a046c083860d0c2602d414d8525081e0dd41b480e701d6099c13480890d1606240c68571073a0524280822f026e01741a98cb7068a2d940bc81a9089a40e25b2c22f026e32dc61a8179980205e21a2d29d1dce0d1430e8b65187a11e462b4b658cd6345c40985e90f6630ec3468c54958704540d08db6880f0ba410d8b648237001c117813702361a8c1dac51f0ae1046e2c98007045e0d4c65b809f02361e641a0840f1c4e035c06c8c9f288a2b0c166820d1c32101c6e18407043246cc70d897914d628a451d8a490bde143c1da4e1ba352204c9c88f2f14062c2e17c82d89587) (ReplayFast.packedGroup 6 0x88e177928c82430ffc08d85d90b6e09ac09082230c760fd42ca42238446471431e91ef26064d74281852702ea3c845ce8da087eb176408d85b707fe0484111826b000e164c596822b129e088c31e91c50c2a184c5ce8ef71c9e149c0ba83f5169118f631e8c290a1e2fd231ec50d0a22301a111cb0304450ffe2ec811b238a0f3c1ff800718f203ac5f18229129d0ffe5668ae3157e2ac41ac83fe8b0305d466343ff889e14343df83fe8a03295c3d88a62880f2b343d88ad885eb3e1c177858082d341a461585111811052604e87f0823705242ec826b000e19142db866b11be204c40d91d127221ecc3e18727023605a417a8501083610641b483790b26112c31e8e510fce101a31ecacf15ca143495c8ef68a0316dc2ec866b102647443d987c3023605a417a881b0e4e4e4446f814904d6001c28088d70a4e18f420e844b21e207942ad89538a1a296231ec34f013a102431e8407860e0b342038c548fcf19cc3f348d78bb219ac40991d102d216dc003826b27221ecc3e1811b05ea140446b84030292254a4a7c94f216608dc7b0440791ae101c0f28a1692a7121c69f8d9d02ea0c1c16682df080e315246bc1e51455140655382a302562d9469f8d7102ea2a4c1a2c2e905b50bd6135800705ea106c1a9834518ad0bd61358007079e0d3c6a583530a020d140ba8c2082d30bd47d181688c7b19cc322841d1cf6164c3f341698c7a3bdc2db840302d2235a4a7c23104763d6a46bc94f0b2905a608d863d0b6e100c1a7826b11ae19cc17a85d911be0524003864506f210242c981690fce0c1c16682ef18a905a60b486830c3217c494041698ce60fbc0b487e713620c1c1668ccf05de26c4335881d0e6e0c5c8f483151ec643940d28257009601a419d463d85ea046c2ec85b704d6001c31e841b08320d4c22f8a8312a62f42541c66b102244ec40987b313622a0c56a8ad726a52a0e346852b1589280e17782da92a74484580463d823605241358007069e50fc0748fb30d06065c8f5811f0d9d0bd608d85d90cd6206c39385b704d6001c17a863d0832112c77b8527161118f62ec85b7079e254c293863c92a726c40f288fa8c7b16dc20180070bb209ac08d82f50cd6204c2438d3f02ea36749c8863c91f7289c47d8a248c7b18f40f28a27144228744a98a028c7b21c454142f58b6e0bd41e78419089619ac40d87270c7a2c262b289b1174207942ad850d143912361e98e9301050bd658481e5144228746bc8a1e823717642db812105ea123408d49199532143454e448d85ea17640908b710bb216dc17a826b0242393c0ba8b031e410bd62ec81210b6e05241358007069e31e47d9868305ea305c0cd812b22fa41a487842f5a576110407580e906163184182848d123210d407585950b064604104819b00ae0bd2246c48d06fd315e567868d15b5123602f819a83b3034406e829a83ab034c071829a829316dc0a4826b000e07642ec8be3069e5114a1f809d11be07540a4826504f609ac00386450c2a19ac20e8e7b102620742c991d127221cdc18a8c57091a1f9c469448da87e027424687bd0a03473c0c8448d9232123401e817503ba0a7417482df080e2a4a246c91909fe481c01e41d583aa19cc246814883ab14040a4c1490bb22f8c63c85b702422dc408dd04102363bdc29381d496e30c14581c5271ded123628085d904d6001c32285b70c1a185420c841d1cf60d3c2c98cdb091a28ac0f28aa6891b100c04e8f87188612343f3c72d0fcd24660c0934a84cb099411447e7890e45b2246c7e7059a234c667848d0aaa2e8448c8b02891b1234831906b209e16745b845018bb22f8c13580071836076630a8418829317645f18c5304d604843398c7903b2052428041d98bb216dc0ec8c77024131e61a783e697c703ac5f14c7782ea3c842938c6198c2121c9ae8fab1b39318624385de82431edc0904c57a392207439b872e97db086c16c4ab7a53a2adc5f641218b6e04825b2c7bd03212d7e06a92ca82432d7c5b282ef02413156863823b1ec5314e07392549887327c6e4426b8a46176428f85250a3214142db8b5f16ca0bbc1354c21959e344456d4be381b20a6a2ecc0070d4a176428f8be28bb3001c2ec86a50a462f8a60dc34f287d031e91380c704660d4249ac04d12692f8e32282e317c52fce0d991ea8bb31a9417180070c8a17645f1c68b0c6a165447fc5c1032e066c04c8fe3023e4d1402f80830fe30d0401e479f8a4e37e22ecc5250a32141400382e30ece16dc352879f06520b9c135c5d9253a2fcc55b90b104d62f8c61045d98bb204863f892ab1c6631940908ae28fe3315c3f88c788f3f001c47f929d05c61d9c28c85250a0a16dc3cf8bf3a55639bc8588c6502434a2c6038c611886086c090479f956e06a4161879e956f131c5f98e6e91ff001c47f82e30ece146429285050bb3305c6f38c3d0bb231a247fc2e30b6e1a9447f860d06563e3c79148ff91fe001c17187670a3214948548505156e306c63c81e518a9306e16186a518ae0b9c72a832b05320a4430a8c1b011608a48608c531dca431482d8f5b217e108481a80630082098c1fb8da698af37e429592ae98370a4418f86150452306a629c127036a19849694c1ba22a39547364b479e4609dc97f4b2d804a00ec7e448ff800e0b8c3b385250a0a16dc55b85050a32))) (q (ReplayFast.packedGroup 6 0x374351826b047e046c1ff80dd0d4609ac09085d90dea046e06e86a304d608fc2ec80dd0d4609ac003864502360edc7ed8225090236bc0c38502844b089408d80dd182e3d7409582a322fa1cac40e8667182619342858c508237176411280dd0d46046c1358fdb19a6305c61a83d8844b0374351826b047e037413580070c8a08941db8343090236bc45f818706d63c0c42143438bb209ac06e86a306860dea1dbcd7b11fe18dc476437b8f621842112c0dd0d4609ac090822486f314f469f422581ba1a8c08d826b0bb208941a1c2ef05eb1e7c2b54225a67218443a58e6f035714242858b7881bb046c13580dd05ea4a741ba81ab096631a45f5813d04490bd606e826b000e0bd41ba841b1f32107217ac5d9000e09ac08d80dd05ea42c41a1904b098a1fc21a1c1e514750bd617a8375197d037608d80dd253a33ec5c981aba42643c206ec5d9023609ac00380dd035622fc5b482f5076e42c20d5c0dd0bb209ac00381ab080e0de48258501076d06ae06e85d9023609ac00382f51fbe12046d7836b06f604f40d586250a06149c2c08187068516063178583247e4d521a1cdaf027a0b543228daf027a3f7c339881710ae3a546fc87e705ce211477c41ab86d6120495d81ab09fd0bd65b491a910264e442c041ab8f7a12ea06ec5d9023609ac06e8cbf035503762ec811b05ea42a40d5867d0d0609ac1a1859308fe46cc1bd836b0bb209ac42b85df073a1d843bb861905d6181c06e901904ea4d5431981dc8eef2d7c633476198a6319a2efcbe30bbe18643ff87770981177e8b188668687061c6c842f58bb2046c135800703561bd40cb837b06d602648d4881d0e6e0bd49aa803723d603a40da8cb3098106ae5b487b7156e20541bc411b8b6e046c351826b0bb2001c0d5846b22ee3f3467e853d0ad906ae08d8343182e1a8c2ec8fdb07fe334c3b081ab0bbe142c0f28a648bbf40942ef476195822bcc56d864d265d1bd68e286f506f10d0e2ec811b0d463f6c1a191c506f2334c37ac6f505de07945248a7914fa298c1e890bc8deb2ed45d88b831736086c2f983d10a161bd21a1c5d902361a8c7ed8343000e1d84669849f0f63079447d8a1b143e0f445134761a392204c9c889b10a4e18942c0861195422a6c5518a970bce46921a1c11b0d4617641a18fdb19a50ede0f28a57149214443df40c787a6031c1844343876e176400383430c221d821a1c7b1093e0d0a3d8c64b0cca204c9c8858115322a541ac8a96876f17641db83790c232ffc8e287d70f610ede08d85d9000e1a8c7ed8cd30c96199440e87370c220edc1a146118c96199440987b3272218442c0d3610b02280a48ac13d1b5d237e22882a2918f11ac8b94761959a2afc1ac8ab08df717bc28890c88c232a643468a9a8b4b1a8c09043b785de16921a7c23106290d0e3b085d10a22079450d41218a7a15aa08dc1211f16046c135800706860edc20d809d069e352c24084b106ee04e446343b787fe305c3088ac1076e2b921a1c12102360d4c1ba834317260dd460b86118356379c28790f08bbf079453d43b78a1e379a1a1caf915822b945008ab30cd6113c40c86fb076e01d499d41ab83ca292a090c5b7023609ac2ec800702420dd420d841d013a0d3c2378d4b090212c41bb8139027a021c16a88c700da0754600412182361764135812103560de4203904b102a1204258812b1a420d0a0d5c1210236176413591c9102244ec3088fdf090212c409c813f0356177c31285271d71177e8e4881d0e6e0bd446f41ab922a09ac090811b0bb2184424084b1027e04e47ef86732392207439b82f513760d3c7d592bb007a177c2c181aa9377120431285030a4e05d47c1491584d6048408d85d90c221204258813f02723f7c8e4881d0e6e0bd44d885270c4a237e1a788c7807a160c2ca46118c22127c5be87608c23231c30889b08243046c2ec826b000e04841bc8407102a412c280c2ef09021404281817523be0d0e177928d0686143c52445018b263f7c1bd836b0c8a48ac5f18500902b47148bc87d786861ae43b5434385de4a343df412182360d4c2ec826b06861f5c24086250a06149c0ba83052392206437d881502411f5e3eb849f118d235e11882d8918f26c417791e915ae14ac91d90448faf472440c86fb16fa04843b0ce330e9717bc2f48b80868717648e4811b06d60d4c13583cf07d64aec24084ff02ea0d0c8e488132722280a1a1c8190df6204c1a181208d3717c4293869a8a033e2417791b30fce0b541838c54880f1ec4552434386861d2c0f28a1b1432143c8b8436984320b62090ca97152a27b454e844f076e01d48d9897e8237046c1ff81210236176413580070b6e0da420e861506f216542c1822b129d0de655289ff15e22bd417786510af617cc34b8837107a1d8439b8fb90b410da62db8121023617647c486450b260de41b484070a02412c3eb850d0fe3079452b47d78f6207943dfca7d05de297a280c8c7154a27fc5788af505de19442f98697106e1d443f3935b1521101e1a98121023609ac00384070832112c280904b256a14ac283855b0fb21c9c3d990290d1a30e23d8c1e5145114065668ad908f24042203c353023617641358007079e306c3eb80eb01d22f8c7d9830b0d06065c0ba8501080e0bbc48a89ba8243046c09083ff97262be21fac6830335) (q (ReplayFast.packedGroup 6 0x4e3422a4e4f9c52092a71cc64305aa32726e4c6d702952ee602e8bb89b4f0d041c14d9d85de263a6c3ca8b03de2d2a20ac109082a2e126bdc1bf0bb135e60858d7180b2021a6a5c10b011534ae2f391429a4f147c44a4d01a272468c89a4cfd812e026c63f4cfb86e232fa3cfc25b0f3d14862908237046239da385c70b02f533d6172826a8a4339d411d8ee2854300ec01c82a086eb14841ba8e971b0d33c68ae87de99cf092c1268ecf0509333e88687de998f0f7c29f84fc99071a1433f857098f30d7c3ef45298a521dca63bc09b012e48240104395872a12fa634c0fd01f637ba628d17f21be2b720f4c1e9025631440b549d798d2191432389d713e531a6322864720fd2a7654e807898cf4ab438888f098a3188c31484bf07863142630d2650f75315e3118629097d315625f82498d0e0f0c3478cb70491314609586850d0e32dc0cd49d783d62b1a0f4c1e902c2057c09586850d0e066c2fa8c8c83d307a4321864508fb27840f5897883d311f40f4864703d625b20f4c4cb08fa07a4248c1eb12d107a623e8c51092207a42df89d698a31a1444a447d82561a1432286870c8e271c24884990996131c4db89d513c646a440987c308fa149c29e89cf256e13b223ec6850c4619fc31484b9077e159a00ec33708fa00720f4c64d03d11f863f0859098430ec41d98e3483fb094c0fe4c1ba5de3ad260bc5751cc1304e07e874a9813179482c45df8c9e177a600cc311c8231725e8c4cb17a12ffe5ea8e41178d2f462688c249773191432387e4960f03b40da8b069767150489f49d7898e133c4eb49338d0a1a1c49948cb80a2232a5d8c65f05810b7e10d82de974319549704b9d85d244d418a82191f8d2e6e32382e52359187e30f8d58972714841ba84aa96f3018c5bc4b838cfa09142464b7980ca01a47564b71834e067c7504b6588fe4d5a5a4c6470ce6145434543d58a560f5259dc115034248da20dc05508352cb67d2834101052c267ae851b00be12aa07ac23b01ea462a39dc73b050d2c1e34386850329080612f820096032ecc17c8b0695e309c41164ad9a26a0ba49a74ad783d607945464aa1808a2a8239ec6df0e792b56753816302ae403255bcab702c6055c8024ab79d4a05647764ab185c6065a552c43f09f2475a550c21700ed2a7636886e309b12a5e02080788c9310d491043b78c920edc7464a958126024479f4a918dd21b82541c2e5264129f634f857091e30404478426d83a609b41034a7b80ae050252fc3a7190528ae1a092ba942f10cc213855a855f019403382ae93ff09d410649bb81f6496403d49b1884211524b0ce390d31255633992c0927710fc1f249238c7e18cc25e47cf8a6a05ec93487ce921f1c1441c4901891612fa3f3c7130fcd23ee1708295263523de3298e5d237d23d663888ed8bd63052475c33500a61aa2470c42f24092366211920491ab10a419c838c91a3154c0d28b968de3010c37848cb86660e8c42ac49b06c1210675a86d7014919260ae81571ef114ce28a8840863303ec03d40e58a1e17ac68b407d8cb2211403e831909aa131c072853311c246cc42a4533908a01f418c84d5098e19846ea85270a66435446891b310a114ce49191b310d50c6603e80e5108a01ac18c85330aa606fc434816b12c204ac33088d51a6a15968d882a28a67039418c89611baa149c33088d5094334d490d8a8680fb039403e83192466038c070866111aa258418682f3059a43aa18cc65911e901f629980e50cc201f44658ce511ed01f633080e301c20394250830d0cba192403e82e905de236203ec665103a1cdc408874d00c2053c035883111b2255494c82ad1e02452c0fc8115062e0c6403e44a18cc2211425080e511da198c03682cf241a197483381bf11d6159484c48ed8942039442a883105e6198442844a18cc6039433082cf09423a3c43544a1825619248a5411d823a045425048619f5a21822b2c59d0ac922fe0ba88709107148425540e581ca03846ea854905c6188c2e085191aa921b67a881232325219e8e886b10d7214148cf431981f603e418c4845908a220a42bc2e90555211603089010b8a24ea421c7f50fcf1f9c10c8244902b09ec108926a8013108c004432382a20c8a1abc0b306ad176e2f285da9007148c69347e78bca4bb23efc5e521b11f5e0db886c814f03d405347bf8d3e247a3dac0f310050de628983788f63196c34f92ea8f5b05543ef479f80ca4a923bbc19f2371003e215800e8ec302443d6474b875e011c03c46f582ae00241d491850efa00640028cf08c5f142c359462580ae0212308c3f120f9177e69586668bb3348454345958a5646fa2c1c0a91d0d160602c92008a0312fc7cd84bc8837041405a41ab83562dec2888b86880f142481043b782ba0544752437b85c633d21a1c1b70615037678f8b3a800f0374172800706860edc1ba837a876f16dc00380dd05ca0edc1bd43ff8a4644dc25543eb87d6020a1dbc0dd05ca0d0c003852306d619147bb824b049a1a2c7148cdb0ce60fac0444343800e03741db834287b3339c5dc43b78a4a0b94322824d06f6184c47f868a86870374172800706860dee125824d0b2a0a3c2c1822c868703741728007068600ec135434381ba0b94003837f004a09ae125824d051e08b2112c13d0ad6064409384ac82371ed448740dd8b6e) (ReplayFast.packedGroup 6 0x188c314827882530a5432180a5054a0b3467f81e91b8d02960188295014a04d40b98615025105ce3238a7b03a5052e5838e0c8253029409a8129052e0a3c14a816d00ae33f40a58241030a05cc6e28d5705ae37ea0b9c16d030a015c043814f0c521e0c106817307860d0c6948e091c0237146ab8e111c2a0404217809304ba494a0b9c06d0575052e34382970efe393a09ac071052a05c471c40a5825201c431186870c8618a414a82d5059a0acc052816b194204d472785b1097d04d61208c95030a0b5c64440a58c2a326c14a8643014a33b40d08d0f05aa053c6858c670295029664d8643052a0b540a78129059a0acc036822f03d235041428e2500ca068408a80a5048232dc37c87011bae0e7c97486eb0126073c12d822105ae013c3488d6b066205cc72d81010f1e09b409a8e6282e7183c2348faf1cce175c729412980e205cc6488db91b46326c09441d38c860b54125417382e6315a0bec4230ab20e9c22c417382e601c434286230c561a1c321829502fa0b54166814f058209246428c7d011e03cc7b6833b1962183465e826103a50cee0378629089235a2124c17302fa326c30a822f050a092419d81e919d90cee033822f034207a4660860d19b61a3c68a8d05007e09841fe833a8577321c6b4428599c6350467c8d0e8493337c6858cf91a7905f603886850c4618ac14b8295045e0af422a8cd51a5233e467f8057010e383444a83c1077a382420e8dff0ab20ff4592417382e6090403886230c560a5415e817d08a905ce0b982410c1a0aec30a80710c860a5416a824902fb05f462b4249829e321464a8cb1012604040e9c4271a6505f602a824882e7183412080710c4618a465e805518a901c6321829502fa09040b982d5059a053c15280710566074c07c86150c1a0a1470f82bb84b209846ee428581f2018c6cd8d1f050a36d46df8093034246143c842859a3e02943dc8cf7030a35320e9c173052a190c166807105660a9416a814f02fa09046bb8d7304b2387c07e81d280e30a543218173059a0a9416a817d048201c40b58185050a35446918dd71aee1fbc2ac86151ba50a160be80710c860a540b982d502d606141428d8105ae3522142c17d00e2190c14a817305aa0b340b58185054a0a146968d5b1c4a1fbc2ac86151c410a160be80710c860a540b982d502d6061414282d71ad50a160be80710c860a540b982d502d6061414282d71a310a160d1817d00e2190c14a817305aa05ac0c282cd054a0a145cb8711255a37da142c55905ae18546b3426d81261e7a0b9c17d0062191c14a8173259e092e65c81e91c1905ce6be80f902fa09046e281cf00c6053c0b982131b461854306806d1c123854213826d0d964af43a5839f0752092c6ff426d84ba024c11787290e8608840ce81a50bae02ec708843f1c0905ce0a78d7d02fa09046e2804504f605cc09581851aae0b5c0cf82f11a420c520b9c07102e5092e5dc8e0083a718546c7417d808a0a540e9824b01fa05f403c86cb1c2e0a1466a8643059a0a94661826d19910a160e9817d057509b60d0814a82fb092c07e81d30d0e01143218295045e053c16a817d01421b6c96b931500f6084c6d1860d1c9e16c470a85971c02109c1c8424b8c860a54125814f05aa1854704424b83a608bc38a828483a71a1c12580310d0a19143218647045e0e7c30a860d0b92165c1eb8cdf1cbe139c6da806d0b62074c1368e45054a0e9471a837d07de10640a4805f1a1634f44208d8e89cf03c402282130e4247f21ebc6430c8a0e7c2e4860d052a03f41d983a907ae139c385814f05aa3832385c6430c8a17243ac8db90b623922273c3b3075e0e7c3228647045e1b34977877307de0df471b43d78b2e05f46748cd9029e16c466682130eb2485c8fe42bb845e1c52142c61519bd05f632182d519a905161f881130bae1e8c4f283d6826b107c0da80ba82270fc44d840bb8d0e0a5c69d8285012e092a018c643052a02ec018813505a900c608980bb1a52047c6ab8031006e0a3c14a8d7d02ae0c2c0a24113806234a408981571af9044e07480bb1a52047c6ab81a70062018c0898039004600dc3428629051e05140db8e1109fe355c04886850c8a1a1c3238197048202cc6e2838507ca073c6ff8e0511d6139c38541459a52188c31582bb1bf6081c6d18213039a05f205dc2950c8602ec16a8e551c1902ee0a78e55006201c40898295008a371c152816f1a8202ec0a291850da2397403c80fd0c2a396a72ec0310072008c3228647073e0e0c30a8e37075e396a05dc2a5019202ec0d68e1f1c4a0acc6dc4dc78c86371a72ac03100e20a540f4816b1973190c16a8cfe994f03f46534b0783d233fa018c02300621a3c62b412983d233da018c0310c2a32c2018c295052e008c72a8455190a0a94322814f022600e43218647191a00c41cf83830b9218340d08145194a165c65e86ff074248b465485b1192209840e6820280630a5414b81290061115632182cd193904a601181351ca900c664681010c8a0a5414b8023007200ac0188647051e32e43068cbd084e04a43d1845507de0e1465283f1195a10fc5834129997a320401c862b0c5208bc97492ef0f6a31f41208c9504ba073c11085d7195a45ec27c81289973323408080231caa053c65c878f0aaa1e9c18dc6df063539569378e389ca3)))) (q (q (ReplayFast.packedGroup 6 0x2dc475b81a11d3d110622083e6928b026c4a24c8b8c8e322a70ace1522e92ab626584c71559145e0c8819b0a322fca1b1c3630a2d057602180f902ba01da50aca0d142a131c5044e65836a10fc8f680392889398e7318c0f0bde2baa731c5ed0bd62afa72fd30515d617a46384d9b8a56366a72ec6510a561a62685cd0b062d0b7610c82dc8cd30ba433483449cab134c8a44e4f85de386a725c52b1d75390e166816c9c47474c1514e21899628f270fc1591d090c2e13b830a9c370c5c9c091a89c2b3e6c3ed4de19bc21c426fbc66305990d368b4834d097d378695688049bbb03c47a54dd9a3b23a2a100c1ad0401374e89d8df084bf30942f28c2684b7097c12d90809b9701f492242b38aca3ae2147c28f0565104616d82d9100a490c2084ad5833e2b526a4c5eb1a9136760d093ac82fb04040be458385c6160a657c51f1b39247e353891e8d231a94657456382161a4220ac5630829031e91180c6998f144c6634a9781e22a5a0e8c29503a12a560478a94961311fc5844dbf8bca4cfa3d6c1150f5936ae34e8dd891ff19f447f42258a3e08926cec6830241366e28692c48bc705542f145178a2e390a3b3c2e10ecd22b628e88ac928314644a04d8f8a964bca3fbc5e50fed360614e916e9aef0ee444b4ad581e607123d7c2330f5d20b60d98dc08d7713e48bd463182b220b2301c6310d7506c60d886930c05139e56a84e707560e9c1d18f0895ab2b546bb83b1075a3c426bbd11707663c1256acad52231159e34f85669ae704fc09c85848d7b09cc106461f867e4a1a275c50f06be131c30f43f98d7a101c39183f909d535b628785eb0d71156e2ad84eb08960f3c05d4d6b8ea20aaa6b3c655234d2d2617186a51691356e17288908e8b0b8c3a24d558be23a521c3c2e5070d2d8610281dc927b1a9c28f82e3127a2d826a8c479201613b46a6c12b256d3526288901e9a670bbc8cd49078c8e241a697c6a31a5d2b5656a91248487090c1a98fe11026219c40840f5842203d2696c65d097d348e2f285ed154534860d281a31061347e2c3822c98c31714003479381261e4a09acc61026a3cc2150c2a106913466339920e8cb7196c163869d0b95345623f8d910956017c1c0833f097d342e8db82aa9a0b193c9ba4cffa1160e8c8444a91809a0d8454880a299ef0bbc71991c9106220742a78cf699f313548e44cf78e6e2a1a679c5f3263933a62868fd699bf0b1c71d4cd9a33a1a943404343888e09dc66f81b719d20d0c171819b19e6336467b809926224674323811f061e0b0c53d860b022133de13b81b719be33a41a182e303364d146aa4cf384ee06dc66f834305c6066c1878dab00da18ac74882c310dd0d0e13b83428deb108c37a4ced83420712674cab10615337e28c851f116533660db8277190e02641858ab11c8e146499b4c55887e31524d8c42d1361335678483f71e0d1eee45b901a89ef13dc3dd8a4498c3027c09a823b1ff91eee71184f706b228d227bc4f71c451d161618328817f13643dd874524ca1c441c680cb017e0712217c42f0aa60e3463084d88d131a24341856a999b0ba417c8b768f930efc44b43f987e20fe43e44cc991a24c5c3ee4cc382be23c490888288de3045c3784cc1832e016c0ca4437886e13022eec5dd1cca0b6265cc5eb0bce31ca657c2e116911576295855c9947328c75f82132099328e10b82111d7932863519144920f1a8c4834c9b86be0d5264ac2e5032932266268c6783d6299262ac341287d2e4e21a840d03e52d863538e4a95ab139c1d78f1284972b54125450382ea0b5c28183cf21792c1e23f8b929603086c5854aa190e20be40ba8d6d106115161a9901c84f301f42a2426d84da0be413c468185c60caa1fac68107e927960d981908f8f10343e380271f5d27160808cae93630cd46e545398aaa14e23a5c047075e1d2a475c04511d5029602383af014923ae1d4874a90970ecc2a88ca30e95151e19f854690830a7c779483ba87e0f9c28b84fe82e715440b94791834a1e42406c21506311fbe22983ef22d214d626d85348fbb03e40b18078854f09748074201854e212c100401384be004a0fdc2a703f51ee607d8aa08e4b06d40c8420388461e9496b9204802706b403282a700264b6c9509325002e080a009c01100261c923cfc25104620a1a3c8c4251bc11a3e347915e8ee701ac08580ec8eb3068c12a87428e9703f403d472182061162385c27108820f9c01d822c837308c40dc439188620e42348cff9010d192620486488d1f009c497454787761ffa273c4e71e160ea488f44e787420e9478e41a9835220ec95384d709a2271222dc4710ad10f662f685eb15810f5e1778a5886770bbc5d642bb96020ba45b042b396b60ba45d7428f85de0be4582428585de2c0213cc26d05d226ba136cd9d1341092e8338ec102b63fa20bcc17907b1092689c8b5a846f2be457284c7159d08860ad816102c63dd20e9c547025105ce2128ca6826b08dc1188f328253146470d40bb8a4a105a052c0fd101a044a038c0ff0fb900c60388031191a02940188cf303d2364a052c031052e208c6be403180e200c43218647052e0a5405282a5059a1154035812900ae29ec043814f1a520e7c6e381a1026a3824080855911e21c5c375878f02fa116422d8e111c02107c21083ef017638142a39168826b) (q (ReplayFast.packedGroup 6 0x281244fcb11099e2642423ce47108e247a158c2b11bf10bde29282f691372c442848b12911f223c6668afa911f0ba41778b1e91134054780815720d9220e0ed822a90ff07ac51842438aea19341214491892226da43dcb150a0e2c4a41fc83f1b2121de0f58a3a90eb148c0cd46118c22056c0ac8ec91d8a0fc476546118c22055c7858f1d07e23c62308d0730c2241ea015c02b1cfe0fc41fe8e7c8967148c25684b309060e0402e819a90d72fcc340486986a63662432c2a310c304ac4ab485b86a6467c440422585ca4ca2017c523044a200c09e8d990ae215ac02e8413024e00ba00fc01f1289216600f88b690a3007c6b9482d803e20b2423c01f1279161600f8584908b007c66c4819803e4ac2226c01f0899205600f893287ff007c1ff4149803e0522406c01f26a9117600f845c8e5b007c39647db803e3e4a362c01f1b81187600f8d3a8b83007c6434449803e112210ec01f043903b600f80ec807b007c01e44eb8bd617945de4405862a086413d88b086ab101430e8d1681bf14441af84eb0c36187406f83548b1b35246ac406f899e01ba2afc2e3257d148696c8aae89e30b9c16d446d9c822f52200d15506cf00c41c342f785ca02cc1ab8199079e13c215bc8090b1a1a320fbc3d1080101f62638de680e70d7c2888c0880df352478b406d85c20cba035cbcb08da2f7a030c2e705b100b61b388828057335473c401f803e0184930801f00c2498a00fc06b00de00b4015801f1b960502035c52103ee01ac74c887e80d700b4037802b003e123c0a0402d83ee01bc4238e8f00d601bc17b802d00da0c7c03e80730c564a2203ec06b0c4601ca035c1f700de226c423884509aa01ac37e406f83ee0adc2e081f7005a01bc03588451b96157c161887f00fa1f6c0b584c70a1a12fc09584770d890ade15b8b5285ef07dc016806b05ee05c40b5889b058604ac3ed92f885ef07dc44d8847101a211426a8dcb05ed20360fb889b005a0b8c353891f0656149c1738df9113d1f6e32788748eaf17ac31745c183ee226a290c1f716a50dee35382e3065d0d3e3528b9a83ef01840fb81eb000e240a186c12f22950bde0a7806b0056007c0a086fc8563149c48f427982564be20fbc2b704f107561088c9081c714342958d5081a707dc17b82aa80e700b42e080d3003e0b8c1bd87ab194202d2016c0e300e601ac0ea830d005a3bb20eac1d500e60854016852083ab038c92782b081c700b4158807300da01ac070cca3156e058c0ac82111d4500b601680e10c2a171444a8e990a3a4d02016c0e1056201cc016887700de01b40358845037e038c26a84c9069e3a4465181d50c2a171c17283cd124212a46d640e390ee0ac442281bf00e601ac3ab40e1856201cc016806100d6038490c80e30eaf49ec76640e3908a0ac4016923f09aa19647c440e181c600b407085c115060b52071c2b100e621dc07180d300d60a6c4548281156e3afc7f3815b20bd1486158807300da14840ad82132119148603682131fe504d6290894f02b604d2158c2b1005a491a337d2710d96203232bc423071915ce11e87d487db14f479a42b1805a0b54070407380e60ac444d434f80d6088475081551d110ac62e38b5282df0ba41a7913480e70384331802d05a900be0ca8e13032100b603982b101c200bc163802d113622244478fe10c9a15d440886b108ee05ba016c02f01c20b1c016807303d6251a016c3ed005a00bc039887701c601b47f0864d103a1cdc0f5866102de18fc16082e7251a41e445d827b05ca08b412243ed80e60ac40f58942861b01b4035821704223b7215bce9907d901ce2e28072856b179c9ba42b18b7e01ce030887b03d6240c2db802f01c20b1c7c4806110f621dc036806b120a193403982b1056a41e410b82111da90ad603082b510ed01ce030887700e60ad6177890c80e7038401782c71f12018443d8877120a3f8440e873710321c1440993910c9a07ac4818645029e1704036806b20f20c5c141827f042e20541088ea31daa068415a82b70c8211dc030807312110ade15285730b4210c473b82da805f0184186887b005e0794454402f80c20c3415b890b00c221ec070866f0cda0184037802f003e494417287db097e48cc8a381eb1f92240a1f6c6a3115a11c41f644eb8bd613aa1f6c5c526810c361f680e0856f37dc070424b8bd615d43ab416f80de4d5a070c30d01c2092c0b7855f10d2216c15b851b0eaa3a6c4628cfb10b20d4c4308864856f092c0b7855f1b96216a0b7c24b01c221dc32b812b00da05bc4348dd50a4e21ac6fc82e705e60adc428465781c2092c035865702e221a232bcdd50a4e01bc3ed848f00d605c4037806d0056007c0a0886b1f7a3e7c6aa88650b3a3a522afc06b02e10c36035824b02e249e2125c06b049503862af887701c603842e3830d0cae16f446782f31f15233e030806d120a24c443d46578b8e233a2e5c6570b9523a635184710c3121de7c385c511d221da74fc2171db93556037806d1aaa3cf274cc51b11293a5e02f92c282df01ac0b744018fbe10042ed4e9385ca0912360c6c11f49203e343880e9d1b1b040414e8785ca0932742c11f1e3539ee04780951e8539de04891d4916f0e5c2448f248f7722dc3dd8f3907fa409a35dc3410d7539d621384589cdb39b40cf81a71fc939b67598fdc96e3) (ReplayFast.packedGroup 6 0x1f8c27087de8d5b193c332881d0e6e204c9c891d10d5a0a8c0958f5d10b7216c667cceb130d216e4a782e9237a2b72356c52310b513860298d130aee193c15181e311020abc19b81190d521ab42708344998f179466343558bde14441ac8354999b2cd40f78a88998f15dc6678cc186a60d5a651c1010cd1037e26380de992b040c73a47af81e21eba29cc4250a71297e0808a5e8deb03e437a4c918d4e0ed2643c51f14f923fe33d88fe98c7024473d4bfd8cfa09aa2adc5070ab52fce2868f5e955b14346a240f584a603d2554c0632525051621081449097196468a455d8a0e1572378c0fd109505860b086f08eb303fc3ac49c5834a271229cc1a50a7106e612881b894bf108c52f4a8f955242c22f0cb5703de2a3a0a1c66302850d5e11285e106ad216e335881323a21f8c2bb885b0fbd2aa65548aad09a22b12584ccd31f562c225eed18322352f662bb8de909261ac25e5cc330a1a317a5e3cb350a1a2d2a5e2cadd0a1a2b1a1ccc39915a12f0e84f850d26252ef69738c2485ef0d4c17b4ba796720b7c544490381aa240a5bbc899149e143c51f4b6d98762e446758ace96d717cc85d4b098a7a2c22555caab172122b635388ac96672ccc26384d5132926ee12989ba85773edc62d4285850a0aea5a9d05d17e2142c60e493d927a2cd259dcb9f0a1a2e2a599c999099e2cca45dc8bb0e8124263e7890918052cc661984cf13c52c9661b84c718c5263e5a684c7166d0e3e322838e92ff25fc4c74b1196222c942888b3296272d3c2868b389623143c2868b209613121c2614ad1891212fa55bc0d701aa0364187884495572aac54c41b1886606c24bfc9ad160225fa559cab3151a17945474ab38bd217b45ab4aab96022e32550cd2320122eaa542d301158e17a46174a838a162f3a521c4511d5d26f62878de2936f2c145a58b5b1b12266a4d9c7410e9a464a4c0cb310a162c824a7c21b1a01251e327830c928b3abc5ad494389ae132c4e3493d8a122d02499cd8f2106142456843218a4633ea18ec31d06410c2e0d9830a92631a8c01749218bce0f447ea491f86ca2032072c64b01c92436289868a921738a412249098a223092481c2e30a3205fc66080b51561074e24381d2915305b40b8813b010d226e28485111481226628685111485223e04480c690ff1cbc5cf487799723042360c5f518fd13ae43b84eb17b918ee291863b10a212b235bc6c11f4a1adc055487b8062314a43bc4eb0bce2eea418c64b0a0e14ac5fe47d396120e0474d453f8586211a1f1c53f09fa331c89583e31f5d1f3e287850d17e11d8618180ec8d933d4483b932a815f02bc1c0466982a22cea28ec14310ee2f7a090c51b024113ce1a98e9a8967146c2b542b788f20ada17ac43324390ace351846b056314742b8414382860b8c35282b105660bd427986690d92135444c8761027a200c259863719151d868e385e505f2135432581ef118a260434889b28d931f3c5ea4669962a135448144f392122f6217ac2e305ea4724408913b0d920be433487cf0b2a22ec17c91c910264e440f782d909e62aaa364d1c910261a9458b8b150d9219cc3488c8b150a2c3c287906e8d932c548e488112276204c3258b1310f614ac1ea906f17fa17c43648a8485eb148c5f08b1f17b22fa432785e50aee1994409880908ee07bc9868ab30a0e1a445e942b385620acc5ff87cf03d6131c51742b385620acc17a91c9102244ec17c86690f9e165443f85192392204489d82f90f9e165443f88132722121c550466999ca149c17c91c9102244ec409939117aa16543348bce8d93112c74042b38562050c58f8b1716222e9c58a91c90a1a204c15982e720de23ec54242b3963e2e9c8e4881327222c5441885270a5619a458942b182860acc15882f489e708640e842b185f20ac217acbe103d628f2159c8a9162d050e447889b02860bd436482b316da46cc4d184d519f23394408852b11762daa159c4f32366148c6c8812b0ec226d415985530bb11d863e981590bb113ce89c8d330ec213cc72c4899a36626da364c89b111e050c17a85230c9e1a8c7ae812b0ad60a8c29386c90e810bd65f08b7705ea2f6444c890989aa482a44cc52322723aac40981bf272226f416d813d02ea3254236c1ef15650bd67ae823f8256388a0a1c89b0c9e223c11f82f508da050c5b48b6d19ca1994293852b10262dac9c886698a32462469f414382862f146c487611bf2149c2a9852b0cd22f0c0ba85191a7d050e0a184c70f9f07ac51941438c9e44e467290bb1a6639643b08813086606940a88d8902864e4444c87cf140511b65e38b6f17aa11b46c4876085eb223c44d823f0a3e1a8c17a4761a272339485d8d331cb2204c40e843327221cdc5858a030e5e09443b0423f8c9e2f845e6823f253a2f6489c850d1026345c9c8906f0bd60b6c5598bc102ea241617288cf816614940cb423f8d46147c46785eb047e2f02467c51f119e04845e948cf8a123412186c4cf0619226e58f8b1715f6226c4678b151b12240e8d98990919f2c7c44d852315f61a8c7ae812b0ad6149c159489b95f6233c351851f113617ac11f8b0e91371a8c090889b1cdd233e5d38b1519ee179458d48bb85f244ec98191bf0a4e22ec16d48c58a5649fa45dc1750a651d8607f876090eb12cc0598874916f1a9c34048a983d6))) (q (ReplayFast.packedGroup 6 0x2a8400e864f01a646cc159866726ea204c4088b3b17b22aaa0aac66318c20074069864f23660acc2678667102613545cf8b95171611e40aa44d58fea1f8c3318cc70fbe15145b444cf85ca39a40e991af0c3a0e1a1b7c57b0be62e8200ec4d5099e007424b86a30c9e199c408913b10261f8c298851f1a4e15ac293853d1a6a16441b78c111ac22f022c8cc23215a18bc5fb44dd9a4e001a267c4cf09ab198c0038d270039133e00e84971f82147c351856b0a7a06ac68244998bce2dfa15acfab1d0509b66758ac4803b034c8d9801d029e216c32786671026474415a8fb71a0a09b4151849918490ad626390ad1a0a09b43e7401d81a646cc267801d0cc6318415a44bb88f2208215acabd09760ad2267c2e5003a44e440e873710264e445ce44bb86de193c67484e118050ad68568d0509c21ab200ec85b0039078e67e861d280a03b200ec4970c9e007459d82b516fd0076327866510261f8c2bb85e50b22014c3fa8d1310221d3468b8b7d09b63abc0f18881055e2f6408c801c892f46cc06941f58bca07d46f4445b8c9e116a233cbbd25ce142461f445b9a02173c404436f8bce144468242cf8a222ae20fac49726e905de2bb87e082ab0b940aa40cd819a1bba0aac0b317e5034e069815502ee267426b84cf09aa2c6c59c8b4f0eaa146c74d9047165633ec1a98b5d1f5a2d5a0bbc15501a6193c0fa89ad0cce204489d8177139226e426389d913ce34d4293845a83eb034c26a84cf09ae05540bb8bc91a4e309a0aac0d302aa07d416784bb133626542658991166626842338e6f132a132c4c88b330cc617a42f3897d06de264a233c5090a22265c4c9853d08ce15a225dc1f502aa034c16789951b7e2682167c15503ea034c1678b071326179c583899308fe148c6c88cfb095604ac4c8836b22fa134428589990976265a167c15503ea266c23f85231b220cdc25541f581a6133c26b81550cc607d41678b33113e174426e85e90bce2a24590836f88e20dba26ecb3d1cde13742dd8b3689bb46a4408913b10261fd42f98fd3204644f41e784dd19a63e9a2e8c155166a07ac50442cf81a6055426b8523059e33ec6c88b1f02564d82167c0d30a46055426b84d5059e36440958e9b06a633c49b08b5a866f04ac1a98cf0859f2d2c58a85e5208e32fc9938b4c83eb2bec57f90471abe49b41a983711bd22c120aac1f502ee055432780d3059e199c4098811272244ec19b8ceb130626347a885f30b76262219bc0d302aa07d4167864f0cce204c9c887e3066e17442f48d05092e1f7c66745d1930e36fc4c6433781a605dc0fa826d138d0b3e0fa89af02aa46a4409939112fd07d60fa80d3099e05dc0aa85d1153106f640991d10a4606f20fbc35f03ed09b632786671026474415188110e9a0abc136415582aa09e63278667103a1cdc409939119b109b6027866710261fd42bb8d131bd2078c4048119066e207c41441f581a6193c33388110e9a0ba415681590bbd06f68e78d9082ab198c16780d302aa06f44d284c713520c1c1368dfb1bfa1eaa0dec663059e193c0de86470f560c1c1368dfc837b148c4d484d1134633ec6af90751355055632780d3099e05dc5c892f90cce0be40aa8e5682ef148c32782791b21034e0de80d31426198c0f580e598c22d5a069c1bd01ca25dc06981e51315034e0de80e5135a25dc117864f0cca20443a6881327220ba41a288571a02034c156877703ea05da072c0e5136e193c332881d0e6e20443a68813272206f44decafd05d226f257ec16f13f903963318c610c9e199440991d1136e3dbc0de866305a6039461781eb14a9039632786651026474443282e510221d3469f80e5137a07ac1798c7281cb29fc5348a7101ca291a4dbc1bd0cc626dc4ffcc61175526de0de81eb144d259610c8b0a837b06f44db89650cc607ac630899a936f26dc0de885b13d72b5c50781ef13d50dbe1b78006936f198c63089b693ab2c44003846906dd26de0de866305a627544db81eb15fa2cd24dbc66305a606f44ea82e51a7e07ac4db49d58cd6204c3fa87e3141e17942bb87df06a61ae41ab8a070a1e35cc50649bd8c9e41e41089298937747d48b0819a929f234c4ff861890b7198c63041bd8cc631840de46c9842a26ea0dec1bd19aa26f43278665103a1cdc408913b10264e448e88cd910b61a8c4a7846b0d9234ec619494f8c9e3f4468b8b531612253c32e8b6a8d5b1f3c61241bd891e33544de864f0cca207439b88110e9a204c8e882a30256013c7ae86ad10ca06f46f185e71f6e270460882f3237906f686d8d950aae3e1433481bd13a93356327866510261f8c3ef85770bca26f46f38cd50926202266cc2e517391386327866510261f8c3ef87f50bca20443a6939123a2345c69984e0937b355433182d31ab233645c58d8716fe179c4de4d8788fe0b943aa80b306ee48040558f77173526f633182d31ab235541728d3f137a2e7a6acc64f0cca204c3f18d550fea17942bb87df06a60d5c6ac4d739b8e383c3d54d598fbe0d4c3278d5f03d628742c68a1a9aab41945118d5183ca2a7a25dccd30a7a12ea57ec12f15f935162868d869a7f383c4834b6b95ce2dac5764d3b9ede278a699c5e5227220443278bd91a2d33663278665102647447b789aa95574e445554cd59a0a193c33288110e9a204c3fa939123a2) (q (ReplayFast.packedGroup 6 0x13c6232885b182232e4619851109e2341429f8b5a81bf22f40f58a5901be29b247ac5eb117b07ac5254831996a085c6f9446587c601860e882192352204c9c8806111f5078e35382e1052a15b46a788fb05a20c0418181e30b92181423286188b1b0f547ec88308adb147c723847111f615b42c185c11d010f8e1f188bd1ffd0056288835f002a163245ec3e3117a07bc481885b11ea07bc0f5898b13ed21a6095886891eb07bc47a890383d627c247ac1ef2352204c3f181eb1d3227bc66289fc917b46a440983e310b607bc0f585ef13290f8e42d83e310cb2bb40f28a7489e330cc4f18b31202d0f8e42d83e309e2263442d8865235214c4353885b03ca2914317812114b913c60f285ee87c726445638abd15760f8c47a8adc87c746a4409939123a214c41718523157a22f455d862f05462b4c0958481120606541f1817509e221124c6c1e5131921960f28864932b27c44f985110d7121965228a510a2221924c9c35f06b62f324c8cabb0a222af4737498f940207bc53a498d94ce29144c5c50f10c9260e62881eb098e07bc4f949098cc607bc54748819b7208446f9455783d6242228bc5170aad04462398081022117be44085ee930311c4648497f83d625f60f789fa923b0b8c68c451388e2144c48e496585c60b0c197493d853a2d821f6c51307d924561618170921b0b4405548f58a1e39ba294c5291bb923ce5058a6114ca2c044fa48ed941229644f98b0114a915ae351856a87af0f5c50e45938b26354a44fce291c311bfe265868c8c03180437f48818bd617b44f848658c9646a49ba88130bde41bc2f589f08bdf27e42f78a448c2327dc28689f288bb18443dd4035806600d42c442b188ba0ac23f9c7f31db2084477548618ee605aa42bcc0f18960f4463848378a1e143455a481f9446286c51080df14391f867da88f48f9f186423485c884970d7c12540d5833603540ca406b8b2201aa19dc33b18e917462e88c708d77485491743b7876e3e3475f81531fcd0f661ec86ba8b4315d42d040d580ba03523bbc6b90cee1dac39a816e8def408c2f9884310691bc67da88ec8d7730442f78aec8d5b144482945e18bc2058c0ac8ea88bc33b0c0ad8fea8bb7369c8bb45d184362baa06ac19b016a03548f543459a0a0d122e5c6530d2e35ac41b45a597fe2f4460045918b2230c41ac835d181d16461ad835d17e915ae339890c86930d2425f4557984a0d64601454586b60d7455a451786b60d745f742ed8cf619cc0418b2d05d913960d0832689c3463425f44bb842649321d4c3a909760e941d7910e8753442c77d83a9221113760b691f487eb0fd428b832a89773bf41d08efe892f1a842e5445b9db20e8c76b43f38ba636f41954375a4ba3a7c846433780be0e0a10ac25304290ade079924885170adc76e421581f6085403bc28b274601da176c41d03e50ade85283a52155072607c81c8856b13941f483a107e50a3e07592fe81cb1f8c3fa87df258e176a069c46b07ba34ba066c21715510076331828f09ba034c147851f003a03342f082e5016611ac69788c7032e1aec94d40d3819a00740698b2b01ca142c2888b45122a2ce2072c0cd003a198c07280cd003a2cac2f580cd230e4dd2147c01d019a2d3c069866323662c4c1478b2b056e001c15a42b78b8a033400e828f16562d3c06991b316260ad600e80cd01a646cc59c85e110c23f12147c01d019a2d3c06991b31672198c06f8b57000e034c8d9801d019a2d3c59c80df0b8a2d5a136c53d19a6121c15a40cd90b603320f6c4250de103360f680cd003a034c1368b5b2352204c9c891b3127a0de4147918884db0334159801d019a07b413682b71646260215bc5050b4909b67ae83371d3507b600e80cd03da0acc1368e6f26ea1ad430d86f7167a2cbc64d8b5a83db007406682b304da0376228917c819b0bb400e80d30cc603348d985c501b9033622d801d056e0bb41ba80d3092e2f0c26d866b10264e448e8814f019a143454581e5141903365448aff174e07b4151821b05b2045c06644978cc627521bac0d3027a0dd2176c45b003a034c24b91b31a8a3332066c13305da033224bc45b056e00740698663092e46cc25d8bc6892f46cc33588130fea1f8c33a8bc70aee33043ef445b90b6125c00e866308b60d1425dc1eb1429116e24b82b7003a19ac40986b90bca2acc59a88611f750ade42d801d01a60adc8d98b10868b404c59a42b7803a09b433184970d6614c43338de70c9a03742df898e84db17942f38b26803b0074136864f0cce204c40e873710221d349c889bd1546079451342798f660ada136c279003a193c069866323662e3413682b309ba349c5c08bab16e6132c2c6426d803a034c8d98b8d11e60b943278ba3098e1994409939104da2e040598aad176e11e45cc81d3235e18744b288b084db193c00e866301a646cc5c68ba3098e16344ff41f59d161a3409582f6803b216c00e4155996e3b4a00ec0d3003a0acc8d981550a8a193c33388110e9a204c9c891d103ea17942f48a8515ba0a8c26382e9068a3aac22d84bb055907d600e81550a8a0acc327866710264e44682826d19d207d46758adc83eb193c0fa84e084db034c00e82b3236605542a2864f0cce204c9c8826d0aae2db22a2c01d0c9e199c26ac81323a22192267c577198237a20aac85b02aa) (ReplayFast.packedGroup 6 0x329a103c4f91275078636e81e10f6905a60498c9282931f5c1a140e7a2ae031e53981e515d50226013803b05da120407380c7010602243388b82818f0cf433e86730c6a18b433c8027007200ec1e7918d029216b415a8b930c2a182c063859b0b6a0bec2ce832b0509039e33986790fd6082c6de85d3040e0d442cb82fb01060f4c7d980e704ea024c1e78dc32522166c30c85ad08d601a42a481690a75120601382ed0076120428e85bd04160cf42428a0516362c7c58c85f30b36183410883d2890b009c176803b04160cf42428bdb03d628da242c1f9147228f42f982f91c562d1c17d42ed996e021c06c810d24060bb2240c5c3000d117e0db86c4889b235c83c43e18a46212a091c6530556048c8df439385e64b8a1bbc47f0cb2357c1b58500868b0be46b342f585de07ac7278f2f03de44f46fc907901fe069412e82f48613170c630426b8d4a2472102cbc105f22c3a0feca2905de2a020cdc253042239ca07ac1cd01ea08440fe40d58b8e03520c0c19b032e047c53d415f8d421a0206ac14f22c203540a881591f8503567be815f202902768018ac6804304a432f802081370174135407d8a4636bc98f8d99090a0352010ce9d0a4632fc25380210b1604fc2df8381067e34b2010c647004219cc2408b491fbe0ddc00e807d089a0f848d5407d80423f7c5a4801d09020ddc2c2885103022102010c0210c76213c172807c8043165c23f8021013a08148d583090136089403e430986ee191c2268128840b3e64010409d88d20ddc237808708be0fbc30586150b360f4c04e83cf0c9248d4a1f92910b5a0fa41848331086201343c08392813b020c746888f01661232010c47f06ee148c04e81290042191c01d8d81040a0d14a1f918d0c0a16d21a2c0832536489c1a2409d812e027420c47db8076009c3ed45af896a16ba35ac5e518121ad41a9871306ad200628589208f2f0c1c04146fd88420fc43cb45e3808e01e460980f920a9088637e82211002178c0af8ea09003088470f8e888bc3178444440e181c20dd23e7d1f714f91e468dd83e48f1b035c64747399f2a3b2c0a98fee8dff14ac8da8e8a8de32ecc076455b86a6156a2edcbe10a562f3a2b6c2e5126202cc235856d0bb6231a35bc1eb14f11996535850d14ad046e35f929b06a60f3c08d461b8c36293c2848a5a8c37141c984461785ca2552301ca1d0a1a288229fc1eb0a7d155e0f781eb0c2114fe0f789fc89e325ac1af896c87ff07bc0f5896282870dcc0a143f38a4604fc74b84ae86e704fc1b984ae849714441254363971e14345d2432985c615b2167c837059e2b12178c39710b20814301427392a629b212ccae50a1a2b3a016c9db005908de30b8418833b155c5bb4143923e0ffa094c00f003902ee8e8939104f100b65c3850717110086016880c801f003c00a86630eaa46cc1718021114a1a9455b8c8b010a2432010c13f25f9003e00a800f01661494558829511f63434458400f802a003c3529150801f144c00a86a522a6050c13982e7036e04a400785f1227a13c4773864f046d003e0a180150d4a454c13981b702520b8c29280e90cc60fbc289819d001e15b42c58021156e16fc484808705e202ec6de803b287e1adc1c1868b082e185441840bb85c6149435282590ada02ec1ba427385c6005429286a5028603a433183ef22a60674007856d0d02074c306852504b2162c2df80bb0ba600eca1f83830c2a105a05dc5b50c2a02ea12cc62d1dc1050e17180150cc60fbc29285130d4a454c0ce800f0ada162c0108ab70286254418782730b7e1dfc484825903d60bc62c5898f0de2393212cc14f062224744408d930a7e34844c7414385c615b435285250d02211422f86050b7e1dfc0a191af017609642e9803b0706139a12cc2591f9502ee8c68801017509663168083087a16d2007c2e305a20ca41979227051e25449a181b703663dec959883b25a202ac01b868b07e635f46e28e111aae34a464e8e051b46096407c800e833b005435285130a4a0b8c331858b05e2186c332891d1c1a1a9448e82e30ada053c0108ab706221bfc34088d306c606744a088230a7d1bfe352828f063e3c8c3e743638d4a0084340884504ca234c1b14665a4da199440981eb0de10d8e1b185c88de31f0c3d993910b16263c47988ed0a12038c83789f686c7117c352915307be340c48e8363030218ac0ee803c85e31a94171831105a20ca419786bd12a206749a192b301561a2c6be8da31a5232741098157008a0bc230dc58b130515b609d92fc8a7f36e46c98cb5008a1e3206ec0dd1c91144e159801484f30a8c6a682da846f199c409866326ea41bc567823704f22b6a278c1ef1525120e1ae86fe88cb17ac1af93750c3639821f1c58b0de10e963518512868b161c49e402d890600b20f1c673231a020c221887d0cf219ec39c41b185ca21d20b4c26303610516080879082430cd40a240df836a3a1206ec3a51c6d01f60f581ef10e500be1a28de6802b216c2328015005e01f445e8cb903d629b453f850f22fa21a4604407d8a46304486d8cb9107d00be00a846501be119400a816910b6304462f8c33197201f200ac6a7002a216c1f1802f0cc6078a00ac0dd08ca0f8c0908a4b14b229fc63c87e90e3e15b47108014824307ac06ec6a708ca216c6088cb909e2037428581211899))))) (q (q (q (ReplayFast.packedGroup 6 0x368c6d284270846108484e9093212a12d425b840f232d036684c80d91da6413c0b180ad212e1564653904f01b23b4c0569097046e427414690930dea3fd2146c1c9051908de00280032132036476980c91e9a413c0b18107210e095c1c58ff482ff018c3ac817e8393426406c8ed301923d348278163015a425c2ac8107210e09642f186d10daa1b7c3758293019607241888313211e21bc99a40c9a09e036476980412132029c12c80ad212e15643ee81630d9a1b4497786df15aa40c41829091046e0fbc1fb80c8860b03647699099008209643ee86cd25de0b3e0568935212d03660828f4d015a425c06c909107fa4264827855904b203bc49a86dd0dc21b7c3758453019623c4101c1591fe903661019093014e03646d18da5067e0ef42d74203820a3d3484c80a7015a425c1019091059e0fbc1fb8a2b21290b3e05690970846413c84c825914be1e943d192d725de20bc0828f4d046f03bc0514203a09e04147a680ad212e0ff41018a5e828b40c4064caa52129029e05380ad212e426c2aa904e814f426c0649093046e3d348278145015a425c2128259059e3b4c085908705261e943d192d725de029c46a9094814f02b484b80a707de0ff4220834121210b3e0d280ad212e109412c80ef01b20b3c3d287d108a60fbc1fb83fd212a424429a91d6859f010412c93150695051684e904f00d209640569097028a1e3c3d287a1059e1f342fe8538859f096496b8390828b413c04780ad212e09640a242378192424c84d8237213642540838105015a425c1678ed31c3223aa167c339015a425c212825924f908de0839087015a425c212825901de08dc36586d524ca1bac1678453192a0cc41f78441213908de0569097084a0964077823708b10b3e12c80ad212e10941c64237a09e01a40569097084a09643d287a125ae08dc46189c4846f041c84380d904ae094484e9081046e0f9c01d8af0846f041c0828ed3015a0c1484b40c9815a425c84d8425046e0b3c84a834701923d3408281071da6421c12b8293213a1e942209315060b103c8488e190e95032684d80ad212e109406486e10dd60a4a064d09b046e0b3c84a834701923b4c085908704ae427422083ef014d03261679095019202b484b842504b203bc18286cb0daa1f3437587ee860b413c020825906950b3e0569097084a096416787a50f464c549778305210e041c0858f4d209e3b4c020834b8fba4262182c0ad212e095c84e83051e9a24d41464305820a3b4c84e80ad212e151c84882170e950b3e12c80ad212e03bc22983f71e9a041c3909086846f02b484b909b084a08dc7a6810505263b4c82780ad212e096407782cf02c64262167c0630f4a1e8498a89c5000601e2149c259015a425c0778458846f08dc827428d8a8e424211bd09b034a08dc139c0651fe90966056909721320ecc769810b210e0e9c84983ad2122151c84e8257084e413c2ac81051e9a023c0778ff500ca05640d08824846f02b484b8425011e03bc37682a907de0fdc26d9169212906761d883ab2122043e2a39092815b02b4305909c815b4264087810d02123d34827819d21223b4c02083b10fba02b4366419d821e421c12b810d1da6018c0848f4d0082023c82780ef033a424c218909907561f743658743043b06847fa40ada5de02b4843419d87720cfc8b1810f210e095c0868ed302123d34020808f209e42640b1819d1fea087421690950812456c10384db206220842db90f31f3d08760d080ef1c322aa20cec10d1da6413c84c8163021e421c12b806302123d3404780ef2136154c21981a5104905fe3d0885e805b0674630821d005a05fc0f38bca82ff05fc016823704b246a40f3881d16761cdc111425982fe0bbc1b14237846e05fc01691a903ce20741a58b3a846f00b40f38304843b00b40bf82730cca180c17791a91c9e37e4409854f272229a410d903e833b170c0ce417f82fe0676016822f0aae3144286809c82ff05fc3398505071d00b6016817f86121774233402d805a067411b80b304b218a474380b305c60a4c14688cf02fe08741ef8ce684b309ac0164237926619cc01685050c2207ac1c78bc4833b00b416785050f6e19cc6ad80150c7900b60168237033906660cc82191efd067631e885b033908de12c85b501660b942828e69070e00c42ee8673046e0f7c0e9861c8bbb07ac30d42dd85ca46a41778813103a4e4439b88cf05ba0c522dac3090b6a2cea16ec27b02ea0b7445845b586120b94282850117950c16618850d18b9096601685dd12320964177864b060a44f48d48e1b1022153c2da8ac50be618142dd8bd9178916ee2dd8006860b00b42ee830512311776566850d15c5140e17785050cea19442f9857b1be2177441a93911012280c23b8502805b190c34e86350c7614146ad86731dce00b417784050f6d18ee68c89328c6b0b942e1861103d62f12302cadf0a1a2b222dacae10a1a2b2a0a9c1530a5113f6272832c843b149494d821d09f916b679391ec8b3702cc3b345858aee1ad2253c4a722b114ee33b873522b20b6413d851d84323a4a202c95702560a8c3a091d126061dac20282d881bf037c0cb450185de02cc280876b23a24e441518f4905b5140639784a784f60e1a242cc610909123632982f91189121635b8c6c890303e441242b58caa19445b342858086) (q (ReplayFast.packedGroup 6 0x29c0018435015a034423a839f00f21b2c93283c50006426484888e10f92424a068c0091f3e010c05383ef081a10247a690910762051a056ced3015a152c84c80091f3e010c05390910762126c54e40ad9da6029c001861508d6182c8438e19213a03ec12b87b90da61cfc96f82871e9a08bc713409f874e04448494019a12e03dc0048f9f0092029c84c809f21220eb424d8935015a1b6c00c8dba813f426484b80f700123e7c024800302fa0cfc04f909507ee108405180d10dc20e7c1d986eb1da6115c02c877f0aa23e6c84d409f82fa044484c90970012000c8278559013e3b4c02c83bd03c305b4042417da132425c0048f9f0092424c1d3842301a20fdc84a8341209e108c0048f9f00920e9c06883f7212a0fbc07b80a70ab205f43d386df038a2b540d29031040e426a0e4c0091d3a00240e4805d081e0d042e2838483933a743cc4111873e000c0888d71039104461cf8341087a100c004800303c245a427a8111212e11d42db8f5d06f90446225839f001204446c8805906fd07861cf8003081235c408841c99da607241cf81e1081204420f0c40322d214cc2db837c83930e7c00190990766425c8ad840909f20de45c241ad9fea00247cf811500ca012404a80a706461be48c292ef0d863ad409983ef07f6123c8488059078e0dfc19881e10d5105ee1918ff4828b051484c4165868201641e38226828b067c0048f9f022e3fd40a28ed301f21eb40b08709212205ec26d915a828b00240b68ff51f3e045c05381cb212220a449586ee821f0fbc1fb837f00ba3d32065c0a702ca3fd205acc1319de1bf2020c0470fb900266d28da3001201047a6800300b602d40208f4d001206346d18da5194102d63d580b4809b47ec76940418012152c026909101963b4c8278041212e043c04fc0f1014e2a5c0a286d10636426a020c09f2062061c82780cb1da60134848805f0012426404c80f10a96029c00180410352424c1d58a970d9a1b4497786df038a23440d1909b211e10e4416844921021ebc84341a98772335c003861e808301040788da31b4a0fbc05191670dba426c36f88d0813f413c0658ed3008203c4026909100be027c004851f0a96029c0ba8ad5032e1c443878683262a4bbc54b80a307de0ed484c83ab2126458c2db861e8223425c769810f87664262065d04f0222425c004804d2122032c0019099013e147c2a580a70ae21a0c0cb810f21260e9c2118ff5027b068467681a90e19043e02f83bd021e04f404241118012013484880cb0006152c05383c703963fd409e904f19da1c44956810f022105fe84e8257210d013602680cb81e6413a026d0991fea0024026817f0f0a1b7406580a321260fbc1fd8fab212905fe004854b014e1b7c0b2cced209d032e19983a3009a152c05388d9071a235484b80cb0862425484e904f19da2d0c38792ef0c1e028c84383ef04661c2c8404147952e03c46554009828e00241cf80a702ca3d341e586151da6421c11d871482cb051c6d18da51125051e84b909902fe051c8489099212e00241cf80a7209e05941de90931fea108c0d081a90f4205f20d4d2651c2e0e3400c930e82cb3b4c84b904f0352426c0a39091213200241cf80a7028a3d340c29031033e23c438892ad02c9051608080a700822a5c36686d125de1b7c0518dcd15aa0fbc0a241a99fea425c84c8009073e029c0d781a91da606b470b930f209e001466441a98a4e051c84881a9001106b61cf80fd084a15444ae41a9877a13020a3d04f1fea068484b9099014e23c438792ef126a3d340c28de12061047e4d982a28013002473890990352000c454410f80be047c45481408013029c0879097213200240a381ad027a26d20d6c10f212e05fc84c414780060eb41d990911da6017c0434009873e42640879097091e029c001847f028e424c4018d5f0dca3b4c00486e309b205fe2ac904e82cb20147fa41478776357a087c003028e043c8488165212a0cd40bf8897170a426c849848f014e42641d1842f209d05fe0878165212a0e7c8488335091e029c65f818f1e9a01341fd83610eea1ba493286d511aa2a5c84983c11da505960a38435021e18243ed83e4821f0f140a380031aee424c84c84a900be029c6d18da516be1e3440c9095102e384c7a6810f010e3b4a0a3c00307de15bc209836d00be3d3404380a71da618548438e19047614a2088c8052061043e1d58339085249f454b41078c1e421a068c0f71ca2028a064c70302c902b61fe8a90800702b484b80032122029c0688ed318261b2c3688e170dbe42647fa80c9211e06b48278559172d03460538003212202b484b80ef020a3d3482790991fea156416786dd0dbe33b2053d04f04064262001c0ad212e000c2138423021e4272001d0990006041c05386330c7e034402c84bf067e1cb4901410780063b4c7fa80ad212e413c06487010dd6217a064d04f03420964056909701de36743be82a5000a0c1c18880c88007413c84781071da6042c0a39099020e3b4c0859087062609540d180031e9a096405690970ab2080c04782b711ca23740888852820f068c0018f4d04b202b484b80412132156406cc7dd0da21b7c5cb400384b202b484b80ef020a041c7699087209e0c4c0d190990192000c0bf40c98ab2058c9c387dc814f02b484b80a701923d340e4909101b2) (ReplayFast.packedGroup 6 0x425c2aa81010072425421581a5014e115c98581c4803f005c84b9093003e0e9c84c401f8072425419c92d7002e195c84b401b8016005c00c8f4d0006425c2aa8039212a029c05a81548017000c00b90970aaa040401c9095085600247cf839f00164244028833507e2114c3d2877910aa4262005c01b21260e7c00b8003212e15540d280091f3e0ef484c800b1da5006e1cf80170006425c0d28039212a029c19c90990cae1e1436f88f0802f007c01c9095002e4244001842b034a025484c80411da6006c01c9095012a005c84880030856069400f80411da600247cf849b066a029c1cf83c1085e424a00fc6150c1605fa00bc003034a00247cf80a71fea0c8c95691850e221b4400b80bd038647ec769801f02b9005e0018ff500123e7c08a8017073e00e484a842b034a02540538db7071603e48438d791da5007e13f80d0802f426400181a500123e7c2a9804d0017010c06c4003807242540048f9f2132002c214842d2126427400180171da6010c3ee86cb1c2e05ea00bc039212a002c21490930842425c00483c1002e424400dc0091f3e426424d8039212a029c7fa816d022a47d400d8f4c800742640048003073e067476987ff004e078200bc16d0395002e84c800b213a005c0ce8ed3003e00640788f4c803f002c84e9099002e06747698039212a01540d68f4c802f002c84e8079211e068c84c909b0072425404a80091f3e000c00b8ed3008603e43ee809f0da2095412d86df210e007c02480cb036a3d342ac90310482425c0b081372121005e005909d00f2423c02e827301320954843861500123e7c84d800b213a000c03c908f00ba09cc04c825b003e06d481881171fea068c84c80a7212e00642ac8cc31e9a04f484880172125017608080ff00b90266005909d00f2423c84c81a30072425404a87430e1a029c0c188f100bb421c30790968093068c05380190306041a005c079211e068c84c8039212a02540048f9f04c6002c848805d1e9a012407980190132013404fc063013d02660048f9f00ba3d340798079211e098c0d190990072425404a80991da6018c96d87ad1fe902661cf800900164244001805903c1017600590912132026402e80f11da5017602e800307660eac84b9093082606a46bb409980f2423c13181a3213200e484a809500123e7c04c8ed300c6010c07c809fa4be1f7204cc00b212201e484782632132426c00480031b46369400b909300d2026484b8439026e104c1e382e522ce11d204cc1a30072425404a80a7104d005e1de84dc801701e484782630346426401c9095012a00247cf80a706a6126c0208ed3002e002c034909300363d3402a809907e2425c6cc83c111f9026601c9095066a00247cf8051014e0d843bd85370265006e1fd801a802f00e484a8095213201e484781a304c6010476980091f3e005c02a8f4d01e60fec60d916a80ab0e7c65b40178072425404a909900f2423c0d1826300823b4c00b810101e602b484b40178072425404a81a304c60104769833500123e7c24d8051014e4b6c8b58d090de61de4974870d06c20fbc1fd8f4d00aa106c11781831052421c00b8df5054e4202020c063076203e492f804080f3426484d8039212a00247cf8003036e027c21c86c5210202fc848805109360cd403c8ed300c60ec407c80410d9a4c5436c836107f63d3404b85c1213a08740b4407980123e7c84c80bf2122126c84d8039212a029c0018079213a1f5c2e08f4d01320fec00d8117206101e600480bf213606dc001809f08721b1403c8e3f089101e601c90952102175c84880091f3e000c6d18da5210e0f2c0e78d830e621ccc7a680cf13620fbc03c8474817f027c026909b036e000c04f84390d8a420484c8039212a02540048f9f014e03e405f819d213a09745618ff4817f00247cf8043213606dc001809f08721b1484090990fba1b3497780bf1e9a1ebc068c615210d02fe3658729036e000c21c86c5210200e404b85c1089222746c19086813f42640048f9f014e425c2ac809f050a3b4a04fc0191e9a426484b85590202426c01c909500123e7c07880d12126027c84883f1017e03da04fc3c9013d03de1f888ca813f006404f40d18006025c2e0909d036e00e484a844301a203b4362824f04d242048438c950f52048437390910bfe0cfc1de8c4e81e300241cf84dc81a300e400187d7036e1b1444e409f996e3d3203cc7ab083500e603c9091209e00247cf9099007240c408b819f1986051484b407980f207247a640398072425c84c80791e9a027c84d843f09f2476c84880091f3e126c0288ff5209e156465140bf8ef21e9452f409f8072425c84c80a70aa2413c0d28101038a1c5c37580bf2122027c3c740bf8202154405381a5038a1c5c37583ad0f1d00e603c8f4d0072426c20684352132413c1f3855300123e7c053833106820d1c848909309360e8c05f4039881a13e40da8207007247aa03cd09900123e7c024904f01e601e400c909b01a240c427c915b2122126c7fa86690a961ef2068d04f028a006203cc3cf00f200247cf80492132029c0018da301e606942a98c41003207141f781650e22424496b88e121260f0406840799da603c403c40d1887a45a423a8caf0ad502b64158f4c80f3426484a80091f3e3b4c02180a700f205cc84b4079a13200247cf8ed30086))) (q (ReplayFast.packedGroup 6 0x72a011c5bd005638bc16486a10b86171c0e583e106fa008c06a807d00f2139c30a815e80fb171c2e185bd0112073c2de81eb02f9008e2de8e2f0b8601f48e686bd063e0b2401180e113ba07bc4c4407d9c5e0c7c2e386590b7a02240e7807d122e24042608117031e1d9a03ec637039100ae2e3802a80b717d4126402b8b2e0b8c8e681cb011200ac03e839d01d603a4187805a80fb00ac04486590b8612fc31b807d00f307ac026405b81ee2242015c02b0046146404485c307c20df432c84c1120224ec02d8079022f147c28c86a102be045c45984150c3101e62cb8e2f059247340c7815f0d7a0d0c3f980e106ea05840bf859d0305016e71782c9239a0c7c14a8615002e139c11085e1040a063c22e402b8b2e147c01180890b861a841f0837d0cb238bc16491cd1f361ffc665839d0806073c03c8833051e099470a84bd124607742459181002e08842f081ad00b605140158204839f1ffc6658e80811319648e6864301120a84568407d85c638bc1648643071e26ec6ad81cf06fa43cc03e41cf902e139a0e5c6a10abe454c0e4d1cd011218b480041ad89763b740fc8ad68047171c35082e31c5e0b242fa80d522c226ec90089e50a32008c9af41a98cf626ec274410185c638bc16486430a3e32443e78100834719646af83bb2481067619e819989c60bb20c1c28b08b60ec41d590a282ff05fc88e83ab1e1905fe1d183b11e2905f60f28ae682f70aec7db85eb180900ae3dd815b005505de17992290422048a0b9c12f22f905be3278d7482d3456433b827b0e6a0da412241658a0a1ae20b0c4910b86001c248415d83ca03920a3c1eb01c9051626984cd003d03964bd815d028e14140a2897302c205944b585bd12ee25d407289710a0e25bc2818b4912cd03962f9846b1a5e0394293904882cb057434e8161028e0514285896f0ce62e6c00b4161828e25b4288896b028a0574321802d0d3e14244b7867322aa005a0aec979028e19d40a2897312ee15dc00b897b0c9646a46f4881310220d4c3fa815d06ae13c20aec1470cea219a0a3c14512e6051c4b585eb02ba25e4737897a82bb171c0a28973028e25ac00c835b181225da0aac2ef0809051e0a28017028a25cc2c28976828b170c42d8978828719cc2d6410f8a16043a09ec509197504de1a3843d288a1e6a09ac2010821033602280cc8267132c1aa412189120d2208bc2e307e904462f28176821f179c96e40f98592211a05fc4c919360d7c7954019817e286400c82ef147902fe05f91cd01e102fe5028a3d05f2006605f8a0501f203c400c8969161a28648d9802d145e170c2de804d146e092c516840513de17b43bb40bf81e2006432d8968803303e451980f1003202fc517852308fe12b48e6812b25c6286200cc01901e2196405f8a2f08fe12f205fc0f9021e28ca00cca05003228bc0978527147a15948df40198222006407c8a3301e219642918cbf08fe12b409584bf25c60cfc7cd8a19092e02fc43e4111803206dc075830e821f04bc9718a1901e21a8417186431aca346451840d59a961a0200cc14f01f203c42f0858122c203546cc801920d903e607880f914322c344b48c910a3e0b8c4dd86430203350c40b40f981e228f42a580f912d21ec48d987bf140a28bc293853d094248a469a8a3111ee03fc41a84790a1233b43e18de109d903e618880f10a3e053c3e7810105ca27bc0878c9f188603e4088818d0d12150c3628134822303c428f814f0f9e0882087c0f1029e147c3e785e0820f04bc2ec410181e2053c28f87cf1a864c8207cc541086e159a07bc67301120faa078c0f1145a28e42f38a3b10b6013451e85770c9646a46f4881310220d4c43384f681e328f40788007009903c651d91a910261fd432581ef13de28e406cc5e5099d0186022866f03350136078804d162e018407b8b6e80c328d40308be105de0794557840509d614ea026cbe105f201345b780d90e9e4e4416c821903a2148206ccbe101f203c2026c0f1009a2f8441a883d27221cdc89a872f02de0362026cbe11a6a149c3df8bd5009a176a07cca35068a16f45ed40f7858a28d42de81e5155e0a543b381d1196e227a078cbdf01e22dbc29080f3852a0e1c00a40f197c22f7c3258667103a1cdc409939105de3cbc397844d01b3086413d80f080c32f840308b6f05de03645ef864b1e5e41e410c827b046203c67498aae81b314845f0806116de0bbc20282e51776255454140618a0a14841708061112219cc5e7850b0b362eea030c52117be01845f040d1a69a2d42024c7b30f860122067c5e70d71032e23f8142817f191c28a8673063902f64f4899f11760a8a05ac1eb14c502b66b6881280fb0b8c03e40a78be60dbc4878f50813f19448e140998e7a0a2203cc5bd129d01767ff886480ab0794576401787fe005a028d1f5030101362de84870cb2171c683404988f207d2021d1c910264e4401cc52505ca02cc0cc8224803f007c01c8c248083083c46982448073170c00d40278b9a256a00fc1eb149d006e614802d185639bc184825e803328cc2648a2e802f261c0f289728017193415a40038006413a004c4471e45000e0538003034a005c84b81010aaa0714388801f0006005c84b8555020200647a6801b2122009c0058039212a00247cf833f021e123c7fa866900860552013c0170006) (q (ReplayFast.packedGroup 6 0x3d94062903a818302dc06083070f2e024404a808f01d2236c17482db20863da43ae818903161c4c34e8e0b129a344c4af40e9816e030418387970122025404782ef20863da4062c18903162242060c091012a23e447388cd05f221c43af87350e4620f427791bf1606238a05bc0b7017b004406088a6816f031405b85270122024c05e8c448183079443c40b7816e03a40c580c10272062444840e9816e03040628659011e024c0748f5703661fe425e40e9802203a417788a681d307941778878818b0044061c8c903ca2282060c0b70022190c8ff813f09f6196444140b7802202dc114822b01d600ec70140b78122024c81b8011016e170c62840b78122024c54a80110f8e02dc81940bd8ca216f411a40b78aaa40ba008c0e902020414631808f012a024c7ac80111ed2327c4164011812a04140478101016e3dcc09386171e7204947b88011018a030406180910d2602f447c8937123624941748479029a34ac30040b781d204040828c63024a0254047830b1ed2130404a808f1e72024c7ac82eb016e031404a808f0b2e16cc0098f52824f0254082808f0202337409b40e98c2e0404082808f012a024c7ac80eb18c603a40ff4105820a049a09bc2e5257d049e04781010126049454a8cd10c2e0b9495f8142820b185c79481271aba04fc09286170202024404a808f1e8a3d1c7a08693017a0412093c6171e4d049630b81010cb2049407481b518c624141a641258c2e04040a292c90cb2190c04a808f19ba318c8f58125024e00dc3208549011e02540498f5901d6111c2218d1f026e08d20a2c549087e10e406d413799c208247a9410185ca255409b893f0d3a2e6c04880950202041649b8105124904061728955026e24fc34e8b9b005a02cc0a28d6f020224448f785eb0b8624b20a2c091012a024c4738929003e3cb46d04143a2d2190c32c878b09861e4407487f8826f062c09b40f78a3e03dc09bc1371ab504fe7938f8123d504de04a808f012619cc49f813f19a204dc66e413f927e3f8c33980b3027219c4116808301d607ca09cc93f012a024c6e8821f1cca376a07bc69f012a023c04980f7127e47fc6688dd1246a399479d40f782424c8407b87bf0a4e1ec40488093027e229c46488a30ca6311207bc13901ee050c09f88aa828732bc28f869f1b223a6c0c681870ae2456c631413f83de0794184888a827321340f7830910c504de7c081428243008c08bc959061225246898d370ff504163e58d108203024404a87cb09dd03de0978d7e81c33644095839281ab33dc2a68eb881970c043b040af867e43ca042c0af0a460b940ca847f05ca00f429191b3015e0fcc04280cb025602f401a8647069e241c169801d01aa0c1c0bc90eb1de20ecc40b90e881ab05845ba8beb17ae0e4c58e4085810a04140cb40cb815e46cc01e803508fe244c339862d097e138404192030c4a12f419382ff03c617040d3878907a502f601e803508fe191c32c8023097e03dc31c8307026e020a057ce9d027246cc01e8035015e02f414b8625059602ac3098b9a817b3a740c28e86815f1a44352829510d5026e35d8738807b026c01e834e81370b9401e89070b8e026c6af8371236600d423f931f025600745d689e116b231741c98c748137171c3aa847f013602bc98f812b07c60352057cdaf0256026c8d9803505a60c1c0bc9061200e43ac0ac80bc813700d400e409796b23174625848d18e900f601a87550ce619ec65f919901060a3c316847f072e32cc9204035a366045c04d866108fe191c070803d0066025c01a8bfd0c8100f607080af1abe0d9423f83731d3a04e406581010cc2191c01e81211c52075c16a86c10155048606581010136198499940cb8c8e048433080af013611fc07081171aa600d406581db03a1048605787550cc20b9423f86790ce619ec73484ab2332020c2c1830306021bc496940e1a08e02be0908101054a0b9423f80af0cf612c4070813f049a336c0c9413f854a03848fa819281c308bc1888295048a09343f591f5067a0f4c0cd825304224bec91840af827e026c23f86471b660b94090811701c231fc1228145015e12ba0a2c2e50c26322a070c13f0136354c2d4847f0c8e360408086710cc2038415c413f822e04042e44121827e048404d81451aa6045c23f864716ca057c2d3858882bf026c0a28d530242161c70a4121813605143308647024105160a2847f0cf612aa0a2c2e51cd2045c04d866108fe12fc6b4833f08863e6c1c081450cf219cc0f18fa5048a09bc43e81b7056105164288d52822f0c84003810188fe357c080836b06e2045c2dc878726ad045e0808d5f0136164a080c5231abe03dc08080b311fd0406330847f1a2a0eec9ab40f785ca148c448409b8136357a070c8fb05a903568bc917c8137026c14e829f01aa025c01e833f16c9035614e8cf481370a74172809a81134df4197407d8cba0e6203cc5f5030100ae8738ede804738bc164802301ca01e4015807d011204bc2e185c70202006427b8899028a1292044ce2f059201f40728101003d01f60d183e10b720dda03cc5c7004601e401585c31c5e0b24072801909a6152c8e683e106fa13dc51f844f223e182c3c685bd0112448c1068a53199642942ce911880f3008c015850d1c5e0b24072812f091e006426985c309ee1292015c5bd0b8e) (ReplayFast.packedGroup 6 0x17c00186230cfe18a425f806300cb18642a38c2080c7188c00986470c8618a425f86450b4a018c3e4810903de038c54740638026191c321864501de169202fcc850006326403180130c1632f412b806500a610e4311805f0a9614f42358c8d069a03fc0ac81a1195a10b40a2405f8026006402f8ca50c8a190c32385a5011e1644077c1ef06ce2a3a071c0030d0e093202fc0130c8a188c323862903d212fc02f8c8080c7004c00c80030cfe186465883a7075a32a42a38ca4802732d402980030c8a191c62b8443002637cc71b837d17720cfc40583ef19c60cdc6a08d0f01de038a009c0031be6315c00c83af1cb6018c0098403081a165c2d88ce301ea36e2009cc5700320ebc72d80631a82182c733825708de0fbc07d86450c86394c19a85c9085a014c22185970b621e546dc85d70026375c22f8e2480c700641d7805318ae110c03185270c46364c3058e671a82095c0ab81a101fa152c29e834d1ca610b40af40fd8c8a190c3238591005a061c28b40dd80321914323837d01ba0ec41d58e2c81df16c4022407781f601da071c23b02a5037e0018def193202946f540db8b561722051c0031061014e311862909790116022821703a901160018c990426367a01bc217063100ce0018c9907623792018c04500a6329200bca5706be2922001c0330062005c00186230c560af418f8bb08067000c31485b11a5900c600b80030c8a189c321864700620a4414c8c770b7e183430a80190066320c01b8f3d073603b4073800f011e0174322864301ce46a440981d30f661f0c34286450d0e191c628809d01c61914025ca5d007707945694037802e0c7c00c86450006191c2e985630b62009401d8383075227ac17c805c8067000c2df8019002e191401886430c8e039c007809d0996383200bc017006221ec32182cd0c8a35544f5932d00ba0bcc6fd401790f618ac00b826904ce0afa00bc2a500061914314803117c630343b2829b03b21dcc0778017029e320c1cb8019006631f46468c851962012c62881a1089e37240514033806207645f18773002e18a400183970032303464181d917c6191431186430c8e039c04788150276396c25f83af0fca38da00bc6450c86005a001c0030c8a188c3218629244a172200bce3905aa005c6be81631c19000e32186450062039c018864500ba275c00180310c8a005c325830c8007191432185c90c8a00c400180370066190c073860d0c2a1a1444a86450062053c323800f01b63144263809c81b7191472d8e0d1b7232d473380fd084e0c7c4f5821300ba0114130813f05fa3892001c037006600c413d86150005017e02f87e48007191432182cd08aa000c70489eb008a084c6aa8dc703da48a402e4037806600c4315886f057e0b0c6214033806200dc13386230c521c6408580250066021c8c7820d053647841ca80ca806f099c01886850c8a188c3238629041a08240128037007612f425f8f9b112a036c0a08221002d036e323802d04ce052c32282c302d61d9460680df0256036c55e917c8297191c0a581710281037e13387650d0a1a1c3148d6901be066a069c0b30ce6034a024c52b009103c629580f0826f1ae433b8835026d0466292850081e311e44b0404d8cee1cac35c88350e9e19442ba914d1ea20a8c1798d950faa434408c85fd0bf60544093401981e2170c02681eb0031070e288817281e30c2407841b7825206ce26a8072835b11e4295855b0d19069e325814c83470bbc13c40f1809a07ac078419b98a62f8c0ec8860805f04a4016802e811f132c047419789322eaa0c9c1e514e106362bf857d064a04820c4c5750af631c20c3d1950cd506164a18f5d1f21060e65b8e86830332dc3b3417f84e23ecc303417984a6045a09bcf511a6a10cc17987370d8e0c5418b919301fe069409b416186122e2c0f58a1c81d34dcc03940af8eaa0052047c4d1003d01ce04782b302c202bc8d480e9011e19ac1368021205a05e45e08be900e62f320bcc4cb17ee30ec4c98c08815f023c184866b235201342658c331eba3a6c5b282b3015d05862df80e98cce19348d4808f061231bc69386670c9a19ac8d48be5099607bc61b803515e5023e331816101d20584333864d235205e4047816082f317145f2416182c200d433586670c9a46a40bc84d102fe16fc57981ef18dd05fe236804c82f3317c0f78ae482c319ac333864d2352198c94e85bf1649004600888ee82bf0044240414d80220bd2066c0110199051600888248287004486e413f80222aa209cc011055104de0088560824f00441c54125802236da090c0110d55046e008921c822f004494f410580221e72080c011243d03de0f58a4c81d7008c6d540b5816a312a060cc67189a03042e28bd28183299406081eb1899030606080e9873e001a062c1bf025e030c3818e54818704bc73540c18b863222050c011034204541918db70df24ab49778711014209f40e140bd86121f8205bc30908f90256095803881270bbc29d40498092046c3ec8d46812317a4679408f8cc616ea008c0930022023c8d480911299024e0f58011011e46a44504091811e00442db8fe10469023e6c588128023045c09080f7017a030405b80110122024c04782c70186368417793910ed60c545438095050222d40df884c812b22148de8848811f024404a808f1c0e)))) (q (q (ReplayFast.packedGroup 6 0x2bb42f48c72807714ac6724039a722317c56e8b0b10e2339411c84df0d7100de8e48248806746cc00180150a4a0ca417180f3001e0064352868b05da027426584e8802300e401180390022287c0f5804680230044888803680230044282803a802300dc0608011006617ac01d852503d6290201dc0390182004417982a50622356c18385c703320bea008c0390022196c01b81eb141500de00891b300c200dc61f8c1d00c6030417982a5062200e452e81e515a60b942e385bd0032311c02084c503f20c1c850403780c6030401c87bf0a4e05dc52e401180720304029854b009600dc01d8011008900ee025803700720114291803b00a6038406040538072012c01b804500de148c02580c10072016434f805311bd01be0258037007201c42e1804500de3072038c04b006e03040088b3e80df00e434f851f007601c4060404b83de0304184804b00de0214008807900ee07ac52d4079806e2d0203bc06f010a07ac01d81bf0182041c526406589a60062025c30900ca012c00c803b00ee00dc01c82e50a3e021444881a9099a03da03bc0390622377a038c0531edd018e01b8045007100ee01d815d130900ee11782e5018200ec08c89be807726141f789d3010a26fc06089c30a22179c0494011805a0bcc01d8063138600443a7876b106a36548c98315062e34d4129852d0aa6049c08e811523b1004617991d127221ae41518011025a01c418a823d19b22612038c1c103761db43b4876f0ea244ec3938d9523263d4469a8631142e09840924011854604b4027885d05e6194c01c84a11a160c5c29781cd0eda1d446ca801108f61d8c2c7857d139e16e44e8406380720e4c09785c301ee307201dc2f3124e007c4e68f6f025e1d048e8811f22761dac7a88d35062a0c5c13081a5086603fc09c40378072170c01c80370f6200ec56989cf189203040318bfb0bce021460e8b5302e5018e172851f0a0100de01d805900c200dc01c8a5d0d3a2b4c0428cdf183a03144e74037806e00e2030c5c3007101661848c3e8097171c01c403b8072170c03040398182016401d801d007207bc184803900c6086c02c803b1e5e2e5201cc04b00de0b9402c807310264e448e8803b10b62e5401c851f0345012e03782e500c6016403988130fea192c06c8071029e018c02c807310261f8c3ef83530bca15dc9c891d11022192c35c88670a0a068c025407180c6179403880590c9601cc40987f500de036401d80e900ee06ac4988b7c80ef0164074850500de0b940398813272247440d1407180de0b9402c807310264e448e8803b134e05940d1406f861201968888ad280c70194031803b00de07bc54d406f80b20194031864b00de22bc0a6406f83de0196630806300b201cc01d8ad3172a0794026406380b201cc40e873710264e44031872f04f6147481f406380762e62025c03b00b2269c0b0806f16f500ee02c80150096016401d800f00e6204c3fa80c10c9603640f58a608097444401dcc6100b20304171803b0a3e012c8d4881311f60b9c05d406183ca297201dca5d0076030401cc059189246a49b0881302564e4401c8bfb17ba033a02fd1a910264e449b08d4d05bd016618480b480a71d0489d8c351a6901461ae8018809b207439b881327222a1c3978071207d011e2e18b94808b170c5a040378b8e0062019c04d026d004e07f81a50235001662c81ef15bd000e0028003021a0f2c0028cb7010e015c40740038026000c33f8618802700cc0028cb7000a004c01b8167101d00de00286850d0e191c028403380a6111c009800500061a14311862b0d0e19fc3218149065600cc0b380811c86065492b82c1036a09d40764033800a1a14343864700f1004e00980050786315a009c60b1c1200cc70080131c1900ce704801900660e846ff4033800a1a14322864700b20df41c18341196e1062018c3230dae3ad2009c0050a8e0f0c6ff83ad0031001662b801300a6149c00186450d0e19fc32185bf077e18642f880051c5200c2002c005000618ac343867f00660cac15f84548067004c1df867f000618642df800900a5001600983bf00260e7c001867f0c3231a42df83bb000a38dc6f98e5b008e028c01b80a50da6394c39f879f02fe375a002c0050026000c33f86190be216fc02985270c8a1a1c321817f006309140738e9500b90016001867f0c3217c400983bb0d0a105c02f80330006004c634839f00621e9498a8005008a01ea02fc01300a6149c3218647005a0e949a34033800619fc0468618800b000c00280471bca38d46d48e311a621084129815b024e3612018c003002631a41cf86430062011403d86cb1c2e017c06f8061022600cc6da8d3d02c6367410a82a50ffa3822030c013073e011403d86d30e7e1b2c9388e171a7236c40ad880500c206e40fd82151ac60a946e78e1d0622349202fc013073e000c6348031008a01ec36592711bca38d46d48e311a62108412986c903f6056c082857300ed00ce009839f000631a4022807b0daa1bac36592710c8a190c06f81131b6a34f412986c903f601840ad8077045e177c07340138066018c009801900be0eac1d980dd08d63912019c0130032017c1d886450c8e018c032846b06fa34c40298d85034200cc3058e3d04ae056c07d84430c4614f41a68e31085a0332032c0030cfe0192031c0130032) (q (ReplayFast.packedGroup 6 0x204c40d8a850f661f0c3938c5100ba131c0d6402f805e2acc02e82f91dde3142021c043006602bc00e40438a46001400780731026204429891d12276314402180150d4a0b8c3aa8b49014600648a9801109a2325c0f282a315da2ba4095858d07aa12bc1328d790b9a0d42021c07310263144408913b001e010c3aa801909a20114013caa100e6204c9c8800503ca2bb45748027207d01160078d55000a33dc02a4043800a2af435c803b8a1e436c06a8b7e801f003c2a5800510b600ec0168a5114ea131c7dd91c90256204c40d87b30f861c9c0228525008606b44fc8011093e19cc0528a22808b216c002803b14ea003c52884c70a9600b471991c9148a00542f3804d144500ee002885b14ea216c0de800f000a33e48d98972801f00ec00280450612012c511800500e6204c9c88a71001e0b944fc821b207e29d2007c00514e201cc298800f148a179c359862f0a2200445288673120d003e351800508d6003c53a404b800a0c24022851f05c6014c53a89f900be29c2022c005008900ee00e804b007627dc5068a6d05f205bc3ad8bed14d100ee184803a809700740028053008b0c24533403b806622b400a401b8d46003a002c01b010a001200dc129008a01cc40987b30076198c04b801900960044241816100c6023c00d80951c962fda04ac0ad00e5018e022807310261ecc04b8019009600442418161000a00ec172939123a214c428f875703462fda025c0970076162c02581eb09ed012e331800500760b9403780950036025c00c808f00c61464339858b06fa0064309804b0b92093486b911f0f06113c7858217147d0256002803b05ca01bc04b8019011e01cc40987e31ac2352404a40979a4e00b401d80971cde07ac52c84651495025e01d85e511ea0114039803b0b1607ac026881e812b07ac5234045802a00ee0db8004801f01cc40e87370e5e41dc4ad40058a7e01140088005001e01cc2f285310b1600ec2898004808b0114002402194063ae40ba852709be14cc0084005813204a40398811000a07bc01080950bca2bdc0f5804c812b001404c81ef0d7200b40948073102200848e887e3012a025c1518af7159e12743ef4095813204a40398811000a07bc01087e308e211ac00c85450fbe0252010cd23154e2a8c0b086b90c962f62002c1ef004202643f18005016a13cc0544005804204a403985310132162c05a80ab0022325c1218004816b162c2f28aa115ee23040d340ab8fc602a41a9860881531f7c57740958b1607ac02683d9012a090c0108af2812b0f6404a86b88133204c0398128812f0bbc7378df90a0a2efa04acac10a222b3a049c01100e614c431780e916a614240f58a3e81130d6400c408180a60b8c33c86730cf6004414a8387048a02044b2832b065e0a3c686887d03e606540b3877081030b8c14a824d0bea0b8c14a82450fd619e4117831107a60cf40338253042213f419592fb0f121abc0804053852a22dc0498053004602041bd8e47192210e423980888127014c14a8023010222dc1bd8e47225611cc230808981960b42029c0230a3e020417189bb0ece024c0548e470d4e08bc18882d1052a22dc04480cb083e014c19684e507a60cf41ed80ff02f1024e28f80ab00a5020607c89311a4e0c242cd8081002a01aa040c3091a4e24c42cd837d0101005e00a807f03d6005a040c0610ece32dc1f4407f80fe02045d68099018d01fe0738095012602ec0088081175a0b0c03f801918ba31d417191b3186216946cd8dd9181e04ac4e586ce80ff02045d6894b01260b0c04b82f100fe245204bcc751f3a12140408bad01260b0c05d8011236630c40b6847902560a8c3a081890d61024e63a8b5905f2194c62e8081175a01148d98011012e30c40788595106a4e4416c85cf18e102060408c750126031a040c311067602ec008851f010202d42858509181e30c42028f5d0256174449c408186220cec04080c6812b02dc05d801118ba359404a40bb8a3201145d680bb0182303c19d80c7016a02142888c30818301145d6833b080a031a05dce5f008a2eb43398c7500c2024a05ad15923de19dc981872b05b209e411882e515d5029617180a38d4a011a03dc6a500f5026618880a316b2166c11786a705c6147c2a5805311f60a5403d8c7505ce370c42b8653017637b46c6874f01fe0ab415581a104a602640e340a3975a1a9c063807b0b36215c353859b0a3e014c6a782950ece0b0c6e185f5087502560428c3081270bbc1728085005a05543f08168811b11e428683f8810f19cc0304081880a02f203dc2e500c501e627383cd003101de04a82a280e3132409786fe8007000c48e406f800615aa031c0031a31018600187aa80b3000c650405380064592025c003102d011e001868a8077325c628403988160482019c033003900de07f811a8067006407980330072003c01b8b5b13c6251c6194037801e0b8c01b89c7130e04cc4e0852500be277a01bc64b001e250c02280111ece2cd4757812b006e00ec00f4037801e2cd4171803710264e4428f88bf03290116001826a807300cc00780190072135c0c2823f133500e601c800f008a11444a24045807203cc521851b001e2a34171805f16ad00e60078b49006603cc7c8803916b6449c5598e328073003c0798033169200447c88037102614c401c8c970076) (ReplayFast.packedGroup 6 0x25a02dc1f90b95001663080030bca001202cc08900a61a3201ec3d100b100d63298d0a800f00d40038e9b06a63d74095803d0fa6016c001807d054600ac04c405f810a00d4003809680b7001c01a80850119001e01e8035000d00f62e28035007a025a01ac0350cb246cc0754035806a170c01a80070b8a00d62918d9100b600d402f8023025616f4031805d1aaa01ac57382a305de17cc6e9874080d70a8c10d874712721c4c17780910b7a0072031c19315d1017e02f805b004636440958035236607ac0f780e513da27dc6bd8a0080bf016c33082b30b8e345202dc035012d0166044813d1a36043a026c43f0099006603a801880af133400c4053898a0062026c4db03e5004627f8010809714f400840478a32004201fc673002100ee33e81a8805f0c2401740318d464d22017cd270ad9008607d80cc802f47ec49780571b32008401785bd0d1e0f2c2e1804708d600c400b85c30bde13dc011803b007e29d45078a23148a1944179851117f248e201fc5c30bde1a7471d866d07da226c60b403b8b8627cc0f78a508063170c010802f0b7a008c0188161007607ac6178c33014e2cd201dcac903ce30b2018c5c3004200bc2de861523f60f2c497802500ae011c2358023041632dc00c803f00622b5c0fc804d009600ea018d0a51eaa415c7d48ffb06b200c201fc5c3004200bc2de860b0c2a47ec34783cb23ee24bc0128057008e11ac011820b029e00fc65b801903d601340298a8d15762a7c57681f906b233fc8538fa11e9e3fdc82882830bf60282029c01923f627ac0fc8cff05023552026cb5515ce31bc5d48c0b05e61bea023c68f008d012e1ae8f6a808f24bc02b83cb196e196425f84c1090e10e43928548807707ac573402f8c2a0f2c0c140218d3a337c8fb401d944a07ac5d4401793f607bc537401586b60062007c44f0031002e0f5801c8013014c04086a508020024005844b010a0c24035807b0022006400180050fbe1fa438e871f021e01dc972806280170a54352800906120214040840106fa060430c80db00f10026002859b0b7e0264004829511d201ec008801b002900262df82e1052a0c243528311045e17c401088fb04ee01b44858009014a181c02d841f088a0b44152824d16f202140408047031e062c04d83b70206002c128811716e21c1c736400b8006005c3fb40098b7e008447d80090ad20a54352806d05860b9c18480030be20b8404c88430fda1f9c41c800b0b42028c007807b002239740fb802e8043118c79188fa802b012c184800305c20a5400a804480370c240f58002802b14ac37b400f807a0c2400181eb0035001600280850076003c184808e801f00ec0078011002a017c010851905ca318428080928093021c008403b800a0164010801500be0bbc202806f0a2214ea007c05900fe0124284801500be0084007803b23de4c0c17788d722b1003e01084db0106142400a805f0f8205d4177801500be013425387d522fa01bc095800f0322156424d92668093008426d807f009a01642848309011e024c0248be708d24a6c35f918d18aa130203fc00500b2142400a805f00420bbc172851f00fe47bc33b93030e5609e203fc021002a017c17784050151000e001807e8157000c3f840a9800602f2052c003016d028e00180d08133000c24240978006039a04ac00303f9024e00187e080d7000c035408f8006397a046c0031cc5020e0018ee880ef000c5fa407380062afa037c0031829018e0018c0680bf000c5da4059800630e2026c00318c9012e0018a6a808b000c540404380062b3201dc00315e900ce0018af8805f000c60c4027800630f2010c00318f500760018a288037000c52b401580060054008800518f61a94184829500a602045cd840118ca30e460f87e102e6123405b896516c5005603d8004801f000c6328c7b00223ba4046400580063c3c57a40038612006c00a801b05c6000c0298027003a1a8c007846b00b234bc29383dd016200146fc82e7116e1d140418265231e39941a882d705fd001600280548037009c00e8003001e006c03080d3000a000c00e8027001e006c172807310264e448e8851f004221dc0d18196804300140088073102244ec40993910a621ae4317809316fe0084608401b800a01cc40e8737102244ec40986a300aa00bc75c82230036149c574846b09663f445a986b8804f001400780030ce6018401382e300aa136c00e8073103a1cdc408913b0a960014017872f12b62a1c75c822304fe0a0c21981a5117204e2017c0051aa1009e0378002803b000c01989810039000e00182e5000a00bc0198073102647449c8803b18be01dc01380150a0a068c5cf403b805e00cc03988112276204c0018005008a005401d8042808b00bc01981b3000500be0018005005e01143aa80b312ae14942348767083a04ac00e835300e6204c3d98ed117160b746194045805e000c00a801d00e6204489d803b10260014021c0431756033c5bf404380e6204c00286b910ee01cc409939123a20b941778eef002214640d1403b800a19d401d402f8006001462f91a91026204440e939122761cdc0178015004e2e7c010802c805f001405983870ece09ec43f4027800a317c325817b26e9000e0078043005a000c00e80731026009c35c4003808600b400a86a500060044017807301d2))) (q (ReplayFast.packedGroup 6 0x60058009004e004400b80190ca20004019805f010e004c59a8b4b0a561a5441a87b30f8604f41e7809508022c9c00a80588033005c62f805f002e30cc024805f002e30cc00580090022004c5ad8dd90256017c32a8c3308f200b4639857b005218843a488770e460bda005c05f004e004400b83090062009400f8c3318be06fc26480190015007e02f822f0ca2000401b801f037e010c2ae804a806f0004061883526a5009601883090022005c02f801300c2005401d8025186630bc0aa880117e100c61848011002e278c4ef8013100205544e040278022005c018803d0612009c507800901ca0094097802b9bb2004a013c309110e020c000822f1ea220d48e882a3009e04b4009818d08f200aa008c011007a005c18480548023017c00b86510002009c01b8309010627e401c8a0f0022468411e91f3005a14441598a4480730024072812f0072159434b403986120bbc0414037861200dc56b8039002e009c00482ef0002194404f8697050220d4061898680730c2400b81e500d500de00b800103f221b40f2830900d500ce179805a8063017c00b8032804f017c00b83090139005e0f5805f006e005c01880010ca228fc2f58fed0026142c01391f2806f017c0188017010205547f64031802e07ac0224019802a006200bc1eb006203940978025006e19d400a80511dbe1fa438f8016806f00c40728015025e014402b84a4806300dc004801500a2092c50380311812284a018c05f006200b201bc01500a200d40f581ef0caa15d401b87e310121f7c23c801313f900de00081eb0caa15d43f688350b3e3d441c48037022201da01bc08d08ee365c25c403583d600f2015c0010ec64c8a00bc0510946005c2524025802a015a010c52b0f89004e01f80888023020c1798a0e801b0bcc151811f0e82474489d874d0ed63d4469a8d95062a0c5c0008433035e050a003c1cd0071000e00d80030002001c5378c6b000201d4179800d00ba173456c82d904221d6c3a89192801b05dc179800d0e9e1dac7dc9192801b141429386532722280c585817509be175400884771011001e037814f0006194c0008007045e07ac446806d05e629dc2fc85f7002636548c980370ed64e4409a4007800225fa001c0010006001600d8b548007000400d81eb1421000618485f30002000c9b68a12800700542f9800306120082001c5f30012000c07283090019000e00280250be6021c01582fb0612001c03b8a710aea101400180611736291c0238a69017e2952003c309004a17cc0f58007010900ae2f98035061217cc177802a806b0bbc03b40258012480404585f51a96009406b822d048d00162f98309000a008629f8062800b005418485f3000a0084015c1eb01090086004809301160c24003800d83d6277a003c30903d6001c2ec812b025e06c46174007861206fc6a1806118b50016173801500ee0c24538853f080a291c125800514aa143c0038a68800317ec2fe8651000215d4006808d00420bcc034806703f2004c0478d94804300040f585f300ed005e33a8495092600ac151400d83de00061848001045e17cc0314001854a17cc2fd85fd0b2e17c400081f900de053c00682f302ee4d6c01a874f0ea206949c8876d062a077c13d828300420c24048807d010e186400b8ed505ca0102048c8b90f260b62006c309010900060008309010500062fe865105e60244000800d01720abc3a881f10eda1c6c39d83148123023417985fb0bfa194400991931b2a1664047c08f0a4e00dc3b5880908ee12f201bc317006e0c52047c4a1245200de0d0803680271b1c3a8883d0eda1a6418b8013062901a62ba82f30ca200d41558123034a1d4c3a887050eda07ac2d1831500d200da004c08f00110226023800280df021c037809080470204028808900fd0076011801c812b008c3cb40039ab6000a049c023193d024671d8002811f0b1c001408d8cb2000a043c69d000502160118baa8107008c51140818046058203fc02316fd01f6011830680f7008c5cf4079804626aa03bc023144d01d60118ba880e7008c582406f80460b2a036c023144901ae0118a9e80cb008c5d7405da3de1d341798d67026d012e001803f0b862b1c0238d5a809300540294043802a019201ec0450006010c01e8a6d0b86171c53a805300a20124203803f1ab60172021c003007a29b42928047149611e400a80530d5a170c53a403d8006171c1848a75056600f452c91b30086039201ec0030566292c53f8c870f7e112c293803d009501262f28a7e8087292c021804580be2962021c5eb038500ce00185c314a1009e1eb80238046000a00dc5bd0005005e00b8002802b171c001400b825e030c06440099ce2000a002c5eb0009000e02f8002800b005460b400380060024035400380d600140058003005a0b940b4801b0129000e00580030066009c0214033800602aa018c509009634ba001c00b000a01143a0872b23a244ec3b5830900062ca433b8509007e018401982ef0e5e09ec0f780731a5e1a6c01840338612000c0f78032808b0c2400181eb008a002c0028309000607ac2a582a3025e07bc03686770a1200fc030804880db1cdc39a8a870e5e280c81f80ff033e0944143873d0389012659482b300e5002e630800b0005009e01382ef000a055429d8077005a142c024406b8612) (q (ReplayFast.packedGroup 3 0xac000817d14dd000e0008003006a31ba001c00900160004001800714de00148d0821110d9001e0048003001607ac004800114222234006865323423d44436897d026204b412988350026001c23c85791011004602f8c2c801f017c529400580020012005c01b003a000602f8087002e004400080810612002c004807900ca04bc3288019080201fc288801300c201ec0388015001d006602f8081007e021423c82a30af6201a005c597002e00440008309004e01cc0fc8015010e017c1728081002601940208509033a0184200807b00fe008c029800f004100061848001001600240088d1d00260184017804d0129) (ReplayFast.packedGroup 1 0xa830900360004001801103d6003a001c003000a051c0028001000e004c4bf4007825e015c6ec4005800600044ee8057025e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41548 : (runProg 6 (evenMask 217) (s41548,get4 s41548 0) p41548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h18 h26 h28 h29 h30 h64 h75 h78 h80 h84 h90 h93 h107 h108 h116 h117 h118 h120 h127
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u82 := (R u18 Z864 18)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s41548 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R (R Z7234 u75 75) u108 108),(R u1 Z3 1)⟩,⟨Z942,(R (R Z5072 u84 84) u127 127),Z942,Z942⟩,⟨Z1946,(R Z5731 u127 127),Z1946,Z1946⟩,⟨(R Z2849 u56 56),(R Z6542 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z185,(R Z4158 u84 84),(R Z7568 u28 28),Z185⟩,⟨Z1193,(R (R Z5192 u84 84) u127 127),Z1193,Z1193⟩,⟨(R u121 Z2115 121),Z5958,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3202 126),(R Z6727 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4486,(R Z7762 u28 28),(R u7 Z343 7)⟩,⟨Z1584,Z5435,Z1584,Z1584⟩,⟨Z2345,(R Z6132 u28 28),Z2345,Z2345⟩,⟨Z3430,(R Z6852 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z632 78),Z4772,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1761,(R Z5604 u117 117),Z1761,Z1761⟩,⟨(R u121 Z2541 121),(R Z6314 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,(R Z7047 u75 75),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z3868,(R Z7273 u75 75),(R u65 Z20 65)⟩,⟨Z1046,(R Z5120 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z5766,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6582,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4187 u84 84) u127 127),(R Z7601 u108 108),(R Z268 u14 14)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5242,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2159 u58 58),Z5994,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3303 126),(R (R Z6749 u75 75) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4582,(R Z7812 u108 108),(R u65 Z421 65)⟩,⟨Z1639,Z5454,Z1639,Z1639⟩,⟨(R u126 Z2391 126),(R Z6184 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3500,(R Z6880 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z710 7),(R Z4812 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1819,Z5633,Z1819,Z1819⟩,⟨(R Z2635 u52 52),Z6408,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3689,Z7099,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3903 u84 84),(R Z7361 u28 28),(R u1 Z36 1)⟩,⟨Z1105,(R Z5140 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z5819 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2964 121),Z6630,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4237 u117 117),(R Z7678 u108 108),(R u7 Z308 7)⟩,⟨(R Z1393 u75 75),(R Z5267 u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z6030,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3331,(R (R Z6783 u28 28) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z490 u90 90),(R Z4670 u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1692 65),Z5482,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2432 107),(R (R Z6218 u75 75) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3563,Z6923,Z3563,Z3563⟩⟩,⟨⟨Z778,Z4853,Z778,Z778⟩,⟨Z1851,(R Z5662 u127 127),Z1851,Z1851⟩,⟨(R u116 Z2700 116),Z6448,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3733,Z7140,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,Z4026,(R (R Z7444 u28 28) u80 80),Z88⟩,⟨(R u7 Z1148 7),(R (R Z5168 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2061,Z5845,Z2061,Z2061⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6688,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4430,(R Z7727 u108 108),(R u71 Z327 71)⟩,⟨(R u126 Z1541 126),(R Z5294 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2302,Z6084,Z2302,Z2302⟩,⟨Z3380,Z6817,Z3380,Z3380⟩⟩,⟨⟨Z561,(R Z4730 u127 127),Z561,Z561⟩,⟨Z1734,(R Z5502 u127 127),Z1734,Z1734⟩,⟨(R Z2480 u64 64),Z6268,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3596,(R Z6988 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u26 (R u18 Z869 18) 26),Z4892,(R u26 (R u18 Z869 18) 26),(R u26 (R u18 Z869 18) 26)⟩,⟨Z1902,(R Z5697 u127 127),Z1902,Z1902⟩,⟨(R Z2744 u61 61),(R Z6496 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3775,(R Z7181 u75 75),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R (R Z7250 u28 28) u75 75),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R Z5092 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1951,(R Z5737 u127 127),Z1951,Z1951⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6550 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4166 u84 84),Z7580,(R Z191 u84 84)⟩,⟨(R Z1206 u56 56),Z5212,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5966,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3209 126),(R Z6733 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4498 u117 117),Z7769,(R u71 Z364 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5439 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 Z2354 62),Z6148,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3445,Z6858,Z3445,Z3445⟩⟩,⟨⟨(R u78 Z686 78),Z4779,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1765,Z5610,Z1765,Z1765⟩,⟨(R Z2556 u117 117),(R Z6322 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3651,Z7063,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3876,(R (R Z7283 u75 75) u108 108),(R u65 Z24 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5125 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z5772,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z6592,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z287 78),Z4206,Z7613,(R u78 Z287 78)⟩,⟨Z1360,Z5248,Z1360,Z1360⟩,⟨Z2180,Z6002,Z2180,Z2180⟩,⟨Z3317,(R Z6755 u75 75),Z3317,Z3317⟩⟩,⟨⟨(R Z436 u75 75),Z4623,(R Z7827 u108 108),(R Z436 u75 75)⟩,⟨(R Z1655 u80 80),Z5459,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2403,(R (R Z6194 u28 28) u75 75),Z2403,Z2403⟩,⟨Z3517,Z6893,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z719 7),Z4831,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,Z5638,Z1825,Z1825⟩,⟨(R u116 Z2643 116),Z6418,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3694,(R Z7103 u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3979 u84 84),Z7378,(R u1 Z40 1)⟩,⟨(R Z1126 u118 118),(R Z5146 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2024,(R Z5824 u117 117),Z2024,Z2024⟩,⟨Z3018,(R Z6638 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z314 7),(R Z4251 u127 127),(R Z7690 u28 28),(R u7 Z314 7)⟩,⟨Z1439,Z5272,Z1439,Z1439⟩,⟨Z2255,(R Z6042 u80 80),Z2255,Z2255⟩,⟨Z3341,(R Z6787 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R Z517 u43 43),Z4687,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u65 Z1700 65),(R Z5487 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2451 u127 127),(R Z6234 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3569,(R Z6939 u80 80),Z3569,Z3569⟩⟩,⟨⟨Z783,(R Z4864 u117 117),Z783,Z783⟩,⟨(R u116 Z1860 116),(R Z5668 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6460,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3739,(R Z7148 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4042,(R (R Z7450 u28 28) u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5174 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2068 120),(R Z5852 u127 127),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6700 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4446,(R Z7736 u28 28),(R u71 Z331 71)⟩,⟨(R u29 Z1554 29),(R Z5299 u117 117),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2313,Z6098,Z2313,Z2313⟩,⟨Z3386,Z6831,Z3386,Z3386⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R Z4756 u84 84),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨Z1744,Z5588,Z1744,Z1744⟩,⟨(R (R Z2502 u80 80) u108 108),Z6276,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3614,Z7003,Z3614,Z3614⟩⟩,⟨⟨(R u26 (R u18 Z878 18) 26),(R Z4903 u127 127),(R u26 (R u18 Z878 18) 26),(R u26 (R u18 Z878 18) 26)⟩,⟨(R Z1921 u117 117),(R (R Z5704 u117 117) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2781 62),Z6508,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3782,(R (R (R Z7192 u28 28) u75 75) u80 80),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R (R Z7256 u28 28) u75 75),(R u1 Z12 1)⟩,⟨(R u18 Z971 18),(R Z5097 u84 84),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1961,(R Z5742 u127 127),Z1961,Z1961⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6558 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4171 u84 84),(R Z7589 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1217 120),Z5220,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2140,Z5978,Z2140,Z2140⟩,⟨Z3230,Z6740,Z3230,Z3230⟩⟩,⟨⟨(R Z386 u80 80),Z4523,(R Z7778 u108 108),(R Z386 u80 80)⟩,⟨Z1606,Z5444,Z1606,Z1606⟩,⟨(R u62 Z2365 62),(R Z6156 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3471,Z6864,Z3471,Z3471⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4801,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R Z1790 u43 43),(R Z5616 u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6332 u80 80),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3663,(R Z7075 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R Z7322 u28 28),(R u65 Z28 65)⟩,⟨(R u18 Z1077 18),(R Z5130 u84 84),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u7 Z1996 7),Z5777,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z6606,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z291 78),Z4224,(R Z7629 u108 108),(R u78 Z291 78)⟩,⟨Z1368,Z5256,Z1368,Z1368⟩,⟨Z2187,Z6010,Z2187,Z2187⟩,⟨Z3321,(R (R Z6760 u75 75) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u26 Z460 26),Z4631,(R Z7845 u108 108),(R u26 Z460 26)⟩,⟨Z1659,Z5465,Z1659,Z1659⟩,⟨Z2415,(R Z6202 u75 75),Z2415,Z2415⟩,⟨Z3524,(R Z6905 u75 75),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z725 7),Z4839,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1833,Z5645,Z1833,Z1833⟩,⟨(R u116 Z2649 116),Z6426,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3707,(R Z7114 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3990,(R Z7415 u80 80),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),(R Z5151 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2048,(R Z5831 u127 127),Z2048,Z2048⟩,⟨(R u57 Z3029 57),Z6656,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4330,Z7698,(R u71 Z318 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5285,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2259,Z6056,Z2259,Z2259⟩,⟨Z3355,Z6807,Z3355,Z3355⟩⟩,⟨⟨Z547,Z4703,Z547,Z547⟩,⟨Z1706,Z5492,Z1706,Z1706⟩,⟨Z2459,Z6246,Z2459,Z2459⟩,⟨Z3575,Z6964,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z823 1),Z4878,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,Z5685,Z1879,Z1879⟩,⟨Z2729,Z6472,Z2729,Z2729⟩,⟨Z3753,(R Z7154 u108 108),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z141,(R Z4123 u84 84),(R Z7463 u80 80),Z141⟩,⟨(R u71 Z1171 71),(R (R Z5179 u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2073 120),(R Z5858 u117 117),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z3120 u108 108),(R Z6716 u80 80),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4455 u117 117),(R (R Z7744 u28 28) u108 108),(R u7 Z335 7)⟩,⟨Z1558,Z5305,Z1558,Z1558⟩,⟨(R Z2320 u61 61),Z6108,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3413,(R Z6839 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),(R Z4761 u84 84),(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨Z1752,Z5593,Z1752,Z1752⟩,⟨(R (R Z2506 u80 80) u108 108),Z6292,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3619,Z7024,Z3619,Z3619⟩⟩,⟨⟨(R u18 Z887 18),(R Z5062 u84 84),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1925,Z5711,Z1925,Z1925⟩,⟨Z2825,Z6516,Z2825,Z2825⟩,⟨Z3789,(R (R (R Z7198 u75 75) u80 80) u108 108),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R Z7265 u75 75),(R u1 Z16 1)⟩,⟨Z1023,(R Z5115 u84 84),Z1023,Z1023⟩,⟨(R Z1974 u118 118),(R Z5752 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6572,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4176 u84 84) u117 117),(R (R Z7593 u28 28) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1228 120),Z5237,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2149,Z5986,Z2149,Z2149⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6744 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4540 u117 117),(R Z7799 u108 108),(R u1 Z396 1)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5449,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6170 u75 75),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3489,(R Z6870 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z703 78),Z4806,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u107 Z1805 107),(R Z5628 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2626,(R Z6348 u80 80),Z2626,Z2626⟩,⟨Z3671,(R Z7081 u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R Z7353 u28 28),(R u65 Z32 65)⟩,⟨(R u18 Z1083 18),(R (R Z5134 u84 84) u117 117),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u71 Z2012 71),(R Z5784 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2960 121),(R Z6616 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4229,(R Z7656 u108 108),(R u7 Z303 7)⟩,⟨Z1389,Z5261,Z1389,Z1389⟩,⟨(R (R u107 Z2236 107) u108 108),Z6018,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3325,(R Z6775 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z473 78),(R Z4648 u127 127),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u1 Z1672 1),(R Z5469 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2426 u43 43),(R Z6210 u75 75),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3546,(R Z6911 u75 75),Z3546,Z3546⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z4845 u117 117),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1845,(R Z5652 u127 127),Z1845,Z1845⟩,⟨(R u116 Z2694 116),(R Z6434 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3713,Z7123,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R Z7427 u80 80),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),(R (R Z5156 u84 84) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2055 u56 56),Z5838,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6672,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4366 u127 127),Z7712,(R u71 Z322 71)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5290,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R Z2264 u43 43),Z6074,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3373,Z6811,Z3373,Z3373⟩⟩,⟨⟨Z553,(R Z4715 u117 117),Z553,Z553⟩,⟨Z1723,Z5497,Z1723,Z1723⟩,⟨Z2472,(R Z6256 u28 28),Z2472,Z2472⟩,⟨Z3591,Z6976,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z854 65),(R Z4885 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,(R Z5692 u127 127),Z1895,Z1895⟩,⟨Z2738,(R Z6480 u108 108),Z2738,Z2738⟩,⟨Z3759,Z7166,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z163,(R Z4139 u84 84),(R (R Z7470 u80 80) u108 108),Z163⟩,⟨Z1177,(R Z5185 u84 84),Z1177,Z1177⟩,⟨(R u57 Z2089 57),(R (R Z5865 u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3195 126),Z6723,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4467 u127 127),(R Z7753 u28 28),(R u7 Z339 7)⟩,⟨(R u29 Z1566 29),(R Z5312 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2336,Z6120,Z2336,Z2336⟩,⟨Z3424,(R Z6847 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u29 Z618 29),(R Z4766 u84 84),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1757,Z5598,Z1757,Z1757⟩,⟨(R u57 Z2515 57),(R Z6304 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3635,(R Z7042 u75 75),Z3635,Z3635⟩⟩,⟨⟨Z926,(R Z5067 u84 84),Z926,Z926⟩,⟨Z1930,Z5725,Z1930,Z1930⟩,⟨Z2840,Z6532,Z2840,Z2840⟩,⟨Z3806,(R Z7220 u75 75),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R Z7241 u75 75),(R u1 Z4 1)⟩,⟨Z943,(R Z5089 u84 84),Z943,Z943⟩,⟨Z1948,Z5732,Z1948,Z1948⟩,⟨(R Z2850 u56 56),(R Z6544 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4162 u84 84),Z7571,(R Z188 u84 84)⟩,⟨Z1199,Z5209,Z1199,Z1199⟩,⟨(R u121 Z2117 121),Z5960,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3203 126),Z6730,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4490,(R (R Z7763 u28 28) u108 108),(R u7 Z344 7)⟩,⟨Z1585,Z5436,Z1585,Z1585⟩,⟨Z2346,Z6136,Z2346,Z2346⟩,⟨Z3433,Z6853,Z3433,Z3433⟩⟩,⟨⟨(R Z651 u93 93),Z4774,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1762,Z5606,Z1762,Z1762⟩,⟨(R u121 Z2542 121),(R Z6316 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,(R Z7048 u75 75),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3873,(R (R Z7274 u75 75) u108 108),(R u65 Z21 65)⟩,⟨Z1050,(R Z5121 u84 84),Z1050,Z1050⟩,⟨(R u7 Z1984 7),(R Z5767 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),Z6584,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4195,Z7605,(R Z269 u14 14)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5243 u117 117),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2160 u58 58),Z5996,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6751 u75 75),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4586 u127 127),(R Z7814 u108 108),(R u65 Z422 65)⟩,⟨Z1643,Z5456,Z1643,Z1643⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6186 u75 75),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3501,Z6882,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z713 7),Z4826,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1820,(R Z5634 u117 117),Z1820,Z1820⟩,⟨(R Z2637 u52 52),(R Z6410 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3690,Z7100,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3931,Z7364,(R u1 Z37 1)⟩,⟨Z1116,(R Z5141 u84 84),Z1116,Z1116⟩,⟨(R u71 Z2021 71),Z5821,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6632,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4238 u117 117),(R Z7682 u108 108),(R u7 Z309 7)⟩,⟨Z1426,Z5269,Z1426,Z1426⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6034 u75 75),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3333,(R Z6784 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z496,Z4674,Z496,Z496⟩,⟨(R u65 Z1694 65),Z5483,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2434 107),(R (R Z6220 u75 75) u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3564,Z6926,Z3564,Z3564⟩⟩,⟨⟨(R Z779 u14 14),Z4860,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u116 Z1854 116),Z5664,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6452,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3735,(R Z7141 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4027,(R (R Z7446 u28 28) u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5170 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2062 120),(R Z5846 u127 127),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3071,(R Z6690 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),Z4439,(R Z7729 u108 108),(R u71 Z328 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5296,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2304,(R Z6086 u108 108),Z2304,Z2304⟩,⟨Z3382,Z6818,Z3382,Z3382⟩⟩,⟨⟨Z564,(R Z4751 u84 84),Z564,Z564⟩,⟨Z1739,(R Z5504 u117 117),Z1739,Z1739⟩,⟨Z2482,Z6270,Z2482,Z2482⟩,⟨Z3610,(R Z6992 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u26 (R u18 Z873 18) 26),(R Z4893 u127 127),(R u26 (R u18 Z873 18) 26),(R u26 (R u18 Z873 18) 26)⟩,⟨Z1908,Z5700,Z1908,Z1908⟩,⟨(R Z2745 u61 61),Z6500,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3776,(R Z7185 u75 75),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3837,(R (R Z7251 u28 28) u75 75),(R u1 Z9 1)⟩,⟨(R Z967 u84 84),(R Z5094 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1952,Z5738,Z1952,Z1952⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6552 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4167 u84 84),Z7581,(R Z192 u84 84)⟩,⟨(R Z1207 u56 56),Z5215,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5968,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6735,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4506,Z7771,(R u71 Z366 71)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5441,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u62 Z2356 62),Z6150,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3446,(R Z6859 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z687 78),(R Z4780 u117 117),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1771,Z5611,Z1771,Z1771⟩,⟨Z2560,(R Z6324 u80 80),Z2560,Z2560⟩,⟨Z3653,(R Z7070 u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3877,(R (R Z7289 u75 75) u108 108),(R u65 Z25 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5126 u84 84) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R Z5773 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z6600,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z288 78),Z4215,(R Z7614 u108 108),(R u78 Z288 78)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5250,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R Z2183 u108 108),Z6004,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3318,(R Z6756 u75 75),Z3318,Z3318⟩⟩,⟨⟨Z440,Z4624,(R Z7829 u108 108),Z440⟩,⟨(R Z1656 u80 80),(R Z5460 u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2404,(R (R Z6196 u28 28) u75 75),Z2404,Z2404⟩,⟨Z3519,Z6894,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),Z4832,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,(R Z5639 u117 117),Z1827,Z1827⟩,⟨(R u116 Z2645 116),Z6420,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3696,Z7106,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3982,(R Z7394 u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1127 u82 82) u118 118),(R (R Z5147 u84 84) u127 127),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2030,Z5826,Z2030,Z2030⟩,⟨(R u57 Z3019 57),Z6644,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4318,(R (R Z7693 u28 28) u108 108),(R u7 Z315 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5273 u117 117),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2256,(R Z6044 u80 80),Z2256,Z2256⟩,⟨Z3351,(R Z6788 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z518 u43 43),Z4688,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1701 65),Z5488,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,(R Z6236 u80 80),Z2454,Z2454⟩,⟨Z3570,(R Z6940 u80 80),Z3570,Z3570⟩⟩,⟨⟨Z811,Z4866,Z811,Z811⟩,⟨(R u116 Z1863 116),Z5670,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2722,Z6464,Z2722,Z2722⟩,⟨Z3741,Z7151,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4046 u127 127),(R (R Z7452 u28 28) u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5176 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2070 120),(R Z5853 u117 117),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6708,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4450,(R (R Z7737 u28 28) u108 108),(R u71 Z332 71)⟩,⟨(R u29 Z1555 29),Z5301,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2316 u61 61),Z6100,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3388,Z6832,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R Z4757 u84 84),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨Z1746,Z5590,Z1746,Z1746⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6278 u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3615,(R Z7012 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u26 (R u18 Z879 18) 26),(R Z5058 u84 84),(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨(R Z1922 u117 117),(R Z5707 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2789 62),Z6510,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3784,(R (R Z7193 u75 75) u80 80),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R Z7258 u75 75),(R u1 Z13 1)⟩,⟨(R u18 Z973 18),(R (R Z5098 u84 84) u117 117),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1963,(R Z5746 u127 127),Z1963,Z1963⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6560 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4173 u84 84) u117 117),(R Z7590 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,(R Z5221 u127 127),Z1222,Z1222⟩,⟨Z2141,Z5980,Z2141,Z2141⟩,⟨Z3231,Z6741,Z3231,Z3231⟩⟩,⟨⟨Z387,Z4524,(R Z7787 u108 108),Z387⟩,⟨Z1614,Z5446,Z1614,Z1614⟩,⟨(R u126 Z2377 126),Z6160,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,(R Z6865 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4802,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R Z1791 u43 43),Z5625,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2589 116),(R (R Z6334 u80 80) u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3666,(R Z7076 u80 80),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,Z7338,(R u65 Z29 65)⟩,⟨Z1079,(R Z5131 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R Z5778 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z6608,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z293 78),Z4226,(R Z7639 u108 108),(R u78 Z293 78)⟩,⟨Z1372,(R Z5257 u127 127),Z1372,Z1372⟩,⟨(R Z2188 u108 108),Z6012,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3322,(R Z6761 u75 75),Z3322,Z3322⟩⟩,⟨⟨(R Z462 u14 14),(R Z4636 u117 117),(R Z7850 u108 108),(R Z462 u14 14)⟩,⟨(R u1 Z1663 1),Z5466,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2417,(R Z6204 u75 75),Z2417,Z2417⟩,⟨Z3525,(R Z6906 u75 75),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z745 71),Z4841,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1836,(R Z5646 u127 127),Z1836,Z1836⟩,⟨Z2658,Z6428,Z2658,Z2658⟩,⟨Z3708,Z7120,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3997,(R Z7416 u80 80),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u7 Z1135 7),(R Z5152 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,(R Z5833 u117 117),Z2052,Z2052⟩,⟨(R u57 Z3031 57),(R Z6658 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4350,(R Z7701 u108 108),(R u71 Z319 71)⟩,⟨(R Z1445 u84 84),Z5286,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2260,Z6060,Z2260,Z2260⟩,⟨Z3357,(R Z6808 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z548,Z4704,Z548,Z548⟩,⟨Z1712,(R Z5493 u127 127),Z1712,Z1712⟩,⟨Z2461,Z6248,Z2461,Z2461⟩,⟨Z3577,Z6965,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z849 65),(R Z4879 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,(R Z5686 u127 127),Z1885,Z1885⟩,⟨Z2731,Z6474,Z2731,Z2731⟩,⟨Z3754,Z7155,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z158,(R Z4124 u84 84),(R (R Z7464 u80 80) u108 108),Z158⟩,⟨(R u71 Z1172 71),(R Z5181 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2074,(R (R Z5859 u117 117) u127 127),Z2074,Z2074⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6718,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4456 u117 117),(R Z7749 u28 28),(R u7 Z336 7)⟩,⟨Z1560,(R Z5306 u127 127),Z1560,Z1560⟩,⟨(R Z2321 u61 61),(R Z6110 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3415,(R Z6841 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4762 u84 84),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1753,(R Z5594 u117 117),Z1753,Z1753⟩,⟨Z2507,(R Z6298 u80 80),Z2507,Z2507⟩,⟨Z3620,Z7026,Z3620,Z3620⟩⟩,⟨⟨Z917,(R Z5063 u84 84),Z917,Z917⟩,⟨Z1926,(R Z5713 u117 117),Z1926,Z1926⟩,⟨Z2836,(R Z6518 u108 108),Z2836,Z2836⟩,⟨Z3801,(R Z7216 u75 75),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,(R Z7266 u75 75),(R u1 Z17 1)⟩,⟨(R u29 Z1032 29),(R Z5116 u84 84),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R Z1975 u118 118),Z5761,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2939 57),Z6576,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4182 u84 84),(R Z7594 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),Z5239,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2151,Z5988,Z2151,Z2151⟩,⟨(R (R Z3235 u61 61) u64 64),Z6745,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4551 u127 127),Z7800,(R u1 Z398 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5450 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2386 126),(R Z6172 u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3491,Z6871,Z3491,Z3491⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4807,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u107 Z1808 107),Z5630,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2631,Z6402,Z2631,Z2631⟩,⟨Z3672,Z7095,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R Z7356 u28 28),(R u65 Z33 65)⟩,⟨(R u18 Z1088 18),(R Z5136 u84 84),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u71 Z2013 71),(R (R Z5785 u117 117) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),Z6620,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4230,Z7668,(R u7 Z304 7)⟩,⟨(R Z1390 u75 75),Z5262,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z6020,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3326,Z6776,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z477 78),Z4650,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u1 Z1677 1),Z5471,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2427 u43 43),(R Z6212 u75 75),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3547,(R Z6912 u75 75),Z3547,Z3547⟩⟩,⟨⟨Z768,Z4847,Z768,Z768⟩,⟨(R u116 Z1847 116),Z5657,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2695 116),(R Z6436 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3725,Z7127,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4010,(R (R Z7430 u80 80) u108 108),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),(R Z5165 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2056 u56 56),(R Z5839 u117 117),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z3048 121),(R Z6674 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4367 u127 127),Z7713,(R u71 Z324 71)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5291 u127 127),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2295,Z6076,Z2295,Z2295⟩,⟨Z3375,Z6812,Z3375,Z3375⟩⟩,⟨⟨Z555,(R Z4716 u117 117),Z555,Z555⟩,⟨Z1724,(R Z5498 u127 127),Z1724,Z1724⟩,⟨(R Z2475 u64 64),Z6258,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3593,(R Z6978 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z856 65),Z4887,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z5693,Z1897,Z1897⟩,⟨(R Z2740 u61 61),Z6484,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3760,(R Z7167 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z164,(R Z4142 u84 84),(R (R Z7475 u80 80) u108 108),Z164⟩,⟨Z1182,(R (R Z5186 u84 84) u127 127),Z1182,Z1182⟩,⟨(R u57 Z2091 57),(R (R Z5871 u117 117) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3198 126),Z6724,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4470,(R (R Z7755 u28 28) u108 108),(R u7 Z340 7)⟩,⟨(R u29 Z1568 29),Z5431,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2339,Z6124,Z2339,Z2339⟩,⟨Z3425,Z6848,Z3425,Z3425⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4767 u84 84) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1758,Z5600,Z1758,Z1758⟩,⟨(R u57 Z2518 57),(R Z6308 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3637,(R (R Z7043 u28 28) u75 75),Z3637,Z3637⟩⟩,⟨⟨Z938,(R Z5068 u84 84),Z938,Z938⟩,⟨Z1931,Z5726,Z1931,Z1931⟩,⟨Z2842,(R Z6534 u28 28),Z2842,Z2842⟩,⟨Z3809,(R (R Z7223 u75 75) u108 108),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R (R Z7244 u75 75) u108 108),(R u1 Z5 1)⟩,⟨Z958,(R Z5090 u84 84),Z958,Z958⟩,⟨Z1949,(R Z5734 u117 117),Z1949,Z1949⟩,⟨(R u120 Z2857 120),(R Z6546 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z189,(R Z4163 u84 84),(R Z7574 u108 108),Z189⟩,⟨Z1203,Z5210,Z1203,Z1203⟩,⟨(R u121 Z2119 121),(R Z5962 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3205 126),(R Z6731 u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4494,(R (R Z7765 u28 28) u108 108),(R u71 Z361 71)⟩,⟨(R Z1600 u93 93),Z5437,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2348,Z6138,Z2348,Z2348⟩,⟨Z3441,Z6856,Z3441,Z3441⟩⟩,⟨⟨(R u78 Z683 78),Z4776,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1763,(R Z5607 u127 127),Z1763,Z1763⟩,⟨(R u121 Z2547 121),(R Z6318 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,(R (R Z7049 u75 75) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3874,(R Z7275 u75 75),(R u65 Z22 65)⟩,⟨(R Z1070 u93 93),(R Z5122 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1986 7),Z5768,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2950 121),(R Z6586 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z270,Z4196,(R Z7608 u108 108),Z270⟩,⟨Z1341,Z5245,Z1341,Z1341⟩,⟨(R Z2162 u58 58),Z5998,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6753 u75 75),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4587 u127 127),(R Z7823 u108 108),(R u65 Z430 65)⟩,⟨Z1650,Z5457,Z1650,Z1650⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6188 u75 75),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3503,Z6888,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z714 7),Z4828,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1822,Z5636,Z1822,Z1822⟩,⟨(R Z2638 u52 52),(R Z6412 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3691,Z7101,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3947,(R Z7366 u108 108),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z1124 u82 82) u118 118),(R Z5142 u84 84),(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨(R u71 Z2022 71),(R Z5822 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6634,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4246,(R Z7684 u108 108),(R u7 Z310 7)⟩,⟨Z1427,Z5270,Z1427,Z1427⟩,⟨Z2253,(R Z6036 u75 75),Z2253,Z2253⟩,⟨Z3337,(R Z6785 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z514,Z4675,Z514,Z514⟩,⟨(R u65 Z1695 65),(R Z5484 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2438 107),(R Z6224 u75 75),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3566,Z6929,Z3566,Z3566⟩⟩,⟨⟨(R Z780 u14 14),Z4861,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u116 Z1856 116),Z5665,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6454 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3737,Z7145,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4030,(R (R Z7448 u28 28) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5171 u84 84) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2064 120),(R Z5848 u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6692 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4441,(R Z7734 u28 28),(R u71 Z329 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5297 u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2306,(R Z6088 u108 108),Z2306,Z2306⟩,⟨Z3384,(R Z6825 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R Z572 u28 28),(R Z4753 u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1740,(R (R Z5505 u117 117) u127 127),Z1740,Z1740⟩,⟨Z2488,Z6272,Z2488,Z2488⟩,⟨Z3611,(R Z6995 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u26 (R u18 Z875 18) 26),(R Z4899 u117 117),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨Z1919,(R Z5701 u127 127),Z1919,Z1919⟩,⟨(R u62 Z2777 62),Z6502,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3778,(R (R Z7189 u75 75) u80 80),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3840,(R (R (R Z7253 u28 28) u75 75) u108 108),(R u1 Z10 1)⟩,⟨(R Z968 u84 84),(R Z5095 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1954,(R Z5739 u117 117),Z1954,Z1954⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z6554 u28 28) u108 108),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z194,(R Z4169 u84 84),(R Z7584 u108 108),Z194⟩,⟨Z1210,Z5216,Z1210,Z1210⟩,⟨(R u121 Z2128 121),(R Z5970 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3228,Z6737,Z3228,Z3228⟩⟩,⟨⟨(R u71 Z367 71),(R Z4510 u127 127),(R Z7772 u108 108),(R u71 Z367 71)⟩,⟨(R Z1604 u127 127),(R Z5442 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2360 62),Z6152,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3469,Z6862,Z3469,Z3469⟩⟩,⟨⟨(R u78 Z695 78),(R Z4783 u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1787 u43 43),(R Z5613 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2566,(R Z6328 u80 80),Z2566,Z2566⟩,⟨Z3656,(R Z7071 u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3878,(R Z7294 u80 80),(R u65 Z26 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5127 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),Z5774,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),Z6602,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z289,Z4216,(R Z7623 u108 108),Z289⟩,⟨(R (R Z1364 u25 25) u28 28),Z5251,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R Z2185 u108 108),Z6006,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3319,(R Z6757 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u26 Z450 26),Z4627,(R Z7837 u108 108),(R u26 Z450 26)⟩,⟨(R Z1657 u80 80),Z5462,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2409,(R Z6198 u75 75),Z2409,Z2409⟩,⟨Z3521,Z6895,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),(R Z4834 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1829,Z5641,Z1829,Z1829⟩,⟨(R u116 Z2646 116),Z6422,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3703,Z7107,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3983,(R Z7412 u80 80),(R u1 Z42 1)⟩,⟨(R (R Z1128 u82 82) u118 118),(R Z5149 u84 84),(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨Z2035,(R Z5827 u127 127),Z2035,Z2035⟩,⟨(R u57 Z3020 57),Z6650,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4319,(R Z7694 u28 28),(R u7 Z316 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5275,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2257,Z6050,Z2257,Z2257⟩,⟨Z3352,(R (R Z6789 u80 80) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z519 u43 43),(R Z4691 u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1703 65),Z5489,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2455,Z6242,Z2455,Z2455⟩,⟨Z3572,(R Z6961 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u18 (R u1 Z814 1) 18),Z4876,(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨(R Z1866 u108 108),(R Z5671 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2723,Z6468,Z2723,Z2723⟩,⟨Z3750,Z7152,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4121 u84 84),(R (R Z7457 u80 80) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5177 u84 84) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,Z5855,Z2071,Z2071⟩,⟨(R u116 Z3106 116),Z6713,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4451,(R Z7738 u28 28),(R u71 Z333 71)⟩,⟨(R u29 Z1556 29),(R Z5302 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2318 u61 61),(R Z6102 u75 75),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3390,(R Z6835 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R Z4758 u84 84),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨Z1749,Z5591,Z1749,Z1749⟩,⟨(R Z2504 u80 80),(R Z6280 u108 108),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3616,Z7016,Z3616,Z3616⟩⟩,⟨⟨(R u26 (R u18 Z881 18) 26),(R Z5060 u84 84),(R u26 (R u18 Z881 18) 26),(R u26 (R u18 Z881 18) 26)⟩,⟨(R Z1923 u117 117),Z5709,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2790 62),Z6512,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3786,(R (R Z7195 u75 75) u80 80),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R (R Z7261 u75 75) u108 108),(R u1 Z14 1)⟩,⟨Z976,(R Z5100 u84 84),Z976,Z976⟩,⟨Z1965,(R Z5748 u117 117),Z1965,Z1965⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6566 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4174 u84 84) u117 117),(R Z7591 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1223 120),Z5235,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2143,Z5982,Z2143,Z2143⟩,⟨(R (R Z3232 u61 61) u64 64),Z6742,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4528,(R Z7791 u108 108),(R u1 Z389 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5447,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2380 126),Z6166,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3473,Z6868,Z3473,Z3473⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4803,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u107 Z1796 107),Z5626,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2611 u82 82) u118 118),(R (R Z6336 u80 80) u108 108),(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,⟨Z3668,(R Z7077 u80 80),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R Z7339 u108 108),(R u65 Z30 65)⟩,⟨Z1080,(R Z5132 u84 84),Z1080,Z1080⟩,⟨(R u71 Z2007 71),Z5781,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2958 121),Z6610,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z296,Z4227,(R Z7643 u28 28),Z296⟩,⟨Z1374,Z5258,Z1374,Z1374⟩,⟨(R u107 Z2226 107),(R Z6014 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3323,(R Z6763 u75 75),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z467 78),(R Z4646 u127 127),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u1 Z1666 1),Z5467,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2423 u43 43),(R Z6206 u75 75),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3531,(R Z6909 u75 75),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z746 71),Z4842,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1839 u52 52),(R Z5648 u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2665,Z6430,Z2665,Z2665⟩,⟨Z3710,Z7121,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3998,(R Z7418 u80 80),(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),(R (R Z5153 u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2053 u56 56),(R (R Z5834 u117 117) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3033 57),(R Z6660 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4362,Z7705,(R u71 Z320 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5287,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2261,(R Z6062 u28 28),Z2261,Z2261⟩,⟨Z3359,Z6809,Z3359,Z3359⟩⟩,⟨⟨Z550,(R Z4706 u127 127),Z550,Z550⟩,⟨Z1713,Z5494,Z1713,Z1713⟩,⟨Z2463,Z6252,Z2463,Z2463⟩,⟨Z3579,(R Z6967 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z851 65),Z4883,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,Z5687,Z1893,Z1893⟩,⟨Z2732,Z6476,Z2732,Z2732⟩,⟨Z3756,Z7157,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z161,(R Z4130 u84 84),(R Z7468 u80 80),Z161⟩,⟨(R u71 Z1174 71),(R (R Z5182 u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2078,(R Z5862 u127 127),Z2078,Z2078⟩,⟨(R u62 Z3191 62),Z6719,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4462,(R (R Z7750 u28 28) u108 108),(R u7 Z337 7)⟩,⟨Z1562,(R Z5308 u117 117),Z1562,Z1562⟩,⟨Z2330,(R Z6112 u80 80),Z2330,Z2330⟩,⟨Z3417,(R (R Z6844 u28 28) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z599,(R Z4763 u84 84),Z599,Z599⟩,⟨Z1755,Z5596,Z1755,Z1755⟩,⟨(R u57 Z2509 57),(R Z6300 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3632,(R (R Z7038 u75 75) u80 80),Z3632,Z3632⟩⟩,⟨⟨Z919,(R Z5065 u84 84),Z919,Z919⟩,⟨Z1927,Z5715,Z1927,Z1927⟩,⟨Z2837,(R Z6520 u108 108),Z2837,Z2837⟩,⟨Z3803,(R (R Z7217 u28 28) u75 75),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R Z7267 u75 75),(R u1 Z18 1)⟩,⟨(R u29 Z1038 29),(R Z5117 u84 84),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R Z1976 u118 118),Z5762,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2940 57),Z6578,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4184 u84 84),(R Z7596 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),Z5240,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2154,(R Z5990 u28 28),Z2154,Z2154⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6747,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4562,Z7802,(R u1 Z402 1)⟩,⟨Z1633,Z5452,Z1633,Z1633⟩,⟨(R u126 Z2388 126),(R (R Z6176 u75 75) u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3495,(R Z6874 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z705,(R Z4809 u117 117),Z705,Z705⟩,⟨Z1814,(R Z5631 u127 127),Z1814,Z1814⟩,⟨Z2632,Z6404,Z2632,Z2632⟩,⟨Z3675,Z7096,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R (R Z7358 u28 28) u108 108),(R u65 Z34 65)⟩,⟨(R u18 Z1089 18),(R (R Z5137 u84 84) u127 127),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u71 Z2016 71),(R Z5788 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),Z6626,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4232,(R Z7669 u108 108),(R u7 Z305 7)⟩,⟨(R Z1391 u75 75),(R Z5264 u117 117),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z6026,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3327,(R Z6780 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z479 78),Z4655,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u1 Z1678 1),(R Z5472 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u107 Z2428 107),(R Z6214 u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3548,(R (R Z6913 u75 75) u108 108),Z3548,Z3548⟩⟩,⟨⟨Z775,(R Z4848 u127 127),Z775,Z775⟩,⟨Z1848,(R Z5659 u117 117),Z1848,Z1848⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6440,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3727,(R Z7130 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4017,(R Z7437 u80 80),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R Z5166 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,Z5841,Z2058,Z2058⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6680,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4421,(R Z7714 u108 108),(R u71 Z325 71)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5292,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2297,Z6080,Z2297,Z2297⟩,⟨Z3376,(R Z6814 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z557,(R (R Z4718 u117 117) u127 127),Z557,Z557⟩,⟨Z1726,(R Z5499 u117 117),Z1726,Z1726⟩,⟨(R Z2477 u64 64),Z6260,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3594,Z6983,Z3594,Z3594⟩⟩,⟨⟨(R Z859 u82 82),Z4889,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1898,(R Z5694 u117 117),Z1898,Z1898⟩,⟨(R Z2741 u61 61),Z6490,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3762,(R Z7175 u75 75),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z166,(R Z4146 u84 84),(R (R Z7479 u80 80) u108 108),Z166⟩,⟨Z1184,(R (R Z5188 u84 84) u117 117),Z1184,Z1184⟩,⟨(R Z2105 u43 43),Z5954,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 Z3199 126),Z6725,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4473,(R (R Z7759 u28 28) u108 108),(R u7 Z341 7)⟩,⟨Z1572,Z5432,Z1572,Z1572⟩,⟨Z2342,Z6128,Z2342,Z2342⟩,⟨Z3427,Z6849,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z626 78),Z4769,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1759,Z5601,Z1759,Z1759⟩,⟨(R u57 Z2521 57),(R (R Z6310 u28 28) u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3641,(R Z7044 u75 75),Z3641,Z3641⟩⟩,⟨⟨Z940,(R (R Z5069 u84 84) u117 117),Z940,Z940⟩,⟨Z1937,(R Z5728 u117 117),Z1937,Z1937⟩,⟨Z2843,(R Z6536 u28 28),Z2843,Z2843⟩,⟨Z3821,(R Z7227 u75 75),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R (R Z7248 u28 28) u75 75),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z5091 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1950,Z5736,Z1950,Z1950⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6548 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4165 u84 84),(R Z7578 u28 28),(R Z190 u84 84)⟩,⟨(R Z1205 u56 56),Z5211,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5964 u75 75),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3206 126),Z6732,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4495,(R Z7767 u28 28),(R u71 Z363 71)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5438,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 Z2351 62),Z6144,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,Z6857,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z684 78),Z4778,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1764,Z5609,Z1764,Z1764⟩,⟨(R u121 Z2548 121),(R Z6320 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,(R Z7052 u75 75),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3875,(R Z7278 u75 75),(R u65 Z23 65)⟩,⟨(R Z1072 u117 117),(R (R Z5123 u84 84) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),(R Z5770 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),(R Z6588 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z273 u14 14),Z4203,Z7611,(R Z273 u14 14)⟩,⟨Z1358,(R Z5246 u127 127),Z1358,Z1358⟩,⟨Z2171,Z6000,Z2171,Z2171⟩,⟨(R u126 Z3306 126),(R (R Z6754 u28 28) u75 75),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4621,Z7824,(R u65 Z431 65)⟩,⟨(R Z1653 u80 80),Z5458,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2401,(R Z6192 u75 75),Z2401,Z2401⟩,⟨Z3505,Z6889,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),Z4830,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,(R Z5637 u127 127),Z1823,Z1823⟩,⟨(R u116 Z2642 116),Z6416,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3692,Z7102,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3978 u84 84),Z7367,(R u1 Z39 1)⟩,⟨(R (R Z1125 u82 82) u118 118),(R (R Z5144 u84 84) u117 117),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R u71 Z2023 71),Z5823,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6636,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z311 7),Z4248,(R Z7688 u28 28),(R u7 Z311 7)⟩,⟨Z1430,Z5271,Z1430,Z1430⟩,⟨Z2254,Z6040,Z2254,Z2254⟩,⟨Z3339,(R Z6786 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z515 u43 43),Z4686,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1698 65),Z5486,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2440 107),(R Z6232 u75 75),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3568,Z6931,Z3568,Z3568⟩⟩,⟨⟨(R Z782 u14 14),Z4862,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1857,Z5666,Z1857,Z1857⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6456 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3738,Z7146,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4035 u117 117),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5172 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2067,(R (R Z5849 u117 117) u127 127),Z2067,Z2067⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6698 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4443,(R Z7735 u28 28),(R u71 Z330 71)⟩,⟨Z1553,Z5298,Z1553,Z1553⟩,⟨Z2310,Z6092,Z2310,Z2310⟩,⟨Z3385,(R Z6829 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z586,(R Z4755 u84 84),Z586,Z586⟩,⟨Z1743,(R Z5508 u127 127),Z1743,Z1743⟩,⟨(R Z2501 u108 108),Z6274,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3613,Z7002,Z3613,Z3613⟩⟩,⟨⟨(R u18 Z877 18),(R (R Z4900 u117 117) u127 127),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨(R Z1920 u117 117),(R Z5703 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2780 62),Z6506,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3780,(R (R Z7191 u75 75) u80 80),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R (R Z7254 u28 28) u75 75),(R u1 Z11 1)⟩,⟨Z969,(R Z5096 u84 84),Z969,Z969⟩,⟨Z1957,Z5741,Z1957,Z1957⟩,⟨(R u120 Z2914 120),(R (R Z6556 u28 28) u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4170 u84 84),(R Z7588 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1212 120),(R Z5218 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2136,(R Z5972 u80 80),Z2136,Z2136⟩,⟨Z3229,(R Z6738 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u71 Z370 71),Z4516,Z7777,(R u71 Z370 71)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5443,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2362 62),(R Z6154 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3470,Z6863,Z3470,Z3470⟩⟩,⟨⟨(R u78 Z696 78),Z4800,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1788,Z5615,Z1788,Z1788⟩,⟨(R u18 Z2567 18),(R Z6330 u80 80),(R u18 Z2567 18),(R u18 Z2567 18)⟩,⟨Z3658,(R (R Z7072 u28 28) u80 80),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,(R Z7295 u80 80),(R u65 Z27 65)⟩,⟨Z1076,(R Z5128 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z5775 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z6604,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z290 78),Z4221,(R Z7627 u108 108),(R u78 Z290 78)⟩,⟨(R (R Z1365 u25 25) u28 28),Z5252,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R Z2186 u108 108),Z6008,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3320,(R Z6759 u75 75),Z3320,Z3320⟩⟩,⟨⟨(R u26 Z456 26),Z4630,(R Z7843 u108 108),(R u26 Z456 26)⟩,⟨(R Z1658 u80 80),(R Z5463 u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2411,(R Z6200 u75 75),Z2411,Z2411⟩,⟨Z3522,Z6900,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z723 7),(R Z4837 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,(R Z5642 u127 127),Z1831,Z1831⟩,⟨(R u116 Z2647 116),Z6424,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3706,Z7110,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3984,(R (R Z7413 u28 28) u80 80),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1129,(R Z5150 u84 84),Z1129,Z1129⟩,⟨Z2041,(R Z5828 u117 117),Z2041,Z2041⟩,⟨(R u57 Z3022 57),Z6652,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4322,(R Z7696 u28 28),(R u7 Z317 7)⟩,⟨(R Z1443 u90 90),(R Z5276 u127 127),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2258,Z6052,Z2258,Z2258⟩,⟨Z3353,(R Z6792 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z546,Z4702,Z546,Z546⟩,⟨(R u65 Z1704 65),(R Z5490 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2458,Z6244,Z2458,Z2458⟩,⟨Z3574,Z6963,Z3574,Z3574⟩⟩,⟨⟨(R u18 (R u1 Z817 1) 18),Z4877,(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨Z1871,Z5681,Z1871,Z1871⟩,⟨Z2726,Z6470,Z2726,Z2726⟩,⟨Z3752,Z7153,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4122 u84 84),(R Z7461 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5178 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2072 120),(R Z5856 u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u116 Z3115 116),(R Z6714 u75 75),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z334,(R Z4453 u117 117),(R Z7740 u28 28),Z334⟩,⟨(R u29 Z1557 29),(R Z5303 u117 117),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2319 u61 61),(R Z6104 u75 75),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3412,Z6838,Z3412,Z3412⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z4760 u84 84),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1750,Z5592,Z1750,Z1750⟩,⟨(R (R Z2505 u80 80) u108 108),Z6284,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3618,Z7017,Z3618,Z3618⟩⟩,⟨⟨(R u26 (R u18 Z882 18) 26),(R Z5061 u84 84),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨Z1924,Z5710,Z1924,Z1924⟩,⟨(R u62 Z2792 62),Z6514,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3787,(R (R Z7197 u75 75) u80 80),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R Z7262 u75 75),(R u1 Z15 1)⟩,⟨(R u18 Z982 18),(R (R Z5101 u84 84) u127 127),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R Z1971 u118 118),(R (R Z5749 u117 117) u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 Z2924 120),(R Z6568 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4175 u84 84) u117 117),(R Z7592 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1224 120),Z5236,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2147,Z5984,Z2147,Z2147⟩,⟨(R (R Z3233 u61 61) u64 64),Z6743,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4535,Z7798,(R u1 Z392 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5448,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2382 126),Z6168,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3475,Z6869,Z3475,Z3475⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4805,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u107 Z1799 107),Z5627,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2613,(R Z6340 u80 80),Z2613,Z2613⟩,⟨Z3670,(R (R Z7078 u80 80) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,Z7340,(R u65 Z31 65)⟩,⟨(R u18 Z1082 18),(R Z5133 u84 84),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u71 Z2010 71),(R Z5782 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2959 121),(R Z6614 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4228,(R (R Z7648 u28 28) u108 108),(R u7 Z302 7)⟩,⟨(R Z1388 u75 75),Z5260,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u107 Z2232 107),(R Z6016 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3324,(R Z6764 u80 80),Z3324,Z3324⟩⟩,⟨⟨Z470,(R Z4647 u127 127),Z470,Z470⟩,⟨(R u1 Z1668 1),Z5468,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2425,(R Z6208 u75 75),Z2425,Z2425⟩,⟨Z3545,(R Z6910 u75 75),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z751 71),Z4843,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1844 u52 52),(R (R Z5649 u117 117) u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6432,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3712,Z7122,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4002,(R (R Z7419 u80 80) u108 108),(R u65 Z63 65)⟩,⟨(R u7 Z1139 7),(R Z5155 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2054 u56 56),(R Z5837 u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3046 121),Z6664,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4364,(R Z7708 u108 108),(R u71 Z321 71)⟩,⟨(R u29 Z1461 29),(R Z5288 u117 117),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2262,Z6068,Z2262,Z2262⟩,⟨Z3372,Z6810,Z3372,Z3372⟩⟩,⟨⟨Z551,(R Z4707 u127 127),Z551,Z551⟩,⟨Z1714,(R Z5495 u117 117),Z1714,Z1714⟩,⟨Z2467,(R Z6254 u28 28),Z2467,Z2467⟩,⟨Z3589,Z6973,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z853 65),Z4884,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z5691,Z1894,Z1894⟩,⟨Z2735,(R Z6478 u108 108),Z2735,Z2735⟩,⟨Z3758,Z7162,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z162,(R Z4138 u84 84),(R Z7469 u80 80),Z162⟩,⟨(R u71 Z1175 71),(R (R Z5183 u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R Z5864 u117 117),Z2083,Z2083⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6720,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4466 u127 127),(R Z7751 u28 28),(R u7 Z338 7)⟩,⟨(R u29 Z1564 29),(R (R Z5309 u117 117) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2334,Z6118,Z2334,Z2334⟩,⟨Z3422,(R Z6845 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u29 Z615 29),(R (R Z4764 u84 84) u117 117),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1756,(R Z5597 u127 127),Z1756,Z1756⟩,⟨(R u57 Z2512 57),(R Z6302 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3633,(R Z7041 u75 75),Z3633,Z3633⟩⟩,⟨⟨Z922,(R Z5066 u84 84),Z922,Z922⟩,⟨Z1928,(R Z5716 u127 127),Z1928,Z1928⟩,⟨Z2839,Z6524,Z2839,Z2839⟩,⟨Z3805,(R Z7219 u75 75),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R (R Z7268 u75 75) u108 108),(R u65 Z19 65)⟩,⟨(R u29 Z1041 29),(R Z5119 u84 84),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z1977,(R Z5764 u117 117),Z1977,Z1977⟩,⟨(R u57 Z2945 57),Z6580,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z247,(R (R Z4186 u84 84) u127 127),Z7598,Z247⟩,⟨(R u121 Z1277 121),Z5241,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2157 u58 58),(R Z5992 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3302 126),(R Z6748 u75 75),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4571,(R Z7808 u108 108),(R u65 Z418 65)⟩,⟨Z1637,(R Z5453 u127 127),Z1637,Z1637⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6182 u75 75),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3498,(R Z6878 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z707 7),Z4811,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,Z5632,Z1818,Z1818⟩,⟨(R Z2634 u52 52),Z6406,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3677,(R Z7097 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z35,Z3895,(R Z7359 u28 28),Z35⟩,⟨(R Z1100 u30 30),(R Z5138 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2018 71),Z5817,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),Z6628,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4235,(R Z7674 u108 108),(R u7 Z306 7)⟩,⟨(R Z1392 u75 75),Z5266,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z6028,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3328,(R Z6782 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z484 78),Z4666,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u65 Z1689 65),Z5481,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2429,(R Z6216 u75 75),Z2429,Z2429⟩,⟨Z3550,Z6920,Z3550,Z3550⟩⟩,⟨⟨Z777,Z4851,Z777,Z777⟩,⟨(R u116 Z1850 116),Z5661,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6446,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3729,(R (R Z7133 u28 28) u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4022,(R (R Z7440 u80 80) u108 108),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R Z5167 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2059 120),(R Z5842 u127 127),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3059 121),Z6686,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4422,Z7717,(R u71 Z326 71)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5293,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2299,Z6082,Z2299,Z2299⟩,⟨Z3378,Z6815,Z3378,Z3378⟩⟩,⟨⟨Z559,(R (R Z4719 u117 117) u127 127),Z559,Z559⟩,⟨Z1729,Z5501,Z1729,Z1729⟩,⟨(R Z2479 u64 64),Z6264,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3595,Z6985,Z3595,Z3595⟩⟩,⟨⟨(R u26 (R u18 Z866 18) 26),(R Z4890 u117 117),(R u26 (R u18 Z866 18) 26),(R u26 (R u18 Z866 18) 26)⟩,⟨Z1899,Z5696,Z1899,Z1899⟩,⟨(R Z2743 u61 61),Z6492,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3763,(R Z7179 u75 75),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z182,(R Z4150 u84 84),(R (R Z7485 u80 80) u108 108),Z182⟩,⟨Z1187,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1187,Z1187⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5956,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3200 126),Z6726,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4474,(R Z7760 u28 28),(R u7 Z342 7)⟩,⟨Z1578,Z5433,Z1578,Z1578⟩,⟨Z2344,(R Z6130 u28 28),Z2344,Z2344⟩,⟨Z3428,Z6851,Z3428,Z3428⟩⟩,⟨⟨(R u78 Z629 78),Z4771,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1760,Z5602,Z1760,Z1760⟩,⟨(R u57 Z2522 57),(R (R Z6312 u28 28) u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3642,(R Z7046 u75 75),Z3642,Z3642⟩⟩,⟨⟨Z941,(R Z5071 u84 84),Z941,Z941⟩,⟨Z1945,Z5730,Z1945,Z1945⟩,⟨(R Z2848 u56 56),(R Z6538 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3823,(R Z7231 u75 75),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41548 ok41548)
