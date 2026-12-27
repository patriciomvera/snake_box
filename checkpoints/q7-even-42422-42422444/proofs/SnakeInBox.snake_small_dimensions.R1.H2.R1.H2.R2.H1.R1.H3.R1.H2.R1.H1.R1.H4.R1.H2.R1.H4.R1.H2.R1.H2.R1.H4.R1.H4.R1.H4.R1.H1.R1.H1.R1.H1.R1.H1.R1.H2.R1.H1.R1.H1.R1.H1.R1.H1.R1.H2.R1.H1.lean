import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s38022 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 8191102043237306908684) (lf 90117)) (node (lf 53330676293663) (lf 136347495776267) (lf 8560289140584953397286) (lf 53330676293663)) (node (lf 1477237857281671176) (lf 981879282807144492) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 15906480301) (lf 1103509461182251016) (lf 15906480301) (lf 15906480301))) (node (node (lf 684626317392527492) (lf 83571943997464) (lf 6272631656766815633428) (lf 684626317392527492)) (node (lf 102816082649251) (lf 10469670940) (lf 1071975471724216388) (lf 102816082649251)) (node (lf 8781650092566125297862) (lf 112157300195380) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905775456473) (lf 1103509464806129726) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11879456905) (lf 1138794) (lf 999900282413105174) (lf 11879456905)) (node (lf 864788446912544912) (lf 123156845821996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690034775) (lf 1026940568519524406) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326221) (lf 855758700152094728) (lf 3326221) (lf 3326221))) (node (node (lf 119307280507017) (lf 105558753935371) (lf 108863999754272) (lf 119307280507017)) (node (lf 141300197695665) (lf 125358016593996) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 112157300277324) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 8781541966586139164680) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1138823) (lf 3408241) (lf 936853185493450764) (lf 1138823)) (node (lf 11208532131) (lf 10200989720) (lf 891813893100847152) (lf 11208532131)) (node (lf 981896882577490058) (lf 1008900880974135340) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 202317522337840) (lf 1103509461987557396) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 42334217805837) (lf 774704900767711243) (lf 7305793440084505690132) (lf 42334217805837)) (node (lf 11068532857727317475340) (lf 85766739230748) (lf 127557846040680) (lf 11068532857727317475340)) (node (lf 6107586579) (lf 1035947767908483124) (lf 6107586579) (lf 6107586579)) (node (lf 2105565) (lf 1103512766159634536) (lf 2105565) (lf 2105565))) (node (node (lf 12013723795) (lf 1116987273641295879) (lf 999913476552638486) (lf 12013723795)) (node (lf 1387172460461703188) (lf 868404) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 193520556818464) (lf 1116994970223198266) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326231) (lf 7010510420318724866056) (lf 3326231) (lf 3326231))) (node (node (lf 85232590831888008332066826) (lf 112155823800331) (lf 114362765885472) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 16643981398) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 136347495612500) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162439) (lf 6051198665889813790732) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 5682272796012252938260) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 8412490000317058220056) (lf 1044939579503476798) (lf 10773348923200854310916)) (node (lf 112713566560397) (lf 112155286749236) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 14496522272) (lf 2007267) (lf 2007267))) (node (node (lf 7527046286980775231620) (lf 85770967531548) (lf 1044953870738718740) (lf 7527046286980775231620)) (node (lf 1433647) (lf 8412553052910864777244) (lf 1433647) (lf 1433647)) (node (lf 15034163352) (lf 105558753935414) (lf 15034163352) (lf 15034163352)) (node (lf 140753999085758) (lf 5682263782215928414216) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 702645114753925252) (lf 119856096297012) (lf 114361558581274) (lf 702645114753925252)) (node (lf 32439015923739) (lf 112162668904506) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181475939) (lf 1026926274868330560) (lf 7181475939) (lf 7181475939)) (node (lf 3195173) (lf 8560054936911655288840) (lf 3195173) (lf 3195173))) (node (node (lf 15944730714125) (lf 125351037140999) (lf 936856485638996004) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 864785690750517292) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274569) (lf 123152416637014) (lf 7047274569) (lf 7047274569)) (node (lf 3457357) (lf 936831195260567564) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1105927) (lf 102263641554955) (lf 7305604288900155785236) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 918817892505059352) (lf 972885284402790462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 1008911876090232884) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 1071950177655177258) (lf 2023543) (lf 2023543))) (node (node (lf 1433735) (lf 13690830855) (lf 828753600967917590) (lf 1433735)) (node (lf 12819226795) (lf 981870487788011548) (lf 12819226795) (lf 12819226795)) (node (lf 122610245066907) (lf 1035940071326974006) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 936831194992132104) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 9328836662) (lf 101166210138144) (lf 84023517546408279781031942)) (node (lf 11732417495893667069982) (lf 126456722931776) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 57731139018789) (lf 7114227784) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178801) (lf 7305766411889671651336) (lf 3178801) (lf 3178801))) (node (node (lf 2214846491) (lf 136347495612427) (lf 909828290939273254) (lf 2214846491)) (node (lf 56630687899719) (lf 981879282806997036) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133265261609002) (lf 9150621013826612281444) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490139) (lf 882782497342226444) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3408231) (lf 972870987395973132) (lf 155659)) (node (lf 53330676293657) (lf 702645108377616408) (lf 972874287944171562) (lf 53330676293657)) (node (lf 58829979639883) (lf 8265060173910305767468) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927727) (lf 747674511809495052) (lf 7449927727) (lf 7449927727))) (node (node (lf 1138699) (lf 83572212531224) (lf 972867689397911572) (lf 1138699)) (node (lf 837764100167843978) (lf 125354795368476) (lf 8560199086184591867974) (lf 837764100167843978)) (node (lf 1008921229322190992) (lf 123151745450036) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956185273) (lf 1103509465208782916) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1204243) (lf 94567060111404) (lf 7305793441184017317910) (lf 1204243)) (node (lf 3691421747) (lf 136350985551916) (lf 3691421747) (lf 3691421747)) (node (lf 12913148743045081579550) (lf 123152416636982) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260687) (lf 114358336356360) (lf 3260687) (lf 3260687))) (node (node (lf 119309428007061) (lf 112159246352456) (lf 127555697704992) (lf 119309428007061)) (node (lf 1597507) (lf 704596) (lf 1597507) (lf 1597507)) (node (lf 56631493189671) (lf 981896876067078220) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244351) (lf 118761215557640) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204363) (lf 3506545) (lf 972885281047347212) (lf 1204363)) (node (lf 11476983971) (lf 112160387203096) (lf 7305766433879904206896) (lf 11476983971)) (node (lf 42336231399437) (lf 8265123224305089069100) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007735) (lf 134704671146006) (lf 1007735) (lf 1007735))) (node (node (lf 86321394720901) (lf 85771235524636) (lf 8560172037099036901396) (lf 86321394720901)) (node (lf 130304007577771) (lf 1026906483658752028) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531287650685304900) (lf 1117015860944044084) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 140753864851676) (lf 6051162634893771505672) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 7748434236364146507923) (lf 105557411659787) (lf 765696601867157530) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 589878) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025179345) (lf 105560230395968) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244315) (lf 936839991085285384) (lf 3244315) (lf 3244315))) (node (node (lf 102814874558611) (lf 981896874993221643) (lf 130856380121120) (lf 102814874558611)) (node (lf 42336097181763) (lf 14630600794) (lf 42336097181763) (lf 42336097181763)) (node (lf 135805189808295) (lf 119853881704532) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293511) (lf 828743704692031500) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 828744804740546580) (lf 4630683653)) (node (lf 94569074278532) (lf 1026904284635496472) (lf 909835988728627270) (lf 94569074278532)) (node (lf 114912724033677) (lf 125351036895284) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 134704134389796) (lf 2023635) (lf 2023635))) (node (node (lf 385055) (lf 11543085067) (lf 7231817313704694988822) (lf 385055)) (node (lf 7449485359) (lf 85769021095964) (lf 7449485359) (lf 7449485359)) (node (lf 136354476007576) (lf 112155286896694) (lf 136354476007576) (lf 136354476007576)) (node (lf 2105593) (lf 828743704423596040) (lf 2105593) (lf 2105593))) (node (node (lf 85771907383428) (lf 126452897726516) (lf 972885281986871322) (lf 85771907383428)) (node (lf 105015911276715) (lf 123157785346106) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181459491) (lf 981890278997311552) (lf 7181459491) (lf 7181459491)) (node (lf 3227943) (lf 7305703361494888349704) (lf 3227943) (lf 3227943))) (node (node (lf 1279038238836817932) (lf 7114227723) (lf 972886382169604132) (lf 1279038238836817932)) (node (lf 125358017388738) (lf 94563771777068) (lf 125358017388738) (lf 125358017388738)) (node (lf 8121032777) (lf 126450951569494) (lf 8121032777) (lf 8121032777)) (node (lf 3391829) (lf 828747003226963980) (lf 3391829) (lf 3391829)))) (node (node (node (lf 581639) (lf 9060401163) (lf 8191048004439824875540) (lf 581639)) (node (lf 126455045701766) (lf 83569997938712) (lf 118761216000062) (lf 126455045701766)) (node (lf 7449731143) (lf 1116998268757737524) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 909823889604427824) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695919) (lf 688139) (lf 828755799991205910) (lf 1695919)) (node (lf 16040583343) (lf 9150611967044938924060) (lf 16040583343) (lf 16040583343)) (node (lf 999920078253867162) (lf 119852807913526) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3514795) (lf 693629111553441800) (lf 3514795) (lf 3514795))) (node (node (lf 86871620378758) (lf 136348502523958) (lf 118758396182560) (lf 86871620378758)) (node (lf 12953575583) (lf 688200) (lf 12953575583) (lf 12953575583)) (node (lf 107598678076773038304034852) (lf 119853881704520) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309873) (lf 8191210127429340741640) (lf 3309873) (lf 3309873))) (node (node (lf 2080595991) (lf 119853881704459) (lf 1044936279760633894) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 1116987273641377836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 893035) (lf 1103464381204840456) (lf 893035) (lf 893035)) (node (lf 3318163) (lf 999876089398689804) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3391851) (lf 936845488911941644) (lf 548883)) (node (lf 87046201075363972919787536) (lf 702645110525100056) (lf 972885283060613162) (lf 87046201075363972919787536)) (node (lf 99740291233317385788735498) (lf 94563772039212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 1103509461450686476) (lf 16040911023) (lf 16040911023))) (node (node (lf 614411) (lf 981868290979348504) (lf 7305658332095684329492) (lf 614411)) (node (lf 26941055131661) (lf 774704901304713244) (lf 999917877820375110) (lf 26941055131661)) (node (lf 123159329734800) (lf 136347495596084) (lf 123159329734800) (lf 123159329734800)) (node (lf 9445854497302812229816) (lf 114362766237770) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1812127763) (lf 94567060275244) (lf 8191237156723686408214) (lf 1812127763)) (node (lf 3691405347) (lf 589876) (lf 3691405347) (lf 3691405347)) (node (lf 15101321423) (lf 136347495776310) (lf 15101321423) (lf 15101321423)) (node (lf 3195157) (lf 6272631650169745866760) (lf 3195157) (lf 3195157))) (node (node (lf 972878684850667668) (lf 125353386082376) (lf 114362363183136) (lf 972878684850667668)) (node (lf 5570617411) (lf 15435874388) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777123) (lf 9150593979034708475980) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408193) (lf 999917873659625480) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3473779) (lf 972886380558991372) (lf 1597587)) (node (lf 15235113123) (lf 123155503644696) (lf 8560172052492199690288) (lf 15235113123)) (node (lf 12249124496039062568972) (lf 9150566939844758159404) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007715) (lf 909811794976522266) (lf 1007715) (lf 1007715))) (node (node (lf 112711552868493) (lf 85770967351324) (lf 8560181044298291658772) (lf 112711552868493)) (node (lf 130304007577765) (lf 837755296490635292) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641470535) (lf 1117019159478976564) (lf 52232641470535) (lf 52232641470535)) (node (lf 17248936159) (lf 828739306377019400) (lf 17248936159) (lf 17248936159))) (node (node (lf 46731190542357) (lf 112159514787892) (lf 891797393312579610) (lf 46731190542357)) (node (lf 136902151184537) (lf 14630469686) (lf 136902151184537) (lf 136902151184537)) (node (lf 141302345441489) (lf 918839884214009920) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440925) (lf 8781397851398063046664) (lf 3440925) (lf 3440925))) (node (node (lf 120409073868947) (lf 112157300195335) (lf 8560054952304818077732) (lf 120409073868947)) (node (lf 46734412161093) (lf 15033253984) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076843046387410583718) (lf 1117015860944044116) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457353) (lf 7453151215494289850380) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074084997) (lf 3473789) (lf 972859992816402452) (lf 11074084997)) (node (lf 1026915284114751620) (lf 83568521297944) (lf 1071965575314260038) (lf 1026915284114751620)) (node (lf 130305886822541) (lf 1026922976333217844) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 1103478676869480486) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 1138740) (lf 882787994900365334) (lf 1187975)) (node (lf 4228243495) (lf 9150503880653881835548) (lf 4228243495) (lf 4228243495)) (node (lf 12765696389844703002698) (lf 123151745351734) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249018049) (lf 972858892499451912) (lf 17249018049) (lf 17249018049))) (node (node (lf 47830433718291) (lf 102258474139659) (lf 747687700647411744) (lf 47830433718291)) (node (lf 104466155454634) (lf 136351925076026) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504007363) (lf 1026926275271098432) (lf 15504007363) (lf 15504007363)) (node (lf 3162411) (lf 855785093397463048) (lf 3162411) (lf 3162411))) (node (node (lf 121506572230797) (lf 119852807929867) (lf 1044949473765949476) (lf 121506572230797)) (node (lf 1026932878448541828) (lf 1035922479140732972) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355080093924) (lf 9150593986731289870426) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539285) (lf 7453178237092054122508) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1630343) (lf 702645114081869848) (lf 855765297221861396) (lf 1630343)) (node (lf 58827831877675) (lf 1116976278525526040) (lf 936859786321412164) (lf 58827831877675)) (node (lf 14966989007) (lf 119852807815220) (lf 14966989007) (lf 14966989007)) (node (lf 16712130791) (lf 118759067967536) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 15033491552) (lf 7231916392896497319958) (lf 2214731789)) (node (lf 35737416605713) (lf 11543167020) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101305051) (lf 7114227766) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 7453178234893030866952) (lf 3227913) (lf 3227913))) (node (node (lf 13745439023113) (lf 102260219002891) (lf 101166881308704) (lf 13745439023113)) (node (lf 1581121) (lf 15301640264) (lf 1581121) (lf 1581121)) (node (lf 130307766132933) (lf 1117018059967332424) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473717) (lf 972885280778911752) (lf 3473717) (lf 3473717))) (node (node (lf 6375858207) (lf 1117012563684425818) (lf 8191237165519779430438) (lf 6375858207)) (node (lf 126457663250566) (lf 864785692227010604) (lf 126457663250566) (lf 126457663250566)) (node (lf 893029) (lf 134702523547656) (lf 893029) (lf 893029)) (node (lf 3440993) (lf 828752500785184780) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3244399) (lf 891813890684928012) (lf 1138821)) (node (lf 2885984291) (lf 702645111867277336) (lf 8560181056392919564330) (lf 2885984291)) (node (lf 120410416439491) (lf 1035922479140995116) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315726385) (lf 1103489670777962516) (lf 7315726385) (lf 7315726385))) (node (node (lf 1663115) (lf 83572212711448) (lf 936845489448812564) (lf 1663115)) (node (lf 26941055082509) (lf 774704903586414620) (lf 999913480042299466) (lf 26941055082509)) (node (lf 5704933443) (lf 7114244148) (lf 5704933443) (lf 5704933443)) (node (lf 1007725) (lf 134705745363048) (lf 1007725) (lf 1007725))) (node (node (lf 10403094675) (lf 94563771711499) (lf 8191246163922941165590) (lf 10403094675)) (node (lf 102266595197074) (lf 14630469684) (lf 102266595197074) (lf 102266595197074)) (node (lf 1008928926708908190) (lf 1116994970223034426) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 972867688592605192) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 136348502523976) (lf 909835981346619424) (lf 1269787)) (node (lf 14161584323) (lf 15033172054) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 9150621000632472748108) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522881) (lf 8781695088973470040072) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3408249) (lf 999913475881549836) (lf 872488965)) (node (lf 29140078338053) (lf 136349643374616) (lf 118761215885360) (lf 29140078338053)) (node (lf 130306155323595) (lf 1035922479409578028) (lf 130306155323595) (lf 130306155323595)) (node (lf 811059) (lf 134703462531104) (lf 811059) (lf 811059))) (node (node (lf 6346382602072256233604) (lf 85771235803164) (lf 999913476418420756) (lf 6346382602072256233604)) (node (lf 1062946280693907620) (lf 837755297430192156) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12618104419007622332438) (lf 102260353220662) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577847487) (lf 936825697433911304) (lf 16577847487) (lf 16577847487))) (node (node (lf 83417800140907063963435012) (lf 5771788299) (lf 1044919782924877850) (lf 83417800140907063963435012)) (node (lf 136352328261784) (lf 868406) (lf 136352328261784) (lf 136352328261784)) (node (lf 1153045214564909264) (lf 1008911876090396736) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178785) (lf 7305676339897124077576) (lf 3178785) (lf 3178785))) (node (node (lf 8043618172539877081226) (lf 9060401236) (lf 972874287541518372) (lf 8043618172539877081226)) (node (lf 46734143692805) (lf 136354743648356) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047274597) (lf 1008926169741606998) (lf 7047274597) (lf 7047274597)) (node (lf 3293515) (lf 8559955859918876213260) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221601413) (lf 83571943604235) (lf 6272586620770541846548) (lf 13221601413)) (node (lf 56628540203047) (lf 918817891968155672) (lf 127557308973160) (lf 56628540203047)) (node (lf 8707854109071898132620) (lf 105557948629044) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958549) (lf 1103489671985922086) (lf 958549) (lf 958549))) (node (node (lf 1302667) (lf 12483387450) (lf 1044917583901622294) (lf 1302667)) (node (lf 11879702695) (lf 1116978477548601372) (lf 11879702695) (lf 11879702695)) (node (lf 122610379350219) (lf 112155823800374) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195139) (lf 6493929528659879837704) (lf 3195139) (lf 3195139))) (node (node (lf 47832447049751) (lf 4832280587) (lf 891802890870751264) (lf 47832447049751)) (node (lf 1564735) (lf 12885606464) (lf 1564735) (lf 1564735)) (node (lf 57731139264581) (lf 112157300195400) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391789) (lf 118759604944904) (lf 3391789) (lf 3391789))) (node (node (lf 120956816408716) (lf 125353386082390) (lf 936845490656772134) (lf 120956816408716)) (node (lf 47833655337027) (lf 94562832269356) (lf 47833655337027) (lf 47833655337027)) (node (lf 16644907236) (lf 1026943867457142880) (lf 16644907236) (lf 16644907236)) (node (lf 3359067) (lf 765688905285763084) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760533807327459983364) (lf 774702708119928856) (lf 114359141662740) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 102265050841116) (lf 999913479639646276) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 136347495497780) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264583272) (lf 108864000188486) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288604689) (lf 15436144742) (lf 882806692101259286) (lf 3288604689)) (node (lf 106114751766673) (lf 112161729380396) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101304989) (lf 125351037157430) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 747672307484590088) (lf 3195149) (lf 3195149))) (node (node (lf 1261021641035644936) (lf 1026922976333217803) (lf 118759067353120) (lf 1261021641035644936)) (node (lf 1441187619047604256) (lf 13690896460) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9003074085041039229092) (lf 1008918473160163404) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408183) (lf 936857583271591944) (lf 3408183) (lf 3408183))) (node (node (lf 12819095703) (lf 125351439925259) (lf 936859784308146214) (lf 12819095703)) (node (lf 57729259986953) (lf 9150449846254446313516) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693613) (lf 134704134160392) (lf 7315693613) (lf 7315693613)) (node (lf 3539297) (lf 828753600296828940) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 8560036924712169029644) (lf 155653)) (node (lf 35736342732825) (lf 136348770959466) (lf 828759099868315690) (lf 35736342732825)) (node (lf 1663051) (lf 94565114118188) (lf 1663051) (lf 1663051)) (node (lf 130307430383788) (lf 666609718516678668) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 79174032212100) (lf 918817891967762443) (lf 6493992585651732906004) (lf 79174032212100)) (node (lf 6862972516324592599178) (lf 10469687324) (lf 8781695121958818873412) (lf 6862972516324592599178)) (node (lf 123709085573325) (lf 1117004865827602484) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905775456441) (lf 1103490773510832196) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14026940553) (lf 16644104312) (lf 1044936278686892054) (lf 14026940553)) (node (lf 105564995960976) (lf 125355869110316) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332690034719) (lf 1035947767908483126) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162383) (lf 882780298318970888) (lf 3162383) (lf 3162383))) (node (node (lf 119309428007063) (lf 1026926274868150283) (lf 13960151072) (lf 119309428007063)) (node (lf 140750441922744) (lf 126457528238156) (lf 140750441922744) (lf 140750441922744)) (node (lf 61029942616135) (lf 1117004865827684428) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506491) (lf 936859782294880264) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204359) (lf 3441009) (lf 8191210129628363997196) (lf 1204359)) (node (lf 11476967587) (lf 102264782405656) (lf 114361558761520) (lf 11476967587)) (node (lf 981897982089117834) (lf 1026915279752052780) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 202317388120112) (lf 738672810515529750) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 80999653353768227677749252) (lf 774704907143184412) (lf 936856484565254164) (lf 80999653353768227677749252)) (node (lf 11068532859376786243596) (lf 918820090991247388) (lf 130856380924014) (lf 11068532859376786243596)) (node (lf 14698569923) (lf 119853881704500) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 5460866824533992112136) (lf 2007277) (lf 2007277))) (node (node (lf 14161207443) (lf 1116987274916986924) (lf 1044949472826425366) (lf 14161207443)) (node (lf 11363716796102272647188) (lf 16643981364) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 23623114784) (lf 105558754000960) (lf 23623114784) (lf 23623114784)) (node (lf 3408153) (lf 7231871349203642138632) (lf 3408153) (lf 3408153))) (node (node (lf 85232590957989897410068490) (lf 112159514853452) (lf 14497218592) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 123159932829786) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941383) (lf 1008926169741606996) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211591) (lf 6124985642184786214924) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 675621310113693716) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 83566508015640) (lf 891820490707484740) (lf 10773348927598900822020)) (node (lf 130305886871693) (lf 5637586996) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 134705744511008) (lf 2007251) (lf 2007251))) (node (node (lf 253969) (lf 85771235967004) (lf 8560289130689348747284) (lf 253969)) (node (lf 3288719403) (lf 837755299711893532) (lf 3288719403) (lf 3288719403)) (node (lf 136354476007576) (lf 1008911876090232886) (lf 136354476007576) (lf 136354476007576)) (node (lf 140753998954686) (lf 666607513789169672) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 702645114753925252) (lf 123154631229492) (lf 118759605092378) (lf 702645114753925252)) (node (lf 11585104751532957909034) (lf 12482936890) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181492323) (lf 105560230510656) (lf 7181492323) (lf 7181492323)) (node (lf 3227941) (lf 828759097586614280) (lf 3227941) (lf 3227941))) (node (node (lf 18143888187405) (lf 125353386082388) (lf 972885282657959972) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 94562832252972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755017) (lf 1117015860944044118) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490125) (lf 972859992279531532) (lf 3490125) (lf 3490125)))) (node (node (node (lf 73735) (lf 105562176487435) (lf 7453178241490100633620) (lf 73735)) (node (lf 127005338427555) (lf 981868287690965016) (lf 8191237178713918963774) (lf 127005338427555)) (node (lf 6375989323) (lf 1026926274868150324) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 101166881873968) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695879) (lf 13690830859) (lf 7231871356900223533078) (lf 1695879)) (node (lf 16040452267) (lf 1008892085552283676) (lf 16040452267) (lf 16040452267)) (node (lf 122610245001371) (lf 112157300195382) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 972859992011096072) (lf 3326211) (lf 3326211))) (node (node (lf 711652314142883974) (lf 119852807667723) (lf 882796790993436704) (lf 711652314142883974)) (node (lf 106115691405471) (lf 12885770304) (lf 106115691405471) (lf 106115691405471)) (node (lf 107598678076773038304280644) (lf 136347495596104) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211569) (lf 7453340364479616499720) (lf 3211569) (lf 3211569))) (node (node (lf 2214846487) (lf 1008926169741606923) (lf 114361558679590) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 1008900880973873196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133265261412394) (lf 1117018059967381604) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539291) (lf 891789696731185164) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286731) (lf 3457383) (lf 8560054939110678544396) (lf 286731)) (node (lf 87045020344130017658339344) (lf 702645109585575960) (lf 8560081977201117233194) (lf 87045020344130017658339344)) (node (lf 99739700883462732043010058) (lf 8412634126500250615852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833839) (lf 747674512212148236) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 106507) (lf 83571944112152) (lf 8191093040436098662420) (lf 106507)) (node (lf 837765199679471754) (lf 126454307012636) (lf 118761216065606) (lf 837765199679471754)) (node (lf 114912791199888) (lf 125351037141044) (lf 114912791199888) (lf 114912791199888)) (node (lf 136904835801273) (lf 134704134668358) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1543675923) (lf 94567328546860) (lf 7453367393773962166294) (lf 1543675923)) (node (lf 3959857203) (lf 442420) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195727) (lf 1117015860944044086) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293455) (lf 118756382867464) (lf 3293455) (lf 3293455))) (node (node (lf 119309428007049) (lf 9060401224) (lf 891817184522125344) (lf 119309428007049)) (node (lf 4765294659) (lf 14630469716) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 9150566957436944203852) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309887) (lf 999913475613114376) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335435) (lf 3359091) (lf 8560172032700990390284) (lf 1335435)) (node (lf 12013854883) (lf 10201235480) (lf 936856486444302384) (lf 12013854883)) (node (lf 59928551710733) (lf 8412697176895033917484) (lf 59928551710733) (lf 59928551710733)) (node (lf 974947) (lf 1103509462121775126) (lf 974947) (lf 974947))) (node (node (lf 95117487743109) (lf 85765531074571) (lf 936857584076898324) (lf 95117487743109)) (node (lf 95119232770189) (lf 1035913683047710748) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531287650685304852) (lf 1035953265466703924) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 17249001711) (lf 6124949611188743929864) (lf 17249001711) (lf 17249001711))) (node (node (lf 1220629) (lf 9060286516) (lf 101165404782618) (lf 1220629)) (node (lf 65424633159703) (lf 13690830902) (lf 65424633159703) (lf 65424633159703)) (node (lf 141302345490649) (lf 1116998268757803072) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277083) (lf 972868788104249352) (lf 3277083) (lf 3277083))) (node (node (lf 120407060603027) (lf 981896878281670732) (lf 828753601907441700) (lf 120407060603027)) (node (lf 46734143692867) (lf 136354072559706) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076870068535266394310) (lf 1117012562409111636) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342663) (lf 7010429357724455305228) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 7231799298206673846292) (lf 4630814725)) (node (lf 125355869642914) (lf 1035911484024455192) (lf 114362498351174) (lf 125355869642914)) (node (lf 121510062301325) (lf 7113982004) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023603) (lf 134704671260708) (lf 2023603) (lf 2023603))) (node (node (lf 647215) (lf 11543863340) (lf 936833394954944534) (lf 647215)) (node (lf 3154468903) (lf 918820091528314908) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 5637734454) (lf 1794139) (lf 1794139)) (node (lf 2105569) (lf 7231790284410349322248) (lf 2105569) (lf 2105569))) (node (node (lf 85772108734596) (lf 136347495333895) (lf 8560172040397571784730) (lf 85772108734596)) (node (lf 105015911276699) (lf 125356808634426) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504023779) (lf 9150566950839874437184) (lf 15504023779) (lf 15504023779)) (node (lf 3260711) (lf 7453277314084833198088) (lf 3260711) (lf 3260711))) (node (node (lf 1279039888305586188) (lf 9329000532) (lf 8560181053094384680996) (lf 1279039888305586188)) (node (lf 112163408068740) (lf 981879282806980652) (lf 112163408068740) (lf 112163408068740)) (node (lf 13282196222757368004680) (lf 136347495776342) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424597) (lf 7010456379322219577356) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122439) (lf 136348502523915) (lf 765693303332274196) (lf 1122439)) (node (lf 126455515504774) (lf 1116976278525345816) (lf 1044953873557291070) (lf 126455515504774)) (node (lf 7449862223) (lf 112155286896692) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 114361021407280) (lf 7986798647) (lf 7986798647))) (node (node (lf 7600842271574581133446) (lf 1138772) (lf 936842191048097814) (lf 7600842271574581133446)) (node (lf 1450033) (lf 1035913683316555804) (lf 1450033) (lf 1450033)) (node (lf 999920078253801626) (lf 123151745450038) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3383707) (lf 6125012661583527231496) (lf 3383707) (lf 3383707))) (node (node (lf 86871553228934) (lf 136348770959414) (lf 1044926379994693664) (lf 86871553228934)) (node (lf 12819325103) (lf 704584) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132963) (lf 1117012562409111624) (lf 130307766132963) (lf 130307766132963)) (node (lf 3375413) (lf 7305793433487435923464) (lf 3375413) (lf 3375413))) (node (node (lf 6375596059) (lf 119856096428122) (lf 1071957877524906022) (lf 6375596059)) (node (lf 113263053914246) (lf 837764095804915756) (lf 113263053914246) (lf 113263053914246)) (node (lf 7315742821) (lf 134699301470216) (lf 7315742821) (lf 7315742821)) (node (lf 3342687) (lf 1044912086343483404) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548899) (lf 3441003) (lf 972874285930905612) (lf 548899)) (node (lf 87046201075363972785569808) (lf 8043483061248158040088) (lf 8560172049193664806954) (lf 87046201075363972785569808)) (node (lf 113813212455107) (lf 981879282807242796) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407076245678) (lf 1103472078591655956) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155211) (lf 1008889885857349643) (lf 936839991890591764) (lf 1155211)) (node (lf 59926672416811) (lf 774704901438930972) (lf 1044953874094161990) (lf 59926672416811)) (node (lf 1728595) (lf 119852807929908) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 1103509465611436106) (lf 1007723) (lf 1007723))) (node (node (lf 3422740499) (lf 918828887084204043) (lf 8560172038198548529174) (lf 3422740499)) (node (lf 3691405331) (lf 13690830900) (lf 3691405331) (lf 3691405331)) (node (lf 15101321375) (lf 918836585679126586) (lf 15101321375) (lf 15101321375)) (node (lf 3227925) (lf 6493992579054663139336) (lf 3227925) (lf 3227925))) (node (node (lf 7969822186296669536392) (lf 125351037042699) (lf 118760409694240) (lf 7969822186296669536392)) (node (lf 6644359235) (lf 868436) (lf 6644359235) (lf 6644359235)) (node (lf 128108608643271) (lf 1026932872340865100) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440961) (lf 1044953869933412360) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597603) (lf 3506547) (lf 8560181039900245147660) (lf 1597603)) (node (lf 8338730055520019054755) (lf 125354526933016) (lf 936857585955946544) (lf 8338730055520019054755)) (node (lf 1495254455082844172) (lf 1008900881645305900) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1007699) (lf 909811795379175450) (lf 1007699) (lf 1007699))) (node (node (lf 95118293049477) (lf 85767544340491) (lf 936859783100186644) (lf 95118293049477)) (node (lf 130304007577741) (lf 85767544553500) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 136347495776308) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248936127) (lf 7231754255613330292744) (lf 17248936127) (lf 17248936127))) (node (node (lf 46732801155093) (lf 9060384820) (lf 909811792090497050) (lf 46732801155093)) (node (lf 12886417560) (lf 15033172022) (lf 12886417560) (lf 12886417560)) (node (lf 1013431976714764496) (lf 9150503900445091135552) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473693) (lf 6494019600652427411464) (lf 3473693) (lf 3473693))) (node (node (lf 6862900449933387776138) (lf 112157300195339) (lf 828759099465662500) (lf 6862900449933387776138)) (node (lf 55530505183301) (lf 136354475212896) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266164902) (lf 125351439925332) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162443) (lf 936830095748923404) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 8191029990041315360788) (lf 13221568645)) (node (lf 125355869642884) (lf 981868287690719256) (lf 114362766786634) (lf 125355869642884)) (node (lf 8707854109071898132676) (lf 1035930175722176564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1108019663920054450) (lf 101166210785318) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1302673) (lf 1105974) (lf 891795194289324054) (lf 1302673)) (node (lf 7449468967) (lf 1026906483659014172) (lf 7449468967) (lf 7449468967)) (node (lf 12765696389844703002650) (lf 125351037042742) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17248821441) (lf 8191020976244990836744) (lf 17248821441) (lf 17248821441))) (node (node (lf 30238650343447) (lf 102263909990454) (lf 765702099425329184) (lf 30238650343447)) (node (lf 104466155454618) (lf 12885491776) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504007331) (lf 9150611986836148224064) (lf 15504007331) (lf 15504007331)) (node (lf 3195179) (lf 882806691161735176) (lf 3195179) (lf 3195179))) (node (node (lf 121506572181645) (lf 119856096297046) (lf 1044953871812460580) (lf 121506572181645)) (node (lf 125358017388676) (lf 94565113954348) (lf 125358017388676) (lf 125358017388676)) (node (lf 15638249700) (lf 1026940568922259546) (lf 15638249700) (lf 15638249700)) (node (lf 3359063) (lf 936833394283855884) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 10201653272) (lf 882786895388737556) (lf 1122313)) (node (lf 58827831894059) (lf 94568469331996) (lf 972888583340376132) (lf 58827831894059)) (node (lf 16040730831) (lf 123151745351732) (lf 16040730831) (lf 16040730831)) (node (lf 2023655) (lf 1103509463866605616) (lf 2023655) (lf 2023655))) (node (node (lf 3288473613) (lf 15033524320) (lf 936845489583030294) (lf 3288473613)) (node (lf 4362477613) (lf 102266124582956) (lf 4362477613) (lf 4362477613)) (node (lf 14832853197) (lf 136347495596086) (lf 14832853197) (lf 14832853197)) (node (lf 3260681) (lf 936833394015420424) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768329) (lf 102263910203450) (lf 882802288551657504) (lf 18143619768329)) (node (lf 35738356162593) (lf 15435874376) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307766132901) (lf 126450951569480) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506485) (lf 8191237149027105013768) (lf 3506485) (lf 3506485))) (node (node (lf 10671579287) (lf 123154631311456) (lf 8560172046994641551398) (lf 10671579287)) (node (lf 1035941177349128326) (lf 8043645201829859950636) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 893005) (lf 1103489669972656136) (lf 893005) (lf 893005)) (node (lf 3473761) (lf 936838891842076684) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 114361558466572) (lf 1204357)) (node (lf 3422855203) (lf 9150287705672744402968) (lf 1071971071932874794) (lf 3422855203)) (node (lf 8043708269824413548682) (lf 94565114216492) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202317522370664) (lf 1103490770289606676) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1155085) (lf 1116976279532273688) (lf 882806691967041556) (lf 1155085)) (node (lf 59926672416805) (lf 774704904928591900) (lf 1044949476316086346) (lf 59926672416805)) (node (lf 5704933395) (lf 136347495612468) (lf 5704933395) (lf 5704933395)) (node (lf 208915397509228) (lf 134706148016238) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 12013707411) (lf 94567328825388) (lf 8560181045397803286550) (lf 12013707411)) (node (lf 29140480991253) (lf 15033172020) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843297) (lf 8412697184591615311930) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 6272640657369000624136) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 136347495497739) (lf 114362497417248) (lf 50031738724379)) (node (lf 15235326147) (lf 15301640278) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777063) (lf 1117004865827848268) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 5534689831825006821388) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1044949472155336716) (lf 1409359877)) (node (lf 55528894341157) (lf 774702702281457688) (lf 1044949474571255856) (lf 55528894341157)) (node (lf 114912724082829) (lf 1116987273641803820) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 108859906113568) (lf 679987) (lf 679987))) (node (node (lf 7526974222789667537028) (lf 981870486713761803) (lf 1044949472692207636) (lf 7526974222789667537028)) (node (lf 1062946280693907596) (lf 7527109337371195686940) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12618104422856248573974) (lf 1026922976333217846) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577716415) (lf 972854494452875272) (lf 16577716415) (lf 16577716415))) (node (node (lf 83418980732527781374738436) (lf 9328836660) (lf 828753601236353050) (lf 83418980732527781374738436)) (node (lf 136352328261784) (lf 16643981366) (lf 136352328261784) (lf 136352328261784)) (node (lf 1153045214430691536) (lf 105560230494272) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3211553) (lf 7453250292487068925960) (lf 3211553) (lf 3211553))) (node (node (lf 1286173) (lf 5772050443) (lf 8560081973902582349860) (lf 1286173)) (node (lf 55531042086981) (lf 15435907174) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 1026940568519524438) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342667) (lf 8781316788803793485836) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074183301) (lf 1105931) (lf 828747003763834900) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 83568521445400) (lf 130855843856494) (lf 10846928735012479320070)) (node (lf 8707854107422429315212) (lf 105558753935412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958517) (lf 134704134406182) (lf 958517) (lf 958517))) (node (node (lf 1433739) (lf 12885426187) (lf 7231862349700968775702) (lf 1433739)) (node (lf 12819243183) (lf 1116978477548617756) (lf 12819243183) (lf 12819243183)) (node (lf 122610379350171) (lf 981896874993221686) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227907) (lf 828744803935240200) (lf 3227907) (lf 3227907))) (node (node (lf 84022336846697872777953286) (lf 5637586955) (lf 114360215437344) (lf 84022336846697872777953286)) (node (lf 35738356244535) (lf 119859653066816) (lf 35738356244535) (lf 35738356244535)) (node (lf 59930162520133) (lf 1117004865827602504) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440941) (lf 999900281473581064) (lf 3440941) (lf 3440941))) (node (node (lf 990878240020267148) (lf 125351037157387) (lf 855785095410728998) (lf 990878240020267148)) (node (lf 56629748359235) (lf 918828887084285996) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076801067) (lf 9150612004428334268512) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391835) (lf 792710503452639244) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205138888510980100) (lf 83571943833624) (lf 118757188173844) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 105563585773596) (lf 1044949475913433156) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 112155823800372) (lf 14966972615) (lf 14966972615)) (node (lf 206716307161204) (lf 13960151157) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 9731940489) (lf 15435874315) (lf 891813891356016662) (lf 9731940489)) (node (lf 864788446912544912) (lf 11543412780) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832738461) (lf 7114244150) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 765686706262507528) (lf 3244301) (lf 3244301))) (node (node (lf 84122774184073) (lf 1116994970222805003) (lf 1044931877552914464) (lf 84122774184073)) (node (lf 175926222913568) (lf 13690912844) (lf 175926222913568) (lf 175926222913568)) (node (lf 9003056068993060733092) (lf 1026932871938080844) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359035) (lf 972886380290555912) (lf 3359035) (lf 3359035))) (node (node (lf 14966579351) (lf 1117018059967332363) (lf 118761215803430) (lf 14966579351)) (node (lf 57729259970569) (lf 918828887084433452) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 114358337101832) (lf 7315497005) (lf 7315497005)) (node (lf 3375461) (lf 7231871351402665394188) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 828755799320117260) (lf 286725)) (node (lf 53328528777241) (lf 85772107743256) (lf 7305703380186586021930) (lf 53328528777241)) (node (lf 58829174317131) (lf 1116987273641525292) (lf 58829174317131) (lf 58829174317131)) (node (lf 1957999) (lf 1103463281961631756) (lf 1957999) (lf 1957999))) (node (node (lf 83572078723204) (lf 83571944095768) (lf 828752501322055700) (lf 83572078723204)) (node (lf 783720904639398026) (lf 119857237147676) (lf 936859786455629894) (lf 783720904639398026)) (node (lf 123709085556881) (lf 5772050484) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905775325369) (lf 134704134651972) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14027202705) (lf 16643981323) (lf 936853186164539414) (lf 14027202705)) (node (lf 105564995944592) (lf 126455380754476) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332690001999) (lf 119853881704502) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211535) (lf 891787497707929608) (lf 3211535) (lf 3211535))) (node (node (lf 101715094446217) (lf 105560230330375) (lf 14497021984) (lf 101715094446217)) (node (lf 140750441922736) (lf 13691076684) (lf 140750441922736) (lf 140750441922736)) (node (lf 61029942616103) (lf 8265123241897275113548) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522875) (lf 972888579313844232) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335431) (lf 3457393) (lf 7305793435686459179020) (lf 1335431)) (node (lf 12013838499) (lf 105563317338136) (lf 118759605272624) (lf 12013838499)) (node (lf 1679437) (lf 94565114232876) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 1103489670912180246) (lf 958563) (lf 958563))) (node (node (lf 81000833945388945089052676) (lf 85770967089180) (lf 972885281584218132) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 85767544537116) (lf 1044957173300133982) (lf 97318390292645)) (node (lf 14698569875) (lf 1117012562409111604) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 5682227753418909384712) (lf 2007261) (lf 2007261))) (node (node (lf 12013756563) (lf 3624304651) (lf 738675003700281370) (lf 12013756563)) (node (lf 1387172460461588500) (lf 12482723894) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123710025212121) (lf 981890277923422272) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162395) (lf 7305658325498614562824) (lf 3162395) (lf 3162395))) (node (node (lf 102815008792731) (lf 112159246434380) (lf 127557308317728) (lf 102815008792731)) (node (lf 15235375299) (lf 125358956118106) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941351) (lf 1026940568519524436) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227975) (lf 6272559594774731063308) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 6272568606372032331796) (lf 4630618117)) (node (lf 125905692565667) (lf 83567715975192) (lf 114362364133444) (lf 125905692565667)) (node (lf 121510062301381) (lf 5771804724) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007219) (lf 1103478676735262756) (lf 2007219) (lf 2007219))) (node (node (lf 385041) (lf 1116978477548142603) (lf 693636808134836246) (lf 385041)) (node (lf 3288719399) (lf 864776897476165660) (lf 3288719399) (lf 3288719399)) (node (lf 16644776088) (lf 105560230330422) (lf 16644776088) (lf 16644776088)) (node (lf 140753462083774) (lf 6124985639985762959368) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 85772108734610) (lf 125351036878859) (lf 999900282681540634) (lf 85772108734610)) (node (lf 11585104751532957909018) (lf 12482953274) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913024067) (lf 1116998268757917760) (lf 6913024067) (lf 6913024067)) (node (lf 3162407) (lf 7010555456314998652936) (lf 3162407) (lf 3162407))) (node (node (lf 1279039888305635348) (lf 125351037141003) (lf 8560172045895129923620) (lf 1279039888305635348)) (node (lf 125907840311491) (lf 918828887084269612) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121032805) (lf 125351439925334) (lf 8121032805) (lf 8121032805)) (node (lf 3539277) (lf 6125012663782550487052) (lf 3539277) (lf 3539277)))) (node (node (node (lf 188423) (lf 112159246352395) (lf 936833394820726804) (lf 188423)) (node (lf 95668720124038) (lf 1026904284635758616) (lf 936857586895470654) (lf 95668720124038)) (node (lf 7449731147) (lf 1035933474257109044) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 101166881923120) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433759) (lf 13691347020) (lf 936839992024809494) (lf 1433759)) (node (lf 12819226791) (lf 9150593952646429409308) (lf 12819226791) (lf 12819226791)) (node (lf 120410684874907) (lf 1117004865827602486) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 8191029983444245594120) (lf 3449251) (lf 3449251))) (node (node (lf 711652314142883974) (lf 123151745204235) (lf 891803990382395424) (lf 711652314142883974)) (node (lf 12953575611) (lf 136352327729216) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076773038304280612) (lf 119852807929928) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244337) (lf 936853185225015304) (lf 3244337) (lf 3244337))) (node (node (lf 4228128799) (lf 1026940568519524359) (lf 118759605190694) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 1026915279751790636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288167125515646877738) (lf 1103458883646619656) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3211615) (lf 114358604791820) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548875) (lf 3228009) (lf 828759097855049740) (lf 548875)) (node (lf 87046200935750735069642768) (lf 7526974227183351070744) (lf 891813892698193962) (lf 87046200935750735069642768)) (node (lf 99740291179273090748661770) (lf 918828889097732140) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 1103490769752735756) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 221195) (lf 83572212547608) (lf 828753600833699860) (lf 221195)) (node (lf 1417261) (lf 10469851164) (lf 999913479773864006) (lf 1417261)) (node (lf 1008921229322190992) (lf 126450682986548) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445854497302812360920) (lf 134704671539270) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1812111379) (lf 94567060127788) (lf 936856484699471894) (lf 1812111379)) (node (lf 3557187619) (lf 12482723892) (lf 3557187619) (lf 3557187619)) (node (lf 15101321435) (lf 125351439925302) (lf 15101321435) (lf 15101321435)) (node (lf 3326223) (lf 999873890375434248) (lf 3326223) (lf 3326223))) (node (node (lf 828746454143238280) (lf 119852807815179) (lf 1044939574134423584) (lf 828746454143238280)) (node (lf 5033730115) (lf 15033172052) (lf 5033730115) (lf 5033730115)) (node (lf 65427854647335) (lf 8412724216084984234060) (lf 65427854647335) (lf 65427854647335)) (node (lf 3350935) (lf 1044949471886901256) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3391859) (lf 7453376395475658784780) (lf 1597579)) (node (lf 15235080355) (lf 10201251864) (lf 972885283463266352) (lf 15235080355)) (node (lf 1495254455082893380) (lf 8486484153190006341676) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 974931) (lf 765696606900404250) (lf 974931) (lf 974931))) (node (node (lf 95118293082253) (lf 85771235688476) (lf 972886381095862292) (lf 95118293082253)) (node (lf 130303739125901) (lf 85769020932124) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308434414017740820) (lf 125351439925300) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249001695) (lf 6272523563778688778248) (lf 17249001695) (lf 17249001695))) (node (node (lf 46732801122323) (lf 4832264203) (lf 855768595756744730) (lf 46732801122323)) (node (lf 11437512784544503578646) (lf 688182) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 141302345490641) (lf 8043699256020504772672) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326235) (lf 8191102041038283653128) (lf 3326235) (lf 3326235))) (node (node (lf 120409073885339) (lf 1026932874287022156) (lf 828755800930730020) (lf 120409073885339)) (node (lf 46734412128323) (lf 125359358771296) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870068535266394278) (lf 1035951066443415636) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408201) (lf 7231790286609372577804) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 7305586274501646270484) (lf 9463472261)) (node (lf 1026915284114751620) (lf 83569997676568) (lf 118760544862278) (lf 1026915284114751620)) (node (lf 130306155323533) (lf 136347495350324) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859795) (lf 118758262661156) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 1105972) (lf 792716001010778134) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 918820091662532636) (lf 4228243499) (lf 4228243499)) (node (lf 52232909905995) (lf 5771952182) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105537) (lf 7305577260705321746440) (lf 2105537) (lf 2105537))) (node (node (lf 1237015) (lf 136348502523956) (lf 936857584479551514) (lf 1237015)) (node (lf 105015911211163) (lf 126456320278586) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 1008911876761583680) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 936845488643506184) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 136347495596043) (lf 118761215787044) (lf 86322065875085)) (node (lf 1026932878448541828) (lf 1008900880973856812) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835916005) (lf 8486511200076538052698) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473749) (lf 7231817308207136849932) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1237127) (lf 702645113813434392) (lf 792714901499150356) (lf 1237127)) (node (lf 1400875) (lf 8265123213309972791320) (lf 936857587298123844) (lf 1400875)) (node (lf 14027448523) (lf 5637734452) (lf 14027448523) (lf 14027448523)) (node (lf 7986667575) (lf 134704134488112) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 1106006) (lf 972870988067061782) (lf 1187857)) (node (lf 35737416622125) (lf 1116978477548781596) (lf 35737416622125) (lf 35737416622125)) (node (lf 990912328639266970) (lf 125351037141046) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178761) (lf 828747002958528520) (lf 3178761) (lf 3178761))) (node (node (lf 1253401) (lf 102259413696523) (lf 891806189405683744) (lf 1253401)) (node (lf 12819325087) (lf 14630469704) (lf 12819325087) (lf 12819325087)) (node (lf 128108474425541) (lf 1117015860944044104) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391797) (lf 7453367386077380771848) (lf 3391797) (lf 3391797))) (node (node (lf 4228112407) (lf 1117012562409111559) (lf 936856485773213734) (lf 4228112407)) (node (lf 1035941177349128326) (lf 864785691287486508) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742797) (lf 1103473177297993736) (lf 7315742797) (lf 7315742797)) (node (lf 3375457) (lf 6125057699778824273932) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 8191147079233580695564) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 8412417942723020161048) (lf 936857585553293354) (lf 1335331)) (node (lf 120410416455883) (lf 1008900880974118956) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449976881) (lf 1103478675661520916) (lf 7449976881) (lf 7449976881))) (node (node (lf 1269899) (lf 1026904286984699928) (lf 6494019607249497178132) (lf 1269899)) (node (lf 24741897609229) (lf 7527046286976412385308) (lf 1071975471858434118) (lf 24741897609229)) (node (lf 5839167571) (lf 123151745466420) (lf 5839167571) (lf 5839167571)) (node (lf 1007707) (lf 16443441360) (lf 1007707) (lf 1007707))) (node (node (lf 5570224147) (lf 94567328809004) (lf 936857584211116054) (lf 5570224147)) (node (lf 12550824099) (lf 688180) (lf 12550824099) (lf 12550824099)) (node (lf 14967070927) (lf 102261695610938) (lf 14967070927) (lf 14967070927)) (node (lf 3277077) (lf 7305649318299359805448) (lf 3277077) (lf 3277077))) (node (node (lf 972878684850667656) (lf 9060565064) (lf 999906875724562464) (lf 972878684850667656)) (node (lf 13356277955) (lf 16643981396) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643239) (lf 9150611993433217990732) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473729) (lf 1071975467697684488) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 8781559983183671934988) (lf 7158066364012550996100)) (node (lf 1351717) (lf 126454038577176) (lf 972886382974910512) (lf 1351717)) (node (lf 114912724082885) (lf 9150593961442522431532) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007667) (lf 134703328296992) (lf 1007667) (lf 1007667))) (node (node (lf 112710479093893) (lf 85771235786780) (lf 8191264177221939052564) (lf 112710479093893)) (node (lf 130303739076749) (lf 1026906483658768412) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856248672326) (lf 918836583665713206) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248805055) (lf 7305541231908302716936) (lf 17248805055) (lf 17248805055))) (node (node (lf 46732801187861) (lf 5637570571) (lf 114359544315930) (lf 46732801187861)) (node (lf 16644571321) (lf 15301640246) (lf 16644571321) (lf 16644571321)) (node (lf 1153045214564942040) (lf 105558888316992) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490077) (lf 828755799051681800) (lf 3490077) (lf 3490077))) (node (node (lf 8043492070650799079562) (lf 1117004865827602439) (lf 7231916400593078714404) (lf 8043492070650799079562)) (node (lf 42336097181701) (lf 126459138850916) (lf 42336097181701) (lf 42336097181701)) (node (lf 9076870067985174806694) (lf 1117018059967332436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195211) (lf 972858892767887372) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 8559964871516177481748) (lf 10000375941)) (node (lf 30239724199971) (lf 1008889885857595416) (lf 14497218744) (lf 30239724199971)) (node (lf 8117504253868195217548) (lf 102261695397940) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 991349) (lf 134702523793446) (lf 991349) (lf 991349))) (node (node (lf 1433745) (lf 442379) (lf 114359275880470) (lf 1433745)) (node (lf 7449600047) (lf 1035913683047972892) (lf 7449600047) (lf 7449600047)) (node (lf 12765696389844702937114) (lf 7114129462) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162371) (lf 8559955857719852957704) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 105557411676171) (lf 792723697592205344) (lf 47832447000599)) (node (lf 104466155389082) (lf 112163071557696) (lf 104466155389082) (lf 104466155389082)) (node (lf 1035953273856082082) (lf 1116998268758081600) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244331) (lf 891813890416492552) (lf 3244331) (lf 3244331))) (node (node (lf 86321998758028) (lf 123151745466379) (lf 828755801064947750) (lf 86321998758028)) (node (lf 1630279) (lf 1116987273641361452) (lf 1630279) (lf 1630279)) (node (lf 136355080093924) (lf 9150621008329054142554) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408215) (lf 972862191302819852) (lf 3408215) (lf 3408215)))) (node (node (node (lf 40133852209157) (lf 10200743947) (lf 891794094777696276) (lf 40133852209157)) (node (lf 58827831861283) (lf 10469408796) (lf 8560199085085080240196) (lf 58827831861283)) (node (lf 13893198023) (lf 125351037042740) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 107764488511556) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 15301927012) (lf 972874286601994262) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 105564659515436) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832853149) (lf 119852807929910) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 972862191034384392) (lf 3293449) (lf 3293449))) (node (node (lf 18143619751945) (lf 102260353220619) (lf 891809487940616224) (lf 18143619751945)) (node (lf 175926223028272) (lf 868424) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108474179749) (lf 136347495776328) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522869) (lf 8560172030501967134728) (lf 3522869) (lf 3522869))) (node (node (lf 12819095707) (lf 1117015860944044043) (lf 936857585284857894) (lf 12819095707)) (node (lf 57729259987013) (lf 8412580083304722071596) (lf 57729259987013) (lf 57729259987013)) (node (lf 892973) (lf 1103490769484300296) (lf 892973) (lf 892973)) (node (lf 3490145) (lf 972867688861040652) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 118759604977676) (lf 1335429)) (node (lf 6644080675) (lf 94568200896536) (lf 1044953872215113770) (lf 6644080675)) (node (lf 927853687049044106) (lf 1116987273641623596) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1657385143260479536) (lf 114359142359060) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 42333143965709) (lf 10469212171) (lf 891813891221798932) (lf 42333143965709)) (node (lf 11068532859376786292772) (lf 9150359765465805717532) (lf 1044953874362597450) (lf 11068532859376786292772)) (node (lf 6107619411) (lf 1008926169741606964) (lf 6107619411) (lf 6107619411)) (node (lf 2105589) (lf 134705745428584) (lf 2105589) (lf 2105589))) (node (node (lf 14161191059) (lf 981879286095626284) (lf 936859783234404374) (lf 14161191059)) (node (lf 1387137825643986964) (lf 15301640244) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 23623114846) (lf 981886980462428218) (lf 23623114846) (lf 23623114846)) (node (lf 3277079) (lf 6494001586253917896712) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 136348770959432) (lf 118760543928352) (lf 50031738740763)) (node (lf 13624729795) (lf 15435874390) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 123151745466452) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195205) (lf 5682263784414951669772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 1071971069919608844) (lf 2483101701)) (node (lf 55528894275589) (lf 774702704428941336) (lf 891817192172601406) (lf 55528894275589)) (node (lf 121509793849541) (lf 102258474139700) (lf 121509793849541) (lf 121509793849541)) (node (lf 111830139851395718072385586) (lf 16443375648) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7527046280383705464964) (lf 1008892084880637963) (lf 1071971070456479764) (lf 7527046280383705464964)) (node (lf 1062944631225090188) (lf 837755298235498524) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136904298930329) (lf 105557948629046) (lf 136904298930329) (lf 136904298930329)) (node (lf 16040845503) (lf 8190984947447971807240) (lf 16040845503) (lf 16040845503))) (node (node (lf 86321931657363) (lf 119852807651335) (lf 7453250302382673575962) (lf 86321931657363)) (node (lf 1531963) (lf 105565599039546) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 1116998268757901376) (lf 1859683) (lf 1859683)) (node (lf 3244321) (lf 936842190108573704) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236565) (lf 9328836692) (lf 882806693040783396) (lf 18143888236565)) (node (lf 46734412128261) (lf 136354877866086) (lf 46734412128261) (lf 46734412128261)) (node (lf 57731273498697) (lf 119853881704534) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391821) (lf 5682272791614206427148) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221666949) (lf 9060122635) (lf 7010456383720266088468) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 981868287690866712) (lf 127557845844072) (lf 10847144907794593103878)) (node (lf 8707854109071898083468) (lf 105558888153140) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2040053) (lf 1103509463195516966) (lf 2040053) (lf 2040053))) (node (node (lf 1695883) (lf 1105992) (lf 936838892513165334) (lf 1695883)) (node (lf 16040468655) (lf 8412697168098940895260) (lf 16040468655) (lf 16040468655)) (node (lf 121510733373595) (lf 1008918473160097846) (lf 121510733373595) (lf 121510733373595)) (node (lf 3252619) (lf 7231799291609604079624) (lf 3252619) (lf 3252619))) (node (node (lf 84023517438318590189256710) (lf 9328820278) (lf 118758261948448) (lf 84023517438318590189256710)) (node (lf 35738356244527) (lf 123158187999296) (lf 35738356244527) (lf 35738356244527)) (node (lf 59930162520101) (lf 5772050504) (lf 59930162520101) (lf 59930162520101)) (node (lf 3457325) (lf 1044936277747367944) (lf 3457325) (lf 3457325))) (node (node (lf 120956816359564) (lf 9329000534) (lf 882806693175001126) (lf 120956816359564)) (node (lf 47834058006599) (lf 94563637575724) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030076604459) (lf 1035951066711900256) (lf 61030076604459) (lf 61030076604459)) (node (lf 3440987) (lf 101164465258508) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205143287027277830) (lf 83572212269080) (lf 999880487445200916) (lf 9740205143287027277830)) (node (lf 102816082665643) (lf 10469572636) (lf 999917877686157380) (lf 102816082665643)) (node (lf 16040714439) (lf 1008918473160097844) (lf 16040714439) (lf 16040714439)) (node (lf 206716307144808) (lf 13960151163) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 11879456909) (lf 15436177510) (lf 114361558548502) (lf 11879456909)) (node (lf 105564995961004) (lf 11543429164) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008927827197264028) (lf 136347495612470) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3260685) (lf 792708304429383688) (lf 3260685) (lf 3260685))) (node (node (lf 101715094462613) (lf 1116994971498381370) (lf 104465953177632) (lf 101715094462613)) (node (lf 106115691389105) (lf 119860458373196) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074083391570215076) (lf 112157300260940) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391803) (lf 8191246156226359771144) (lf 3391803) (lf 3391803))) (node (node (lf 14966841503) (lf 1117018061242564708) (lf 999913477626380326) (lf 14966841503)) (node (lf 1477237857281687620) (lf 94563637723180) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15906676941) (lf 134704671031304) (lf 15906676941) (lf 15906676941)) (node (lf 3391845) (lf 7453232280287582666764) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 7453250294686092181516) (lf 548869)) (node (lf 53330676293661) (lf 6346382606463792283672) (lf 7453277332776530870314) (lf 53330676293661)) (node (lf 58829979623499) (lf 918828887621337132) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960551) (lf 666609718919331852) (lf 7449960551) (lf 7449960551))) (node (node (lf 83572548509830) (lf 83568521052171) (lf 936838892378947604) (lf 83572548509830)) (node (lf 837765199746654346) (lf 123155772080156) (lf 972888583474593862) (lf 837765199746654346)) (node (lf 123159329751244) (lf 119852807913524) (lf 123159329751244) (lf 123159329751244)) (node (lf 141303956185305) (lf 134704671522884) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 936845489248239752) (lf 16644137080) (lf 972881983183503382) (lf 936845489248239752)) (node (lf 1466419) (lf 11543593004) (lf 1466419) (lf 1466419)) (node (lf 12913153249393488019486) (lf 1117012562409111606) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244303) (lf 909801896485847048) (lf 3244303) (lf 3244303))) (node (node (lf 119307280490633) (lf 105560230330379) (lf 122058139484192) (lf 119307280490633)) (node (lf 140750441873584) (lf 136353133035596) (lf 140750441873584) (lf 140750441873584)) (node (lf 57731273252903) (lf 8412697194487219961932) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162431) (lf 8560199052099731406856) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1597575) (lf 3482023) (lf 936856484028383244) (lf 1597575)) (node (lf 15235063971) (lf 10201137176) (lf 999900284157935664) (lf 15235063971)) (node (lf 59928551710789) (lf 1116987273641639980) (lf 59928551710789) (lf 59928551710789)) (node (lf 958547) (lf 1103490770423824406) (lf 958547) (lf 958547))) (node (node (lf 81000834017446539126980612) (lf 85765396856843) (lf 8191237155624174780436) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 85767678754844) (lf 1071984269159415912) (lf 97318390292621)) (node (lf 119860928987282) (lf 123152416636980) (lf 119860928987282) (lf 119860928987282)) (node (lf 1941725) (lf 630578716770140168) (lf 1941725) (lf 1941725))) (node (node (lf 14161240211) (lf 9328574516) (lf 747682203089240090) (lf 14161240211)) (node (lf 30239992635415) (lf 12885426230) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025212113) (lf 1026926274868215872) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195163) (lf 7453232278088559411208) (lf 3195163) (lf 3195163))) (node (node (lf 120407194837147) (lf 112155958018059) (lf 127557845188640) (lf 120407194837147)) (node (lf 1613893) (lf 126458467762266) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 1035947767908483156) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260743) (lf 6493920523659648335884) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 6493929535256949604372) (lf 2483200005)) (node (lf 125905692565637) (lf 83568521281560) (lf 999906881764573252) (lf 125905692565637)) (node (lf 130306155323589) (lf 119852807667764) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 101166076616740) (lf 2023651) (lf 2023651))) (node (node (lf 647185) (lf 1116978478823964700) (lf 828747003898052630) (lf 647185)) (node (lf 4228259887) (lf 9150449837458353291292) (lf 4228259887) (lf 4228259887)) (node (lf 136354476007576) (lf 1116998268757737526) (lf 136354476007576) (lf 136354476007576)) (node (lf 135255903944894) (lf 6493920521460625080328) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 83572884127876) (lf 125353654517812) (lf 936856484967907354) (lf 83572884127876)) (node (lf 11585104749883086422042) (lf 119859250413626) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181459523) (lf 8412697187890150195264) (lf 7181459523) (lf 7181459523)) (node (lf 3211559) (lf 7231916385199915925512) (lf 3211559) (lf 3211559))) (node (node (lf 1279039888305635340) (lf 126452897726548) (lf 936857585150640164) (lf 1279039888305635340)) (node (lf 125907840311429) (lf 94563637559340) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258185) (lf 1117018059967332438) (lf 7047258185) (lf 7047258185)) (node (lf 3375445) (lf 6272586616372495335436) (lf 3375445) (lf 3375445)))) (node (node (node (lf 319495) (lf 9060384779) (lf 972862191839690772) (lf 319495)) (node (lf 1035923583015338118) (lf 1035911484024717336) (lf 972886383914434622) (lf 1035923583015338118)) (node (lf 6375989319) (lf 105560230330420) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 1103489672657010736) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695903) (lf 1106004) (lf 972868789043773462) (lf 1695903)) (node (lf 16040452263) (lf 1026906484061798428) (lf 16040452263) (lf 16040452263)) (node (lf 999920078253867210) (lf 5772050486) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3482023) (lf 8559964864919107715080) (lf 3482023) (lf 3482023))) (node (node (lf 83573018345606) (lf 126453166161974) (lf 114360349671456) (lf 83573018345606)) (node (lf 12953575599) (lf 13690830920) (lf 12953575599) (lf 12953575599)) (node (lf 107598678076771388835266596) (lf 7114244168) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260721) (lf 972881982243979272) (lf 3260721) (lf 3260721))) (node (node (lf 6375612447) (lf 1026940568519524363) (lf 999900283486847014) (lf 6375612447)) (node (lf 98531217821735768226848774) (lf 94565113970732) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941613) (lf 1103463281693196296) (lf 1941613) (lf 1941613)) (node (lf 3244383) (lf 118756651302924) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 286739) (lf 3359083) (lf 7231916387398939181068) (lf 286739)) (node (lf 87046201075363972919820312) (lf 702645110390882328) (lf 114361558712362) (lf 87046201075363972919820312)) (node (lf 99740291233317385855918090) (lf 9150503889449974857772) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040911055) (lf 114358605537292) (lf 16040911055) (lf 16040911055))) (node (node (lf 352267) (lf 981868287690473483) (lf 7231871355800711905300) (lf 352267)) (node (lf 26941055131685) (lf 136349911810076) (lf 1044949476047650886) (lf 26941055131685)) (node (lf 123159329751184) (lf 7114227764) (lf 123159329751184) (lf 123159329751184)) (node (lf 9445854497302812360888) (lf 1103509465343000646) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3422724115) (lf 94567328563244) (lf 972885281718435862) (lf 3422724115)) (node (lf 3959873587) (lf 12885426228) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195679) (lf 1117018059967332406) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178773) (lf 1044909887320227848) (lf 3178773) (lf 3178773))) (node (node (lf 972861642219094152) (lf 125351037042695) (lf 891820483057057824) (lf 972861642219094152)) (node (lf 5033746499) (lf 15301640276) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798918) (lf 1008918473831350348) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375425) (lf 1071971069651173384) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 3424627) (lf 936857583540027404) (lf 1335443)) (node (lf 12013887651) (lf 119856968712216) (lf 8191237171017337569328) (lf 12013887651)) (node (lf 1495254455082893324) (lf 981879283881033772) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 974899) (lf 1103490770692259866) (lf 974899) (lf 974899))) (node (node (lf 112710479126669) (lf 918820090991050763) (lf 8191246162823429537812) (lf 112710479126669)) (node (lf 97318390243469) (lf 1116978477548339228) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531287650685190164) (lf 1117018059967332404) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17249001663) (lf 6493884492663606050824) (lf 17249001663) (lf 17249001663))) (node (node (lf 29139004497941) (lf 112155286732811) (lf 882790193923620890) (lf 29139004497941)) (node (lf 11437512780695877238806) (lf 704566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709890961617) (lf 8412634137495366893632) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375389) (lf 8560036922513145774088) (lf 3375389) (lf 3375389))) (node (node (lf 120409073901723) (lf 1026932871938015243) (lf 972870989006585892) (lf 120409073901723)) (node (lf 55531042021443) (lf 126458870415456) (lf 55531042021443) (lf 55531042021443)) (node (lf 8781695141208057757862) (lf 123152416637012) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424585) (lf 7305577262904345001996) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10000343173) (lf 3441021) (lf 936831195797438484) (lf 10000343173)) (node (lf 125355399856260) (lf 1116976278525083672) (lf 999907981276201030) (lf 125355399856260)) (node (lf 121509793800333) (lf 102260219002932) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859763) (lf 1103509463061299236) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 425995) (lf 101165136347158) (lf 1187979)) (node (lf 7449468971) (lf 918820093004709916) (lf 7449468971) (lf 7449468971)) (node (lf 52232909840411) (lf 119852807815222) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018081) (lf 936830095480487944) (lf 17249018081) (lf 17249018081))) (node (node (lf 30238247673875) (lf 136347495333899) (lf 972886381498515482) (lf 30238247673875)) (node (lf 102816351084699) (lf 12483117114) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789603) (lf 9150593972437638709312) (lf 15369789603) (lf 15369789603)) (node (lf 3326247) (lf 972874285662470152) (lf 3326247) (lf 3326247))) (node (node (lf 121506572230805) (lf 136348770959444) (lf 999913477492162596) (lf 121506572230805)) (node (lf 125357547602052) (lf 1026915279751774252) (lf 125357547602052) (lf 125357547602052)) (node (lf 136355080093924) (lf 1008926170412744794) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490133) (lf 7305604284502109274124) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1368199) (lf 702645106632753163) (lf 101165002129428) (lf 1368199)) (node (lf 25841543503907) (lf 8412697165899917639704) (lf 972886384317087812) (lf 25841543503907)) (node (lf 14027448519) (lf 5771952180) (lf 14027448519) (lf 14027448519)) (node (lf 2040055) (lf 114361021456432) (lf 2040055) (lf 2040055))) (node (node (lf 1140957193) (lf 1138774) (lf 828759098526138390) (lf 1140957193)) (node (lf 4362477615) (lf 11543150636) (lf 4362477615) (lf 4362477615)) (node (lf 999919527894007962) (lf 126450682986550) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211529) (lf 7305604282303086018568) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768341) (lf 918836583665713163) (lf 1044928579017981984) (lf 18143619768341)) (node (lf 864796144299262110) (lf 15033172040) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 128108474425509) (lf 125351439925320) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424565) (lf 936856483759947784) (lf 3424565) (lf 3424565))) (node (node (lf 6375596055) (lf 1117012562409111563) (lf 972885282792177702) (lf 6375596055)) (node (lf 126457193447558) (lf 864785692092792876) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315742765) (lf 1103478674856214536) (lf 7315742765) (lf 7315742765)) (node (lf 3408225) (lf 6493992581253686394892) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 8560081960708442816524) (lf 1106053)) (node (lf 2617548835) (lf 8486204919017992585240) (lf 972886382572257322) (lf 2617548835)) (node (lf 120410282221763) (lf 1026915279752036396) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449944113) (lf 134702523645972) (lf 7449944113) (lf 7449944113))) (node (node (lf 1400971) (lf 1035911486239457304) (lf 7231916391796985692180) (lf 1400971)) (node (lf 59926403964965) (lf 774704903452196892) (lf 8781695123058330501190) (lf 59926403964965)) (node (lf 6107603027) (lf 125351037157428) (lf 6107603027) (lf 6107603027)) (node (lf 1007675) (lf 14497218683) (lf 1007675) (lf 1007675))) (node (node (lf 10134659219) (lf 94567060389932) (lf 972886381230080022) (lf 10134659219)) (node (lf 12550824083) (lf 704564) (lf 12550824083) (lf 12550824083)) (node (lf 14967070879) (lf 102261695627322) (lf 14967070879) (lf 14967070879)) (node (lf 3162391) (lf 7453223270889304653832) (lf 3162391) (lf 3162391))) (node (node (lf 972878684850651272) (lf 136347495497735) (lf 1044942872669356064) (lf 972878684850651272)) (node (lf 13624713411) (lf 14630469718) (lf 13624713411) (lf 13624713411)) (node (lf 135805726957799) (lf 1035940071595622476) (lf 135805726957799) (lf 135805726957799)) (node (lf 3506497) (lf 8560289124092278980616) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 3375481) (lf 118761215590412) (lf 1089541)) (node (lf 29140078338083) (lf 10201415704) (lf 936859784979234864) (lf 29140078338083)) (node (lf 121510062301387) (lf 1026915280154820652) (lf 121510062301387) (lf 121510062301387)) (node (lf 811091) (lf 108859503460384) (lf 811091) (lf 811091))) (node (node (lf 112711552966797) (lf 85767678558219) (lf 118761215655956) (lf 112711552966797)) (node (lf 792728653582860428) (lf 1116978477548355612) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104422856248672278) (lf 102260219002934) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577847519) (lf 7453115184498247565320) (lf 16577847519) (lf 16577847519))) (node (node (lf 46732801122309) (lf 9328820276) (lf 118757590827034) (lf 46732801122309)) (node (lf 16644513944) (lf 15435874358) (lf 16644513944) (lf 16644513944)) (node (lf 1153045214564942032) (lf 981890277923520576) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522845) (lf 7231889363602151653384) (lf 3522845) (lf 3522845))) (node (node (lf 8043618172539944263818) (lf 1117004867103031372) (lf 936845490522554404) (lf 8043618172539944263818)) (node (lf 55531042054213) (lf 15301689444) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 136347495776340) (lf 1908841) (lf 1908841)) (node (lf 3244363) (lf 8191020978444014092300) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 6125012668180596998164) (lf 11074117765)) (node (lf 56628540137507) (lf 83569997692952) (lf 122059750834270) (lf 56628540137507)) (node (lf 8707800064226900869260) (lf 1116994970222805044) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958565) (lf 101166210834470) (lf 958565) (lf 958565))) (node (node (lf 1695889) (lf 1138742) (lf 118757322391574) (lf 1695889)) (node (lf 11879702699) (lf 85769021194268) (lf 11879702699) (lf 11879702699)) (node (lf 12765696388194831515674) (lf 136347495497782) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3187075) (lf 6124994647185017716744) (lf 3187075) (lf 3187075))) (node (node (lf 47832446984211) (lf 4832280583) (lf 855774093314916384) (lf 47832446984211)) (node (lf 102816283967642) (lf 12885590080) (lf 102816283967642) (lf 102816283967642)) (node (lf 1876069) (lf 1026932871938015304) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 114361558433800) (lf 3309867) (lf 3309867))) (node (node (lf 120956816408724) (lf 123154631229526) (lf 828759099599880230) (lf 120956816408724)) (node (lf 43435608825923) (lf 864785690750533676) (lf 43435608825923) (lf 43435608825923)) (node (lf 16644907238) (lf 1117012562409242714) (lf 16644907238) (lf 16644907238)) (node (lf 3424599) (lf 747674506507845644) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9739988966106397196292) (lf 774702701744422923) (lf 909808493555613716) (lf 9739988966106397196292)) (node (lf 90067113590792198824411146) (lf 10469425180) (lf 118761216049220) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 7114129460) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583272) (lf 107764488560708) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288473609) (lf 15301959780) (lf 855785094336987158) (lf 3288473609)) (node (lf 106114751783085) (lf 11543314476) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101305037) (lf 123151745466422) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 738665108095631368) (lf 3178765) (lf 3178765))) (node (node (lf 1261025489527685140) (lf 981886979388424203) (lf 114361020842016) (lf 1261025489527685140)) (node (lf 175926223028256) (lf 16643981384) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003074085041039229124) (lf 981896874993287244) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359031) (lf 7453376393276635529224) (lf 3359031) (lf 3359031))) (node (node (lf 14966579355) (lf 1035953267949748324) (lf 972886382303821862) (lf 14966579355)) (node (lf 40136939708425) (lf 864785693569187884) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693645) (lf 1103492968507588616) (lf 7315693645) (lf 7315693645)) (node (lf 3514795) (lf 8560027917512914272268) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1044936278015803404) (lf 1597573)) (node (lf 2886000675) (lf 10200973336) (lf 855785096081817648) (lf 2886000675)) (node (lf 981897982156300426) (lf 981879282807259180) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 202317522370608) (lf 114359142408212) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 42333143932933) (lf 10470121500) (lf 114361558532116) (lf 42333143932933)) (node (lf 11068532859376786292748) (lf 85765531271196) (lf 122060287901790) (lf 11068532859376786292748)) (node (lf 6107586627) (lf 1026940568519524404) (lf 6107586627) (lf 6107586627)) (node (lf 2105581) (lf 127557845344360) (lf 2105581) (lf 2105581))) (node (node (lf 10403111059) (lf 1026915279751708683) (lf 118761215672342) (lf 10403111059)) (node (lf 1387172460461703204) (lf 15435874356) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 193520556818464) (lf 1026922976736215098) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293463) (lf 828753600028393480) (lf 3293463) (lf 3293463))) (node (node (lf 85231410240267290920763402) (lf 112159246417996) (lf 1044943972181000224) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 868438) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 7114244180) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227973) (lf 666609712812425228) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 1044953870201847820) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 8043555118842196099096) (lf 114361961480254) (lf 10773132750418740527108)) (node (lf 130305886871749) (lf 4832280628) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023669) (lf 16443441184) (lf 2023669) (lf 2023669))) (node (node (lf 7527046286980976582794) (lf 1026906483658555403) (lf 999917874464931860) (lf 7527046286980976582794)) (node (lf 1062946280693858444) (lf 837755298369716252) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16644833497) (lf 918839882200645686) (lf 16644833497) (lf 16644833497)) (node (lf 140753999085790) (lf 5534689829625983565832) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 86321931657349) (lf 119852807651339) (lf 936842191316533274) (lf 86321931657349)) (node (lf 34638576050203) (lf 12482838586) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 981890277923536960) (lf 6913040483) (lf 6913040483)) (node (lf 3277089) (lf 972870987127537672) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236557) (lf 119852807913483) (lf 114361558663204) (lf 18143888236557)) (node (lf 55531042021381) (lf 16643981418) (lf 55531042021381) (lf 55531042021381)) (node (lf 8121032807) (lf 1117012562409111638) (lf 8121032807) (lf 8121032807)) (node (lf 3440973) (lf 7231799293808627335180) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221798021) (lf 9060139019) (lf 7231817312605183361044) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 1026904284635660312) (lf 1071984267011932264) (lf 10847144912193109417990)) (node (lf 1695823) (lf 981890277923356724) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 1103478677137915946) (lf 2007269) (lf 2007269))) (node (node (lf 1302663) (lf 1138760) (lf 972867689532129302) (lf 1302663)) (node (lf 11745452199) (lf 8486484144393913319452) (lf 11745452199) (lf 11745452199)) (node (lf 122610245066955) (lf 1026932871938015286) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 7305586267904576503816) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279848181766) (lf 5771804683) (lf 792724797103849504) (lf 84023517546408279848181766)) (node (lf 96111964126363120197550110) (lf 125357211287616) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 55531981545509) (lf 119852807913544) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522861) (lf 7231979435594699227144) (lf 3522861) (lf 3522861))) (node (node (lf 1302559) (lf 136348502523990) (lf 891813892429758502) (lf 1302559)) (node (lf 56630151028807) (lf 94563771793452) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176133265261609034) (lf 1117015860944126048) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3473755) (lf 855760899175350284) (lf 3473755) (lf 3473755)))) (node (node (node (lf 684626317392527492) (lf 837753097467133963) (lf 1044916484389994516) (lf 684626317392527492)) (node (lf 102815948431523) (lf 112160655638556) (lf 1044953873959944260) (lf 102815948431523)) (node (lf 16040845519) (lf 1026932871938015284) (lf 16040845519) (lf 16040845519)) (node (lf 141303956300009) (lf 134705745166440) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14026940557) (lf 868363) (lf 118759605059606) (lf 14026940557)) (node (lf 97318457409680) (lf 119858310889516) (lf 97318457409680) (lf 97318457409680)) (node (lf 1826911) (lf 1008926169741606966) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 101164196823048) (lf 3293453) (lf 3293453))) (node (node (lf 119307280507029) (lf 918839882200645643) (lf 107764488110112) (lf 119307280507029)) (node (lf 141300197744825) (lf 123158993305676) (lf 141300197744825) (lf 141300197744825)) (node (lf 9003074085041038983332) (lf 1117004865827668044) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440955) (lf 8560181037701221892104) (lf 3440955) (lf 3440955))) (node (node (lf 999903581552459926) (lf 136348502524010) (lf 1044949473900167206) (lf 999903581552459926)) (node (lf 1477237857281687560) (lf 94563771940908) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15906676909) (lf 1103503963624030216) (lf 15906676909) (lf 15906676909)) (node (lf 3424613) (lf 936839991353720844) (lf 3424613) (lf 3424613)))))))
set_option maxRecDepth 524288 in
private def p38022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1e06687070de201ea386c70d0199501e14682fea80b018c0b9815ca807034c07282fea803177420853ff87f21b7603186dc85270a4c96753fd81ca037c13253d582e64f529fdc70301994da69b4825c905b2134416863ca7f30e541e553f7831205029f9c06327e54fd6378876480fb018c03e53f3807a01da9cdc17301ea0b143a6537780c600fc1fd80788e9b018c9cd87e90e9a096c007800526ed4e6e03186f50e3e4e6a9c8d39104bd4fc614682faa7df1c6c394537f802a03349bf86d88eaf1fa43ab5381812e4e029f6c11727d14fae074848ea7d301b40fd81648f3f20d43cf53e784460aea0b1c11702c5059e03681668f571e343d553e586fa0c0a9f1c117028d1b8637080cca7c3015c155822304911c1638280cca7bf4edc10553dd8de21bea13bc33f04ed4f6e24e850109a54f1e03793c6a7a703949e953d9811e09da9ebc2db05711df6426877ca7ab018c07a81e30416056c38d873ca7a7034c18153cf81fa4f3a1f5c07108de0e541f553d180b6051a37fc7570fd21bfa9d6c2d906052ab604980fd055e4eb2534c83b0f2529365348a4d191e04c45564a6994d204bc0998ad694d329a409a8a18a79f0abc17f53cd85b2099233cc67927971a6c41c884d10954f26036811702cd1ba637487cea78f0b649af4ac3958604d468a47db909a1f6a41dc83d10751c2e38580cc8f9321343e453118cb60c2c190477b8ea24c4417a46eb86ea1bac3bd53c586160c7a9e1c65506160d143bd8857106e19e29e0c497259d4efe23980ea8daf03ec36b416380da07e40b153bd908a1d429ddc05101094ee610f858b04c11d2641a8748a76f1cf4378c8350de14ebe03393aea76b05cc10553b380ca03349c98160a763215c3bd53af807601da37cc8470df14b3e31e869b259e20aa9b7c63d26de1fea9d6c05701714eae0478067043e4e7c13c93a98e8e1d4e4238752a7234e443a453a780ce4e7a9d2c1e1037e033405286e18e06211437b46d78126013405c40078e8a1d3436b86e10dda1ea400347a58e0e033236ec0cd0e061c1c36b86dd0dda1e94003c00700f54e8e41a87a4a7431d343f487a8a73f087c12e539d871e12cc1f4539b80ee000c0ad539980a24ba23b1c0a305ea1be44238762a72f026423680eaa72b4e4c066538fa71e033238dc8350e354e4e38d9391906a1c1a9c7c7092612056a3b4c6e10ed1001e00383e48e2f211438b538d80ca00f407a817326c701dc06693630dd94e2e172938980de0992395c81b0e554dce9b98744a70f07a40ad5385908a1d129c1c06b00fd1c9e4238726a703088c14547a1908a1e829bfc8470e094df639c820ca6f703e410580cd26c61ce20dbc095036d4de606982fa8e3b1c7440d874aa6ef056c03b93758e2e4dce42286eca6e31cec388c8470e214dbe42b882a84a7025c12952fb81324bea9b6c6e10e9920464268810a6d70b6c07e82fea6d31d3406686e10e15094e17082868497092c00e8252837302540dc5367843e096a0dcc11f03714d9617a80cd0ec24d8e4228702a6c301bc172935f84420992412c61d0dcf1b9c412535d80e20e541f7535b803e00cc124535980a64b7a424c8490d354d5e08082fea68702540dc422da6861dea115c22b045a194a18ec12b046a0c72374c6e91081170e33185c30ced4d560cd81c4a6a720e43b6c84d0ed91b9641d86e50f260dd29a8c659092a12aa9a7c66907c212d29a2c69b0a424d14425534d844e00d2375c6eb0f1d4d2e10483768eef215c3bb53498a3a4d1e3e49345909a1fba3b7c76f06ee1b943c9534390ae1daa9a0c32125ff1a6c97f876e8cf7195433d533f82aa0cb2417c82f0c794cf639887cb907a1f2a3ecc7d910ae1cba99dc66f0d814ce63e3933790ae1f6299ac7c70fa7215c3e9533386a60d5418a8284a6631cc4997c83d0edd4cb627d9328a65708c41718284a65302bc0ec53278cda055425b532585c20a0a991c2df0509124628e883b107a1fc2243c48701ae1242990c6c90d1d4c7e32c849509514c7600d803107954c6e814829924594c66112822306ad4c5e1a98357012e088c1708284a62b0d941a9408580d60212973c39d25cd4c4e04c8475073a108a988c8450ec14c3e06980d70a311e1e4228786a61b1b34354530b80e20faa3d3c7a72613206c38e53078b261674329530583f605aa981c0dd01c600d2980c69b0ffe4bfe41e884e844f08941138652a5fb01c423a83eaa5f711dc21152f988fe03aa97bc11d094d4bd627b8458a5e700c40a452f189ee1172977c6010d514bb632e866f0d214bae238848e810701ac0808082a5d301ac04145cf8cde19cc2e752e7813211d420d52e58a5a149c35452dd81320e5c96e52e388de0fb6038839507d94b86237848ea5bf01ac0818082810301ac0818080a5bb10d4236841aa5b711bc1f552d98d360dd4425884d0f214b5e27d86a8a5ab1a5420385ed25a71344968c69b0fb24b3e42b8848a59b0b8c14352cb8d2a17b420385e2a59320e43fec84d0ff94b1e14e92c58d361d744138850a587190c960c601257f13dc35452bd8d2a101c26b52bb824e075a95cc6550cca19ea95bc12703694ad632686490b6216ac1738264a5671954333867aa563195433d862f063d4abe2fa82f30c454ab634b830f06b60d0a955c6950a02127426846778caa19da954c3e107f9) (ReplayFast.packedGroup 6 0x11ec98546ff852a1bfaa52c30b0685528e06a80d306dd52861e785fd25e9527e019824ea93b0c7c3b6879106e9526e0c48336a93315d4a2a549782ba4c2436f549588de1222a49c2b50d515246345948f8b02175aa46d3b11091522e1ca930aa91300cc1e6548789660582a42c7f726f9520e294848ea6334c641245481830a4e0a9f7c15d27de0682a3ad47506dd1c5638a86dea8ff0094124547d867a0dbaa3dc47d07d951e6371876aa8ef01449c1547585d21afaa39c44d017951c623e80eaa8df17c440a546d89f6075aa35c20d28d3146c25f5467a66e1342a32c1f902d1518e0178148a8c304440f086f70dfa511c39f819f04160cf41b8836ea8bf1bc403b545d81fe112405e5455872a0f3a3abc75704f1510ea0680768dff010c10c80a30dfe09e21a0c08f051e08641a0543b8d361e641bb542787360e64329541180ae0ad422880bca8170a3405c54098d924bb23aac7430ea950160279382a803213c9fdc7f50a394f0e16293b981e6010c14c8762a75710b43e1884ea74b045c0b253a1892e0ec4254538782e64e1a9cec68b0bad4e6e9d083e486830b0c1a052f3803e4bca3b1c08b0ec505ee045817aa6d3019c9b4539180ce4e429c6c66727854c1607893a490af0244a054855858a5022003c069000d214e0f1938c84ef023c13b485181225002426c0692771212e231939c908f078ca21484580e250ea41ec1e3280920d60f1939a905f022ca08482785964eaa40ec05b0491206e036930480f7018c03d407780c601da03cc06300f1178e34985e28bcb1a4c2f245e18d2617822efc6930bbd135634a84d489a31a5426845678cae159a0cfc08d033d096e033825a814f022c0534279811e09e20d0c08d0341068e04681a287cb01a41f240a38116028a206c09108190f8e03483e287d301a41f443e780d20f9a130c06704c10976033825c84bf019c12f416180ca05820aec06502b9057e032815e82b701940ad440b8122102a207c091081d029604580a48647196c19143218cb60c82192c65b064912be32c84ae895b196425644ab8cb212aa18fc65b063d09ee047827a8823024420843438d2e0d0a26bc69509ad134e34a84d2868f1a5c1a343458d2e0d1233ec6550cf912a632c84a88ad3195c2b445638cae158a2b2c6570ac901fe036807e902f20f441747d7907a1f5a3d7c83d0f5d1ffe41e87fe902b213442547bd909a1ef23acc84d0eb11b6e41a86da901b20d44064743906a1d0a389c8350e251fde42293fa8dab211436a47b3908a205a3cdc8450f651e663cd87988f0b1e6c3c247758f361dd23afc79b0ebd1cde3cd87368feb1fdc3fa47e18fee1f823e7c7f70f9d1f0e3fb87c28e6b1fdc39a480f904e2052405c82710151f0641387c08f63209c3d84801904e2002371c8570dc5201e42b880e8fd7215c403478d8f1a1faa3f4c7e910391cfe40d873e8db3211c36c479d908e1e723a0c8470e811a6e42a869a909f214c34d484b90961a6a419c8510d3520c6427869a8c7b20cc31e482b906218f2371c82b0c79005637180148dbf1b7c00a46db8db6005236cc6d900291b5636a8014a7bf03d403193dea847019ca115387822201949c353db83c251529e6c0fb009a4e0a9e2c46f284d4ebe03793cca73f196c9e253678d2a4f6a995c09726554c8e04b9322a64b025c99253218cba4c8296dc07125b54bf608192e08837026420d40c18126030205ec093017915e632f8578883b026420e442181321082134c06f04d1099e03782668517025c1454283812e0a0a142c09705090a1e04b82868513025c144468d8cba1a320b5c06d02d5021e03580868177024c05d40b9812602e205fc093017d059603681648aef197c2bb457f8cbe15fa2bdc65f0af515f632f857c8d1f197434746918cba1a4295bc095256d06d604a81b4836702540d943ef80e20fba1f8c07107e1058e0be81628ef70e7497e475180a2020a3a2c10327311c9636586a88a8b0ba49df43418ef609e2149c0f903c2087c04682c500ce04340ba81bd00764ebc37688450daa1c943a28751002a51540d0939f26ce09e42a2849f068219ac149545b8bfa1aa2a2cc17d2791515e0b693c8a7bf4f7c03b5455811a04340de819ea8a71124245475d904e1d72a28c0f7275d05a60368168a89f180415c544d858e03e41b982f4a897180422943f380e20fca3c4c71b0f11512634584c68f171fa43c547bb8f1a1eea03fc04f00fd511e4228724a88b022c07982990086028a132c06f005e0992a21c10b02de056aa20c2bd287f03f4181543d812a07dca1b535f80de4d7a966c22105ce4e22384c097259902060298080819b1c24066543b820a11bc0755439892a4b3aa1bc105286b11c407546e1805e00940b5417b8dc2029a03fc17b00fd50ce16e83028e2b206c38a5431880e2db2a17c08f276550b63d086eca8571e6c3cc837aa8531c9c3d1542780de167c1f85425884a122aa00c38f28014e469c880cca8470b2c9b35421820a5072a0fc7a30f6b211c3da541d812e0b5c075441f8132107a381c063019a1c0c42286ed00f600149b45393819a4e4c0ae44238132108aa0dc06f05b203aaa0cc0d7282f03a417f474d86521d32a0ac3292765504e33692ce84d701bc13554118072029aa07c0d7060550363788754a81703dc23093fea81303dc233858727fd)) (q (ReplayFast.packedGroup 6 0x410482b93b106520d12446c3310132025444684ed09260c3cb1888d091cb1dcc3e784aa911b0c3c0148019028213c4279888d12860c843b987cf26a2275a446c30f11a20c843b987cf26a2223404c8093040a12bc7cf907708522392b19c66d02aa04c425b9335095558c6255962f864258b63ba87d0ac57024c0148019012a051c0ea50c58126025c04a82bd1f8b1a9c0ec4fbd9f8a0ca482090c503863ef2b14c0d9005205aa893c5910ca53f160498095224e415c0e18fc4a91b20cc373861a9c5b1a5c04b8095068e38b4a4656278126006404b802b261a5896a8482bc904b20944195129906620042b150598126025c04a8fc72252070c82c5623901e1782b10c0db019e0c0aa89c4612a25580600c802b049d57e6aa385e0a25b20cc373861ea0e31a5c40a4fdf8d2e57e27e5c093012a3f2cb00907103823f7a7e5cfcb2259587e2f9884ea0bb1dd482e561d871e56d2b0dc093012a44ac7e481c320b558663a88386ac2f21049595615891e1162b09c30b2681584601480190291583e049809509f20762b06c6e909553f4e0e181bd1fa5582e06d80cf05fd582624b9557aaae20c2b03d5730951581632a86771072580e3fe88150c62159282ec8430ced3f2e82e81c31f9558060de81bf1f5557fe0e08fe6abfb2e3c5bc83b316d157ee3158637096957e62f7827110924ec41a155f7845e08c432955f58d3a0c54329823106ad57ce04782c30e1557c61108266abdf11841c783e9283e1042af6c105091957ae03382170da957a6232838f0b160fa2af3c1112725579604884630fed578e16881f10f49578607980f91d4d577e07e82a7017957760fa95db869a06caaecc47d07e1575e16b82feabab11bc24555d385ae0a941118282ab2317c4ac855d1892e134a4d6c5410acd2646add80eb012a0d5a4c4c99113120edc4d6499187760ec44c855cf8caa57369e592b2ab970bcc96c55c98c3a571e373883eab8b0ccc34855c3899e102aae0c72b0dfa0292adfc1e90222067aadec7f5109d56ee04b82e101d556e608581111f3956de0929342ab6b1b64377539380ca4e4aa06d40d27b156ce14895b1843e4f62ad7c05f0aea093aad6c219052a4f62ad5c6cb0d7d56a617c860101620aeaad3c57d0bfa17fc06055a5858608641478278ab4707cc08f816aab0311d4ac0539583c64e540af55a183ea0d34170836ea64b0d34992559f8a3a1fbc3f887c9107612bc25583f50c5a19daacec2b3060b03f405e42fd860a035417e559ba65e1e4aaccc4fb016e0772acbc48b0a6d565659185c51639564e1c394b70a75564629f8564ab1f1ff42b2558d89f214d2ac5c6d10d51052e08c81b2828b052c00d8144ab1317c442455878cb220caac2c0ff0919560e1988690ab030e741f9557f8e6e0722abec7ff10250f4e32d883287930f2400f83d2aaf720cc3738622aaf303fc05e557780b211041cb83caaaeb0c243ba831eaae71f3c42755358bd654d2ab8c7c90ffa158c31b84a8aadf1f2425455378be654daab6c5ef1092201c2f1556b9066203c2f255698efe4cbc9885567aab612aaab2c4f52ac1558e3f7851caac306b4274555f860e0c82aaec54f0069556e3e788410cf5556604680912a46125c3ee95578f9612aaaaac8390cf5554e2f9842eaaa3153c2a68034aa9f12ac09581dcaa9b1924273554b85e60a7aaa4c1350391551e4078832aa8b0d641bb55438312075aaa0c69b0c5219eaa9fc84906164ec41a3553d8f821f7aa9dc30b068d54e61118284aa6f0244045842eaa6b02440479526aa6720ec4095531a79619eaa97c2eb070954b635d8352aa5702340458207038d54a69b387dd107619eaa93c5410bc9549623c8612aa47125c26b47a980ce1ea49d1936d2a431e94005825caa3f024423287f6aa3b006c124551b89f64cb4075809303b120ae27984ec9017202c41554ad841652b4051551980b202eaa8bc41f08460e5c978551580b6093aa89c38f07f254461f2942d00f51e9e03284b310961e9c0b0550f80820194078950b108e543638b86f6aa17070c051435f858e0dcc1af55098cbe093aa83c03f01ee0fec03d5505858e0dcc385878b06bd540e0798429008a05eaa80c4f903b953fe01f83f707ca50b403c54fda46a40d61fb922ca05b40d42c5902ca9f7013405d54f985ba53de2398612a9eb0254288850d01d6008c0da52b78c02116a29cc4e1256d14ce29c86a10a6553ce16d82fea9e3028ca56820ca9df040402992e8a9db07b4194815aa9d706cc0db812709cd53a617f80e90915539e02a8146a9cb041417f54e3807a01eaa70c4cb0a314a1694c84672509168e018811b023a0fcc2d085a30ca5537e1d0839f0ca54dce9b9825ca9bb0b6c1be94caa9b7509c1e554d988de0fcaa39c2b328e5535e40b87dd09a153561c086a8a9a7125c26854d18a020832a67c18327d1533610b93f326e6096aa65c105060553260df820aa98f01b40fc80eaa8c700e403b481d80b6518c40e54c5a7ba0292a61c1012901530600d9382a6fb1c5c9be5481809e5202a5fc2dd05f552f616e82fea97703a424454b983fa0dbaa5bc2db03fa50da97cc1fd25f11d5610c82790eaa0902a5ac11702d515160fc806d0a8952ce0b294b180624c2aa57c20d014a52b637c873aa5f30ba497c54ab88f60fc2a54c7130df54ede9db820ca94f) (q (ReplayFast.packedGroup 6 0x21ee452887aacdf13d4354566dac5a4c42b35c89711020f84445566580da01ac87e8f5702e6460a47ad6650cde1a2c47a56698bfe15fa47cc07100de599a47ac07100de23c447688dd11ce125428e87ef0fe21f243eb931f269e0edc47c88f52ccf152c2d8566581c619bc0688071004e005c990848f249659941e7965b11da0f8446e566580d63d5c038924b248a0fdc46e5663802e0094127566192c2558ab2fc51d2cbb1f4c3f6565b8b9a23e2b2cc0e301a2123a99ac4952cae4cd4993565782664d42b2ac0e3004e10dc26e841a86bf07941af5653858a4da2003c00704b9594627a81dcac9f085cb26c2d304b9592e0298084a6074c0c1f9564988fa0fcab23c2c901e61e92b22c4e12685590e1159388ac83133c0d1563f811e023479e834d1de558f60f4811102c158ee1d28652a5cf138c973563985960982b1bc05d07a158d6091816a829707340a553ef83d204440de816f27dd58a607d92e8ac37016c2be5611890a14dab04c1d92a0204649a154a188f20e9420e53739066203c2ef4a65901e1f7a524c8070ed5156632b876b0eea1b8c42185590ced22c64588a49142a04cc5694a49825e04d453248b194922aa40988c8a910b01b4035818e90f721b4442813510f522969b988a5026622c29b9c131025e24ca976c06f04ce00ac07541c78fb2071a92fc6730d7d487e3318676a1d317ec216506b8da61aa2802c04f010927ae1db89dd8a82158a4e5c62d0c5e58c24d1c4f90a6d259e34f838492c317c42e383b72ae125760ec81d700aa02f248dc7c3100523be2fd80a111d720cc3e0843291af181c2a185de91a3180405b82ba8183016406048c39236234433788c291a317a448048c390fa246c46188d711fa19ac46c830f0d22197434b80930052025c01588eb11ee17fc48082bd063223442a1856f0ca6196c24992ce91d723f434b86570a7e23bca1c88ea9263196c4d149239e3e47741fb91de9237246c46c86910126025c49185d10bfe0af411a8930927747548f085dd23d524c648389670cee20e43b6939f11a1248e48d887d11fa037406d89010c26181c92f491b90fa16dc48d8923118624c448349239236248c498c5bf11f9248e3378906923719cc46c86970d22024c04b891b0caa171447b85ff12020af446885e9046a268a48dc87d0b6e230c48349158ce2230e368868e917320c4997831e9147205431984aa91234dcc03d4879a1de475c194921e8a4313fc29048718caa54c2348c8d910fa58a446b895d0da6583c448869112364bb445180930052006404a84bd0286245443c813102aa24ea348c87d0da6583cb1486911172230c13892ed012e12f4438815521d11a4643e86d32c1e1a440cd92ed0052006425e81432c35226604c8093005a0064a5084548d2321f4369960f124609c404c809513d6277427884eb09da272c27f84930c9258cc34884bd1131248e01480190cde1a4425e8143124d231e098935091232574b0788d7112221f449188c7200a13dc4b0893113e1258649185f52c1e231c187819b12c2280a802c9b7014240141388a02a00b024c04b900492bb22444ae892310fa280c06e80cf091e025c835557f8cd6150c967551b86b21b0299fc299200941de09584aaa0d709c4907505b880e494a82cc53f0cae4b3a82bc099012a13d4275504581b6410e015938892bb21f436880db019e2572820c3190ca5257617f83868c7b18f448ec7cf0951243e27d8458921714643624891912221f44878915123a228c0498029003202544858149026a2506837905b037e3ea249bc4f112612476333891c90fb58a443e890712ba236449b890f12820c3c33389151146242c09a8fcb864226ae3ba88430cf525064878667122a247633d88390f92024c04a81d903aa13d40958889123924de46b904101b600ac9c4837d126e2504862951513a5250644f9611135524de82080db00564e241be83810126025c04a865f0bfe0af43548235126e07544d5889e926f04acb08866709ea19ec41c876d0f924e7c49b8889128126ae4938fcb067e26aa820c093012e0aec15b85ff2c013f662b28fbd90021dc2716c309025e0c824ebc3090641274e049809503a925764ae88d8937b55fc34d49ab812602547de8fca92cf199c331896693474bfc9cf497390721db49cf496184e238b24aec87d120e22464489611113e249c138890092a715042b249318132025428684ea924f025c82c8927037e07048354927a0b2024c04b8fa5037a3f62448c0dd01b603640108093012a07540ec951b025613d449393110ee61dd43e78891134622244d548918d2e195444849278d2e19544988937128217ecb04487d866258ac43e48b5880e177a454d62d111122462fd869a911b101c2684889892e12aa43ec33110fa22344a9892712ba0c2c19087730f9e4d444b0487d912222a443e8135111122a6098812f126d224643888a9026622d2446c88d00520cc400c81412c52025c04a888912e624dc18783210ed61ddc4de866d02aa4114196488d913e236401483310032050406d802b271258a44468890927741047cd81bf20852246448830f012e025449d83210ed6275c82281550652274c0cd9056a08b411419f9040927702544a0893b0336055482049d7861e1ddc9d883450336274c4a1c66d267d2246187809510fa2244190819b0ed6) (ReplayFast.packedGroup 6 0x11342308285205248bc908423f933e08fc14dc071251508fe478899f0096498c36580710a4e3a3411f929307f649bc7ad86a884870b2c9d3423f8096267c0368071222e23c4931919d02e603d4acf823f24de00fc03b806d00e2445c8ce81e302e603d403791f701c6038406f80d100c2009c37686f30e7e083410881bb06e2532c91a82c506e6499c35e850d29ea4a548a7951f037e4a1c818843b083508fe2db899f00da01c488b8393009646740f1817301ea01bc8fb959f01c200941d396a107fa47243d6803d042e4fcc3fe876d0dde1bcc3a0873f04220dc4a659235106a090c4eb829b047d3d6e07180d11eb559f697782fea45f00e491754a98046005c0a45291853252a4417526380e24a42025c99f0096491e0358f888a5b009c00b84f70795012e07180d1091623c44cf8f912cfa14b402543df858a085c14c817b014e0f7c37d874904b93e161b78f608a5b01ac6fe404bad261094296852701c20344038806d00d601840128f7b1dc63c2c78c8f7103c6012c35491cf0c0211347c282ff050a3aec2308f4f24c603c4923817aad27005c01296792a124b92b3ec8f1133e3e4422390a725c957ee337868ca4c701bc03582c505863c6a927d05d13ad491e14882991e21429e01380170cbe0f3a7adc4470915267e478839300d6429c4cf85291eb548be148817a9eb742fc7ad49c381c2034417f499fa14e01ac9178392931326244cf83b3138548be85f8f56a18757ec2c750a791e20e4c86190a6a39f038c06884390915430e1fb83a700e2473c29490c2a39f01c40118017216a5aba853c8f10726567c0138017214e14a4292852b239e062492283cf230e197c35451cfacfa0e4a4d5c9ab2621461e0138017079e17f41e550a7a14e59f40c49186a18742fc92750a780e2008c00b90a7249e42d60c48146a14f422c1fc90a70a5e14c485a50c1a4c6537491750b5a16a491c85fc1892cf942e624585fd0bb142d60138017079e0f2c857c65f28b5429e07a806d0046005c93c925722424a940c481e32cc6050c8e781bb276e4fca845c023002e05b40a348f1ab3e23c283ec62f06413da6194926487270e4c0388f69215541a6013801707953da60388393215e596429490ac8727038c068839307f23da486090bb2906430a7b4d59f11e20e4c1fb8e191ed241a485190b70a4a14acb4986a8a0d301b4035852920a241ec0c7905382e621ca7b4ce1900da42fc85c9053214e14c483e8f6901ea5af42128447086a5aac85a906908c20e3cb4e84cb08161edcb3186f127e6422ab5ec0e301a2122ab55c0f5084a11247db8ed3837e5aaa1c9c06b1da65b0c1c988f5098e3b421c9c06b2d7a3b421c8c58b05a61e949d183e900220e4c1c893b306560c9cb62c6770dc620dab61c06b1da601b40c796a32d7b14a4767559f81c60344035851b2b3e5af4b60c48f1d9d5af628d96bcad7f0fd47b756bdad7a23d4acf80e301a201ac24784c71f115af6acf80e301a201acb5e848f1ead5af60c4959f00d6038c068848f1f1116362a585788b13008c00b84fb0291053e2ec85d70a9615f208ac0e101a217642ff82fe82270b1403087050e16594c36c936d0b1a1624089811504b61b8c0a788370cee226ab5bc08d2609567eacf85b72d6e124433e56bb8f6a1d1a121c217058a00f407a8173106a01dc19386ed0dde0c849c287410486097429f8562ad730b443a656b791ea240ab58c06d223e05cc8d156a18aea5452acfd59f2d62038c06880712d6e5a84247928aad4323d4b5056b787f2567cb5888f501c60344b50848f25415ad624790ba8b671db419245af8b66191c2d7559f81c60344038959f091e42aaacfc8f52b3d386601380170cbe0f3c70c56b3a1fe05cc8c256b181c60344b51848f24a95abe92596ad87ee4912acfc9032b3e239ab31c5752cc55aae01c80a52953517c37d5131838652a27e7cfcf226207047f14fcf838606f47e756a980e201b4869817120e95a9e1a58318a72b0ca41689394ad4b180405b845cad4723d425f56a18312131ab4fc38f0815579e0f495e6ad3b037c01192d703694f6e24b84a90f8e4cdc9d884d3037a4f6c105835d06855a6e41c876d063d5a66194938e9d833ba47618ea3037e3b02774d6991d4e07047745699838606f47525697847617e42b454a9814a52a409d569580260014a8853218cde4c829a7c495269d433e0f187f682a701b403590ce829f054c0a7937ead27009c00b8571079d5a462ff930cad1f17fc354568d826612bab2dd3f30dda09643fb549d86125272a7fc38b29fd4a7ea3c831e91eb4a7c47a965aab235644b45cfbd063d4fee30d8829a7f620a2b2dc66f0d921a3407180d100e201bc036806b004e005c2478f89223e47ec94588d311ba0ca41fb926924ee1af4951858b2cb60f3ab44d0df1e3205cc8ae529f91ea4a7a7c8c06b1f215a1e193949ca53f038c068848f253d433e82490cf1d9201b4035968582de3b6a867c06d209241be0358efea09341bc0b98175209141be8378171219d5a0e130871d02c15a06770967f82de3b3ab3ec023002e051a7b4c17102e641f2772c06d00d63b941948f68acf71b441c15679802e00942fe860104a159de27a81ad03ad59d63b68320acbb5974993567382e605d48275671a65e1fc244bc8f9079d225644b88f91129229607080d10605)))) (q (q (ReplayFast.packedGroup 6 0x1b476f804b1e0a05bc0898393032a12f4038806b1efe1724481419580d601c47bf8f55032a226c34285c10b8e22520cac07100d617247bf411380d601c403a8f0502263dea0bdc04101e244c2089c5b7009601ac0388f5507fe1ec441f867d00d601c42948f7d0d1614c406880e3091613dc0368edf03c601bc7928df512d20ca47b094dd1e9203e475f86a91d6a01040bd407581c60344247806b00e23de2025c0e301a2012c247811300d63d5c03a8113032a26926f3c06b1e112696038806b1ef2141eb5f8f8c832b379c0ca81892892012e08981950096141c03590bf1d851c0627f89b88a0f012c089906e8097386c28d811300ea0654025807100d6079c4d28df11eaa3d4c2338f570a5e141c3808ebf1d611c0638080e301a201ac0308023011603c4022870d05a20b2c2458f511e6a109405281bb037e5774776450780d601c47aa806d1db612cc2338506934b044c0ca807100d6269485f8ecc9d7f14c44ec86a882f7038c07080d100e201ac0308025091610943008439050a3ddc79c8463059605ec14882ff1e91276607180d1089a122a4d2c04b09fe065403a81131da62764036806b2b3e3b2c75f83f509663b544d289b89d8b01ac0308ec50e1a57840788eae9d8b0b147624edd88ce079c28d85069da7008c00b852f09f24fdc6f34e1980da01ac77049d9822606544ec87249bcf01ac76749d980d6008c00b90b51bcd26e634f86a71c3214da4d2c06b0046005c32e868b097a1b3c76a8f751372050c1db83b109f22764a2d89a49d8b0b2c79948f180da01ac6f48edd07ea3b84773852f0a621a2c4784e1b82260654037806b1e3e42fc762439180d601bc6f688f082270654038806f02260e448ef90bf212123c670c86a887230e4401f8113032a012c03888f11da6413c28d905303ce386c84e94a900da01c487d80f5037639d270dc5310a5e01c485f8e1b0d51414e0389075217e4602827d6591da7044c0ca8071249642fc8554e77865220d273ac173276e01da478c39107f6044c0ca8e7511e201c485590b10d16386273ac391007e044c03a804b01c60384068807100da018401296af21f6473c0f7848b249246042128601089a118c07a828520324834165817b05220bfc91048f187220fec089819500e201b40c488f12236414c8cf48f1832a0624025868b11e2386607180d1217123c6353869f09fe14dc26348698532029a1c8c07100ea044c921819521420624036910920a6463a1c0c54b0aed044e08983f700ea01b41c0904b02e641ca1c0d08b02250a6e16293048227044c1fc83f7009601d40ca80e301a201c414d83812d5e123c03791dd1cee39d425981ef08ce0184445917f097a03d443488f113be0e4433e95c70c410e06025819500ea0fdc1fc8113053601bc76981891c32423c85483810d1613dc1ef88f1212d3b4e025819500ea0fdc089829b1c3b12cc4454381acb2428a14dc0e301a201b4011801721f23894886904b0312123c28d84f70a62434407a81e7028206ec106873d0de21aa49f9967921b5044e03a83f701c60344036811309164432089c381009501d6013801707960a6c0ca8023002e42d40ca804b26a601d41c0811287bf0454843411389ee429c036927f209d01d69a9804b00da01d42599659209d01d6025935308ce0a6c853819500de01b4ad683f92cca1a2cb2c904f2126387c70e81ef07be3ecc227844108a242cc1c790872132024416280f707f2018400187a502da01d49d1811307d2003c12b93b287bf429cb2c868b084a0f7c84c81151da6421ea6a88a49da701b4827842501be008c27d84f3036a41e4769906487bf03bc01c806f2126018400b8025058a0f7c0bd9087051a15d4126566581c60344b5a55ad80d6038c06896c0a6a701c49a995ad2155596e1be88a4ab5b0a6cacfd0bf03294e5613892aca6a70654b2c852f214e49fe7ad927c9da705cc07a8ed28b131dd4192429b8b123d6c14d90a7032a596493ec5310d511626035804b00de01b4030858908ce3d5c87e91e307f207bc25992592cc646fcb329183007a03d403b86ed0f421c5c0af883d00120044b2d83e8a4e71c84283c78d0a0d1626038924a8537009c00b83cb09f611140118149213d06560ca80270046005c14d84f709f20f2c0a4927285370a6c0ca80e301a21224222858924e701c40358ed1215a0fdc8524589832a0a6c07180d10b121222934c2070a450a6e0258071251601b41c0911e832b012c035819524d23e2414d806f00da47ec88f92392d6223c2934c04b2cb213fc92652638cee4d4c190524d8d9614d2478c46700c207bc2598869000703dc16287f727261bb40018076870312cc4764195809601ac1c08f5900e24934036806b21fe12cc0ca96b311150e0602588f107022292814d26f07f64a4a4cfc3f707f249fa478c4ff0a6a2294b2c837d11e2491c233806f00da01848d191fb223e49a407a8173096621a49ca48f1acb20a6a1c9c07100d63dea11fc3f92541012e478899f00961b2c11f83f724c60e4c29d83f724c61b2c81480e301c20344b3e848aa4c714b493e852724ed0e4e478899f00960e4c11f522f843e4da281ac2cb2b590e4e1fb90290d960e4c29d5029a14e3a1a1c9c3f701c60384068806f00da018401286a91eb6443c8f79035239e03dc1629193091649cc0f184250c02) (q (ReplayFast.packedGroup 6 0x1da469c0f507f200ec085806f00c226e446991ff019247424dcc0f500de3ffc7f993f30dda1c5c9c28e3b107a53b481c83e12042593c35e903c91db0f7c8db48478386022c0f180f50076042c03086ed0dde1bcc4dc87170e221cfc16282d1108e04e4b43820a8193022c06443db87ee23341fc803b021601bc030919122ce46941ed8fe5011603bcb31915b0193085c06493f307b256d21edc3db2cc6456a1edc06f22ce00ec030821720d211442209087234245dc048838f2b6a5142064c217011603bc9f986ed0e2e4e14af5815d07b6032412e48e7809601d412a888502b20fe41fb803b02da042c0378061004e005c473919122ce4694765966307963f948ad843d011603bc9f982172c3a4682473c075110a012c08588e71c765a8a473c0f500764c24379807691a71a2c25f415987ee038c06f80270046056427884f70a5a13e429281b50836464493c914724e212cc26793ee82b312f428d83f707f205b47698159114a00ec068806f004e005c8bb923b2456476407a81e3079e598c2ab91b727e6085c73a86ef0376070c3a09011281609020acc16d02b123368538e8482b30dc401d88d311ce23b44668159026a4f7c71e91a507be45da769c0f707f20fdc01d816d021601dc37687171c763b4c93d8e99254a14ae8c3852a9da703dc0b6803b00ee1bb41fb806f00c23b4cb31885b11da47b48c883dd058a433a769c0f7007601dc37693850e2e042c0378f49214e3b4a7a4c3f723da46448e082c51e913b4e8c38ed30a5714ac3544f49907a085c1f0825c9e6b129c3294ed38d9614da442c04b02562214769804b02e221ca776c1c3037a3f52769c04b00ea04ac036806b1da6063c77683dd11153bb6769806b009604ac036818f10b23c2c0378f2b04aa01d477683291ece491c0f1806f00d63cac08580e301a20184a6e8f4f058a03e406693930e7e12cc7c8848f01c2037c068806b0a3608340dd81bd29ea3bd2776c85903c601ac0378f2b021603840688061108e1c64776938f01e203e47c48ebb1e9e3b347b8838b0092240c79f82a705fd3bb6037806b1e560b141688f4f2cb63d9a76dc37b0a461fd43cb4ed380d6012c0b78f0a84ab012c095815300d6012c036812b031a21ca0adc0410116042c0f183ff01e21bec37b871b0db61fdc12a815a9d9b038c06894529d97009c00b844f07953b0e7ad90a701c6038406894cb0916123c222906a9d0710d42454e3b83de38e6259815c9c6f009c00b84350795389e14c80a29c370bcc1bd486da4da0fec947474d87f63a0a03ac075009601c43a6918110da45d470d89c30566389c0688017017601c471c80e3210e13e4244919a9c4f270c15980711c72421c225919a9c3701c403690d3021601bc8b2812b2d5200ec0308027002e3f8c04580ef1c4e38dc37d80a3014a0a342128e1b22b24fcc10b86ef0db20ea41e5918e9c6f01c47f180ef02565aa401d945e9c4f01c47f180ef00da434c037916502565aa401d81bb1f9e389c8c581ed2d71389e01180df03660cf407080d100e20df4aee916d27e201bc0389165043e0b2c077944327b121b6025807100da1d34869810b00de459409580752d52037c0119451058a1bb49de871729da462c43681bb1c4e3f8c7e795dd036645b419e95b29c4f012c03a874d00e2460443681bb00da434c085812b2d5201bc8b294510dda1c5ca7686f50ed21bbc3a09385058a03dc01d80d1002e02e405d828d05ea0ddc3cc8e27233e0fec8cd8449231d389e037807122ca5aa471b8e3b00d601b47139159055621cc8b6818f29224e9a713c28d042e09042f8869a90db01c403690d3021604acb54806f22ca514437686ef0e221be407b803b00c204ec8cd886d231e0ec41d580a512063f8c8b693e122b257ac048886508764662436c071004e005c1e58425089202947f1474d90da1d347138075009605d4038806f00da47d488a923328a20b14945885b13713afe0f193de9c4f1d344368075009601c4037806d249647d488a810b114a0dc41be8f6927a92ab624a86650cee55bc41c49d98d160f7a4dcc1e3021605d407a80610dda1bcc38b87f70e7e20f4106851b0a0a5a8a3a6c86d00ea012c0ba80f501be0344038806f00da008c00b81bb038606f48fa9115205e45340f180b903660a3419e874d155a0a9c8e3921527e6085c165940c8e9b008c06f81b3067a01b4038911500de47d491989b928a21d343769265277a5774ad89214937301c401182c505a20b2c91495dd240921ee376807690db26e40f1806d00e2079c88c8e2700ea012c0ba806b0256596497285290a4e21ec0c789d903ba21b24dcc0e301a226e42474eb1a7ba51424dcc075009605d407a803b1372517c39e4e2f8a5e3afa70dc01728fd0bee07080d129aa0bea4dcc51b00ea012c0ba80f5041a21ee06f81bb004601c4025807510f63f3c0da84f10386406470d8f5b204a0fec81890330a521a2c4dc4e1b80e238343548531206121ee0de81bb01be03440118017017613dc70d81b501a2005c05d843b09ee01c443d86431d1a14a4273487b81a2005c05d84f7025601b40358ebf031e21ea70dc0711c5e3afc8a74df1837a3bba1ffc1c307fd240e047821f0db1225602083ff81e202921c9c041038204ea0cac7130e5101d6035807100ea3de2089c1c3295d01d603a806b00e2) (ReplayFast.packedGroup 6 0x3c410b8f331d5e4f84789486183c60fd4085806f00d6018407c88611e5e3c843458373058e2294a34821090c303e40f1810b01c6034403082c5271e217425994831dc9217e037806b00c23c1c7938f4b1ec6078c07c82c506e62294108851b2cb10e4603a888501920dfc387821b02da012c08580e100de01ac030802507223c1c7938f6d1e96078c1c5804901f20b1426687270df21b6448182171e763c5c42f932505063bc419e81bd2b7d217e14682ab2a163ada42ec1e301f24e4a380c2490af90e4603a888501920dfc387821b02da012c42e96590e1e05b4035852f0a5214c425e839103c607bc786439190be1aa41c7846101c201ac01296bd084a4adc142886107ea0e4478787011e190e46037806b10c60e447974863871e1184035806102b63b1475e84b31db92186037806b00c23c8c781815b1d65217e03586a30cbe37cc22d898890bb1184085806f00d659642948e2f1bfe37ac6f68def108f07bc25980f9058a4e4a387c70f0122038c068806b108e10ec6fb8e2f091d211e07180d100d612244328e2f10ce0ec46f9470f811a024404580e301a201ac6f28ea51d6e59548e7927d091d133638c88470e090dfe03a80c900d6086c7a6888504aa012c3878eb911a613341628de701f2078c0b6810b01be01ac011837f29da0ca438f871b0f161cf41af820b067a06ec0de81b31de50dfe0358f6f00920e2c4d2868b1bce078c26696bf02da042c0308f6510c60dfc2ec85d70a96239c10588a500d63d946fd808d10d658fc42f885d271a2182473c06b1bf2037c0688023002e06ec0de80b90176569c779949309e606d2431c1e3021601ac0308863114a082c47688e71e7a240c38248d380d6032410d80751e9a379c1b989c308d2119c7c788d31ec9270e03580c9043601d47a6888504aa012c6f38373099a0b1407c89a50d16078c0b6810b00d601847b78f650716012442d88a50e0a240c79e946b11db01ac01181bb037a5774779470f80ea0324266806b04363d341628de701f2078c0b6804b0216018404580410386229410583731ede3d941c588e70fee056c38783b10275239e035846908ce3e3c469c6bd1f15229639e87390e361fdc423c3dd02b9086e064888504aa05b403a804b00d6086c6f389a503c61a2c08a89c3114a053c1468371055e3ae402081c3107b03c4a5644cd80de01ac794421b80d6056410d83db81c60344245848f138614bc29892ee843738041fa8df282b3038c07080d10d16532c08a848f0bb214bc32f906a8193221412a816d00ea012c07180d1002e0fdc0ac821b01923b3471a84cd22e651cc1ed9086899b01bc76691630216038c06884cc8193086c0ac807507f20fdc025803b02da01bc064916b22c63f5cb31906901de45442128ec32522457a064c21b02b201d41fc83f7110a095407180e101a2032441e8e35232e1a2ca658115091e14bca6a483da14e3d6c8348445210d032610d8159110a01d4025883d019203bc07b8fda819341a4212816d0216038c06880c928a21bb438b8e3b108e520c7f44847a8a21bbc37c803b108e029a064c3f90076042c0308fdb22f60324b319154908f0a3408594510dda1c5ca7686ef0df20fe401d80610046009406480a5052206ec0e088472cc644e48c6932522dd211e8ab91532bba449241ec21b02b201d41fb804b110a05b408580e301a245cc266d4510dda1c5c71d94832329086e0ac888501c6034410d83db8a5e123a10dc15900ea0fe41fb804b02da221412a80e301a2018410d89b9091e078c07a803b02da042c0708027002e146c294853105f608741e5842502260f6c71d94ed2046537480a43db81ea0384068871b26121cf4379821127e60dc418190172cc63fba10ec1e30216087438d873d041a08440e183712996403a17dc51b03c603d407080d1002e3b3410e871b26121cf4379820d04224fcc0dd837101720c0c73394932369087671d94ed2181086e0f180f502b201d41fc83f7009600ec0b68885021601bcb2c85290a6212f410d821d1c763b348f8421d8a3603d4068806f002e1c6c39e820d037602ec05c844d089247cc72c9493029d086e44285290a36078c025810b00ea01bc10d8ffb23e2070c9be8e3a84372214294851b03c6012c085807500de018401380170796109421a82fb07b6598c0898e0b1c123ff48008fed08c20e3c2598e3b13be1c64390867d0f6a1b643d588390816087410d884b099a198c41643db8216400c90083ff2a1a38ea17dc08b01223ff20acc075009600ec442825502da056447383db01ea211c17d807707ee01bc8f6810b01c6037c37687170f3638ec41e906923fa0f641ee8425088214648fc84cb08150bee07a83f7119a01844dc82fb11a61a2c4768e3d07be48aa476d3f311d938f603089b907ee233401d810b0dda1c5c41e906907b211442209087246e46dc04895ea91a703d41fc83f70076042c030927b23a201dc10b86ed0dde41a438b8441107a4a6c1ec80910db10bee03089b907ee23341fc80d111a649eca08923b055e0bea4dcc1e301ea042ca2882c50dda1bc438b9385107a0f841ee952091a7078c07a83f7119a042c030868b2cc60f7c9159451058a1bb4378885b0f4a1c5c1ee883c908f0fdc1fc88d3108e409cb31903a908f0fe41fb806f108e47fcb3191ec908f08d407a803b108e))) (q (ReplayFast.packedGroup 6 0x25e24c4c693258925264a488c90c02238a4a4c5e7011e022c11d82a112071d6c997875f0cb60c7c31a869a91f30d944b748f58d2655b2478c3650d8123b616c826a91cf00bc00d824e91a7088413448cd8be2158a452c1732d71226e31195c70cf9225e07b8006832f05a4a5a8196912b0a3ca26488b88f20b8c3094007ad2a001a442c21f2c7121ce36586c290d7016c0a44867877626b2432c5e90be617c46c948638bea306a430ceed2bfe44da296c5c70a59216e2df8b72847f08fc7c4485982020c0a11fc23f25151c865b8852d8b922ee2283c3bb076e2d9a093c1272c8913360c093cc898f085c168825a889703eca7d424d844609321efc653284e0bee2a9803485371664b24425584524c8a10ec59b04d5056e366838282b31d043a3411380b202e206fc101010d0326043808501ae007c98540758bee158a030c309259d012e2c5964c802f01b400b80c900960184035812b031e435c0ba887280c301b40358ee2802f0324089801701c60344247806d21a9005e089806d0192095403a804b00de087401d83f707f205d417d8017084a112c030965921ca448c7e0868b07be0ffc75890f280c3109417d806d00de018435386a109e65a7406f8445086e438c8898fbf2192442c0ac808b08c20a6c87840df884a01bc03680df21ca448c7e090cb087a598c04583ff021a44740ad90dc8897005c2638ecb0896037a263c0e301a2123c1fb82fb02ea03d4036806f00c2037c87284510882421c354911d21e6024423082c528a21bb43fb81e503ce441435a9120802f038c0688027002e12241e580de861b13ec0ee421d80d6032403681132cb23b8208ac1c31c4d044e06480750096045410e83f705f600ec29785290a62146c03680e301a21aa47178f5b21a244447df80f502ea079ca12811285f701b48538e24843b0454036806b0192095403a8de90db23d6c47841158192386403a80c901be14b4853806d04aa012c09580e100de009c00b802500760fe489190e50d164354b3980f5079e598c2ab90dd042e4fcc377874104820a341ef90f3051e0a1487540df80da38641fb910c819301d418684cd07ee08748c882fb110a095403a84cd07ee0fe4186821d24f61a2c466806f23da012c0b880c900c226e4390922b24f2045429280de85f7221403a84cd009605c406484c6843b032402584cd02e201d444284c70192012c266817110b201d41fc83f7061a2214085825501c201bc030851b0a6214a4297850701ea1c848f889b905f60872390c04b099a05c403a80c91c39141e0378061232a458c8cb81ef08ce12cc0ac800322e5133618680c9110a012c12a8075099a05bc262806b0d16216c1fa8f02899b03244428075099a131e39084c6899b0c34064888504aa01d403584cd11361a2c283888b0a5212cc7b983f51f2d133606488850cea1312186c88504aa0c34266452b892e12a2266c0c9110a095403a804b0a5613340b88027002e0f3c43088f90d0a1312430c06f00d6216c43085871df121864e381331291216e0358f0e908f1f243f785228e43387447a452b809605bc266c0c9110a095403a8027002e133434288972cd5133606484c511090f6e41c84972add0dfe0208112861b1a2c06484c48437085cb2940dfa9aa0cea064c8850096095403a80c904360dfc06f415b8dee0e3caf540df82da01bc0358061004e005c06f830d1e523c240ad842507950c3606f90a7074e05b4834842507b60c3221fd5bd0a450c36020808b021601bc0358061087e3be478e8f2703c6070c07883ff08c20e3c89886fb0dee1bf4389871b0db6511c3cd87f70e7e04e471d830d08160b0c9ed443f813601ac030815b1dfa3c1caf082c508c20e3c21f81ef1e1a14a4b51443f80c2056c020809b0116042c0358023271e133419486f912063c040528efb03765774774415b8082022c08581e301e2056c1ff40df82da042c07180df00de01ac030843f1d9a41a475b8ea71d5610940488461071e078c2958eaf01f20b1442e84cd09661ed475e840b0e1f14a4a70452ba14e0f6a21fd0a702da042c037806b1f063ca47848eb908c20e3c0f18ecb087e3d34295815d0e421eac1f4858713b23e32295c06b09663e2cb518ecb214e14aa21fcecb00d63e0c230809100de3ca4853816d02160b1442e84b32d461b2c8c386a886ff086c01380170796086c8538255087a10fc843837e82b71bec37c871b099a057406583d902b50dfe42d821b1c6e03240358f09043611042128e37019201ac1bf8eb88723138c0da437f83c603240b6804b021601d4037806b00c2070c07888950df2133479482c51e99086e0648885009601d410d837f072259640b6870f10c2042c28d852910c60e2c02496bd03c601ac212843b108e031c23381131d79211e037806b00c2211c78e815b1d5d211e0f1810b00de01ac07c81131d56211c75e486383c601bc0358f231e8e3dcc16280f90966119c9c9486180d637ac8e780e301a2217e24786d98a5e49f21c8c075110a03241bf870f043609540b6804b021601bc03580610722217c230838f0db23c8c7818f471ebe0b140f180f92d311b66085806f00d6018402488611df23bf478082c503da53b4194938f0e32578436c8903042e3bec9f08ef690c30124085806f00d601840f188611e8a3c74a76832905a21c649c786d91206) (q (ReplayFast.packedGroup 6 0x12746d0527da55632126e4c6630cca3722938cddf1b964aac6eb491d876e200e4ee891d100549b624b9265892a36fa924c23b15e9491e0e882bca4874c044ee5237826612aa7a5c54f1e95455e04c84031072210c3ed87992a460dd40cc9156a3fb1dd48fe5229877645ca90fc3b70951485602f83cea41b17bc4275205892e45ca900c309105a55528ffc3bb2ae147f6317831ea3f304cc4e551f383320d528f8c5b723b308ec8694deb8c7e19042d54de789663eda4e3c6a7138e37ac23c8de6a39f09b481451b786ca244a8dad62f095d468600e93ae835f06bc1b684e90c921b0a472c49511c919ae184866b0dc546662f585ef179d46562bf8579078e55728c6cebd19e1462e104843ea30f13cc0d684e90c9a194498b857d088207628bdc65919ee342424a85ef2aad45de24a917591ca275a8b9c6592c0d45ae32c916b109d45be04d82a2941704cc505516d8476432e86592b2a2b306b48ac516b8f9e595a8b3d62f2cad459633786be8acf5a2c2b351638c0a177a8afc23b1d7b0c2418f4431877617b432c884f10623af43e187ff08620a5443349c389ea270a8adc3a32c7516262c4869a981717ac6054bc58bde17b45e2515989d2190c354515786b24cca8aad5750d35454e23c80eaa2a345442fc85f71819454661b85fb1b25302e2f785ed1815453632484e8a28f1cdc0e55139826a272a89bc057017544c6103943aa24b3ef41914fed85d60ae24e5c9cb1fd944861dd8135109e43cc19087cf0c7612b288ec0ff0175292652485e4a23312fc8f24847908e12ba888c35906e942e609a89cb2171442e25281b109d144263259314a20b11b420e50f38ee61dd43e7869b0c6612b2878c65b2a6143aeab984aea1cb0e7423a841c9227244c36150e38332135286ec497092a36ea86dc3350319434e34985410bd6433e9808564a1970c24b4d50c98d2615042f59372a18304d4aac50bfa67a4d4285cc5b30cf5429e211846d08b9428632a8657195d425e3648ed2a127005c4cc4995802e2652848c14f0afd423e3329530a1170b5c1454ffb81ca039c7fd507d8fb6558a837c1992a753f062f88fc0a0d300c400f8146a0a7406433e504f805e4d0a81ec495102d40e60998320a047009c81150338cba1b3c35450298bd6549a812c12b2b31408e0718422a0430e94211501989f620e43e4954ea02b1b2c92f50118d9a1afa807c6730a9616d2116c22d2949400e34b865b2c2540063e7880293bf11e41718ffa8c4b277c31286270bca299426b49df90923bec99b89de9fff19cc2da42318462088c2bc4ffb851600cc2114ff38b7e487a7f7c1f3023e06d27f6c67b10721db43e48eca9fd308d41d3857c9fc74aac99c93509fb719cc9c485b49faf5a6c33e488b86ca222a7eac5c50c393f062e28eb69f7f20e433e4f97902a20c441c932f20fa19da7c8c5cd0a963dba1c0c5cd07013e3eab984ac9f0720447bfc8210c353dce3458efe9edf19c42d54f6da65e0c926cfd2ab1b3d16ce2d988389ed3125ca91933909513d964eb959b06f529a61bd8a690ced3cee24a8f3a9ec7007c1274f5f8c7e1aa2797c4951e5d222e366888a9eb71974ac54f5387c2163a7a5c2230af93d2609a93509e8f0edc98f4f45826a081c42393509e7b038401a4f3b826a3cbe33295669e2f0f1c123857c9e1b4cbc1904f078caa19646484f01a65e275a77dc6932ad524ae00b892a9df318a440a4ef7907219da779c1351de312bc776d62d06493ba632b8ebc93d7171c4f54ee584520b7c145488b8d8a1b0c339888a9dbb0354069828b005e06ca769c66f0d853b3608c81489d8717a47614ebd8d2617ac75e4ecb895618ec1904ec58d2e54fa761c5f115cd3af62a0956a9d7317c46f14eb7a79619f262ac6970d263152759c5f10bd232b2758c207087d3a9e1db892a9d4b16e4ac84e7589f25822733c0f129e139660c181668ec703cc3b1411581f204521bfc0f106fd38f635196249c6f022cb234e3580ce578a3d3c1ef0f4d168e23e85a29c5f193c1a948678bd6219a1c9c10d072521a602188689c4f0fe4b5f499f933e40a244cc4f7113138960f5964093d717ac4f54e1d820a575270cc4952c65382e020950a84ef0b3413b485188c22142426c2cf1099212e034884a93b313d44ec439183ee0e421ffc04107fd382627d96a4935b17ac4d648d78bd2235a6ffc0f72bc137ee07f9472905f03bc417412783ee049a6fbc6c92bf537b602696288a7307dc29c4de98d924cea4d2c9a51bd202f26f5c41f083a00cc1d19561051137a600e801f050a03a420e4de78d4e1a7c35f86c50c920d342744de58b16001a4efc63709ad27660d684ea938f1a9c4e1c1ad137313a43288356935f0234047953a934b035406b8285006610724c4c47f05c603aa4c1c47b291525fe998832091f323e446749498cb61a5c41949138c960d4247cc8f911fd1ba637492b891f3179c48988f8923f17342d685ab05ca11eca45935f0af5244e349865b0122022c41987c1085d23e632d869f0bce0244045808f123e17fc2fe89b312261a4caa385e311ae179430288fb0c7219cc36088f9258a0a7a47cc35905e625fc7ef88f8923f252432d869f0bce022c04789af0c02247c4fc869313120a7c17989832a8e1a4c0468091011e178c46b85e50c0a23ec31c88490ce64ec4360834706ca) (ReplayFast.packedGroup 6 0x123c22954f19e9603841409468a9db193432884a70afa06a498b47018066007c2a68700a96b077404d88ea908f19bc1b28f6d1bd211fc28c80d9108d41f69b3850120f952be20f94ad88ee11e48b254a98a86181c2f054918d2a1a4c6514c458cce199462254838b922c42a3fc6551d6d32062fd8c80a8e70d4c1aa809728a551ae04a809706a951a6a29803528bf06a49a94ac5958a3742a29c315062e00d2a28c0950126076a902c35506a6025c3259204a683196c9a05109a2123db2a24c65b064251249978629106151361b28382a893196c1908fcb265e50ec418544385e630eaa1dc6950d26375aa15cd0719fa3394688850125a94dc634a86931a914ca62038d9ea6031a543498d04a4f3210caa050a7a14e116a938c2d70509211e0fb8846a4371b24ae24cc397c6572c66152058d9a0d949998355236f0b8c36051578cca199c67b4f3d835a1e4c20b86ad0d6a57d479e9332a28f03a428c505386a24cac3294fdb82764dc41064f6d8d9a0d943614f6590924cdc95e4ef9872e107270fc65f062a153c3294ac58cb636445628c349b93140428e4d9f8a0241f49554d738d264fba606c5e90bea30ba571c5e91df12b8657085ed0bde303a570cc3b0bf6366a56bc5e918192b262fa8be6958b20cc20387c121d1272e2d885ad118311f4985484781ca07f499947938cbe1d6e2fe92d68eab089c124429f8eb61e4c1ba835906a20774136809b053d1b967b6875a888358bc9a8443da65203aa210c23b260258121bdc12b03ad0de632d84030eaa0e9c1cb842111161b941bd8c0d083a3f6c07480d708da11e4180916506f22a6c5678ac505e639bc9d54379a2720de46aa437b91160e5c1d3865f0bfa10f421a83c706f611042fa8a9b17ee208e09a8207108d1106445865b0132272c88581490882197c4608a9b15922b1401a82f3062a153c7b28aed0cde459432986050926187c25487cb1045272e211847922ca1ef46eb913915c10dee60d886315ae358469d82f306f636dc36486a886f717241bd46e5874e196c6d78c3315c617d409a90f31b3d110609a8e1f21d510863aa83970132222c22090e50842107427a81ad1386271c0748479266609544d28285046245941ac900f03b616dc09586e513962efa372cc1b1a7636dc1798dc90dc9110644583a70cbe100c2fe843d08824b5c8c386c91ae6451c2fa8c03185e30ec2e4849720a5451e8a387bd1bad451e4e5812b03b606647b48c2f1a9235a4888c2f31ecb172444d4d7390c636a46db8cf10f8b1a543dfc66721e11ef634a92048eab100c3aa888b24e235cc6068fdb151a04d489c837924361efc3e593511a850de609a840306f23d146124379840e0bcc7b287c50d923b4c1ac8ce306f244443de87908f8b366c8ab80a1228e1f127edcc0d183635f456b8d3b2222081c179942b0f8935ce44585fd236e35cc43185f51fb630ea6b9cd7324f22bb461d8d55026a081c1798f651a2149e693c81351e1949e62fe8a9b158a0bcc93c86290c6a19ec41c883f10861db43738799063e0dd411a83590afa15fc32385b70d8e4c8e302861ca4f317f4a214d738bfa306c56b8d3b1b6e0bcc6b9837aa4e3222c6d78c3315c6353409a82f324e2272c6ef86c91da645941ac836b08f25284684949d0c2608d42e6857aa4e317f48db89cb1bbd486e5fb91111a61455e61d8d9b222302842174fdba2722a6a6cfc9d71a111d563aa84f5035a13a43268651262e15f42fe89c68eab222c32d840326261d5420f8421181a03a406b846d08f200cc1d283011fb645943ac8849266e49c432d8dc92a611d6634a8c2f1a920bcc7374755911617f48db875910c617d46178c3b17ee272c09b875508460e942bb857d0b6e08d47eb830917cd1d562fa855701d211b423c8f4b17ce4acc41c91570eda0bbc30a8ebd0eaa486a3acc5fd236e4444445865b08061d6493c8dd68eb317f46cf943b185e352417994430c5218cc31a867b1072210c80c87590eda1e6404d831f06ea0a7c11a835904da4c8c2be54438cb620c441d8d730cf950ee27d865b08061a5424b883110921f2c99b84ab2a465096095819903ad367e32d84031b521a5442493371b3d4a962db857aa223222c32d8099080636bc6e78c331a9a1a542fa82f31092205499b87912a460664952841f01d2444499952a59116196c418932f1a9a13ec96c835903ae4a941a94ef98bea30ea534d30503ad0f7e33983de86f7081c32d837b14d23be43c84d738b6e17242df85770a9635caa08c76d0fa950363ee87d7264d30362f985f51819502e75e8d10a36f0e048db53f78fae1f728b2c6c922c946de364866f1da61afc1b595249117222c36691b6a7e317d42f88c36a7df199487853df9a9230bc6e98d0505e608eca4e4f0d9e1a18a431a8fcaa7b3015405c528d8bee213a93cc69527b13e2e93c928d07ee3e2a2d9c5b30cf94f6e11d9154a7b3212499b9270838b08140e253b7893a13429d3c23b16014e36618915f1a0d37862a18de0a6e708ec584535386ae0d4c17082849e1b1954786533b84762bfa77dc35504da3bea33cc6550cf14ce61ac835494d3081c53453238c9e0d424bfc309025e25fc0e453058256275a786d0f1106218bc78653018c5e3f5a962c0f904354a96095955ea537196c8aa4f4b9e960a12948c49d18211b963728676a4ff))))) (q (q (q (ReplayFast.packedGroup 6 0x35e45aa840711ae2d826bcc6931092201c40a88211af2101c46b92af160935e69578af88eb30bf43ac8d398cb62d8c56b881510424abc5834cff876245ca677c70126a64c5c00e8033079615ea66ec37b0955330e00e802f090132061798e7097b700bc01984a69317054c4c58a5594d206b4423498b82a61b243c9898b19de4c846fb8bb10d26320427a81ad2a862f6c6758be322f604cc52a4c818cb61b243c9898b0d26213c3f0869b0eea33bc6618309063e08d46408b7f17461ef46c783a703321c042bd4c818cb61a4c4248807109e1f8434d8775182a35e469c8da305e6101c96c88d706b236b484b854b09fe438c6404cc38d2633ac66e8cff1986125c1ac92d509fe425a6bac13322cd35ae32884a526a600742404cef8d921e4c4c5865b0b6e2ec44ac86932af5336e3f5881e99030c2475e832105e308d40958c810af10bb617882ed0199256658082f316b90de6099934082a7054c0cf8ad706f23c1c4ac8ca9137232ca4acc19f02a60de47838ad712b233bc27f89b919b6312a677c1ad09ea13a42758651138e33ba670cc8f18861a4cae64cdb8cce12424acc15306f2329c3498f0715ae2562534c36524090de60a9819f19b62b84534865b06f226e634989a5902a1fbc0d684f50a3a13fc0ec89b9134a13aa1bcc153033e06b466d8ae114d213d432d8ce106f2228e27f837b11450de61bc84ea99c32b846db8ce119e5228e28e87ef0f92228a534ccdb02a62b8432d819f035a13d46ef869310624cbc5348d0a9a5b11dc20e4cef86ae0d4c1708d2c99c31a4c5edc30917b5336e0cf8153197d335e184837b1f9532fe56b8bdc98830ec498f4bdd835a13d41bd8f0c97b70dec9a04ac58d2620524f7c4ff0a3927b65e28c7b080e213c3f0927c9337181435f499786221c5409c4959a11e32524abc133111124ae18493408db7088c93845c3846a15ea2a4c54b0af50eb627f86c2808f196c34a8831265e3af40238309109e1f8403085490759151e27f86be875b1a5496a8817257a07ac2a3810d1ba1067e0a9819f178a0eb46418c79192232941de8cb2875b067c0a98bc529223c1c2e183ad2b9a311a1d6cbc529223c1c36d83ad2b9a30fa1d6c49707620eb429584070f9e585c62546db978a573462045c3833e054c5e294911e0e4f2c281d2b31885067e0a9819e893713fc26843bd892e101c1d6c3b1095210b43e087cc833f06ec5ee8ac50cb60ef4570943b102a213c34d87ef0f861f3c3ba819f1ad6341c6eb89ed13de30c46c583b122e612bc98f843f0a3a10b424c849b026e079c20285090db61f9a0cfcae10cb61a6c3ba884f0fc21f3c0dd85c3092e196c19e84ab0f7a04b409b83b1075a335c4cd8997180a35d496a92bd0a06067c39486db8db608dc75e45c3892e2b8432d869b0eea205441087ef181e366c67283090f7a55fc1d38d990ce6152c28e84ff1eda34cc75e92af046a4a921dec65b0b860ef456b892b10724acc32d9301199e213c1d887cf095218b487843bd8b861a545ed84970d2a196c19e892b0f7a213c34d87bf10720ef41d883ad0f9e1f843ba895912ae33545ec84ab257a4b540968503033e1ca495882370db5170e2e18ad71b12336c34987be8b871a542e18bdb8bce3cf43338f4a8b871a5432d884f106620543df87f50dce20e45ed8cc90b86338433985c9255e14746778cbe99a3199c70f4ac59812262c5628c0913163342677c4ff1ed92f767f48dcf17ba33bc60e43938cb61a6c3ba9341063e08dc14a8625021a1c541c94cef9b56196c488884f1afe36dc20387c3085e026c67983090d361dd475e9449052a04ac312819903a92f766e789110cb6205441c884f0fea1efc6658bdd0b86147467784ff0ce63db48888cc09fd3373c488865b1b6257346754f3d9e7a17ec2f68be69e97125c32d83090cf620e43b687c9105a0c7c295853d1fd13cf667185ef17b5387eaad852a9ba3067c39586de99a3196c42787cf0f7e337466893a119fd1246248867a9b9f373c2fd85ed1835373e6be85ef180d35b696895d099031a9c0eb4bc5978a32045e94ac59b2235b46ef83b11589363e24b92bc9a5b3d2c1428d25803a00cc1e5492b8f92205434a86330d2624ac2544c098d2a1a4c6e749959a4a0ec4696462fa4f21dd418f86350c5e54c24c5c98b0bda17bc604498b9b1e17ec619492b9b120ec46b448638bd2218a488c6950d2636a21e3c4fb0bfa007c05a83c7214d220618a83508e03193c2a793528903051c0eb43df9ba2125c6d841939bda06320a9c79309f617f40a981ad03261ad41a983550ca2193c18b809709da3cf405a83c72c36076a0c9c5fd230e27620a9c79309f617f432f8701078a0f1c0a992f70d561204a299469032600bc11883df0bad1aae0498099019e0374b0a4481932a24ac00b8693131624444cc86650bde43c20a9c1530f261b3419a4281892a45ca0c9d45328d20d443578e1e82a71c0425f828100d601b40a98193002e2202140c3c5078e13eca28879328a651a470f86730d5a1abc35583ef28e60d440d28281061a02bcabb8449090203aa70fc02f094e387aa76d45306a108ce0128233050203aa811c09500564d4a380c4fb0bfa1c0406890228e031c043c984fb0bfa429ca768093016a192c35794f106a153b627d85fd214e53b404980b51c3e51a2811c0e32046) (q (ReplayFast.packedGroup 6 0x8ecb45895297db2fdc5f68bee997b196c11d8831265e1ffc18f8639061215942e38cbc8f2b0bcc957879506e924765e98bcb1786125c48e8bce9aaf0bccae5881506b220846a3d3231bd12fd634a86931ba52fb65f98bed19b22fd24b0c9611efd31f618a834918f935061718de89a4f31646338c5f18c6316c66cc3b70b8e125c4014cd590661504b1149b989f606b44dc4cd38eda1c8a664d2d126cd330e9b387e1060130b63648de908fe3b4a603c17d03ad2ff621e865117f720ac22181d8887b13ec4e0902326a60d5c1a9802505c20db421e49c18a2a105427549b993720c5c3f949b999864d4a4d2d3f7096d264e23b8518931f548c380ca650bbd12060389470876b12b480089dc808f295402343a9847622e21c9c9b92ba1011e0a98047090236cc240804702a61a4c5b88c0b1916196c3808b810726302c4d28da48727196c349918b109e1f0c4248407185a10b4217808d076a0ea43498c17138233b418483928e03196c3498c0b1a5e213c3f08d47080e4aac6a04567863e16dc7ec4481808e054c60584811ac2263c4c987010c6218d46be83b30ace27960a986c90cba33522b3cc2f0476159a380c6570e01264e364865d02a63bc24c7c6570d2a323c380c831265e306c24cc23b2319120632b804702a6302c34984990902263c1d9870110621ffc4d6823b134a304a380c6930cae2694643448182a6011c24c86930cae302c418932f18da264c0d6848109ea1c048f88bfc9327333c8af8c00890312046af44998d26195c6058499131e0ecc20393aa931f1a4c32b8831265e31ec66c915f180d12663498657181620c49978bfb080e43241dec60522ca13fca00412d880e10b2023c153181619743648cc9008e364c6b783b10f7a33546e940479992349c32c8c0b0cba1b240dd833d0d26011c5b883bd19aa1964418932f109e1f3c3e188150fde279c6808c2b13ca361c1848ebd07620c8411c8237087e14748b990e9263e04b410084630a1212643c68014877b302c4d28c9e808f196424b8047077a2e02023c69318ea355c4c9898f19a6101c18492d510924d0427f8807008e459431591629a4f19646058d511a4e1a4c6a3c9a51a8d3326605865d0d9233247488cd517513bc666a8ca29d233a4477885c71fc53bc61db869322e612545bd4e918d261964418932f0ffe2fec43383bb22e61254637823b17fd335627a8ef098ef335460193db18ed33268a886950cb220c49978e9117f72fec664915f18d545461db87bc9a4f34bc69383bd1aa1438e099892a9ed3101c1dd852b1ed21f340cc880f239e0d5a7f1c6930cb20eec9214f6f8cde486a778c6030d51262e1dd8280890306b427a898b1986559427693530a2a0c5c2404e9187761ef2605cc0b22a136b69a98357005e36b2734c501281a4d9a6d6c033094e57da66ec65721a530b699b880718593276800856898fb37a462ec2e305092f161d89276914704ccb1747f383ae539c0ec47019bee550c99042f182663bc20cfc4071fc5054e17888a31912228c0cf82f102a613d40d687010cbe29a43648c4318b632143c986a90cda317427f8bc705e6323c34985ef134a147431387f10fe61f5c37384b5255e187c1ea85b70b0618147b78c8c9147228c0cf84f505e2329c5e68659035a325424a83010f9e3372451c15318fa0bc45e28bd3033e13d40a985f50cb206b432f86c90d52228c62e4bc582a62f1463ec6c90f252f160cf82f1178931863e4837b26a12f165e286930cb2269262ec4f5035a271c27543018d2648320cfc3010f261b240cf47958dce1e524f6c0e70911211e1f0929286030bc456b815329220c046538c9d18fa322424b8659108e2f343648c6105e6438a180c84729222b5c1808bd3191e319c32c88151b5a1fbc48fc60513de4592180d4af2922247c6438c5b178e31ec179840713da3a4473495ed020a03a4180491f8cde524456b865918ba2f2c62f8dad0c0a181c6f491651942152c48f4c5da9222b5c58984970cb2101c62e917b1b3e2f2262ecd9f18b945ee6d692d522cf181427f9164a25b03a4171890aa223082451f50f188fe1462871c81525aa1e4427f837506b23b4a485c6cd12153cf61798f3c9fd3597428e4f4b8ce61b0279ecdad25b23c3630283591bd139c61798b569c3f4fdc9554dd185e62d6a6e4c2f3104936b6179912c9ad74cdc2694481883a007c2404d39a69214aa4dcc7dd0f9614aa4cac68d06621302178c15314aa0bc23acc1ad14d10bc60a982f109ea06b43ac93211bee550c260498b835a13d46b547599316054c364879305e2121c2db8ad70cb61d644dc8e971a711d664c581530d921e4c17885b715ae196c34589b9090e39f469c42f182a61b243c9898b0eb22b5c1788ba90d2626526b3c4ff19df0d6484b49958cb620c43e589950cb620543f787910a3a13fc84b835906ea0bcc57f42f18d921e4c6b3865b0d921e4c56b86951092201c42787e105e20664616865b0d2a213c3f0936716f50bc632d869b0eea1c04677830726820bc418f4d9980b2076a6bcc49d0a024c9a6b3c65b15ae1a5440a87ef17261ef46bc83b10a3a14046b34d799b9236024cacd37132a4c7c69f4c2d880e4af426a863709fe177c30291648eb316dc2e6848715ae196c3ac8693102a20846bc8b5b0c364abc3038c2c9af3196c3498849100e) (ReplayFast.packedGroup 6 0x24765fa8655123924f60d684f5127a32b46e28d0d0cca335a49ec6550d2624762f795cd18924fbc67c4047802a054c0238bb89223195c31788150f7a15847df48379de2195c5fb8bf317ae150424b88668f8b08ec317455fa5fe4e322acc5f9095612a4095856122de0c32281cc8322be3392218c79b0ded0f7e3158564872717e432b88151092434c41088070c3a0a3c5f6429d9bba19f2087c65706121b8c31e8559106e0c7c2b08676802b043c14e8a69035a005460486570726455c1ef8dc1192a33dc6dc85eb0a820c249e043df853a005453481ad021e0e4c6048657092a0f7c218855f1a1110c6604865710ce150461985f90f7d0f7e00a8b1a8727302432b804702a6377c6e18ca907be342c52e85411979043e14e8a69035a00546048657008e36bc6d88c151b3a368c675854122ae12748bd8c88802b0a7453481ad08620e4c00a810f0a06309467d8dbd0bf21f12281c6570d2617ac2a08503092e219c8f88bde90cf199c90045038f7e33d2087ca69035a06643329529021e17e42f58c2e821f195c6b98c2f1a0a08ec184831f0eea49e200aca69035a06641b286cd0cae524462280151792326464985f90a82125caaa87db102220b4269830709fe0d44362826d0c0a178200ad4912a52328c62385eb0a8212541b28657127a24fc95988390f922044416935109520c1c188810f07760ebc1df8351002a09b43dd85e10bca1194205439388620a7453481ad0332195c0238153037650ec1c98a5d0a06309c9ed8cfc8a071254a1d86570a0615046648dd68a0720c44278e910fc24d9c6834393a876195c64d8ca5129e252c6598c4d092a14049b385410cda39a41c989a50fba0ebc1df81570f96205c4cb935088630a7453481ad0332195c75284310a0624447528657211e195c60893db19cd140e6438c8526ce1f7441d8502886329a40d68911008e473c6d0429d853a10c4433896b0d2617ac48e496b986645b4684491d8cae20c4847932f1842457c67b4867853a10c432b8ca7192a1a4c2afc5eb211d10c60238bb286f712542a085eb0d26195c65e429d82a6297465f8657053a0dec218862f047610f67788fc0886332fc14e837b0cae011c0a994912b2a3ada1bdcbdd035a13d46618c4b19324acc6308838853b32fc14e8657008e50ec1bd8831265e4e3421887bd0a82157ca0544318cae50ec418932f109e1f3c9c68497095604ac2188ebd1d2208ec613443198fa50ac0cc946c86f7195c5ea8c9b194a32cc180850108621f3c3f095d119064d440cc84fb06f50a765f88cbf008e06b4662843d1a2230eca2183090476527414e831e887b011c65f8cc50cae1a4c2a08831265e1ffc21e823b184e355c5f4443d808e06b427a8cbf10ce3af4672896b12d210f44dc8651123a13b2662c657189a326c659866d092a1a4c2a09173259e0eec183843d19052fc60a98a5d197e331c32b8d45198a2fc45fb8bd70cca1254349854106121714b624cc58cae08ec2e2960523b2199c6624d4598ce330e62286931985331e65f8657008e35146aa8c69092a1a4c2f5854110623a446634ea58bf217ac60d4cbf808e3a948c68cbf240b244467051f18b8a4762670c6571f8132fe0a98a5d008e3a948c6865719c232fc21e83070b8a3f047eb86930476306a21ec1ad0879463632b8da1183a36dc64885f90d2608ec8e782f32319473e0cc81ad199236aa8c6ccf3293a3af414ec3590ee20d543ae826d05393a9669e8d3518b62fbc69d8665047617e42e286771bbb4b244a94cc38cae54c263ecd1117d233f46618d0693e719b44f94bcdac5a12b24f9c155134b269426945678ace37da4f2c49518e510b6a9e842c8eb3519c3fd40478eb2011c0a98bac91730c84a0884b68eb3011c5e68ca71a1230cc11d85f90eb23024184865711711d663ac8047179a353461982f313ca329c11d89f31a120c24a4e8ea506b237746f48611266606945f149e593ca011c5e68d4d008e2f3461982f3035a329c11d843d1a1231f499c949c88631a4c2184805900a1ff43cc8821230f0dd4786861ca2f708ec184929ea07b00bca2f4c738cda51e475e4bfd8dc61fec4a94be38d923b4c6168518979b011c32b86930bd615045fe903d18e62f346148be31842125c65ece91106131ce02386930a822ff481e86570d2617ac419880113d632f4639503d8cae368c6448d9d19d640f424e91638cda0c24a3c50e9816a0c3281ecc1522be33aa48ec4f5035a105c48e9452a0730ccc9904bfd89ea19740a986c90d522ff43014fe3861240e27bfc50128013a46184866d102d355e184866d207910c620384309a4f20543c88e1a97db15042f046e584761b941504a5d8bd24fc252ac6932485247609f80b503b5011e52a804686f329746678d691abe0c243498378808f054c32e80470d924b5c5fe891d0bce2fb45af8bf516061b2432e92d70bce196c79e4bed97da349c778865b15ee171c40a87ef1042247c30d4d2785e608ec32d8cbd0b8e188c7bf957a997b3a4411d865b0d361dd475e8b2897db2fb49b88cbc923b52442f3891d18c62f3c79e8659191524766938fe31aae24745e34d579fc6195ca488d569fc7171c5884bfd8d92197496b84fb035a2ff2196c77910420cb4786861a9fb33af47de89529eff2084318958e9de31a543498c2e9d231a543498d689adf))) (q (ReplayFast.packedGroup 6 0xcb412a8c3b27b6344212ac047065a0ea4a1d86570a8209545f88bc91062254c34d82f30f9647643af855884ab36fc24a8254875350ec6d08c1d1b6e33cc6d5849d0a050cb6a1d8657194a32cc64d8c4d17e21504a0940b5865a02d21bdc23b15f50cb619680150d9e13e481985e7062e0c54327864b0ca21e3c1d4855506ca0dea1d4c3a909321fcc34a849713591fce6a48c2f1ad208ec17983b70b8e20142b44499a922326424a89ac875334ec6b08c1b191e33c417985c704761264a4e877106b21b9c6a3432d802a1b3c18b83150c9e192c19687f30aaa0d2c1bdc383070a4ebc27c86cf1bd230b416e861305fe02bc24295010a76051c345801f13950cb6196801509f240cc2f383070ca21e3c1bd84970752207c4a9c4970a821a4c32b87bd10620edc5ff8e9117b1207e2af8bc287530ea424b85410d26195c8a88c6f282630fa1bdc5410d26195c1bd8c1f17c2207c600437b92a6150411d8567097a0dec6678a53076e04cc4cb437b86f63f642e38d6492a7150434986571926311c638881f892a19b49b789ea8f1f1434ab2432d802a13e481985e70c960c1c5e5832d15f50ce63038f52865b150434986cf0cae2f74196868d0b6e2f446428c5b18860bcc24e866d0dc61e3c40f9186865b12f4196898b067208ec17985c7100a254a19cc5410d26357419c8cca865b15043498657190a310c6368a47093a19b42e38155105a0cb25eecce9190e08ec7ec85c71abd2f4611d85668673127419c498b8d2634d46918cc1093a171c4c54bcb802a13e48198651035a2fea5e4cd4b19b234aa4f9d31b238526b632b9173076e31da4ccc3a7076e26645e4498b8cda24324b4cd6b109124ce24a866d02aa27cc25b81990faa075c48bc7c920ed1fce00a86cf09f240cc0ec87f3089a12f429d490d8a82195c11d830917f9200e24e89f28abf0edc2e388028aab1b3c25e95828a07150419c43a586da06941a943398cae0ce2180c3b71ab50a8687c868b2225095632b8d0722c64e32119c36506a21b2c1c282d707063db4a1b90b50a75009e0138233016a095460e8c3b1ed2303a12ac233004e02d45f886951816195c150854104aa1a6c418877506023da4281430197e21a546d08e9119e50a866db92291b3509561198027016a32447b48c828467009c60589c1016a50ec6d58dbf1316362a05ac01509f2180c819402793820954013866f17ba2fc44e0866f2876011c3308657016a30ec5f4854100c102d632b89c10cde50ec023869b0eea212499b8bdd002a1b2c811823b016a06640d284d309ae13fc2018233074e0a845e4915f12d10a861b5835105c61b12119c657106620048b989ad1b6d02d600a86cb20460d4c9a9836b06da1aec0128bec804f270400a86cb207a408c11982550602009c02380b5183a1ef41db8c04816b1a54023865710924cdc419875d17e200543659023047602d40cc81a509a613fc361836b1346424c4e340b593820054365902306a64d4c1ab932d1b5a0dac1b6802504da56ec35189c70542144404d86bf08f24bd2013c6951382005481e90230cae19746d6802714ba194c29e855f129a02d448b8cbd121902d600a865d14ba408c81e89c11b5a009c329853d034a1b2c5f3836b0abe25341d280b50aaa0074499494d892e4a42499c1990d2a195c424933709ae100c484c3cf1791157e34a8657047620cc40085650b6e0e4e6fb932106f312f4199430184aa270432b8301008e50ec2af430193820054365903d2046195c32e8c0d1b5a009c5f3865306b214f49ef869306022f846098c1f061219b4a1c43018cae47642db8df7097a171c1bc425593820054365903d20462f2c34a8393060208ce53483651eda0e140d283510d82144412a82d726560a140128033044608cc4e384a7084602bc5f386a325e90e4e337867319662f541c98cb086032f2c00a86cb2046195c27c8909008e32446598bd5129a2fc418087cf0fc21ef425583a70256075c0cc81a52a46134c20184ff17920dac361490993820054365903d204619746d68a5d033206940138be70ca60dac29e893317a62f1c4848497074a02d45e885b90c0e200c608898e92670054365865d204640f44e08dad004e2f9c1b583590ca6297434a8933181130461d38403179124ce4998ea70f7930260d2801514ba19744e090230cae0e9405a95cb18ce0e4c63240b5802a06944e3855328d202d4604851120420c3402e8bc898131b2c4d14bf1892e49fa5f6c9c713450e96a1383a517912f2e4e080150d9640f48118ca519464664a48865d0cde36b40138bed1796195c79e8c5e97db0d945f3d0530d812f7633786732876375c6188dd5072716e43038392804f06943658649094e009ca1383a317922f5e1b591b706a12f2636584f9138e115405789a30a2203aa4e3c485090603aa4e0c0150d96408c27c81ad0a1a0d4c9a981af13b245641b58025138e4cb44e080ea94cb299495e49b98caa423a4d2c12b1255266e682916d185d24f632b92790eea0c7c11d8ef11279265e11d912513590ea63498657075125ae2ef8a6509a9252e3498f6485f7154417d410f8cce043a49ec7bf17cd247627f899a867308ec1848c7282a705b419c40478bf217ac61d4015808e00540a9891d186e1a4c32a894b184524760238153002a195449e8bf5123a37144a5ca5d211d) (q (ReplayFast.packedGroup 6 0x89ca8a4f6582da0592141d5f705053d4e7be84cf1eed3d369fa82f49e7b11b42454f178b0e001a783c38f08c20f9277fc03900f13336333866519993be606980e709153b1e2368ef8868b0c3c1a24d5783f605a260acd57182a3b1a771c08f011a3f1a1a0cfa71f420d047d24805806600c44024ed982de3ea2769c1bf00860292768d1df065248f2762c05327053ade08180869d4f17fc2bb4ea58d9e14ea735c54b0b9a15e2734c22905be4e22705c1012759377e02781469bbb1ea41f2800d801a004c9b44d2d872e34b26ebc4f10a1a13a26eac2e704d5370e099967490cf196c433425180be09426e0c69f070136fe2e285f10cae58143158629219d202e23b841a8b1f202c2c7423984724e7a6d7cf830bbd36b621d958499df20549a2879109fe33bc1bb4cd58cae33526d5cb730c0e2dd26d1c4cf2275225e16288969b4317a42f98b849b3b09f400a4d9b8c020bf2383c0630e0d362e04b8093056e232a6b9c03b021a06f407a81a1182201e26b5c10300d607f4a1a4d69812e0b7c0754d6588c20e3c1f14d61821a07840d04391823e0e426afc1ef290d357608185290911356e07f846d087602ec00f841a9aaf05d40b9904692c317c44b04d4b8f921eb26a4c8e526210eb61ac83ac9a8f03dc03d4d45a12e130a695c5f32755348e3258649035a54b4ab24d09892a597c25a4d05835a0d4a67dc469042e32ca67bc13513ad222e44584e699eb0c2c1a24ceb87ee49ea674d5c70ced33868ef8cd98966479a66bc17102de3c3a667c69706161b8a665d60d0ced04560208114995b05bc6564cc98d9a51324ffc4ff13fd1f1605b87c4816b17ac05a4cc78da6268a662c6011e2d27762f589dc90d303cc4344cc381e2382a63ec6c918f906ae27a81aa981317fc6044cc18cb64282030c65b00c132fe349957e997b01949c7445783ca541222ac4570d4e1152659c58b2736012a656c1e314a51d2e3a586f3195301dc002825c994f19648754ca38cae580a64cc2f905ee03aa62bc6cb09e2315a64ac05d29b5228eb2b830b1145323e02e931d028532261b2838505f229a263ec66f0d7e0ba47694c79a63a1ffa63bc6730c221b02639d4f90d8931c609a931098df01741e54c678a2614da632d35526624c425ebc6c105c62f5c1aa8125036931860978fca98b710542734c5986d20d9c07549678d960d9c36082dd12cd315e2868536989b081c28f4c4b8bd217cc6cd4c47857e0af417b828a987f024c04c845a933f025404c84ec932f267c7b889971f2530de23184cf2d3d30ce324864b025130c607d80bc984315fc2bc854d079530560ba816f1db1304639386ee9813153c1228578980b07740ec811927a1300601a81a928e52ffe8248eff2d0a3b225fecb1516220ec45894bfb851e0dd25f7c26d29492fb604a809706ad2fa6901933f23592f9e8278282978302645e04bdd83fa0d4a281c5032412404c14a91b88a07140c14782992011140e7fa8291235d06ae0d58502850f0b5c14349ed81a627b25ecc05f0aed2f4e0729378979707cc08f8164979307d49a14bc3805e54725e0c397006929c6523907b1da205cc8284a5382160572523ca471dc605d486b4a4782de05c478549ff88c64a124f5c2e1051524ce4998bd484f3177413c49e5897e063a4e0c1f92c691dbe3b7831e935b196c783499b8966579a4cccf4d24560fdc919499787ea3dea4c7cbf124ca36aa4c5c1a709d1254e1858fde927b048c329493398ae09c465948dd80b25172244c4710911005e00b88dc8007019c0014917830e0752484c30b1fad20de05b890e903f196c76248058632509a3ffc05d028d1fee27c90328fe7046c08e86528f8b13ec95b475f89ea139a2f2ce6b2af5157e05681d88ab303ac0568e748a07129427444998be655ea21ec0ad05f20aea209c4a308390f7ea5e86c087530b74360432da5ea545c20992fa853f10e4354429d89f214ea119c26d0806179205ac5410bbd009e013832d053e0a745348199035a08cc3258f6d09fe0f7c24b84d30fba20ec05a4233802a1b4c1b2838514d206a40d681a52c1e13e41a882d7050a007401280330752180caef86a92a0218fc11943a9ac1e1b4c4e389a325f6242214ec027053a0cb41838a5d087a0f7c49e869507522f4a21ec6510f1e0052196c32d004d0ea632b85f92b9a0ea21efc99b19450a7e6478c1b22da33c214ec9c114ba009c14e92050cae10f41968657002a13e4179829f07531f14625432d8d26338214ec0271382297414e93710b8a297432b832d18ce2fdc11d88310cf21ffc1ef432d8b8a2974196883717810cb632b91d918be125c2af8c58853b171462d8d3b17de08ec14e43018cca19e214fd5cd256618cc41c883b122e0a7a12ac497092a34fa05ac5c50cf9011e1dd8300804f009c05a8645002a13e402386030e49011e32583070ca2095419683a9002a583c369804709f21e3c53483651eda144c288943b070a1b041c184ff0c0a0b7424c89ff1b96375c68889c701d624cc29d80af14e20624a8044998332150424c8bf1131e134c20187dd0f96266429544998cae30c46df8d07047627921d4c015060e194432b8da1183a36dc679823b0d261504336878f1b562fc494f432d8cae32446598c9b189a1a4c2a084950cda1b8c3fd89eb18f109561838651008e195c00a878f2876) (ReplayFast.packedGroup 6 0x772775d27707ee3e2268ec6931a3925067e489409a7b03d49da4ac79a7a2b1c09a8c68947728ec7758a9702662a42775c12f02622f1a51dca3d140e04d451d498b89ea262a76bc49d0e01347634a86971a393ad627d84529d5f42cc2148fb29d5b06fca304eab80aa0522754c05d02911c0e16987028e5707a4984872b0e7e0574a6881a09c2f197419d8e169c5f287c515813514092b56235885287c700441f143798d1a0de43474a17942e2b540998aaa9c4b07dc26d81b697db2fb47128209040a29ea712cb5d04062a1a5f6ca31144a081c5024a0383163ada4fec125036527de081940493e32c3c9248b5e93a704040c5808684a30f3c0198250939f007401983ce936f01749f1494b8bda252a46fc4070bda4eaa010c8df0b9200824cec13526812186430902292fb13e43924701880e17b438084d0924f00b401484a6920f0fec851402181ba00b4985802091fb024c0148019012a07640a448f7a6a21964ab948cb852a0a4484148ad8cae432244fc60125ad21b6325864f0b5520662fa95ca8d5709c437545b1a2fa05cc87b43cd8b6e0fe443640218042241c1e685b10d56206444f8093012a237c1fc87e69033274c355c5b7066606246fb45b18b6e4c821e6c5b70b6221f448a88c281b317f43554021879a16dc01080d9118616c61b2946a81b358842d880d88fcf3f3c7ee45b1819e006497440d9879a16c4049809701b116c600c802b0492232c049809712fa16c4754828f1d5d16c614882951e2503662ff82ba8043033c01080d901ba036c7eb854b0ce616c21e6c7e707991a4606d80d90d211f9e3f389068d231a441b747e7819e00642db87e68ac33e842b08fac8fcf37dc990818b27050f3645688f701b600ac1338099012e0f343f38f1b1e4e249c7988461071e160c167860d13ee20649d185c707c90f361e687e78b0e23f21e6c02901b2036c0158267079a05ac76b43cd81b600ac13380991e4e11840498eab012a3bac04b8f1b00d2037406c8089022207a41e68f2d0d7a3c84166833f1e561f9c28c84cb03461cac06680f31e3a53e479447e78a523ca21e6c0951dd607a404c8f27071e118401680190966133c28487e70fca4e8c3da83e308160fd421283cd1e45249e78d85dd1e6123660df820c915b23dc4ce8907012e02542db9321115a0d5443e48ada12e16dc9908df70ce6033c06d8303003200ac12780dd01b20084049802d012a16dc7eb83330b62062425e83cf25d638bc0ea8e2711b2249c456499d936e16dc99089fd0b8e26724dbc9b706ca21f2425c84b285238924dbc5b70ce641142d8864f136d23664808d8b04e223624dbc0db01b22fb41b7497d9d5a3c4414c8f3291ef026404b80951eee3ce477788f71d6a27f478a897d140617747c086bd1ea627c427989b7139d3c567928f150d7a25f2792c0951dde0264938497d812a3bbc04b8f39004200b400c8f6128e60cfc4be4f15812e3ce404c8f771f02177450149b7936e49ec93c4eb58b6e4c84338858101b6025c01580950b6e4e242d8864f1d6a0d5c43e4eb581b600ac9c48f2500323c5404b8f391d6a4ea41214eb5812e3ce410f80951dde024c75a80db01b20a5481a8277067a3e1247bc8fd0b7223da93dc02d00320f4293cc3bb1ed549c62758f5313e13c561278f14a32b17f48ca5265806600c418c52438bfa15da892c54b224948f62f686930cb612742038e911026177a914c18b2c95105620a850b09cd486e30082f71932271c20a92f4a41b03f405d5209869e194a902c6930bd221c2900c3bb13b93f562f88fd494a34f744174a43a4023242504ca4314a204d45045203826a29da655c5c50b7e32aa900c3bb190547c6322802b012e00640498bed1c7a1a428ecc0f71cd94176333905d1d79473e02f949f079d246e9d38bac8ad317dc219891b0ad146e631c831ea36f197c32e85d8a35b197c028824f0446092c3518ded0ea20aea8ccc19b189d463664c8384a30f50b46b24f3d887603fc79e44218bf210828bdd36f0ac545be10b916d858a09728b1c4492a3129562f58a549b632b9409a8db0a2b32b640998aae92d717b4203896a868f0c2c1388346a20747a488183292481455e303861a9fdb0d6c956837504da3fb28a8c6930a820182897c35b22571a5c96c51259cd216d226fc3a309be108a87cc6052a353bdeab88ef6a19f433c2da50eb84fe0d5a869c01d2911433e1729642a16b1a5441850a18bfe15e25eec1f717b90ce62e083389dbf018c03280691dbd424e03180f7058603327a6cf4d27e5423e8b294b71bd13f6e08581e31fb5418627884f90369404e35382ba98630134618475980ae55e203ac4970a820eec03a84070eb1223624e888c9f9341848098fc8a0ef56943038242a0cf17f42bf411d82320474274506183863f226f2c4691bc9413e309847f0d854126171828aa08f11bc1f846eba55a0d6c37550438d9a31643614fe18c7612e27e6cfcd038206f47f04fcd9f9a070c8974fdd9fba3eba81ed2db003e4ba2811cfb520ce06fc83d5021a0be06fc8394fdda0ea06fc8304fc99fba06f47e45013838244aa7facff5177216e45de500997724dcc5914ce999d2188a7fac5c50b7e2ed27ecc0510ea93f5e82180ea8ecf1cfc3b34fcb9eb205cc87f4fc19e9e05cc87a4f838072028a7bec0d509153dc6088815c9ed3)))) (q (q (ReplayFast.packedGroup 6 0x4b2678e8f9b004600a401294b7020a3eaca0d83291f454acea58846f1f65096e03d800504b54ac60f18f9e912322449c8471d8e3a2212952c025253f21147d9529185b20992942c7290e92087c194825aa4ff00940b4421b84ee162c10d8fa10e8a3eca78ec0251e3949ee0ae917d84563a8a0aec15d1f65449ea6e8fa89faf008c014802501da03ac7c0c4731f653d961a9828a9ec30cf41454f23858200bc9c480231f4639667d98e3985a63eec01284731fad37767b28f9a8e830b4c259858b0e81266e7c08faa8e070b5c38148a585d204049f2489585ba4efa3a5cfa5042a09e616782788dd723b47d144df85ba184a1ced36d110900960128fb28597119c1ce8fae804b0094751815d9f52280c7da4025804a3e8c03381df02ba3ee426f8fab03ea07f43758f9f1f3a3edc07a808d05963ebc1ce8fa929ba0fac7d38fad058a00fc9b1439d88d6118c7dd839d1f610b2e26f8fab03ea3e740468f9f01ea07f47db81f91f3656e437580251f46077c0728467096638ec001899b26123e9c16586f31f4a4fcc3818fa089bf05747dc80251f46077c07380d301ca0b4444a8f9b03e607ec7ce8fb71f3e023407a88a509be3e9c6ee8e390e721d2a71cc0251f46019c0ef95e50fee3ec423584671f763ebc1cec39d053537761b894ca89bf22947cf80f503be039c069837309be1d2e108851b091d137e45288951f363e7c07a81f31f3a02340fd8fb7004a3e8c168806703be1ce439f87f70e96119c2c084df1f5d22960ae8fb902da449c7da48958b4a00947d1832905a2039c06980e51c0a3e7c07a8e77299a3e9c7d094e51f6a0ac442f4703854a53920aec15d045703d47cf415d914a00947d181df02ba3ebc2c383f91bba0b447d586eb04564dd403e415d804a3e8c45281df0ef63ec4048815d0e063ed47dd86eb1f5622547cd88c1006239647d4489585a20ca49c885812bb11bae0fc8f9f02e63e6a0aec77b1f6222547db88a501ce05749bb948b1f59057604880251f46019c0ef80e701a61bb437986f10e2e511caf2873f1c6a0b2c1628fab03f207d40ae8f9f1f363e7424795b9099e146c0d186eb04212b56afb828a914b031c44a8fb708ce22947d74895804a3e8c0ef81fb03fa3e6c44a8faa914b118c56a4895914a3e7a26fc4632b023ec213bc0f91f3d08ae0ef81f903ea07f47cd95b91c723eda0ffc0f727e505760fc81f51f3e49fc7cd4025804a3c8c7514025804a03948be815d004a3e7c07a81f31f3a07e47d580d301ca01dc37686f5277a1da49c48e69042a08847d28fa1112a09dca038fa682bb039401e8f60804b3c8c7cf8f9b1d4603d40b984df1f764ff41108fa1007a01dc3768717004a07fc115402583be07d401295b902b9137e751870309bd3c8e06980e5271200747919382845708ac7dc47039f6a05b43818fb9224f3ea434584c49fbb0fc47d747039bce05b407287031f4616948938f9a9bcf11a42328faf15ab1dec7d8470385a6077c7cf80f50e060fe41fd8faf1f5a0fac7d945a582e63e7a26fc0d301ca4e2473482211f4a3e8404782cf09be2b546f38ea289bf39a47d282cf011e03949c482211f42007413580d31f52137c9c1818b1f69137e75181ff10a63ee4234859f1f5d08ae07380e50b36184a0ffd27b03fe3eec75180f51f56077c07380e500c638149e38fa1007a37549c48e6900ee16042d285a71f4a1bc41158faf1fba544c2338fb109be3eda93fd3871f3949ee0728fa721ef3a8c7d58373058e03d49af8fa11e9a0a341478fa504520a120ffd0f71d4603d40ff8f9d03ee49ec7db846b278e3e84429927d9cd2023c7d245a9854a0bfa0ffd27b03be3a8c04681ff1f5e160c23493fe83ff05340cc81ff011a49ec0738ea31c0a4ff401982211f420fcc2d488530456119426f8fb0a4f703941678fa504524e2256ac1fd1f3e2b547db4de7803a4ba210cc0eb08e23eca012c2291f4a08847d0802b004a49ec2d382191bce3eba93dc0332c923ebc93cc4b324e31af47db5249858643247d3522f83f205aa8d0ce691f4945f60b69127a71200bc0b350f78c2e3e9a81ac3fb1e430fcc1ca8fac84c316047d982df1f4a0b647d382e71f76019416080e901aa57cc7ee87e92746183430b85dd1f723ec42cf8faf07d20e2c007cf210915002e0f68065065200243d293b30e92003c13040098012002cb41474184c21c74b1e4561856e0a3c57b4219843240d47514219843208d42d38faf0b363ee42c080ed01ae00f41fc807b2a261bbc7d890c90e823e9c14782410ac20e5c7d98435083924f6090893ca19304147d950b38d7a3eea841c16d02e605947cd4fc989663f22822d3611f4140d60818fb280d701ac08080eaa047079416387f69fbb023c16687a49faf0b141658fa728423e927e7c39d25b53c6e0f781eb1e353f260b58f9a9f0b4c2c06b92e89bcf4be46f34d6b88ce35ac7db4f8183ca3e7a7bbd1a125d13d869af8fa09ea706040404f398ef63eba799c08f245d3cc67d295a11f393cb60f181e11e373c6c7cd4f278c2e3ee2792c58b08d24e8c3a483e50026012a791cfb503163ea2763c4351d8d35ae2308fb11f6602646b54f21886a3eb2381c5850e062246000800b11213c760b48fa903063ed278dd5a31f393c562c5838b08d20fa2789d56919e93c4615788dc8b2f165c8934eef815a) (q (ReplayFast.packedGroup 6 0x3e9c0098fa30d7a3a8c005817321ed004e73b86bd1f55002e17382e91f4639dc7d5400980624acc7d780131f3a002422f846708c209847db400980263e7478e8f9b1e4604240118029004a00247db82190016012c7dd812908fe03ac7d9943d02063e7c7d38ea302e62172025d2b31f5e068c7d1858b00123edc005804b04323c747cd8f2325620032005c21903463e8c9598faf1e3a3e6c791815302c2096c7dd858b00163eac1708fa504863ecc3a787ab2bd23c547d892dd1f590586074821903463e8c0048fb725663ebc78e8f9b0212030c13b8fb31f4e4b2416e82d702c23eec7d2871f0b160e7212dc21903463e8c78e8f9b1e46042417482e31f563e940f68329285d054e10c81a31f4600247db80131f3a3c747cd8f230212138c7d8809102a6096c7dd82e91f5607b4a0a425b82a6004c7ce80091f6e138c7d884cb0432068c7d192b31f5e3c747cd8f230b16002caf78fab0bba0b847d2415381d208640048fb71e3a3e6c08480c304ee3ecc7d392c905ba0b5c0b08fbb1f4a1c643da81528433068c7d180091f6e4acc7d780251f6a086413b804b1f663e9c074852925920b7416b85191f763e942c588852d76054a10ccf1d1f364ac412f81a31f4608647d592b31f5e00247db825b03463e8c0098f9d1e3a3e6c0328f23005e3ccc9b48fa5042e0d3499295a11f42574c146837126ca3e9a12dc58b216508669598faf1e3a3e6c0d18fa300ca3c8c0848329043209947dd81290f4a32f4378874902da115c1f084c704b60d7c7d044579e46068c9c88fa286bf4eec751426583463e8c9598faf1e46162c9c8825f80123edc0098f9d006202447d8847704bd08660048fb700263e7401880e904320244130cfb104bf138c211421983463e8c78e8f9b00ca3c8c3d2874904323eec17194231f4908669598faf1e46162c12f41a39f3e099496b80091f6e0b7c7d282e71f76023c79182d91f4e09dc78e8f9b00ca0b947d581ed0e1a1eec0a987f70e721c2c3c580e9004a0dcc13081ed0a32146c108815506c1054e0098f9d25663ebc26584e310a23ec2025c023005200940768218801300bc0048fa327163eac0048fa325223e9c13b8f1d1f3607bc9598faf096600bc13482612711002678e8f9b00120ca40a98faa8013012c7d392b31f5e068c7dd858b06be3c747cd81ef09663c8c08487a700124eca0a9cf9f00963e9c9598faf03463eec2c5835f09fe004c7ce8f1d1f363c8c0848fa906fa56847d29165011e054c07a88591d45054e0f784b302a64e4a1afd2b31f5e3c747cd810905ae0b6c7d28fab06521c746af421ba24e3eaa0d1c04b1f4e0b7409481a31f3d04a60098f9d006200bc04780911f4a04a47d841a380963e9c16e8fd71e3a3e6c0f792b31f5e12cc791810927264ecc0b98ed906523a8c4528faa80973c747cd81ef25663ebc2598f230212006c13b804b1d463e7c10d8fbb03464e4c0b68084834700bc0478fa50346412210dc2771e3a3e6c0f792b31f5e12cc79181b18b1600320d1c0131f3a4acc7d78f1d1f36042419e834d1f560ca46af878906bd012e13b8f1d1f3607bc9598faf0966004c7ce8f23006200bc006858b1f76012c04780911f4a3ec4171812988f20a2c0d8842280973c747cd8f2303de4acc7d784b3021216949c9400d8f5200341f440138096004c7dd80230052009416e8129219203aa094c0131f023eea025c0131f763e049598faf1e3a3e6c0098fbb1f4e068c0948fa306523eac35e8fb7096609dc0f48f23011a019410d870d0f1a00c428484cb099e012a10dcf1d1f3604a47d181a306523eac0098fbb25663ebc233927083473e9c0d181291f464acc7d78f1d1f36086c7d584571ad63a8c41a8f9e88af3e9c10d8fab04ee004c7dd8f1d1f3607a404692b31f5e3c8c08492792765086e0d1827702523e8c017821b1866115c7b08fa4867f0dcc7cf421b9e3a3e6c0118029004a117c0758fb302063a8c73b8f9e834709dc0098fbb02523e8c78e8f9b03d24acc7d78f23021200c407482e905c63eac7d28329067e4a1461981a308c2132c025c4231f61004e0948fa31e3a3e6c0f492b31f5e3c8c2c584690026012c7d3827725f20ca49688faa8097004c07492b31f5e04a47d18f1d1f3607a4084802505ae0b6c7d28fab043e0cfc1948741109a3edc7da87470e4e3ecc38781a280274acc7d781291f46162c78e8f9b0212008c0148025002603b413b87a701d63ecc7d3832908e211b47d58fa91f6e3ec41be947d1095004e9598faf08d204a47d1858b1e3a3e6c0f4808d00ca3c8c385870d26da1eac97c93171f4e086c0258ea3002600141f4815526c54c5e78e8f9b02523e8c97c8fa906523eac1be94cb1f654be69598faf08d23c747cd81e91e4602340948fa30b164e423d3d2b31f5e3c747cd8109004600a401280ed01d63ecc238846d1f6e1e9c7d8412982524b5e017826890db11c42948518825300bc9c585811f5604a47dc859b10d9115e78e8f9b011a019422b4c339e3a3e6c0468065067e115e22b8f9e90db4acc7d78fbb08d23c747cd81e9011a01947918109006200bc9488fa704ee4e2473487050e1603a47d287270fd20cfc0d184cb08463ec42ee860c82533c7495981990b6e04a41738264825330cc43685ab0c9a04a2968c2db05c23e9c7d282771e654b3e7d595bb1f49) (ReplayFast.packedGroup 6 0x56479980e3259d05660038faf0253160482340e38016003c0368fa3058a0574751827700c600240129369272200141948ddd26c5004e0038f3880173c747cd80071f5e01c4007815d1d4600946f38fbb00263edc2318fb31f624e5c0058f9e8027379c7dd8f1d1f3605740098fb2800f001c070cf2d1f3d001e004802502d63ecc007806d1f460b140ae8ea304ee3e6c070858101c63eec006800708ce032a071c00f00da3e8c7cd8fb3058a09dc23481b109663ed47db852925d503867cd800f00da3e8c162815d1d4609dc03180e11f76162c23481b111f64da49c887f7000a055443d40e19f363ecc007806d1f460574751800d0b0e0fe447d889710aa032e0098fb680db3ecc03682e71f76003c79380cb278a3eba065c0cb01c23b1c7d840e180da0b7c7d282e71f76177406582e51f56003c13b82eb01c20cfc1a040e1844256ba065c15d1d463eb41fb80cb00da0b7c7d2800f05d6234c2b08fa0819701b41738fbb08d20b7c074800f04ee0574751858104c6032c7d88e831f5a00fc1c583f72a21032e7dd8fa505d6057475185dd16ea0fdc7d695af1f420adc1478b0680db01bc0128fb3272e3ec4065806d1f5d032e7d9806f004a11bc075802d00423ee42cf94d880db3ecc037802501963edc2388d6901d63e94010800d00d9032e7d9800f02ba3a8c06583f9001a3eec78d82c9071e1184048827702ba3a8c0318009004a1e949d180e11f920fa2070c2c904ee057475180632a3e1bb400480250b0257c47d0821b27e5032e23080911f6601bc007827702ba3a8c070800d1f760b2406586dd0e0e160401e95f11f41032e0ae8ea3001200940f881ef1f563e6c06581650dda05b403e40e1801e05747518025004203ac2398fbb0b060b2478d8856801f003c7d9406d9f761774480400f9f4e003c237806d091e042470e8d9b1f5240cc19a406d80da003c237800d1f760094038941d1f4a0b3c0848e1d084a038410c8439088e3ec47d684650bba0e3420687b90fd21832007c0e100da38147d780e31f6600347dd8159091604240078129084a11a40ae8ea305ae3e9410c8439088e3ec47d685dd07ee1034a0f83e4801f0e3c1c5800f1f6108ae2458109091e0876300906a82b305647d980e31f5e0574751821d1f623a0c7d683f71f5e01b40718fb3043a3ec47418fad0716003412d8fba843b0574751822b0439096e2348cb319f6087c7d087031f490876048806d1f6600347dd82d31f5e11a40ae8ea300c6449c18182fd05ae0a344cd8fa50e16177410f875682b34eb47d140e39f5e0564036821d1f463ecc0ae8ea31f3e03d422f80e901c603740318009004a0034a1b846d1c723eec7db8fb103ce02443d293a31f9257a210ed4170d4e39a49e382bc8433381410c41599f5e05647d94219a9aa3ea20acc06d01c2117c07480e301ba3ee40ae8ea3004a0034a65943708da3eec17f8fb71f62056401f803d1f5a3e842ba82b11eb617620acc28d299608747d181591f421c0c7d285dd104d0566b278159043108761c7821d07d21e8c3a993af1cd21d2a10ec009004a3f2210cc28d2c9e085c3a382410ea6155c2ec82791eb60aa47d240e181c23e8c2c0821928663eec2c58faf2b023ecc70e92e308de0bf408492b6843303847d1858100da3ee410c94bd05fe3eec074858b1f5e0fb42e995811f66387408485fd08b5086603680e11f460bdc7d98581004a00347dd858b1f5e11bc422802d07e503862c088ec80db01b42c086eb00da008401285850b0e3eec7d782dd090101b67d4821900da03849f2406d82ba3a8c0378fa300da08ac7cd8009004a3eac0f6821b2d71086610c8fbb004216dc0ae8ea3004a096c12f8fa30b5e0b4c10e941d01d63e948be82db011e090c7d58749270a1bb4130807d02da49fc7cd81ed0652379c448426182ba3a8c1fd8fad1306379c71a8fb684bf00840ae8ea3004a506c1308faf278e3e84115825e84c30b6401092a484b7096c375425f82ba3a8c1fc803d08be0024012951300f63ec437684770f423edc7e483e684b708647dd815d1d460094169821d283a3e948be8243270a1bb412d8faf08d2001a12dc15d1d4640d40ae8ea300f600fc790421d85a600840ae8ea3004a03a422f927b000e4a7c7d7400787f2001a10cc0210431086e8418f9e843300940118fb283470b5c2d441538b32184a006c00d02063a8c0a98fa71f723ea40d18fa3058a3e7c13b8009004a08642c085991f5e3ed434585d90436001c1fb8fad0aea3e8410b825d270a1bb484193f2843700241658fb70026533c7cd42199f723ea49ce8fb48347035410e400d88e63ee401281a302a63e9c1628fb91f523e7c13b8473001200947da868b091e175c29485810b323edc7d782cb03ce00342598f9b030605920d1cfa305ce166c9764161872a0a6a0a9c4731c0a041416e848b021204a67d481052996535430082fe8213122c27b848e819739a47d293bd0bba032cad29044819711942ee87b31f4e23b42c0860c818f4d0c7ce404b83ce5792011c1051129004e7cf8ea302e6008c0098fa7043601c47d784611f62031c065806f1f463ea407080d108be381419494cd1f420bfc158908725ca10dc24640238096009401182dd286d012e004802b003200b404c80211f623ee42308faf0b324c0a009c06f00263e8a011cf9f1d46))) (q (ReplayFast.packedGroup 6 0x6e26eec08f05861e926d6c105091d366e353869f0a7535f63668365070935ce325864f0b5935bea7e8f4e8fdb4c7c6a583fc885b10b43f6851c9adb17cc4244d6b881e16d26b4c5f120b1295632b8a549ac307dc0db49618b8e2582527c133149d357e33392629a7b19547cb4cff89fe3132484c5b7121133ee3f7879104120eb49a5451f8a96032a1d6c3ad0a3d335646c82be996f024c15b4c3d8bd22c82558cc3d156204d465b4cd380be52623b3c0f905ea1d9c1084c91a63a3aa2535c0ef28c5293eb3688889437286c8ac8131025e324250dca6b143604d45274cbd8d2e51fa1a2c35b068932ce83f8cd721b1323610393449913196432d8b1498eb17a46be4ac395862c82636cf010e6131aea5084e6986744e46d94be78c962f5e322865115a92ed6090922e90a307844284a678bee47fa240c1e1090129960479092949703c476940278aae009a442c0e51109285e230969e8f7319043dc415f820a057a4fbc6d32b19087627b821c937b04047bb499b830e501248ec105297d10562788414922303bc77f490d88da36b2480c1bd1ac121ee27b887a88af1b2c22b48ed81163b8a0dcc1f30371236607f916291ab0dac5eb48d38bf2243231ec6590c79189634a86248c5f196c31743b58bd60ed2452c6951221225e32c90f2912b17bc6b748918cb63a42372c5f90dc922161b3912c835f145c0d7487b8da6584242bc77b07d611620aec4e302b9215602d934c90a303c446c484d83d23dc2425c18513ed21161488f82906f11b474147eb869a034c06a8bc917ce046477742e385c654e23f4ceeb25151ee6323864f04b916ee172826a8b6314fc2dd85b08f670eec77b47ab8caa0b7e24b884f0f7a1f8416f84d08f53125480c47a7913e00523c6c35912851e2e40a87ef291a247428e47898ca219247b684e126291da63668c888eaf195440a4753844641223a7c6711f22599c966858c8b6316c498f474b8cca12423a3c5f30c35056636984f92b2605623a0c4f70e491ce6ae486768e4f125c444942509a51c7e60282be8e3b197cb4745b1a002158a257c135095d105e2d88f5084b313cc2fe8417078a116a0afc473091d0046077803900ee1bb438b87a10116018c0f784671c7612cc9b1801102be09641f4470f8aa60a2a386c12106311c2e02e83ce8e0f4994a6f470382aa05da37ad16121c205cc78f46eb880e29942ef46dd8cb2555a306c1bd268916a633386788b4b1a5c187882c8ac3196c419869b10021dd48dc85648a0f05cc75d44dd83c60832263c1731d7d12060ba8d7288bf166c6ea44578ce6144430786be885b19a43e987eb218506c623b81b0872f0e5c1ce8b80884f026c1488be8881f537c985440d85ca52e21f6c02f006634948ca83ce87cf31d41f2cc6b077631b21ced5fd072e0ec45b843978a0e57f21afca1706be04c409a8a4a86bf299c0978c8c868319cc361433fa8ea1b0a16fc42728010b6623195c28597076402a81d684f7016c02b81da84f309c40684277906218c42b14265823206d2130c0552239097e02a80ba82ef04bc0bb8cd313ad0976a6f83ee84b7096c2dc85c116e1096e5b985c7176908a6287898a843b18fc10e41a1808a03c40df95c10341086e0c389f6843317ac66a41f18cb64b620f6c365185906c61cb8422833b17cc67f41418062007c0a0406f813201bc1739152801f003c80b8ff7051e402a0aec1f71325056636983828253180424540e38bda101c216888c81c33f2c8c240d18bd252a2065c5ff0af9031e3ba85f50d3501c624a83bb095101b6ad181d4804b1a5432c8d6c8043180441b401382da05145ff400f801e482c14a91ba801f0a6414891b080171a840ee400983ea0752003c43b2af2007c882400381fa0a9caeb400180063e8c000800724924682002c333066a1a2c0c74003800e00040688e58800300040ae8021000e041c0018fb1000a3ce2001cf1d1f36057423284630005001678e8f9b02ba11a42338fb30007032c7dd40019e3a3e6c0ae8ea30b4a3c747cd92b1001600047d18003000e03b40ae8ea300c6003c9b14003800e0024012808f012202347d28fb11f3a08a41a695dd264a4d0c26e8eee80033c747cd815d1d46169478e8f9b000e03b40ae8ea300c6380c70380211f4e00141b880010dda1bcc37a873f0ed23e7c17a81e31a7a17d43fb808d1379000600380ed02ba3a8c03b80e10002000a002c00b1e3a3e6c00992b1000700847d38f1d1f36001c07680d702ba3a8c03187f70f4a4d8c00186ed0e92001403e825d07c216047ee4021a192001a009c08f011a3cc2005cf1d1f36001c076815d1d463eac0f68f9f02e6002cb5c8fa280170574751800b001f00f47d08221000e003606a938880173c747cd8fab03da05747518063000e03b40058009004a086c9b1400b9e3a3e6c7d5927d1f460ca446a40079f66002c0038faf00e2003c0368fa3058a0574751827700c600942378013001a008407582e31f4a023c06387a51e661bc42c0950725c63eb2063c013000e3ebc038846f004a003401080eb05d2266a009c0071f5e04a40098fb11f76001c7d7846f004a01c4071899b2b763e942ee806d1f46087c005800f058a002412187470ea61ed413d833d0916109420784cb033a031a071c0131f6202440038faf08de002c038800f00da3e8c1628277004a) (q (ReplayFast.packedGroup 6 0x1a4c5a7462d8c5a216a635c4f118d54b2696482b8a68f04d48da532786122672635c64718d5414e369867306ca29a44458f6d0d82389e0fb9052879b0f347138f78a26f03fc89b4f519ea20922316d3270a9618b42db94830b92428411a933fa1962ca2316c62d0b922da299dc65f0bfa1d028bad175034e143419f462da9064c9c2e48c031ae216dc31782350c5a0e9c2a45339895218b2999c8050795300e2f485f5180512a631984a8a65709c48b986372bf14c9e33a872091cb04d44725323888e0f2298dc1890705451e072914698d719342868c6b1dfd4c5e1e2924298eb17cc63a530380ae016c0ee52f98a96599c1ca89caa5db29ec59e819b16b54b7627c906aa5af17fc8354c398bd217d461c52d38b7e2c7a968c0d52975216e2e4885a8a1f13c42878536a59f0fe47674cd599aa15fa966c6a103b149e65e59278a59344dc15d52b7826a1b7276bc5411dad4ad627886a8a567006c05e4d1f8d2e347a958c4f5034e2572952d33b16314a7e02c81dca5330e544605291a1fa05cc7ab4ec785723b1c15d5285803602cc702528388de103a285c1fd01d510662f990b4882b142c2738415198e1064882527f88fe452a93ec6110c1e03aa76dc6191db549ee89c8b8e9a3f1a4c68f5279822e218293ac11902853f6e0b78fdaa4e313dc29d5265816e13ec0ec52498da60e1291cc4f71df10566b07815913ed486e513870316d544a632b9128a427144c29a41c7838e135a381c2050e05482e82786c0a3ff19cc17d8652a3db005c36051bb856635f28dcd4f3070546c61858894a343041c62c5195a036494c2149244a31b1a4462c517d8a26184c362517597924d0c28988728ab3144428983670ab13f067e09178917319b445c5167a8820ae28b1cbcb03ad4566932840e9ad719343288d6aa2af268c07580ff2a01282e5228a0aa1e30d943668f6d21e21b02829c539036a0c5c829509393ee262428990d891171434445498989f2424a05fc0fd017d005e00b89889f07005c7c14855802e21520acc01702b10fb600b83ec85f7005c17d5153802e4e5a011c0170045454600b921aa297005c8c6512d802e5542821c0172085423e00b908ea257005ca764c99802e326262cc01718b1300600b8c009783005c5e049c7802e271a2acc0170ab1449e00b9452a23b005c8ca50f7802e56ea4c8c017132143ce00b943ca1b3005ca1b40eb802e03aa01ac0170069204600b92b49013204440450c9a1922da2522c13502622912864cb710be22dac5948b75162212543369150a18750c45ba4a5987762962859d02513ad10fe2f9843ea1271b2c29d5087a5de009a209c50d1bae104c2754d49826a3522841d54d1dfd41fe2f99400a08b53ac2755035802e331c0118fb0a0673be44d150198c024c321bac37504da0bac46850179ae251fa316d1730c5a21c2805c0170ce6115c82150018c023d6a7fbc4bd1d493fce145904905c21b027ddc4ff1f753fc61ad88189fcb180405b82bc9fbb181445649dd880e27727ebc01702b60da464c83869f7f101c1dd84970a561f343e3880f266e02d48b384d094cf299c7df46638cc619e27e8c0ff091535c63498b749ac713cc9774c4d8c6604d462640479ac6011c6b849c389e2270a7e5c2f315ed3bfe28695aa989b12ac9a38c4c9947328c410488b9eda1924278888a9387143492645e1802e270cab2827f1dfd0d0e33983410d7e0d6430283430c7217827e4c5fd25e13eee34a92d29f730d340db4fb7820a506a49ec93d02c93ed61fb91ec8673150c19c4fb3807a131a665c3090256498a314c6290c66332a7d8c6d3070d22d62f688b49f5f14743a3821389fe1814808420f826a45d2061c2130186083a7d6c3f72335233680088cc9173055418488b89f57136c4894fa38b7e3e8a7d4c0bd03a93e9e1848d7497f70d6c5fd92ac9f47198c7d14fa58c0e2c827d1c5e90c0e1ce26afc3091abd3e8605b8f9f8c020afa7cec5ff0ff53e6e2f78cbe9e971b2c7a547b38bee1eca374c6e9263d3e5e29491e2882f0d6c20b4f8f8bd2455a6ccc05d1b313e160cd907c9f0731640ad4ceb9f1a33ac9474f818cc6199c59b4f7785c22f9a7b8cd571ec3519484b4897912e0c8431a863b1f1d12ee6b384ba9ea3153c110857893bb2774abe80b4986730cc573491b92362c6a0e0cf51038206fc83c4f51800206f47f24f4fa32e452c0de90a887cf0f9c64583b118fd3ce627884a69e671c8473f4f31a03603cc9114f2d9f0a007479647219e6217143904f318a5a2dda796d38901d24c2a793c46b08ca4a62791c28f1fe13c86808836e801b0884028800c9e3b022c0488fd09e370bcc5394f158be644aa69bc49d1a6d3bde77b85189dff129477f4f0189f2075a77fc4a300693bde36586c09dd72c241798b649dc7532c0748dac923f17cc48f861e8e03150c30387009db321ac754857c9da7113ca8c4ec780ae093a75fc0d301aa14341b786c49d4717dc40f4c11920230447014e9188f210724c4c097131127f60fa834b13f93a0e07b8063059211a49b14e7781aa03a4acb422b820a52f4239822b2865396606980e7091d25ce4b986769c730d941a84e359fe654cc0684e1da506484c2ee9274801b003497448cb91960002703d2a30c2e48e26f3cde703a938160ea81dd09ea2f22701c03b01ea05d403b4de7aca2) (ReplayFast.packedGroup 6 0x132492e4329a1fa48fc19491e28bbb4a742ee921c996732cc0ba817320a908fe11f93f91b653b862c28ee12cfe3c22773c7e71d820fdc7e680011dce06fc82f4f29a1460fdc8554ee182e23b847734eaf9d5e428a773d07307ee41d2770c17502e6412c1fb904c9c0f00c41e74dc5a32e3dd40b991129b7b002c70283848a0f3f0c2838fe69b6749dc7c483fb2541350e23e901099af335c7734cdf9a86265a2c3cc5918e516168868cdf1dc1160e2c185850b0e49422c1d1df0b0647aa6c9d3af27160e126c4cd89160e150c5824d8996122bf45798af115f619547c093750ced36062d395d884a315d41284d3b9a763caa68bcd171e5135367c086788bbb17749534d43a5b64a8269dd1ef07ee47da654c0f7058a0bd43b286f10e9232a2698c6d91a53271c30146db854a1b6a68bcfb523e933ae07a8210879b0f346754cdf87ee4452668cf871e8217747cc4ccb88e214d264ec10529d1306e94b92890bba48625fdd24b2d5a3d5a5fbd25b24a617749074a579c0e4a824d8d4ab2bb245924c2d4651aae21ca4b0cb87080e2eaa48acb2d02aa2e22209c4f1082520a62e689148c4720a431148a583364502433c3b7193a3d1a2b1c659106620041db85630c6e45ca421c96104265982420d48b08a920b67878f731e151efe27a871c8f6700c40d947a98be6338a087c10f275a2ce23cccab5227233b21d7c5eb0bda337a087d3a9164218b4333830924c6043c2ad4311953604d460d410f875e1ea408786cb0f25043e9d4810f1642199c31687b30cee20e4421876d0efa1e645fd83af27522c84184862d0cce043c3d99263025613e4b3b81d715ae16a434a83111b111ece9d486670c5a34c46a18d3b130a19da1d7c3af2752043c59086670c5a19dc41c876d10861e643be8bfb16c50ebe9d4810f1642199c316867710721db400a83af27522a323d4c6670f5218b433b88390eda043c9d48b210f661efc5738cf71b651efe31686670cee20e43b68421153633dc60d47b38f66009c5db47b38cce18b433b88390eda1df4421879917f51ea69d48d512752043c5fb862d08422c82087d3a916420c2408786670c5a498c2adca8d026a2e4a1dfc6970b510ebe67b8b92868b37b415f410fa752199c316867710721db408790b316410c46333862d0cee20e43be8199068a4ea43e4883b0caa42d41d79339062216a21d7cd15035a36a2087d3a90f52199c316867710721db48fc8841021e0ebc1df86950d2e332c6c443af8be60eba1dfc5ff0cce18b433b88390eda47e442187990f921df4590905d046a3fb466883bf1a2e59dc6de43bf892a219c98f43af9082199c316867710721f249d48b210f7e4ce4188c3b11ae1043e42086670c5a19dc41c87c903764ea452b816d0caa1ecc4d98d931b0226c424a931f077e0ebc45286990ab6043c9e2831110592296333862d0cee20e43e4935102562c846c987bf114a1a5c9ce8ccbacee344a3d9c8410cce18b433b88390f924ea43d98dc526a204ac66588651371332e68f967717e921069d48b928f534ea4333862d0f52332cacc47a9a752350c3d48d4d1082197c4c3c5ff12f9261641c87c9188234a2420d3a91a62199c3168d510f6634ea3d4d3a9130e26140dd866714ae05b43168677107e210437387f526f634c405b87a91a754dee291851d0be61d1c0f386230a0a0b249bd4cd1892e3344433c867074e14f42be53cb812e024c15e53c79bda3c7a8bac03910791c5636591748627192c8248f770d810c4618983110e294f163e486670caa12549a8882d062604e29e0cded29de0afa69ac81b0d85095612a8d34a77f143480a53b38d2615048bd53058bd220520a7c5fd029e419a8fcd3051641332e6658b2099e31a4c2f585a894af4eb49d98a57164247e467853b3a75a4ecc51b4bfb9d7a2c1c5fd8b4ea7674eb49d98b20a76b17c45db53b38c5a199c33b88390eda3f8c5c993ad8c5a4eae2f493a0a75317a49d3c6932b9d422e15e908b057d38269e6900503b92f067048bc100414e86349947ea73b18b46e98a671b1129163038746941729145058aa0a6c702b40754fa982d2568c9e480d31f51484e3659212999f196c667518d86ca46322f0d0570bc1421e27d9086908b03bc42243ed80560fb288ec54d22390a76369829c9f7307d47dc4ff789f23fda98bc693164115362a693169e3b023478e4f7786923dda811c6932bf109de32b82768e57018c9b143798d9e0de2088c1110e5536be2f48dae91ab039446a48d38d26234a3a7c5cd0e9d3c5e1fc8f168dd717b437542198d2608621cec4250739109e175842687db00741f64f4d81f2408a6f2c0f71e990b4e1698de48cd7196c33549318d2e24c2895d46b22550ce6334833884673f9411987c49ad719246b5539b8c5a4e5e68e947ea72341242d74a61876e0ecc530538f9d3e51fa9c6c48f08a93f86057830c9a6f05547f0894293230db41b589909a6b34dc69a4d8f833206b46c78ba6a70f1b349bcc36524154dde27c95010232076295dc6a70ca61fcc95d5375892a169441c52b18d262ce2182c0d325610abe15783049ce339c457d53738cce2cba9b8c1350d2624aa087c495021d4dbe3668365068131ce6398384a6db11c42398f20a6d32c846229204a6ab21c49a9c6650cce33e293dd27b151135ce328864b2c8635ca9a6c6972697)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c42f586931a7a2cb2682c55b19e229da66ac55b0bd61a4c8d4455b96422ce4333855b249d0c4659c83111abd32f632b946e98ff00c40da4c67860a043a530c5f1177529665308a58977717cc63f4ac58aae4802189c6cb18cd08be117831294cf1b4c287499f8cb24caa4b4c66d1a6d225634a8968911b1a54a6b48258cae45ea3fec0cf22951fae2ff8cd48fb7583c84947b38d963afa3d5c7eb1f7106860f081a08e4f1ecc88245b183ba04645e44305860a1ea4316836510ca3dca182c7a90c5a1b341c283050c0a0bac5dd88650e710efe309904f08f211fc324875e860b1ea443283050c5a2b1436686c10cc20efc2d88d1d0cf116c63d4862d158a0c1436683bf0d8a13fc36086730cc2192c1a8931504da19dc41c87db0b62223471a8d8f17050efe36686c10c921b1427a85170a2a267c8a543058f5218b45628c0b077e0c14393836527351c9e3028c0b0c5a1b3433a838505d6582c16e940300460bfc07e815b066e198c00a88248cc70a7498d9500860b0efc3d4862d158a1b3433a830509ea180cb37864323e21c9c1b386bd09ce11e433187aa8e4f1b34301966f0c8a18b46828cbc8cc714d481a949b22ad0efe3d4862d158a2254301890b06ca1c9c33184ff077e4862331c8950f5218b4562860312161b34808925f0cc51c9e3d4862d158a2254301890b06ca0da427c8e7514ce331c27f867d10721ff43e487db0e4d242e36683850d82500ca0c863f12fa242a331c6610f520d94605862d1bc23bc43314de19816378433c4a6781fe55e44ae801b179122563d4862d158a1b34301966f0c7e3bfc3d5c0151979198e62a8662877f1eac605925b077e225453347ab9a3a302c58c8b1b16261eac58a514da29a4042562c7a9158a49427b9d47f0d2e3dca562c865158a4e8459c4ac590ca199c33b88390caa2b1453352638be21582930cc9905711e664328c330d2616a43cc46638cc62c7a1dfcaf3077e2bc292dc30906162c92778c4211de219e2928c7a924a148666059218a4a349ec58e523f8d9a0e1290ccb4b0d2e4d4c33c4229ac1e13e420a822894cf2e145338b92a41f17145814fbd9f7a5a5a900c3b3219147e604a809909d547de36586bf29ee268a8fac13f253d332e665853a89531f242544d158d2e1a4c68a4ccf892a333a412cd1d104947be9598e7492bb13e44ae51a18fe63b62673c4bf14ad20ee2eb90a08f5320ec673810f23de1ea436687bf260246828f7cad710764ac48d0c62d28fd20ee41d86670c5a195433b88391b4220548b4c6950d262ea24c3c5e9234120ee41d8ce7021e197c2ff84f5261920ee673883b002a199c3168ad7269a19e241dcce70cbe261c56b93a70c5a199c33b9169107619545c28419175145a6673810f0cea45a28d0c5f31a2545a6b0786d3060a270c2868c6b18ae32747d89249066e06241b3950122ae237422b916899cf18b48d087a9256247bc33c866519cd47be95887a914ee18b469e91a9988a19e269ec1351a791ea62f487a8a34318b433386771072043c32a91a118ea41c433c86931a2a1b341b28ce9aa5e33a2567c5e90be62b3a8d0d1a10c5a199c33b88390eda33dc9028a8ca3432c842f4862d0cce4c5c33c4bcd826a2f3467b5191a7562c828bec51301d529465288a6a8ecf0b1c1b987669ba3374457f44a989522052818c299206145e651b8a1d146a09e451151698bae15ea564c5e915910086a6584e50041362e0498d8aa28b17a49da4d8b8a06362a889c9eb05ae3d9210cc6050431337e86487210bb2337a7f0c47308e21b12415ca8f170e028458446ff9516181c546414f878a053a35bcc770ce61adc30784e11fc2410a270c51709c24cb407546b78d9a1afc360851509c24cb48c645dda43a06ec32486bb0d6e20ac93592a70bba073416a91a7207e03c437f4cbd9ee6302c65e4f7396862d2c7b98b40a1f339a487350cd84e23f7c87c90229f5f1fbc4108fae855f015c1574727911a1c9c5d48b7d24022e92446cb8917262de44468b8a9b5f150c30384071b5d376eafb8ff298ef1b341b38c76977719949b948258caa2092375c54303361baa2d8cb93176e2e145dd8b9f077617dc2d84d53969e2d345228b4095d3376c57482071aa53c6e78d8a7aa1670bcc579508182d6063a83ac369036541b636691a10709417e36680e501ce0da48be50558b8e158a371c5410dc537262fa8dc8a09b271c97a4eb98bd23ae2825d33d118d40862f4860720453f9e8ad845a9f9b4cdc9db44ada4da12b27e0cc7d0c2536560679382808f36540234fb5880e18927d6cfcd204200027ccd6732d013e1e3f383f91d813d9e34b86931a411c2638482530d813d1ea328d570d853bf60db81f503ee1b0a4c5c5171315305660a906d1dfa05c48664f3591964202772d4271e6937fe4cb90c8947f28fc4448a3c85a73c2c8bc91a922d246748c98dff07ee0b4a66bcf091f5a4642659c8150d361e443c28fec94bf3b949c84229845203aa21cc6d90a5210e427345078a0e5a2414c8fc094b732cc66b8ed494b3296c52c8a5e9b6b3d1c9304d959ece36546da4f738b8a299a6cac3b1076e36527b3c3b3076e35fa2e4c5c928fd3d1e7b383f724cd378634a86971a3507be0f79144816b02d46f085de9e832b5415b44c98bb21c842644f2b8126026406780dd271936b6a0c8dac8993) (ReplayFast.packedGroup 6 0x10ac231809101e2330c066820b046e09bc17692c6a22b0e3421482d908620292285c4710a15443688a912307ea443288dc3ef208e00c40b3911e9e6b446c3459116919b233465748cb91963cd28bdd12d2485456612590091c9d45469818248a26b500c1c2430f86160c3c585414f8cea053c3d4475b8cbe1b343ad512989f23012880c69b23fa19e2116c22d26211a3e338868e9f23152c2e6867113964d7c07482e726163e42874c66f03da3db436485ff21b20e044c1874ea1b30d9436084df070933ee0998cfb0eda1f24190863b246d435632d90709e533ca45af4d9580323652386c247048a00d2112c2250e19433e2c584692ca5431e034809108c21e92101c0f90532511410182f4a1171b441c2503582d2059c06994c088bf1734850440d88be1032782c05f00b2422a66ed03507ea0fec78242338bd6195c52a8cdd10660e9c11a880f0465067624a819c88a71dec823935d08a5429e3698fd2a13b17a430d509b846a24c284ad15926153f4e32f8fd2a12704d467945898cb6162215ac759056a4b92832c4552896075c05c4ddd8b325762079c0f31bb9415689c8b68a09f33dc5b445cb87f2172a38bc34b2b6d0f8e38b87a10966119c1f18e3a886f2f6c113429f886e0a7a778c40f25063bc2826cafd05e62d6281fcf3f242e0fdc908440d9bd210348b25035a31e0fe4781503381d2503a785d193233a0fdc785501fa2b64412703c01b1c0d3f5e8ad841a9a7b195c69e4fd5966605545cc4db3820614ea12ecdb30fd21a0c12e4fd38bfa4afa6eac2db1bd116ee2dd8dd51bd13f062398e949f7341e4784817121a93ece84e8ec907ee426a7c9d4ab2bb21afa7b9c47322c93d8e35083869ebb477c23391e692a7196c4a9468f8b9a1a3a794c2f316053bc623d85369d7f28741798a249cdf38fc7374e959f8245920e0c1c1226a07047e990649ceb17cc3c54e6f8bfe422a730cb6b0a022db271fc5ff0a9e09142be4e3589e64002714c65b1b1d37fe303948c9bc31974364889e8a8f21246e487d30c0a151c9a7458f8a86163a6dfc9331cc136de34a850120fd363e2a190228bcb39bc2f246918b821a426c4c5f50bd22c1a69ec6590cb6322a0e5d3310395337e57681351b6d336e09a8b94983b307409a8a9c996f34147a04cb18d6e45ca651d1730c6e44a262dc0b1020d30fe590823b160d232e00088cb05324252603ca29077628aa270c4e11439295e7948ece932f1a7c1c348fd876e31ea466c5b9196121062f890548bbb121c1e484bf0bb920f611d8ca3255d1a463488f8e8c7b1254334863c8fb708ec433475f8ef6215c22d46b78c6218cc6b8921f0b8e2332348ccdb06711776023927689c308ec50f44c987c2472a221c09701260aea210c10308b9105600c802d079e30fa1efc097196d0e960f5810e86af06a41ab41eb8b8a07aa17dc649082907be28a8c5a83d7156c69e84fb0d9a0bec30090192c4e3d7c32281eb0d9a0d941d28f6d24fe1b020f5c4fb0d9a1804b139019016e19d42ab959903b204646df883d179207ac73f8fd7099217420f5c37d1bc107a60f481ef218d07a60f481eb22010bee2ad8d3d0fb60f7c1b3836906ca155c12582fb0cea1b341c3833709f6108435484e11ebe06ecad18443061a02bc8c6936d0bb9110e1c381890885177625f8e9489c31b341c384fb0376075caa18c0708870e1c0c283711b1d108633a855b0d9a0bec1c3833707be0d9434883690fb634f427d85570bce1a8c221830d03b204f40c281892686108433984c920da111c86485d919be1c1c4cb44c98a2a183c92f444387be156c69e80af231a110c22684510bce1b3417d838706ca1a443ed84fb09920734270851508421adc3af44e187be0d942f39396899319d419b855b0aae075caa181850bb2295c23e8dfe85f7155c1ef86cd0ab634f427d867506fa0bec35485d91cfd116608c87fe85f70f7c1be87db0cea155c264855b1a7a242c1ef83650d4653cc9968369015e0c3408c9343020a50642f382eb0d220d9c36687db084219f433982fb107e1b9c7ea860524be13842718841219d0f7e36687db0ab634f427d838508b202bc1ef85e705fe31dc210cf810ab60054210855b002a19d46c444218842315433c43df9ebe0f7a22cc55b1a7a19d436683830aae1f6c19b824b070a0bac27d830d03b24c6c47e813d002a0a1c22c85e728064d0c33e883f0dce187430286c50d82138c33985d10bba474a22ccf5f0d861b040fb82dd21b24d0c271845890ab357c42a4dfda0d21ffc853483dab3202dc14683710376176441e4de191a23e8411195149b7f30140a3801d211520f60b68dbf24ba4624920901f030e079441e80391eb936fe0b681850312469c935903f1f2607948ba4d8f9c5237f47258fb31c7d242e09f90e88fb7156c69e890b05c302dc300821d0ab21f6c29482e10659242e2ad960f0cea155c0138d8f0a1a14442898e75015e4634075924918ee0b742e8890b21920fc46f6844d08a20f326c7d60f0da6331c43d900b0906161a3edd60f198e21ec241904285c313ec05b81d903ee1804b07915109c6234492482e1209915662ac82f70fb5357e0198f629a7b0c1411a8dbe8ab3583c4fb9249138635f42ac4d37a622509467a4d05a9263012678c1f7206525764ae91ef2685335612583048ab717142ad8cd51a0a)) (q (ReplayFast.packedGroup 6 0x5fc87082911e3e12fc72a846123ce12cc5b583f923d21a1c3544461a3c6029c97541e9890e478a088cf1f05de11247fc843523c21cac1fc91e908c20e3c088948f07d1044678f80ef0072109402e87a30df202940dd81bf1d9a44ea06cc05d1caa515406c8ea926ba152c3f986712231036602e83950796515427d80d900ba51541ca83cb004204445e1813d005e0174a2a83950796008417781e90a960054144958128f624ec51b41e980ba51541ca83cb0bfa39543f985790b3a0fba088c05d072a00d40a391e500ba51541ca83cb004206ec422913b05de029c4c1899b02fe479c0f48f1f21c2458407a811110aa334c9ae84bf0ce24be242ac6f30dfa03d4031808d084a0bbc05391ab07da292c0ff81611ff2475c8f584492aee0bfc79382c10199211602e9455072a0f2c2fe8095023244b476c805d28aa0e541e585fd09f6073442b47f788aa512c36b476185322942395d18712210bbe17791608deb0fac8ef46098c1247aa2d1d60110a90f0e5e590e085df0bbc78f816d0723029c0434141822e1ffc8ee803900e6248c3bd91e325b62f2c8f08141227606ec88a42ef80e605d484694570de90b8e8f28291830e4012126c4812275082e090816a84070bbc1e140a7814e478a0a9c1c326fa32b2079c18121c1029e07f81031ff23c7c1c88a6b040647ac0818f1f22c203fc7fc810523ae03b406b80d50dda1bbc37886f904161d84171908d0522029c1f591dd07f6054c8f440a79e3e018c01c808b23be248c7ae83f900ba3d3407991e923b6475405391ab10d2511421281bb037e4c74aee913a814f424c2ba8425049a0a3405342919e3e479401c85290b46477c49183f900ba47a4243842510d2029c8d5828d052215d412691d48b47260c8ee8ddd07f647a2105c20b23c90bbe2ab90c88417080c8f581031e3e458407f8ff9020a475c0678e550ec20b8c846872b05de478410591e7130647746ee88c10b4610a400f90c922f62d9a177c10523ae03fc7fc916102063c7c10191eb0ec20b8c846877b0e55082e8b0820323d61d84076810523ae03fc7fc81031e3e0e44171908d0de61cfc376806301a6012c16382c323b64754177820b037606fc89d81192bb50bbe08282ef23ad0b8e37786f903860454661884523560a3417191d48ec3079c0f291e70d7a476a395d1df0de61cfc1c8820323d6040c78f806322c203fc7fc810523ae03b4069872b08c23d748f085290d7a05748ed913b06e65322395c6ed01163d348ed86bd23ce0f8c870817f27490e460818f1f22c2034c3b0420382063c7c07f8ff900724584076872b0406479c71b8923072201e40b686f502ea4fb484643919c6e477c234820323ce04148eb82c902063c7c03180ff1ff2022c8b080ed0dda0e443fb81e1227538de10191e70e56477408291d70592040c78f806301fe3fe401c91611fa61dec8f0846508525adc89d839114d5080e8b081e701fe3fe40818f1f08d603b408291d705921cac8ee80631c6e1bc40698fb71246080c96d877b23c2540c146935a9fa7040c06b80d302da52cc37a4fb79e3e4584488876182da3f4a1c8c6ef0df21bb439591dd020a475c16481031e3e018c07f8ff90072022c8b080ed0ec23d343fb91db03c6438408f8fb7085247842718391037206ec4228ffb869a47527dbc0a7014a0a440dd95dd23a91d8606980d5019e11a423291df23c24b9c27189c7261d1cae1f591df08d204148eb82c902063c7c03180ff1ff200e4045916101da034c7fd8e370de21cac701816d1f6e1bd2101c08b1e3e018c3fb87610e0a1be401c91d72356080c3954ffba2c207840f1913b2b4643827e9c6f502ea3ede9d2908c9def195cac44e218d9219bc8b294b90d81355671086a897cf197436487a6949b4d6c5e184a68ea7076c136906e86eb0d6c1ba468d9a4a38fa1e2cfa10ea623421afc6710d1903462ff80210cbe163483383c506be293434986a9089e0af413685e901a2203c64488328f8b2a0458a812f14550f16850864720ce17fc2c68c090cbe1f1435483c5089e0bdc9bc8c468f8b00840a290670bfe197c3548fd3088a2fb483c467fa1ee005c77b43c78a8640821e2c6a9089e0afa16bd12717cd09660b68a508043197c44f959924ca04648c780211fca2344123824517823b8c8c7802111a23f948199265012a4f4c1239599023209145e08fb70cfe44b438683c50f8a02dc12c8023262616d42a68f9d0bad008633f959924ca046404a80b70cbe008438683c504b21f148ad834f1ff656da010d59924ca046404a918f1f4200841e3912d01960f1401a827f234d00867d082d724ca19fc8c7865f035a008456a467fab32499408c80950cbe19243258647198a464c88e867f1aa9469e9e99342a32756649328119012a1c342a6867f0c8e331432586490cbe35568ff85d69a43043c6aa8d1106b634828c7c65f09f6406269bc65b0d2e17cc6b6869b276234da30fc3590d861b0427f8605268a0dcc30f4375ab3204ac988876b0eda4ec43c883752949225e32c88969a6f1dd469b4e2d893a22420e5c12f1c5a08140e5518981ea5212891cd050495424e2ba83c89e672bbc57d8d751439282e5058b689ab317a42f98d58956f424c55b480b8a1a13dc36586430c7e13a477f86c303ea0ba4215c9c718ad0bb62ec8f3284df138c40542378dfa) (q (ReplayFast.packedGroup 6 0x477a03fc11100fe0e42062c073023e477472a80c507f6248c8f4846f07e216642ce91eb081e0b5416791db1eee4752062c11f00e6479406282c100aa42348ee804902220bbc05380790de61cfc0c891df08de4b6c01680eb02a6063426081410376282a0c8c2ef018a0b0407991e108c653fc2c094f70c11054e07991e103e6368c0f44139818a0154846811f23ba012407991e105de04e487081531e3e06448ef89230399064616080a708de4b6c1f88b6b005a0feca6391e923b6166416a91ea82a704e4870815323ae47940c080de82a7029c16382c30592476c8ea91eb012e151209cc0f323c201548468cad02a63c7c09c8ded1ff1054e98486f300aa380c846411f82220154846811f21c2054c65693090de64d647018f1e82a712cc37a411f82a6080c07991e10222118c0f3809105de39549ac8f1f00c603d40c8913b03e608348f491e507d6047c8ef84cb071e3fbc0dc824d2312431c28d850127460fa42c085d70d0e1e9c243424d812a029c16080eb08e647ac16a82cf1ff6476a08fc3eb23be4d640c8913b023e03cc8f093591e3e03d403182030222118c0f3809105de4624382851b0f6a285c2128486823f047c0f9809500aa029c16080eb08e647ac16482d5059e475c8ed91d5069a57740018de6841b0fe437a41919e3e015484680f323c204442678c1082a7080c8f2824d227602540a981f303223d4c78f419181e64784088846303ce015484682ef014e018c01d80f500f21bb437987a10f36012c39f82c1041a03ac239846f23d6477c1c78d651e0e1404305841082a7044402a908d05de43840a98f1f007603d403c86ed07c61bd20a9c24d01e647840c88ff90892054c5b5424da3ca044407991e100aa4234177810d099e12044808f1f0e52020438d818121c238ec37a420380aa42340dd81c311b23fe20bdc42902f504468f2811123cd068607880f5278e3fe2088c0a723c611c47cb848e81e71dec1268ff922c2015484681c323c606848ee804923ca0bbc088842501e63c7c4918202849b093421d91e2849b04448f14237811a07840de91888437132c21141a18342478a0f4c055211a07cc1269160839b461c03c4141828245820d0c4350221064602a908d05de43840f18139032210941ff837f0dee146c3cd907d142e4bf48ef4191a1c204e40f18055211a0bbc0a991dd08520dfc28d814282a7438402a808107d606448ef8d5d19b1050e05394950912338209cc1e300aa42340858065038603c4020809105de029c7298e57195a054c38c871b2612146c37c87110e7a0ffc09c84250852477402983cb09120e248f382370dbd03ce2128403086a10ec07991dd1ff21bec37e86f9011603c438d873f034244ec7e781428343015484682ef021a21440d08d9f109a43840c08eb68287050c0fb84e310d906fe65690e08287477c0348055211a0bbc05391e71eba079c052870514a60b0487081f322a50506177851b0a5208340f391e6822311b4053848a81e70154846842508760ffc7fc40d9821612cc9398e3a814b12cc1e1807f896603cc8f2405d830252ca02ad1e501b201fc052805523ba01741ca945518de13dc2fe875e80ab044405380d913363c7c0528ff9007203bc28d82ef23c614a48b091e703ce05048f08463071a10a40a1913b039a33ac02a81bf0f6d01561b891e100aa102c265826503ea476c1b98bd323ad0736177873d037f1bc45354143837e44520a0c77b00fd04468f180a701b201fc72a852f0a6211bc09486a8814b0364053805504be4f643008e550db2478a03fd1e323be029c06c8055133614a48b091e700fe4774052817f097a438425981111921029602a88d91ff2017406c852923ce458429782ef191e49d40a18435227604748f081bf099e284a03fc0d922c214a48f380a713363c7c07a91df05de0fdc01f80790dda0f8c870817f279101568f1805523ba01fc7fc9161039a44ec0f080d90376146c17780a71caa07a478f803f01ea083439e86f100f2248c8f2846f0916113436c405580fe3fe48b081cd2276078402a81bb01b2478c1f580a526b23c7a052c51b05de395407a820d0e7a1cfc37880a5235607fc8eb91e5022f37ec36c40a591ba112472a8f1105560ad48eb91d51eba299203fd1e322c20b8c78f80ef00fe477406c81bb0a360bbc0538e5523ca14a436c91e7088e079c1f583c9041a477c2ab85710e7a122c8f4862d101a11cc2c185ca80ff0a4406c91e500fe4384052821b23c5029602283a70376146c17780a71e3e478c8b084dd0e7a1cec37886f91222029449184252ba901fe8f280d90376146c17780a7022e05fc9f491e700fe3c7c8b081e7041a1cf4378814112210a4607891608407244407794c483d3086c8f240d9a2c207a405391e513363c7c07a80d923ba00fc17792f3028a05fc87091e325b6477c491838b00f22dac37784b30f3a479c2448425040507a68f191e5014e086c78f80f508c244ec14881e90dda1e6c9758487091e24348f3846f23c2477c2128c3683d303648ee91e504363c7c01f82ef03d201e2148c0d923ba479410d8f1f007e06ec177829088c303648ee91e504363c7c01f81bb05de0734148cff90522029437d86f103d22442148c0a7084a10a44f692d122a647820f4c0d9014e248c97091e281b3479406c91df03d2478c22384450982) (ReplayFast.packedGroup 6 0xbee072861285ab14348b282cf0a1a1b2c36280a51dfe19246eb81f505aa0dbc278850d0c9218fc62b89c30d9610e473b42d58a1a45940a586cb0d8a029477f86491bae07d4ad184f109ce315c1b591530206436a15ac50d09e211b423990828297315c4e184f10296120c0d386490c7e10e20a5c14b18ae0ad477f8473034d0ad662b850d09e2192427381b3a5e644120d3c0b90c263bfa0a5c9c318ae029428684f10296192431f8d2309ce11b421c81a70f66122a0d3cc5709e2143432484e708da1b2c35c8f7d077d065670081919d1e0fdc744414b817214348fb40b5977a3ae459c8cfd0672202405a40a5832a052c286888b0d9613c462b80a5032245343628369231a21ec15a4191814a315c0ca888b0a1a13c40c880d310f60ad42094191832206540a586cb231a0e120c8cc5702960b74a7240a598ae143436580a5249221cc36282dd020a0642052cc57138606540a5850d126e1b2c1b4918d06ce455c0828fb1031202948b28336814b270c49b8367032a1b2c286836922ae315c0a5918d020a3ec40c486b9059e13c462b814b032a463407f81d9034e1394286887b18d604140d5888b0d9619740528653003a5a9a0d3cc57029606548c689c3126e0d9c365850d06d2455c43d81051f62062463c816318d6040c0d581bb06e213c427382d520d213140a393d11dfe2304345801d006e20442bd839704b60a848cb84c71ee906560a5850d11161b2c27880e901ae039c62b846d09063f8423981952089052e286888b0d9613c41e1814b07c6139c0d3846d18ad069e0a5893707d206ca0a5c3c30d96143444589370ab2331c0d383c106ce0bec8ab8c991f6206240a5866f066d0ffe8cf919707ee3c3a0a5c50d07fe156449b8cc70786069c1e083670d96222c17d915719323ec40c4814b066e1b2c278865d196d0ffe2ac89370a1a331c1e181a707820d9c365888b05f6455c64c8fb10312052c0d584f10c86192484a8d05098a051c8fb82b70d16007452f42fb89e20bec9b643e989e2202c80c41b389e21434365888b07860f8c273841d006206cc0698a672016161a1f1c649094a41d436143c38a1a1b2c2788dd709d6453425192c31d210f0636592491fc232621d0c341077e1b121c8c92b1a150e3e70f8d78871b11ec6a143899f2239aa1afc5cd06bd0dfe734936105710bbea32838485c745947e0853285b31b3c337833f247214d216ac66f09890b3e26289c2856b1c9ca754291a6a25a341d88b6a84cb1b0c5da865284bf0c2431e424d97b215e2101c20326b65362114c66512e5080ea6c92e3040508363dc857c84070e842be41f38bf620c20f4c363070907365858af104762cd20dfc17f136d06f62708a3283734f248b141a1826204bc621410d83b20b2c07f810c832b3c844ae81918c9208a20bdc65f25ad054e2a5857729161d3a0a1c14314ba17c40a94141846a05020a9cc4919da33e479d8f2f204a2ad20a1ceb3028617a42f88c328287297433380b7061a04ac316924f1d65029ea0c80a6828313ec05b87531fc904e665588cc823f17fc088c3811cd61d3c02f93f881e727c408882f3023e03cc57e8665240a30fa08fcf290223044407982fd066a399452e947e822f13dc633411181e60cd490782fd0b8a3ca473285c5166a17d4ae740f385fa3bac1259009066a46ca062c6350acd02e62868eff05d221ca053c6cd05fe31641d440a5870e36f4198814680ff496c190407984d619ccb2140698d9a23c202ec69f2372265a02acacf154624c455d404d869a27aa025d16123c64794062811f23ba04440f380f323c2015484682ef0172013403c8ff901e210a41ff817b0df61bdc37c85010e36012c0348cad00c6477c8708f1f08de07cc02e407981724794062811f0222079c07991e100aa423403f91df0342431c03c871b014a248a03fc0a723c901e60628055211a047c8ee80490222079c07991e105de068486393a30de201e2026c04d23ca031407991e1023e47741c68055211a0124088846303ce0bbc09c8ff9014e477c0d090c700d24e8c37887b508160ec403cc0791aca01fc78f40a7814e395408b4139871a10a41ff84310815045e96d801f08de217c086c44d025255e2034c0c501e64784088846303ce024403481a10e0902e602691e501e6478408f91dd071a044402a908d05de44ec26789010e521cb438d87bb05b2109421483b11ff2120478f84cd0896438478081431099013602a908d023e4774024811101e64784177804d227604340de84cf027204ea026d1e5023e477408881e701e6478402a908d05de39540a0851b02f63fe405c80f501f23c7c8eb804d022d02e61778055211a03cc8f0811103ce047c8ee81410a3605ec7fc91e501724384266815282f710a41bf4153a3ca14bc28d80c500aa423408f91dd009203cc8f0811108c6079c27f809105de3c7c03191890f4a06ec3788fef00f2139c49184a325b502e68f281410a5e14c428d80c500aa423408f91dd009203cc8f0811108c6079c04882ef014e39540858fdb02f64e4c0dd8ff90966477c96d801f01764bbc05c4141a3ca031407991e1023e47741c68055211a0124088846303ce02440538487091e109423791df00d206843d287050e361e7c37c83c107fe248c7fc80a5899a02940df4139832a2402062c0a70272031478f807f207a)))) (q (q (ReplayFast.packedGroup 6 0x545118833101e45e41c083a7077a10aa24fca05094228dc349849e894317a451b449f893e28aa244ca2b145217cc2448a05146e1a4c24fca2109234c9c50f4489945628b451485f3146219642448a370d2641fa244c46d0d9228c42448a2b0cb213fc2808d4522ca28bc1ac86050f7e287451b8015144609c47ef863920451226515865908da28b424484810922008450e8499146a1b243378df717ce1d6c05a85b71446289434b8546893317f42a586710b9a39ac1c092f9049a3d42248c49108d912262368489092312442e68df6892328b42368a35136202d424383e1251512265028a2b145a11b42448a35016a1a4451b44898bfa39ac1c08235074e3bcc50f44818be617d45148021143911b651c846d14521ea411a85f3147218bc50f446d943e28e45159139140a00843ad833b09860bf475f922488d72c9c1038a7687ff33741ff44639152275a0c9c4fb03ae0c34ad1819287d3195c1f444618c8635aa16bc09705ad117e0c09034877f039c1df443b8b823e3a19cc6d3067110e60908166886b152c22f41ef89e607ba218c1f50e2d10ae349899e8843389c6b044138cb212a2208c0971b15102e0c2961887d317ac9d943e38b824aa21e1c6d30cc504b62f6812c878317d4aa543bf81d24db2128c05f04a10ce606987fc82b30cc425e8158838b04bc0e243158b9a15220a0c5f50b9102e6451830b02da32245c684c101723ccc0a088a30d2e0c545ca85f513710c564518697062a2d5c2fa918a862b2cb43818a810eb637dc5c98b8f0b6e46c20a0c0b902da13044518b8d19121a5c6e7918b13722d5c5ca86d1062902e60b684c1114602e40a0848724aa1b2419b414191461a5c1858b8d16f205045ca816d09820c5659681550cde3d1c243911e828319944dc8c61092217dc5408501171e1efc5c540b9861602e45ca8665257231844d58839150204ac3b6877d02824e7a05ccb8d165a1c0c6f08a80816b2c445b580b5167e02e419c8a2681734324588865b059e0c546b886c901722d4c198875b26420e1c5b385b705d6126205cc3bf16de2dac588865b059e02e427d84f516ce36dc5b640b986e20c543648b11016a2cfc32d871d15ee02e42fa912f16510efe05a8b3f1622196c16783151ae21b3c27c866f21921c7457b83bf0aaa2ca47f88b52877f0b3c18a90c90d9e13e438e8af70bea2c4405a8b3f0cb635c45139613162204cc5b4433991462da215ac3312cf502d65948b75062a197416786c906722d9c58890c916d60ad45b98543077e02d45b68dab24790efe8648b11062a0ad45b98b750a862dac33683090cba0b3c364833916ce196c5b780150f7e2da45b690c31cc212544464339a10e1e4c5b842cf877e2c4453e833919920b3a19cc3bf162229f419c8b6f062a0cc490d8b28877f2da4588833916de29f45a98f4516d50ce65888315016a2db45b5849d14fa2ca482790c9062a0ad45b98b291ae21dac335854316e90c565bb82d5062a08d43d490c8862b2c4499f8b7685f7195488042d5a1922ddc58882d50042415453e42d596ee2bdc31685f5202e2dda167cb3f16d635245b442b58b9a0a8c73585fd16ce152c8508af70d4e15241d38c03165235c4588865b125623ac477812b0136077453e42a38b9a3e442a6811f26b50a7e32d8831112e4cbc1d385c3064909d62aa837884e70c5476341b38a8622d20cdc2fd2469027e33885cd25f215ea04ec4070bda066c6328f13262207943b8876b0ee6203c99b93b10e6a4af426a953b039218dc24f84a104e609d404f809d0bbe11ac9bf41a78bea213a0a5c14b0bf208ec17982a30cb64bfc19281c31a4d052e11d85f91205052632f9690823b14e490440b99f962d4a052c5ff057901be9e680872c961082027d09f0d1642da008c01100de4efc308850d0d960d0449b804f1bae07d4215404f8c86004403793bf0c2214343658341126e13c462b89c703ea0a7c2754011802202d428686cb00de0d044e193bf0c22115c33980a5126e13c420981f501d60cfc885922f18ae040c86d84c4802302d403793bf0c22143436583411386115c33980a5126e13c408e81a7029613ac27381f50ca203ac05c801113b20cfa008c54b0cbe052475481451db23aac435804f02da06240bf85fd0bfe319c2a48ef11dd6166c91390ef1e86488480680110095069e278850d023a01bc9df86110d960d044e184570ce6029449b8c57029613ac27381f52b42190c075833f004603fc0d6886b056e34c20a5c06f18ae1b2c339814b0c86194414f901e829701bc9df86110a1a1b2c1a08673014a24dc6eb81f5067e271c3c781b2801f003c46585c7116102d649b806f08ae4efc30880b501d6270c25e865d0ce6315c4e3810318d624f40a5868b0b32173486483c9034e05145ff8e2f1f65069e03793bf016a24dc339861118ae271c22b850d082602940d581ad0e29052e4e184bd2642029419940b9820a315a05ac06f0d96143c28684f1068207d42758ef90cba0a7a037c06f0a1a315c15a8e9480df0b5462b82b505f60b5462b84f1059e052c15a80a50a1a02d405c86490d72139c6eb95a30bae01ba05cc93718ae0b3c278814b056a029428686cb0d8602e4075810306de442c0b590da816b315c15a8647034d01be19a84030c0a1b2c0c6810300de565c41b810f248643247fa91030169) (q (ReplayFast.packedGroup 6 0x2c4c5958b8316f204cc2c380b4808b094ca048331029617e40228b1301ea5194ad1843906a62d044518b7881eb0544a048253008a17e40a6833106e2435c43281b9051a2c4c1848b8111c2238c336814b16f212540998dc320a21c8c3bc87d5104241a40bc8943065e12dc25c963701ea07941688467221e4d943d28f17076e3c9430e41b997022c4c1258af90476437a022c25328120cc40a586d1008a51640b481b9206a0bbc07384f92bda468c7c48175216d01160a681bb28120cc41b8829d06fa0ac402290df05864f3411e404586e250241988253029a0df402294770479011614690f5037603540568fc30586437c9af90e7058a1d8c01b8045049e434c88742c39f8643d411a93c321f20ada158c14d28120a741be90f503760dc4125911f21be0ac407f8fc327724f0c16190e71cd243b2158c14d2812447c14e83312c56094c15892d1091a142c7b942b184a6197430192dc853b50240a682530662422c14e9419223e0414af6823d09f24f34a4081dc853b422c0a6940906620be414e8b1d047a052ca40905102662e3a14ed08b05f205440a694090662052c2fc823d279a3b14a408fc3221e5944a8083bb08522e2c1c78b8c847b5024198814b14e2053412990692c6e0e5c8874151829a094ca048331029617e45858b3502a2135414e908b059a08f428390df05623d6a14ec14d28120cc4129815116560a7459a42cd829a502419885f91616135486b825302a20a340dd814b06e2422c88381e50a0e3d6c15982a91f8643b407880a3059a1bdc3c383608a0f13d427c8b31165a2ccc280934912ad13560a594652b4610e41a98b2511462cb20a8c24b039a437c0b3801b1f510536a0483312c56094c0a585f90da2055459a8b2b02a2092c0a680d301ae452c14ec4d50ab22cca0a6d40902a2239c198814b029a51dc9e88a7082a317e4a0483310296054414e85590bed0a7614e85f928120cc40a58155029a041407f81030a0e1564578415184a650242fc8331029605545958b35029a3f5426a908b02a2040417c81cd2d110546a048d3d0bf20cc40a58155166a094c5958fd509aa054436883710c12390421f4609965606ec0a5816f27aa18247c48fe1091918267629481214a0eec59645f782aa05340e6968922ba52040b786f289ab17dc5858df70cde0d942db8b2521aa3eba129c65d0da250243048331113e18f412584fb1eb617e40dc814b0cc61bcc36f82530dc6055486f90ed15f6435ca04833102960a3c14a90f51f86530c22684d48dc7092c59c8b2515e2073413891ae84a7094c143908a8dbf1b4432e9087171d198e0958a47279a0c3231ed409066213ec2fc84950cb21b4432e889f1b1218240dc814b0c7a1b7c9a686630de604cc5858b21163a2c343368ef7061e1b8a379c24b20a242240aa81cc8dbf1b4432e9409066218242fc84fb0372052c84387a7163a2cd44fb8a4709fe22e2331c12b11ed18f627d83311c11182636887928bf31b4430485f90c7a1e4c5cd463da8120cc40a58b890c1217e45cf85e9162e2cbc18486d10cba421c2a08b45149e2e5c71a8bd115f917e6304863d09ee50242fc8b9b0662051458b814b171204cc800824b15fa08ec844463da8122c5c198814b17122a0c0a2863c8bf35024198814515062c5c0a58b890bf218f631e8b988bf3182427b85f88c13502458b833102962e24597860916f518f6099860b840a41ea304c30916d604cc1d891b48bf73ef48af45f98bfa3d6a2e5c3c9079e01647cf45c982ce0bbc00d920c834328240d08ab302662a7a2e2c5e921c5170ea35887c8b3b502419884f9053a075c75b8bcb14e1161e0b681550b070f8488d9117279242b22b3c8e727a1156e94592a30b1647ea2a4d29525020fdc7ca45478cb6448217dc62d05f62c8229cc5990a63529c8b2450f96c62a341038bb088d711ac599450d85ba3752272c99106a1138e52d814a834f1a5c0d344e197f602d226ecaf905e62d5226ad11f02e63e22266c5f50f1505c68688f0302e241ca261ca5517250bc61db82f0895304cc44b44a5a73e2d22250c5f30cb2561c96c86e70c3d127e3539246854717a46ff409f8a96173463b82a30af6027c1f6938889231a4c98244898cb607c4498869b05d608d43c28bef057112061518434874b152c04f42338f8a04c40998a74825f22c41d983b714b22b2c0978c7a829708cc09583bd1466052c51485f70cae28ac6038e2f0f7a28bc27a8a370d2652d2119c3bd1466052c51485f7143e28ac603889682970ef451983a5090228c4367865d143e0ef4519814b091228120a5c481146213dc367865d25de12045188011145e1a541198a25143e0ef4519814b1439120632e8a1f077a28cc36484810913421c6f08a23143a06f424444818466146c5f684a1093e08cc51283bd1466195c6774233877a28cc1198a05090228e42528a1d1c6a28845178a2b092217ac51b44918d2a1242252ca1f077a28cc11d8a211d7a1dd42fc86570d36127e3498a36891317e4498448184660ef42ad8a32874b0e9451c4233943e0ef45198a370bd608cc0de80271262288a119c3bd146628dc2a08693046618b46f08a3888db13e438e43bd88da28a41de8011145e1a5451680b5033a28aa236d33b077910ae34a948c877b28dc244849f0042287424085fd146228ac32c846d0d26) (ReplayFast.packedGroup 6 0x244045808f0112068402681af047a401c78e909718fa2f24017828a847b52b40d781a10112197411e88ed0cde378484b84311fad08f60d7804d0342277c8b241af809a0684044808d0116023c0d781f703fa3c747e389df1bd106be0d0804d0112264c337865d1e3a4d0cadb8127005e194c28c808b0122023c80380e908fe11ec38781af11f501365f380890116024411e808f200e09fc78e804d034a06845f1423d834252ba0d7d02d04ce3ff20d0c65d0d9208f2044c65d0d9208f404480b7034202340478291035e26a44bb8ea3127d06be04680910d2a06bca914291811a023c4d089711d4624d20d7c6570fc206bc946892e835f1f8c3c287e10cae26bc946896e834302240468091034225e44f38945135e1e0c3f095231389068604481c9016e1a34364866f011a024404794af1fe644f2044c6c9039202dc32e8089011a024404781af295e44f47188e3305560a4421a88fb078e26cc0d095368523022432e81c90d9206bc05b808d0122023c432829113ce18944fc41af815a02cc27a81af2cde1784156851506aa0dac0754291816e195c0468091011e2194a578e3310923ba499b89c92a4627a20e4c6c9039107461e680b48393074432e88f90d5107163ae83c0802f005c4828253002e24140e488cf038a000425e86d3053a0b3414882b0853b023404588a110ee0a7448c42918cba23e495a829110de43044474291811a022c0999559052222ec3e887372a910b3627b90008563023404588af1106269c14ed04b2a91072600b8905000212f4046808b126a072444341c5800212f4046808b038a24d44438253039322cc4bf895a838b233c00084bd038a0724129886e8393000425e81c50116023c09986e503921f443ba8fe31156094e47c87fa839304ccaac865d0da60a449a889d113b622dc4d385fd2cdd07160e28731265e1f2c0e481351d95072650f88c712710716046808b2a9207240988a1e802f005c0e2890504a60a741588887056202444dd838f12b50b0e260800085630ac450f809112720e3c49242b181220234a9187e30f0a1f7c3e087dd0f965564368865d0116255c09a89af10fe21bc3d3955311050a764e88253111e24fc4df96570fa21dd47f1896284a70234045833104a624fc4e8898d137e12546648977135e1dfc3c187cb0e6a487c620954913ce26a43ad88ba84a70cc436881cb0fc61e1412989af19920a72129c1cb0fba1f5c3e58939125a24d424e8501243e4d3c1298944853b072c3ee87d70f9625c44ba896d092e140490f934f12f2094e34788fa839702340489523255626ea0e2c01713ea278c4ea849d011a024426b8b1b0fc61e144d78b4912ca19bc6648f6d066213fc401889283431f0cb0f4017811a022c14e81a1129e005c4bd89af0f061cd40e288c52a9227320e2c94f002e25ec4d78781101e07144fd953514010716366865f0479005e36683650f1227840e288c5035a348cab2898b06aa1b043b48016838b253c046808b139a04d485f95488343233c337808d0122094c47c81cb056207140a289511eda3d6c0d084db09b2418a0e2c253113a0ac4046808b135e1e0c39a9549038a221a158c8f9113a0234045816d05860ac20e5c89d11f2023404581cb058621d4158c2cd135e25c409a9549267a0ac2166c08d01161e0c39a954911d10b0e337808d012233247b68f5b0662136c26c8145110e04d483142b1866233244b8935112e90a76046808b13ea2c6c12988bd171a04d4aa490bf13a9094e32e86cd047b23e4b3741f389e640620e6c391163506f67cc8fb8837344ac63f8354833f4f9c15f4179864a30f20b4c035224e43aa0b3c3371ec503d6a3f863501e905465718eeb25b22d9207ac31f232102ee75c8c4b00422b8a05cc233037901fe27b85fd00dd011606a93ea80030114a048331029617e40a28233000229dc53a8a8102aa4cd482884ff1ec1000600085f928120cc40a580450466051403f80a10c162cca050c7031f4e2e3203fc14b0c162c6a000d4090662052c0228233028a17e436880f500022c2c53a81551c32414427f8167017605a2000c6d128120cc42fc804501ea052c119800109ee400403f8a77118e1f443ba8325214e073203fcfa7029500063689409066217e402280f5029608cc0a2965711461f1c3bb800114ee29e40aa8309128641441ac81f2800317e436894090662011407a814b2cae1f443ba8233028a275c6ba807f16560c1c0a880b900020284578866f00220d9498a8f6d1c7207b40fb83390cfd0546a0483310da2059c2e4927881eb052c119814515022454828816702d2355c05dd2790a6a006c06984f7017502e69e68a70808b1b44022835f04a65024198814b0bf203d405c8b0b163e2c540aa80b50762446c1f0926f222e4c740b340b9a8121b44022835f066217e40a880b902f22e4205cc12b02a250240cf8b430bf20cc40a5859d0171067ea04819f0662052c1b294090662422c0dc81f3ab4610e41a941b981be291a0cfd4090da201141af8151172217e41988179829624540bc4151a81217e4368804506be0cc40a581331aea0c2459b815102f3160c05a41518bf25024198814b01ea595c3688045191235d418487cb0c6a04cc0a881f315e105467ce87bf1faa2cc40cf8b38829b19a43368b3681eb1b44022835f04a65024198814b0bf2))) (q (ReplayFast.packedGroup 6 0xbee43886550c5619843328667188a0bec65c81cb17bd04c650f8aa3026231ea2c1cebd273e32d20dec1bd029515e63348cce8abb27f41a78faa8ab317fc9e08ded1cdd155658b8501163114f658f939f1699146609a8462878f196c1e345078b9a19c41bc44b78cda05543bb87d31286359c25b44d98612275c45c876b09fe1ddc3c6887289ab14047f444bba68218ec36e44b98cde265499040cd8e7e0332252c4f702f508be9dd964b0af908ae1238cc50f5107ee3538e6b0a9615f433986cd29de07ec3d4822b0d8240441be83db263a206c1c7422b8ce61a9c2a581fb0f521b3477e8e6b0cbe08ac1ed81c1151d07ee339854b0d4e15f41d385790b6e39ac63b865f094a08bc0fd44a58ce6152c35383db0afa11143668efd03810f6e32f91a0845f0a2c15e41fb9a3a2a3ca3f867d181a0f6c4314079845e01e40fd422f8bfe1914986864f01961b34325865121d208bc2278ddb057908be98e8d25063107ee327883a80f31b3425c8f77070a10d432786cd0bfe032c25c822f19920cdc1a783170c963db4328864518ee01e4252860f27824f2c1b88003193208ac0fd851309763aa44f244bb83be05b414681bb03aa06247c4903722ea468a25cc5ff0c9e032c328864518ee01e4252860f278210d49e5930d0c960ae405282f919323b4c8218f8303f6144c0e989e5066d12969e586cd0c9e192c36085b520223ddc1b4847b24c102768a7914907ee3bd2003c0070139119e003949688b3001c8674451800e3a0a21cc007258910a6003937e884f001c42e43e5800e1b52066c00701990e860038852872349142ba91be871f2ffc0c68a3886c3379c5ff432f8a2219fa178ce3f13d50bbe1a68de685a30f941d988fc859b1a3c34f8e6a85632fcc8888c28855b07d40fb9096853b1a2c5fd42758cde144c29983330d1609d2145cad517b60a2a148c7d30eee19b40aa84bb12d1066e1438ba5052a1b2405a8291097a0d7c4d88b97053a37445d383e103350a765988b190d9211b4542829d17150aae011908e854332846818adf1b4e0a764728cf685230a5433783790b9a28bc5cb80b516320a445984295963219bc2aa8a2f052a0a1c5d24295813e2cc405a8b9705230c243368155171612546e187d509720f845d342879716099e05a83b70be2171c35b8ca284a70a1c5ad8b8b04a6052c58c80b5254a0bc2129c0b50cde210c2f885c704a6155413387db18510a1e5ad8b8b0cde02d442182870aaa2e8a143c14b166202d43378843076e171c2ab8ba3000219bc4c282cd07920a840aa8b9684cf19bc05a88430aaa36e2129c66f016a321c62f88430aaa2c6a11ec0011edd031634c80c4839717bc18590cc83930d94366846d249213e436d888122a1071e2fa82071a4d07165f48427052a46ca06fd3cd01be4eec4cb82be81eb1a5432d884f0fc24d9c0cc835316a1023607a808d012218fc0f9866f1896057659d8b23177e2a3c9b88b94811b19cc04686cd0c920e144c582f7193214541d040918c7e03d40f98305046a19bc33986610cf620e43b6815d25a63af4048415d8c7e03d40f98305046a19840ae919112e6261c31741af894a2c6a0aec63f03e60c14366864b06a20a941c240f58c7e1b340ae80f5060a0714330862d14ba33a207ac6cd0c7e08d412581c515ae1984316867710721db407a415d8cde2b8c0ae8b3b16462efc32d869322a90576339866f177a05740d78607177d06be325835104da19bc3398bbd15c62c8c7148bbe82bb1b341c2866f1ece18fc3669009038a2e1c3398bbd0022506426f86c509fe05747d2865b035d0576a0c84df050e3d9c0ae865b1b7d0716279945a835f41fc5d941a199b62c8a0aecbb320fe2e1a048cb3b0b7e2cda047c6cd0d8249f42eb408da8d6230a045cf6d17ba43c2026c5b32321005e2288fc508b20772003c007002e199c332895e802f001c33d883911fe1a4c2f48757000f001c00b88da800f001c464808b011e01340e28732809b06bc046808b11d25524467400782ba01340038017011a024404581a1127e24a44538b1b126a125c10381c6834306840ae804d002e07244df8b8d1302072c3ec952a83930234045954921821cc44b1932f19ed068632d804d000e023404888bb11661a54a9187dd0fc24cbc0d0884e82bb0234048815d0e621cbc99793370392013400388bb127e26fc09a89d712c505760268007011a022c0ae88bb127e55244df415d800e2274046809102ba0726a9184d7093a26ea0aec8e9266e1a5447c89050cba023404586592a921d046b6892e809b01344828007002e00444538929163654ac10387350f2e55140ae404d802e023404581af039201344c09549026a31b2026c1af009a23e448286c90cba0234048952b040e1cd43cb837706b2425c35484db09b244ca026c011039206bc046808b047a1dcc39a804c847b004467b8b8c839300444b281af002e25544ad952b026a1cc43e5935112bd06be003889c834322ac75e88b7046a1f2c24a8891263e14f42ae83a7019622fa0aed52b0e6e1fe4044ccff212d0136aa48b8c800f241400b8253000e013400a4007811a023c0ae804d011206844768007227d0686364866f0e110576044815d212e31f40fa836e81130134364866f011a024404780890e1244f2044c04d03921b2433780910116023c3849006809b) (q (ReplayFast.packedGroup 6 0x125495b8a8f002a1d6c0a888491a42150c3358b3a81c30334010866f177e17a40ae40d98cde2e52066c0cd0cde2ee2066c66f16760c242f8866f0ce62ef44d68ba1172a125465f8bbe811b0a741e6408b8be64d1202acbe9038a3c8c806404d828a052c119909e8053050c026854b0ce6197c0148653028205243668079022e022c63b93810162129422b808d083e091c99982451b2611b42ff83db0a360dc420780e1124e1184047838520264b244e086bd226e03b476f8ee10b0a3e2c68b899919ae078c4ff82c5019a0842014c141028605243668079022e022c0268c77270202c42528457011a107c316865f048e19cc99982451b2611b42a585ff07b63bf42c082350a360a3433a8371044a0c64014808f2026059c89b816d031e149484a867d202220fc30286e701c2345c3a38f8b14ae16144cc8cd700aa27fc0f380d9195237c2070cd59199a0a5a026c14302821b3403c814908da045c045885b046a3e0433b88390eda0b54026408b8282050c0a48079022e091c366846d011a0d940f5838520be0be40d181b880f301e404581430282038411a855881c34da4316808b0cfa20e43b6939f21962c92058cded0ea2404a03cc0b104620d9c03c93cf06fa022c07080ef02560d846f3818d029503be05880790c5a19f441c876d046a0bac0bc889a81c3050c0a08149011a13f4212823101621b3403c808b03923bf41b393cf06fa0da41468675097e065c80e91431eb243fc8c280e101de3ab441740798286050404580b103921b3404687a90eb63bf403c85ff0cea424203cc1430f521d6c0a082f90292023476980a503f601e40a7854f222502c6118808b028605040a485ff01621ea4a2782bf089e0bc2058c22b0282050c12285ff088608c40458149011a27ac15d82a518b202c427e42a58282050c2ff8231011608ac1bf81c9011a0e341678d1d0c5a08d47c0867d10721db415282d58c5a464475e897315610a96316867d10721db4152422b828605041228235046217fc1bf844306d20d9c0e4808b011a1d6c4f5843d01d60e34167862d0cfa3e0416a897304562c6a16ac83f0dce18b46a942cf8c1e403a118c6cd070a1b34316867d107e1b9c0e482eb0d82181431041c98286050404581c90c5a19f441c876d04610a960bc947e8463191c339814f05d608d429e8fa316424e7c5a741c9828605043238673029217fc33a81c90576175c753844f090e48fc35c8ce684572c5c2aa874a8393050c0a086470ce6053c045808d110a4e02045c1430282022c32586470ce638e40a782a51af9053e33a883a8117050c0a083650d9a02347b690f10116451c987838503ee193c1aa822b05ae068c0a74141811a050c0e4875b059e3474118862d23220504a3f85e906210b3e0a181c90eb60b3a118c67505a907260a181c90f5208c432f808d0602152c17d430195ae3e0414b42fb978610dc52690408393050c3d481c9002a050c167c2310d9a0d943608f6d0cbe023416741c984621b341b286c11eda050c32f808d03920b3e2108a68852f347443842318c5a198433b829710e220fc373862d0ce6050c56b875b04610a5e0469168847f1b0c23f86c0845316c40ec41f3a42a172a0f7d4271fcd07ae22b8c7706ca4dbca35833922f9023e64c82f9011d050e0f5808d17ea18b4a3f814310c9024622b8c770ce612144e3808f8a26410a046c08d011e07ac9a9809118ce08d432a867b03e620e4317907118a1024604681eb011e07bc9a980910a2e145436684f30c0208a4b138f5f193219ec41c876d047e08d4a2782bf016231648f6423fa73e432c65d4229a6a6314434b814310e107ce53090cb052d07be047809103de07ac046823f04520664167905703e50b3e3168798845308fc047809103de02340f58d1f0c5a08a43308c67046a0b3c33c4229847e023c04881ef03d6023436686c306b218b46338229046a0b3e82e8297875e34320f7c6cd09e640648fc81ee847f02440f5808f011a1b344a3823f09e640640f7c6430c7e07bc27486c32022316417c95a9078a3b7211fc1eb011a023c68f8bbb0c5a0c0464b42299a3e195434d87850c5a16a467a8cba83e713d436684e9229a13ac32484a308f21b0c20e932d18b102460468a5d03d6023c68f9354811f0d9436680910d82181404681eb26a6023c66a8d7d05d6050c3168738811f0d94a3580911eda145c28a86cd229502360088675097e0234366865f0b0e59bc33a81f306ca51ac35480910d86145c26d8769011d07ce2db823f0cbe0a5c0f987a9046a08a4a3f865f03e61ea411a8c75217230f214bc23f1b1251fa11fc6970d2634545618628846317d421d42298b6e08a41188909157a2afc55c83b10dd108c65508aa5154e0ec4556422995762b341148aa2811b18b4366865f0b0e59bc118814903e630243d4808d047e0d941a8855d06a908fe11886cd1812197c0f987a9011a091c2c3966f052e08fc1be925c847f0aec89b844b047e0b3a14bc6cd01224974361887d0a2a145c8a5408d8d9a0a946be8ff313d60232118c5870cbe1b3414b83650d5229a426d89130d8a08c462e42979d3e161c17d87a90afe16348e984f308a60fb49498289243a353414b8c3918060f842f48c24887730f461c8c0308760c4217dce9f0d9a08d417d8c3d21962b222c3c5e70bfa1ea43168573271d) (ReplayFast.packedGroup 6 0x7ea031c18b279900f601b8185028900ee32f865d05d900de04b80630046197c32e80f30b02057c01e8def1cbe39448ec8243270a1bb401b852d0bb239ca01bc0230cbe538c03d807d1c8a00dc01d816d11ce051c70a403d8cba057c0798581012e018c011865f0d4600f412588e7051a3b1c00e82150106476472d82c522da1d249c287650dda0bd41b881730a5a08aa0b9c07b00fa00ec0b681471c2d057e0af93e100c6088ca84805f0d461a9422e865f072e3a120b1c0cd0341057e03180231cda00f60318df9012e018c72d80f30cba058c01e85810cbe45bc9c286ed1a8e14b40af416380c63922079c0630cbe1974079409780c6197c32e809701e717447fa8e98812f025c079415f80c6197c32e822a812f025c031859f1d3103ce04b806301e6166c74c40f38cbe190431f865d0bb216aa04bc023012e018c736409780c6020c30b8e9b0b4e3a2c048c3f90169020e6fc8063812e02d4048808300461a9432f869d0cba1a8c07980630bb239cc7278e4301ee057c0c88e89072e0e748238415032a07fc70181731aaa39fc0b18e2a832b160423780231ce61bb437793850df245bc4348e5d1c220b942d380ff1e7a3a840758e930592077ca8f415f804639cc32f83c9089206fc21287611c21024604880f3a36e3802048c091236e39fc0118e731d020b1c32f869d0cba0e1472180f306760dcc146816d1bc90246041865f0cba17647274083810602d48db81950cbe11bc6af930a8107017c011865f0d46092c6af950907a211240cf402ba5362cea011c0970cbe19742ec8023012226f470040238122190431f8023236e272c700801f0105008e108802b0cbe18fc32e85d51d32008c239815f27a6023ca0142118122197c32e82110baa3fd47008e991d3a280c73f4211a36e024432f86410c7e19742d68deb04221c84700421182024ba400f8f2c81230844112810508de122c1088225236e197405a83eb046212fc82381050056024410e422b8bb23a62108d1b7042202d432f865d03220f24212822b1d32112474e8e1104b21312115c65f0792109410880b50cba0fe47468e8b098a11240b68a511c190646039822b032108c674383fb1d3906560ca822b84561d346fa422b87ea0fe46f94225a36e025c74c42118cbe1974390828d236e033410840978cbe1974390402b8032025c01580931c7a582a0dfc6a50d3a1a8c7008e431d3a05d40b98d55037e38aa10ec63f0d3a0c0c16d83a88423197c32e915883f7402470941c989222c820e2c291096212da0dcc8191e1a37220d9c26d0c0e363a0d1c0fd0785065e85d92cf215505e6345909e80c32c545c78011050e1a545c4849d0be22e4c2a08b2d0cda01820b3c4bd029504be0a291bd025e42120a8c3311992345436884b90b6e19bc5c6865d02f234f40cb84cd1cea05440b38d7b182e227c5694197971a05e436884b90b6e19bc0a88c8a82f32c540b3866f0da212e42db8b8d19122a043ad8e7516f1059e33786d1097216dc1988cc9171a196c2668e7517122d0c57d8b791c6a3e145c541518cae17c43c540ef81de2e4a0a7c0cd177d03be07781418aae171c86440ef8be22c8406680ef0d92197432b81410ee21dd499788010d3609dc34a863107760a1c2b28c3f1ac62e120a0cb210282052609a8a8c82832c844eb8b3882732c6ca528b48822f17d42f48bea81eb253426940e1928246540098a0c80f3052409c866f019a19cc5de811700f200444c786cb0cc243242e78ff501c2087407a8483090a411c8c68141108e14a4639414199fa372c6e388d3184d03d603c813901c2087427b8673019a045c3378ff50b9e43245de86cb0a6e52ac804824b09922e82070c0cd022e43240a4866f0ce62ef40708079002250ec4c780f50cc2312c023814f028216f441283090636219c67e414f9a1e097c6e341498cde050e0668b228273033408b8079002219bca1d898f0ce62ef436589ad0cc218fc0a18caf194a2c846348fa5027237245ea92c1148627746414143819a3ae45de80e1002250ec0a180611a1d050e0668eb9177a0044a1d8143061241620a1c5b900220334a1d8b390c0e32f4410909c82830044066943b076e16f425683b50f8e19ac59c4117822e4cec03c4117822e01e4008866f287603d43658c4b02822ce45908c3b061211b44ce8aec828319bc03c8011131e19cc5de89ad0cc22c8c2a18011287605040088d070286339208bc66f164601e4008866f287619cc5de89ad022e2ce46838143267633920a1c6070366201c6b64117861219bc3398bbd00f200444c789ad1f362efa087c3e10b1d03d633780ed972a0336014810e80f3033403c810e81c314fc2a18de281b31a5428080250c1a23da066c66f164619bc5d980d90cde19cc5de89ad01c203b40668ba115c2125495b8a8f01ea2d4442485790a862efa07ac66f15c22e84325833d1a462eac2808117066a3bac17e80f50d76489a08bc33d0cde2b845d0864b06ca03d2066c0cd0bfe03b407080d90cde19cc5de89ad0c8e2e8424a811682830c2440b881312c2235a08bcc4b106245cc40a932f074e20842be8577046a16dc75e8d11148a3392076c0d90d2a1a5c31a80ec81df34446e58cdf22ed03b63378ba117562d446918a8f026a1102070c0e10cde1a4c5df40e181b203343378673177a26b40708ba115c6))))) (q (q (q (ReplayFast.packedGroup 6 0x34c777801b036a0704253807301aa00a433785ff053a01d46be8333007601848ca8133026101be300806e8157121462d4075943228545078fbf141901360a2886114e2286450a8a0f00ea2832017c04d1bee5024000817d0d4e0ae41ef826104ea00bc14985110a6500be026800128120f7c0be8df704c209d435384f7057213e4225828b00220354055811b040209747f7816b005e04847b2425d87be05f435384f709f20ae4225804d05160004a048df704c202ac08d8004840337dca04800104ba001208dd409089619bc755811b04010976a04866f176a080605a820104b90a4e07590f71a81098627c84f7089619bc07f82610a4e21cc8b2854500090a2e367845706be0f247e88059816a115c6fb866f0fd216642c9859f1bd211847bb807c809b05f427c84f70d4e14bc02684bd016a0514225866f0d9e3e4c04680592a320f2498e8c2101a605ac0bcc68b02f2004c717404d82fa149463e866f10e614bc25e84f909ee112c35382b900221b3c22b843507920a2c1b6804c852342ec4838ece82fb05f425e93cd07be19bc14982e904a60de425e86cf0d1619bc7a38290860312f433786cf1e8e0ccc14842e987be05f414984bd279a004436782c1062614dc288804d00b20f2498e85ff184205ac34582918026052a026c0b50cde0234a59804d11aa0aea026c0b5011a26c4337824305d20a44345804c85d305143098435072e052c1198f9920e50b0629480ff1ee6122a149c4bd279a19bc367846d015a37841e481e10a52122c63e845723ed078605a84bd0cde1b3c18981e108ae49f40758de918ee0dac19982bb17f5078605a85d31f260f320bec3df002219bc0009409249a144c28881e101aa19fc0be8fe509163fdc199423796aa2d843808b62843f10ac014417d87be0044337924d0a2614440f086cf11aa05f405a41e582d600120f0c0eb01fe3a920bec6cf02fa236429d417d847a0f7c337924d0a220aec6fb8001081a1b3c0088efd1bda05b428985b728120a3428d87e91a76356c07f867f01d608dc0be809d1e1640fc0f0821f1ade0b0407c81e51b6a0ba42a484591e6a3dec94391c908ca0e8211bc16d0022146c6448029013a3c2c81f92ed1ade087c0f082c100ce1a5407c83731b6a0ba42a48459215a3dec9438293081208da17dc1e1087107960f2876685eb1a9c15f42f193624bcc29c41ef802200a2011c02303dd0bb6011875485af008c999428b80460a2a16ac0230e0d0476011811c84cb008c13242cf8046448a12ec02304b90b1e01184368577008c84a42b58046168a158c0232cdd0a960118ee48543008c64a429d80463d0214bc023260d0a56011897c8523008c6b9428780464aea141c02320a509de01192dc84bf008c49e425980461d02129c0232031091e01187a6848b008c97742438046103a118c0230b2d08ae0118724844f008c7b4422580462012111c0231fb1087601182828423008c44f42018046536a0fdc0230fe5077e01186d8837f008c83541a18046590a0cfc02329bd066e0119492832b008ca13419380464c320c8c023044d05ce01192e482a3008c354407d8046194a03dc37b171d00f6279802980f62d6c03e802902da0b0c01e402980fa00f4014815114c600a60a58b97007a0ad41988029016a0ec403e84250da231043e687c90f621fbc1f1848702e60f2498e868f245e37349ae90fd0a3a12cc925417380fa00a4212815f890e4912014c02900fb0a5401e4029807a1b44014815f16fa1e4c0b981911a3a17c405a85c700f9064668e8c9f1a02374c2e28da482e700f40148d1d050e327c6808a6f1ba60cc40c985e91349057e01e800109820cc466440f380020cca041c487249501ee58c828716622e94079865b06e200a403d8aff1ba217d48978015168d01ee05a8b8b174600f4041816d005237842ff8b7d022217cc1d88ba7112e104c2e081370f5a1fbc410807b07fa100448f8747040211420a3c5c10169020e0a5803d00521b240b9819501062f84236814702bd020e0c88195007a052c0b980290612066c7ce8c131fc61254041419b807a0dc42608f6e832306540b9814b0322051c60f815f807a1b2433780291bc2057c6c24147833617a434980b50296196c212918b028d064601e80291f3a307a0b9c2871a0205cc0c88c2a82e700f4143814b03361a4c0148de11b0e17b40b98dba83370a1c6e98195007a0dc47b7803d0d9200a4617846d0981064601e8287051a052c33781911b4a04cc6dd90dd09b10656146803d0336064601e83712072196c1b885b71ba20bf41998e652af645c42fa82b082e745ac6d2415f99f635da0a3cb8d1b0a29b41d885f3095103ce0cd803c805303345d5819b0051025e1db80b4810712dc3b5407d8ac62e2a014cba316622a14014807d18be2d5c09a91771a7d01f65428b31007a2c64103807b0eda33dc32d84911b5101ee3c887ef06ee0d642909096807b03345d5403b9d923adc84f4029807600a45d5403b852a02d41b882c3066200ec6498253193e20a46508691164100ee5cb82c30662332414381510da200ec3478add1a92346a01dc2a1016a1a445d44037908202d2011c03700461a8c01e8345007500f68d68036807700dc01d803d0316392c066865f0cba402201ec0cd007600dc01186a50cbe197435193bb279a382415f8a1b007a) (q (ReplayFast.packedGroup 6 0xb41b58d2902e500fe026940929ba02d401780190002003400880290d2a35bc208805b00be144c288803f21ee12148268af9033a39c202fcdf70b6e003400880290d2a1b3c8b285350c0a13dc56b8c89291900fe05a804d2812537400c802f0822016c6b78001001a004436784ff0a261af42a4803f138e413401480b51bee16dc34a8aef00ea2b5c57c8b030766038c61f8560807f02d401786bd0a92013427f8df72812537400c841100b635bc0b685b70002003400880290d9e0dac1728d3b15e62bbc5788afd061e196c24e866d007e01d4581805f1ed63cdc1f4858b104d01d61af8b050c0e2c1a02fc0b5076e39c201fc66d01ee017c1fb803f207e472425a80770faa1bb42d293bd0bb6569202fd03f238607fc37693bd270a41da02dc02f1ade00646fb9409000219bc02d80ff04c2493404e805f207e0a3c8e1405f80be0fdc81f828f2391017e78c828f1e7d016e6b7805b1e320a6475d405b93e60fdc81891c8809b00bc6fb9409000209d42998ff700c2529c01882f1210100bea048011005e4b7c42581031bda006c026805703aa017c909805a80bf149c7b9810880b700340008019002219bc367924d199619fc53982fd0a05015e00882ad20c207740da404d8376218415681b4805f00648e694091bee0034000805713e23a9469e86cf24e213e429984ff002200bc61885b700521a54605804d10c206640dc8d3d129a225202bc6cf24e23a9427c853309fe0044017800d18625024014869506be0134430819900ae03d499b8c891ada2be202bcdf70b6e00040148695191206e412a8236805f00bc05a404d830a4012017ca81178a29fa00ccdf7001a19bc5e1935b049615d400c807500c2088c79c8ea4803300640068df7049602d400082fd0aea15cc367835f26b62f0c008874529b235bc12c87fb1df206d440e8ee71e35006600680110cde015c52682ec801b1b3c00c802f000250246fb805f001a024c130819a801b00640178df701ba239c05591651bd207f4008805f0cde00349b084ff0a22149c6af816b25f603844738d5f0b6e00a4080805b031e129c60281b500990406127819108c2174a070c02f0156459400c8df701ba357ca53805f0a4e37a49b0860108b6174cad785531ffd0376055805f22ca149c367871c8157017c36780ab0a4e1c7406e404d91ce0ad40c7804c81bb00644738d5f002219bc06e92f70569037600c802f281237dc055851311ce05ac0068001000902ae01786cf0a6a017c6fb94090cde21cca6e80190156357c47390130ba63ddc79c8230815700bc367835f05c5017e02f802f003237dc03a8d5f294e0a6c8b2408f846638ba03ac6cf06be26c202fc02f001a018400c805f005e37dc2ba824f002219bc16340618fd202d2006c019005e37dc008866f0d9e0034028874524e23a942998d9b09f2112c163824f06be15bc7c9939901620f6c06a80612416047435e81c10ab62a2a030c0d500024124710402f803212f49dd8019097a1b3c047852f03363014017817b097a05147b8833317fe0ef2017c4bd0032023c29786cf033630140a280110a5202ac05a802901ba00bc34580e100c23dc45ff8a1f00ea04d47d940e1811e14bc367824481bb14bc12283c8805f023c25e80b501ba22c42e384bd028a19bc294887328ca00ba06ec4bd028a00640478529015602d406e8ed521520fdc85840dd897a023c3678011003214bc122819b028a02d477c88e7072e06d408d40aba2ca26c41f592db1bba16847538d5e811f12f400c86cf011e13e40cd8c04813f027c283408f897a05140de8059897a3dc200cc01909ee1804115402f94b6059a00cc059097a00bc00c80fd020a040417c80d701a6023ca45877b261652cc0189069015613e477740ab897a00440da83930d160382047c059016a00bc00c84bd020a0404069808d263a1ffc0b581bc80b300bc00c80fd020a040406b80d31312366c15e806f1362522c02c406f816a3a943679271002200a434a87e9263a3244830816b0382063c5388a0d141e06745084019805e143400c800106050066017866f097a02d400c86a709ee1494297916500de11f40439033011a07b416b8d251e0901be35393cb0a1a19bc82193d301d5006600c86cf01ba039c28882ab0a6d006605a84bd0a1a01bc00c802d1b2a4c2c04783cb09160232047c253060501be286866f01d6023c9e9402f8cde1b3c01782b705ea01bc04e9165015611cc29b40ab87be00bc17a866f056e01bc04e924d097a459443980110526410c189836d0252277c38f848b08b63b14180409d8022144c197406f805e0bd4367806f1b6601bc6fb85b7005e0bd406b82b7002200a434a866f0d9e02ac05a8e69020e16041af8865026237a423087ab1eee0a5c2af807d0aa207cc1cb8201013a130c5c7409d8a9234ec3f6809d05a6470c916846905f508065cd8a8316f62e242a38b16826316dc30288651a7a004410f410780de37dc01782f50d9e1c742e940ab805e1214083406f80de02ac03784bd01ae034c01782f5056e004433781070a5221cc3d5855f04021a2c3f583c9026108060a29165005219bc99089411d2a10d42c8807504be004a0becbff029504c60a280b52cd2519427183970237171c7d68a8880df00bc17a86cf02a2004425e8085003e035c01782f500de106c802964b1d6e) (ReplayFast.packedGroup 6 0x5672029d1bb03b1013606680ba808f06ac014403f84f64c6201dc13f178100be27d81a9035a37f2016c2b10051005e273802880270ec405a401189f205ec002801100260cdc27c8fb1056606fa009c00505c2004427c86d3059e0c141e481d919e24ddc704814b0e42176402381651b8900460ac801105c2004c06680468027004417083c90da605640b684f90a360a340dd83710e4217648cb80c3037e1cf439d86f10df2004ca80902b01e2028c0218039238a102c7ba40139bda066c1598f75238a07fc918401189f205ea007d6770051003632d8848801333044dc8ae9087d001600280b50012005c008808d0022005c0098005001e14442898009097a0034a5594a7296600cc00f906904920c540a583971f3205c2008c00f0a22144c00284bd1b2a0044286806a8023001425e93cd001a004434593bb005a021c042805501aa0074142402d800a00443458005097a4f34004800d010a401484f801b005a28ea008c005097a4f3400b8013001e144400480b5001a00449dd803b005e0214802801b003e015c20d81d5038228ec7578a948077001425e80c8805f00bc01d83f52456470414c9026807748ec8e88299207500be81792330532471a016c05703a9005e00284bd001e004c98e93e918f20024b2581bc802700140078511001212f40068899002603542868017005e044c762803b25ea17f48368333005900ee017800f002206c2017c01700260014004800f0a4a144425e80110d9e035405a866f11aa3bf4017877b0846007c9c1808c805f051405a87f720ca007c985808c802f004c06a8005001222640078525097a005c01785fd1c120782017c017000a002405a84bd1d6a4bc43bd93cd0119005e002800f0a4a12f400b8258803308941e74013800a002444c800f0a4a144428984bd002203ac00980af0032005c1964019815e1154186906925f5004e0098019000a1a2c00484bd001a00b61258145237e02e484f4019800a12f40a2800f0a4a144400480b5003200bc4c1802c805f0514047829080330044b2580850fee007c21140138bfa004c00c8005001e260c25e8145001202d403f802d811e065a00cc005097a0514004856d00b208bc0bc40138bfa00140078009016a00347e483810dae52ac046400f80121b3c0078013079213dc29b4013800a12f4007964b1ee200240098cc7028a06f2009c0050cde003c25e964b1ee245940048379066615b4009817c801f001425e8009016a19bc367800f0032023404f8f928033021c9dd80d7062a3a52007c005097a459400480b5001a1b3c125800f0d1637745fd8073200a00ec29b89a3017213dc097400f800a12f47b891650cde21cc00480b5001a0044367932106f23db4663837d1dfa00640468085001e0074144401988fa0aea007c145049602d49e680c90382003c8868a07153205545494013816a41a40fd88c10ffe377c0464009802600440048005097a41a497b81450a5245942398c7d0cde21cc297800d06da1fecb15810d138e10c403e8e950a96180a009c009000a12f429491650cde051423985290a5e004c08c810d03bd004e0a288730022539c1144009802600142948c7d0cde21cc00c8009089a1fea00cc005002614bc16081dc801307540048095138d004e00284bd0022004c047801900521a542fa84bb12562cb200cc0290d2a2c5c58a85f5093a1b72009c005097a00340088a3b005e08d40098a1f1dda28fa009c66f001a004c002852910e6459401684bd147600640178235002200a44a694650d2a296c60a86190b121b745e3402f801a001400884bd14760064337852910e6004ca32916508e602d401f802f1d2a152c1d283151cd636041d385e7088e4c74152830700a6237402b804c80a7287c8da8a3c809b00a434a8a5b1f0e2a4414f8a96807f001425e80190cde14a4439801328ca02d40a585c714b500be5208c23171e2f3c7d38be48033004c9908a030009004e002852922ca12f43458ddd00260062016c473020a463448e4019816a3adc0478fb2802719bc00285290d1645942398873097a0034040801904a2004c1e782cd1d29004e00284bd0d1614a433788730036052c9178012803302043378195176a05f2002c66f0d9e0004a048df7003200b40188399073600bc9ac803f09f2149c7548265000900fe6fb8019005e08f49ac802d0062484c0b5818f1d521fec2b89322805f00b401894090002006411e827500223fdc0da800d00521a5436792711d5203044308df70b6e00046448a73037229ea016c02d003208f4a048001001a1b3c0178ff704ea49c41e580c100a601ba017c0191bee19bc0178513007e05acb1a81211c0e15b403e403f803237dc11e93590cde1b3c0c7870b18de15b42b8879307b500be00c93591bee5024000866f0d9e21cc16c853506da13dc98e8c6f03c900b600c8df702c20e542984019a81203cc01780191bee000400680b5009a00b484b8de909fe144c302891d1bba35bc826803f0ba63ca43088411001a0044014805b138e2c1c76b8af8807f0044014802d000200346fb804d1bd200bc48e80b51bba35bc826849d0c0a30b42db86950d9e0d7c0a6861301b6016c5778af1160e2c1432d8309021d00b60268df7001a1b3c01f802d0d7a166429a85d30d4e080a016c46f001a19bc36791651f264b6c15d851306be))) (q (ReplayFast.packedGroup 6 0xa41b6836b0006053c01581ad039607840ec809326c500a60a78003005606b40e58029024e011c0e68099059605a2015c17b004b023420386930cae05f4695400b80161b34108801100060532005c00302f6053c2f580b304da09f413f80ad05520a9c005802b005e13fc01d8199035a00947da8108807702cc05682a904da09f4153827f0016000c0bd814f0a8217ac32b803b01fa3bea01dc1cb03b100ae059826d04fa09fc05682a9054e002c001817b029e17ac0a1864b0ce60d4c0b381ad0056033a017c0cb0d8d002e001817b029e01e400582190d8d002e1089265001606a4879803b005d02b605980ad1f4213ec05b860104fe51ac9329303069e300403c8022815b02cc13e826d28d6053c0a1800302f6032c06781ad03960d4c32883070c9600a40f986c103c20794201869f01d640a40568813057e076c997831c819f05ec2a085eb0d26195c03c811d0d8e13fc41892d5020e38b408040cb800605ec0a785eb0a8202cc13686050cae408a059c00302f6053c2a085eb06aa0d440cc81ad0c9602cc46880cb0d3e09ca065c6c30d8213fc302896b004a0422059c3510c960d540d68199000605ec0a7854101661a7c30086c30d8213fc302896b011902ce14a83510c9619441aa81ad034a063c00180b3066a50fc8b38859044e002c69a8178816703a416e94e10d8d0256203865b0d2642d44278849265e1f8440385df259618dc31c826d257a0c7c0cc823506aa4f5c8b340038bfe000c0c981cb00f204947b6402b8c0a196c6c7814e80070cd401580cb024a02542ff8143029e000c06b80e720660ae415f826d0166033c1e38166819f0084339851f24fa4fe48924003805617fc0678003057d033e2ff80cb024a00ac06780210402025414a80ad091a03ac0d2804d840a494a001c5ff0056032c09280cf22ce008410082950286053c02682eb2bda000c06a815906b2036c32386731075056632d869320b6064206dc0210d861b1c00584df0542147a06ac0030056032c092864f06920d3c41d92cd0681033e14a80d51b3a0dac15c84e505ba192c363402b846a053c3498143009a00aa04ac5ff012a033c06d844322120c0a092c125074e050c32d814f004201340ac87bd0211056634988de824b056436683651afa01e4a35823f01f6326426f81250a3d05660a78173080e1a4c0268159013610bc3e081b082b305cc01082830bfe0a5419a919513da097a065c143029e008402681ad03961c740ac81e103ca1ad435886ad28d60d541a9826d04fa1944183864f01d607cc056840321ca34b40ed9125019604ac0b382350646150c5244159839606b409380470052026432683a302b105ce010808c82b317fc0b4870d1b3215f2093c1ad039607ea092c36303ee07a436d835481fb101c04640fb80f21b0205ec3e50ded018e2f9801322e5007600e8063015202be0b180e2815312f40004063811e007609580a900221b4c27c81d702e6540429b80ff13ee09dc02e844d00c602f400e801b003e02bc0ac868b02d6122c96d8d9309c611cc2d7814702962e440998b1e815f13e4054812b2a02075c36984f90a6e03fc0088277089a02f400f801d0eb227dc02e806311ba3cf464e848b25b6492423993250c0609942bd925f0bad02a6002812b2a0209ec05786d301fa0e1405480fb01ae035427c81d703ee004413b81ef00f235f435e81fd05ae0aec093821d00620494143826f04c909ee13d8274850711dc100427b80220a0a132c26504f50a0e288918c84eb0044369838505fe09d413b427b8c06053c2b58c1b19a208f470e427580f2259a02ec38702a203f4159805c84cb051c390854b02cd09868cd91a501223c220b7d0fd02de460a102d257099e45020bbc20502ed097e23894e0836f1b34129803d1c4a01e40db83690d8502d61fe80b484bb100405a425987b202d212ac3dd016909461eb80b4847b0fdc05a423787ea02d2119c3fb016908be1d580b484530ee405a422387c202d210fc4cb09f9080e26584a68403132c20f41b7899606da0fec4cb268500a6274802883f713ac01441f389da00a20f5c4ef0051079628b802883c3145401441df89b600a20d6c1ad005107362518028839713d401441c189e200a20dfc1eb050506f60028be682a71a2c0a9406580ca119a0b9c1f52269022e103808a819b05cc0668b1a836b24ac08341b1935a20ca0d5d1810d1646720cec3ff0169066e16a83f2832f296c7878a511fd506560e5807483234b6407b418f862e0d5a0c2cb8d16ae44c402b417d877603b2066c0cd1b6105ee0668bb8805703340154179819a0e3a0aec0cd02b905ce06681cc82e3033455b4167819a2ef20b0c0cd105505560668932829b03342ee4131819a3072097c0cd1dd504a60668ac6823b03345f8411b819a248208cc0cd19f9044e0668d18821f033464d410d819a353a084c0cd1afd041e0668ce4820b03346074103819a320a080c0cd1b0503de0668d3281eb03346c840f3819a26d2071c0cd151d03860668ad081bb033457240c3819a2a72060c0cd18d102ee0668cf2817303345d940ab819a30d204fc0cd17f102760668b50811b03345c34081819a309a03fc0cd174101de0668bd480eb0334584406f819a2aba02fc0cd16c9016e0668b3a80b3033456d4057819a2b62013c0cd004e1e4c5dc40558152) (q (ReplayFast.packedGroup 6 0x1264001408d8902000a040c00300020014260833119922c6c04080cb011a02545558b9d1f0a314a04ac003000a2c6c0658b170127140433482231a110236001808100ea00045528c85191612948008b1b098200f4198907d19924662040cb1501022bba045d4010c2a10b2040c6590006000400284c10662332458d808109fe14743fa81a71619020600193210b6e332433786d10d7e18142fa8c55291901fe0018001000a130419893210b6e332458d866f179e31442fa807e80eb000c32b8075143e0cc40548b1b028217c41339321000600043408cc9189e01fe34b8077a91a084ca004075800600040b68071898201be002800280d3050458e405f892a2a0a02dc233046e3de202cd28f047a3e3202bc3f109c1011e01e8f5a805f000c33885cd0d1e4be46e0402b84d609a407286e08047000c9af9389059a273a005c0030ce2067c1018296800f3b4441a40038286008c0ae865b0006001c03c86cd0eb608440bd814f0a820654003800b0139000e015800301c500ae0a180ed0046009e09a84bb026a009631986352c61002604b80088017009c0054003804a0cf400580270005009602f81430cb6008c04e869710924ec40a7802500b64e5403a40258286001c1ba805a804717a40a7401da63e352c00bc223028e02d2003c143000626b40498007029e0234076869710924ec441887cb10661f0402a8013087e41fc65384af1a5610cc98f917303ce03c427f81370806101428484930fca07ac37c8199068e028a004c1411945001e00380b9029e00240bd8cc1000602340f784070d2e35b445693370c0a033a004c6cb0006024c2368009020602dc80140098d9611b40f78003029e024c0048167135a050c2a585ff0d2e20cc84d87c10afa00361d3812c801307bc20380030d2e024c30388d7101e2524419806f0c4e1baa003c0070172000c0a78093001a0024082894920061f0409581ef080e196c08e8131129606640ea809b2aa5002600681ef0d96053c00182710cb61a5c049894921aa207c4a9869b0eba203c3c883590eea002496585e301e603dc204835d0782386c11c96b6801b03040f7814f0206101c001833d02aa01dc3658697135a23d440c83590011001e00380b88013181430380af0d81001e0a78007029e050c0018271003a07bc988822d0ee20d64407827902ce3d2c30292cb0119001e00e81ef0006024c03b81050236020498884070ee21dac003880f266e030c2ef84f90c6e134426b84ff033200ba001c003013a023404980091afa506400680bf0286058402d80ad0d2a07bcaf68e0e801b332419b83650b8635f4366800b004600ac00b94f901f500260048093004a002c011869f029e07bc20386930286017c03f865b001a4b6424e92d5100e0d6427f88d70682059a012c2fd0012024c19a8e651cc61a6c3ba81430156016a00bc3650ce631dc0df80a729ca068a004c2eb1afa04ba001c09d029e024c0a1865b001235f417b80170006059c9c3864b036638e2001c143000633246be82f906ca170c34980930ce6027c03483d30c0a49f440781f703ca0d5413692cb016d005e0a781430cb61a4c049884f12561f3c05d93510231002600181430cb6024c0a78693004a1a6c3ba884f0f9e03540048403002e011c9a8892b0231005e00181430cb61a4c0b18d2b0026015a004c693000607bc06681430cb61a6c3ba884f0fea1f3c03c808b02c604a40b8805701324a6c11a8009002e02540f5400982860c2400180570d26196c42787cf092632fc02c816700e24c7c00483a70a3d025635386a109421b0c175834d0571022e0a1804726a2275c08c404793ae02ea012c1430006053c3498047004a101c06a40258006050c32d80930d2620cc407821f004a05ec38e80d50116181435985df259618dc13691f31295022e34980030286196c04584ff00f21b1c1ac80550309022e349884f0fc2534c0668b570116015a023c0030286196c0a786930126011c2ff817b01aa101c04a40d5812602dc0da40959fba1b2c03c86bf023a3eea023c14f012608ac02384070286196c349884f0fc2033c3028094819f1b2c03c86bf023a126a023c047020d032e01e8252812349640488f56808f13dc02340b7821204d407040b39d9e42ec04890aa813f1b3435f860f208502060f78605013e00740598167202a3d2c27f8359029e101c185822d064209c43b58fcd0101027e0f784250c0a1b2c32d833d029e101c30381670ce640547a5870905060d6417e812f1e2a481c138809e8167181c0a740af8ce6059a023c1430382024c34a8047015b26b434d8775015702bc4eb409993de0372023c04709f6024e2f9808c808f03b427c81cb012626b402380b90d2a0b7a049c4fb0119011e27c81cb09f6011c07a85010201011e2f9804680ab004c3de40478d4213fc03c86c306b226b427c81cb0d2a1a9c005804700aa14040868b4909122c6a02ac1cb0d2a1a9c005810f022612245ac40478d2a1a6c3ba88492762011c280810d027206bc055828f25b1011e0878b5901020bcc0f8403b833241f40d6402f859613e40ec9579198d009e34f8003004d00ae36983850786015413a4029893a1352011c0030029002e00182950029000e005836506d6000c30080b709f608443578029035a0d341a588d1004640cca65821b121d00a693280038016) (ReplayFast.packedGroup 6 0x4448d8e7b1cfa010c27f8a5d2801010e0018e7b1cfa19bc36493210d7e16dc3028a5d291900468df803924aa39f400d828d00a6488c008901b056e010c0238f570302061c87e909f2306042c0e1950f022a1bec73487130e361d0c3a4804b027632b410b916f064e0cac24a8d690481004600d8ded1eae07fc3768011270a015c2c0805d00d645bc025406b8006495434386010b3e1384227815080bb4c8400140578ba6096c92c405380a6406c00080030a1a50fa029c28d00763d5c023c01b00221094528403b8002495401c8181030e216470590fd213e460c16d83292a1d00e60a5801b803600e47ab401b82da40140428087213e006c069816502dd00e68c1807302da05d494893c9213d00b6001819d0b6e1a2c0d5882d047a45fa014c0131045005600189b1044606ac8cf400d80060c241038ebd0ede1dcc1ac87f501110016000806f171a2d5c103852319121fbc2488b928003000c0008005005a00a4368879300de003400a85ff009a1a1401c400d808e2d0c00180471a2a00b401486d10f2631d4038806f171a196c4a489310d361f0440782350f0a2de45c9907f09fe003457d827904e20d0c5c8400d8006011c00280010d1600b401486d10f262de438e9669001a072a016c057008e01bc0388b2d150202845c44029808e2e240018005008e0cc401d808f02562e3c2f8800300de011c5c680050662052c596802900e20c2432d802d269a21240e294008077000c0238005171e17c45968331029601bc5c6807120062d0c48a8b8902ee2a0401d8029005900ee0018005008e01c4596806f171a0cc40a5891502ee2a045c48b8f0be2400c5a194590ace00ec02e8e230b1100ee001804700de2e34368824716f200ec5c99329011a072c029405d80f601c2023c071008e0174099805680bb18d4319963100e1015e00180050662052a023c003000a0cc403880470266052a016c0030da200b435381ad03ad011e02b85f500ba2bc400185e700e2118c0238ad680bb000c2f38f5b00e217a42f985f100ba118c01e8da080bb01c4671803d11121f443ba8325046a343400180050662000434586d101a1015e25d8070809b0444001403983da436200ccfad0fce08f4760400b800619bc1df8c2c800b0174002824b199201c452e80570d2e391c579823b169500160058003000a121c80084451e5601d2005c00300ba01c401c8019264216dc00580011cfa01342f88b8f026a427c0a292f3030e174c29c870b09c101760018cc91052017403585ff118601d401c8cc900e201b409a8b4280eb000c0ad83690da20aac1c3406d800620a4990866f0016000484f814507b6061c2b687b909c101ae001805d00324c842db8cc900d64d2c026406b80ba332408b405d8006006499085b70d2e01342f485f500ba309400193210b6e006434b804d1052332436888c302b60da41c382ab1b4200e4664800b019606dc452405d80064c842db801900721a5c02685f50be617a44148f8500ba01ac0658d9680d701c46a48c1880bb000c00c93210b6e1a5c02685f50bd22c1c0018223003200e47c288291362032c0018005010500e6664800b007201740358267158101ae01c800b0d2e3b0c02b405d80162a0201cc00b1502000c99085b70032017434b804d0bd220a40058aeb00064c842db80190072017434b804d0bea17a441489b1000a002c04982232496121c0658a9a80bb33240058a7880af000c00c93210b6e0136001866f00e2196c03b403980162a0a00cc003000a33245a4807100162e34543813518e21dcc3e784ab092a2e62008c3c900d5002e00186d1070e006400582af0072121c001800b0da20e1c00c82af002200e600180a92251004600186d1070e006400582af0ea206ec00083711eae460c80d8039098e43f400882c3000500460bf806c8017000c00080570022130400180750032015c00884870da20e1c17c90c507060b6c005805d03a60634a63804d0cde0e34270404da63a48ba005c00300ea006402b86d1070e0e0c03f812b027a332404082a91eb6073c0058d25188d002e00186d1070e015c154808d00ea0064008848705f243141c182db00021384990804d0d022f5c0054081800601d400c80570022121c86286d1070e0e0c1ac8071057a02947e283c9033207d464c84e11e2611f423a919517ee344a03fc1dd03aa0634177849e80eb000c368838700ae0be41c1800101be266c6f692e901020774942834d093d015e00186d107060e1c16d93570006006402b83c90da20e1c64e806b872e491202bc0030da20e0c1c3801926d6015c98e806b18f2540400a8e0480d7000c00c80a900d60f2c00a80030cde089202bc0031052000c36883872832006464e8056809b138404a9581009901ae001801b0da20e0c09f922f03190066001807500061b4403f838728060e0c16d87932832582c03580a91b5a091c485866f057600642704095a956142c270408d80061b4401640819bda245a038c08d00060204054833100e20f2404a815e811b000c040808d162a2c5c1988829003a2c7a04ac07105a20f9a046c07117f90206001807580020014260407180060004038800300ea1b44198838705d62c842f486930f2634f4034957a80ff000c368821080eb000c03a8081011a34f464b8c8b1552001458d807f01963acc06c408d811a)))) (q (q (ReplayFast.packedGroup 6 0x1fbc9344003813e00440118079015e006415d800f00724c2c1cf877b00de07ac0f984ff0d4e000c4328005008e0124025801300f6025c6468d8c80970044057801900f2090c183809f2916008c9a380691e9d012601c806f28022a1a023c06f0d262c84077808515ce31346ec40458142024403c834b01ae02a201ac0e901ce01d4052400b80de002c2474003817a000a018c18b000500be04a80028057023c00140238312000a010c057000500760c18002803701342a680c08033183c23d80a2802b02445bd821115f900460248002800f000c030805703a1000e00880a7003a006c010805d0ba6014404685b70006005404c817f2b46001c72c84872c6a05ac090807d0ada32243c980050046181405192eb01fe006437f40238c3652344108693262e1f245cf8f491519008602e80a70006007404c8021011605aa010c0210006048409182310139008601080a7003a00bc04480990036000c5da922f1c0e008c074804504861382011c0890036000c5da922f024601f401080a7003a00bc703803103f202640bf95a3000e01d4048805d01a216dc2c880a309c2121c975825f048e00f407f8245000a006453980f1151220f403b4021814e007404c801b00060084044805d0b2a167c015963501ca396401184e08057068403e80e5041500860158002803b02b4001401b8006117c05340079b12000c0378006802b0fbc1f8803101ce05aa003d5a30bd236845d88b93173e01c459092651e8a2a32001c007000600540378b8d16362ccc47980e100362eb40a080970bf602dc580401b8a9601b406a85fd0042153400d802f049a2f0c1318034800f001c02e401b81aa4d7c0174007802a000c03780e1014e0144123806d000e32241088a5d00b603c4075812b031a37b4186400780de00440228e59016a03840038015014e052c75b820922e20bcc02e8051048e084403a90b3082e2bc2003c0810006010424a805d00da006c041400380de038400a80bb016e000c023806f0022002c24780b900d6000443c8b2e800701ac023806f003a02bc001822301c643bc2598011244e4bac05c8879166d000e025805d00de43ec7aa92210022002c24780030172001a00ec0a7003a01bc00a818700cd022e72c801080cf37b418680e0803b3adc0084015800a01bc00a804117322c5c5418b2f19ee59c49344015800a01bc24a801516362ccc1078a86802b03b40028091016600540318b1f1e8a2a2a00ac0ed012202cc023804b00ce01bc057805d0b6e004405a80050072088c00e8015244243ec73c822f0452032c0f182c501f2022c0ab82570a0a10a2079d203161503b600280f301e204d454180ed151103ce00280eb01e32c5c58e80ed892a006a075c0eb166a45dc5cd40eb812e17c444b40e3960a0bcc03140e1890e004206ec06f16922c04032869701b1034e037809100f220548b98821092a03745cc861f0081016e0408b2d1686034c89740398cb2196c01c405980b6016200bcb83002e2dea03dc097002601ea06fc5f316fd03765cc804122622a0a001c1ab0005036e08f800281b306e400140d7855a000a062c0c50005035616680028003000482640d3800239c2068c5390005033e0008958819b000428740cb800211aa064c00109b9030e677800281830e2400140bf862a000a05ec153000502ee0de800281730004a5140b79bc2000a05ac0011dc502ce3478002815f26c400140ad9ee2000a055cfbf000502a6000833e814f502400140a5985a000a051d1650005028684b8002813f37dc001409d9bd2000a04cc4bd00050256344800281231b24001408f8d06000a046c681000502263388002810f0004593408580023542041c00116bd02060008b5680ff00045aa407b800234ba03bc00114f501d6000836e80e70004631407180022d8a036c5cd000501ae00082fc80cb00045ae406380022d8202bc68b0005014e0008af480a31a1c001404f80022cf2024c0010665011e2dd80028087000c021804f2175010e00880470086426402490a304663b3c4e990b68093011c0219099000240cca4540478b6e004485580b3046e42dc91490a28087004402190a304663b3c85b818b0191010e94c8617217900160028a80808300045ac403b80022c3a01cc0051549006e04b85f119610046001801b0022492c23d847d22c90046008801b01ae4e647ab823507aa024411e84e10722473a00dc0470022012401783f12496006c27085750121006e01c9255008e012401783f12496012c033801b0302061c6f6803b21fa427c80d8f312306488c085804103c60b14021805304a209642134043a4aa00e40c090fd2306078c0c3909f1bda406c02081c300220144023802f0096006c10a8249051a543c733825700862e72029c42904aa0192024c0470096019c008803924aa473c6af824b248a4c2c146924b09c20e2c0c081871bda014487e909f2036460c127810b0092330c10a80bc808f000c008822127124e2c1738de88077000417e828d1bda00ec80d4011800600441668e7b1cfa011c5ce814705462e7a023c00300220b3402385ff0072495425e8043171a2ebc111801d24960e9c10640438002011c73e8043163e2d845c88f45092a2a2c01080631705011e00082fd244641340218b0505e62d82021c003044626c49254011800646fc01c9255097a) (q (ReplayFast.packedGroup 5 0x1c0028025162629fc7a28b7a804b17cc0128a75002a1a4c54640258be600146448207018600a498b4007801a00640008025005a00d4006806f00320004017802b1626160c5a0801d0ed61db42f3886527621e440a88fed00da4ab42ba8487033609b40588006805b32242db85f3003a4c5cb0f948d0fea18144f780a2804b003400c8001005e16dc6d0801d162a2c4c590801f163a01b438e8b1f004736bc0e5401f877615a4055809b039606b40ec401da53600bc01086950c621a4c06281cb0e3a2eda006c06f19120064000802100d600745778b011d7a1dd4997800d14e6007c56b90b50d3624c40e58e4d15e606b401f401f800200bc00c8c8900d600740378b0115de0034539824715e63624498401d804216dc64080d880334ac400c401b80ee084403f40199616322400085b7003201b459b82a3167100669318b34802f196c02980c71d790056002865b0d3616243ba8ebd01e5000e01284ba800301bc0018d3d00021a5400a8b9b175a14048a29400802b1a542f88037171a3dfc5c440038006000403780150082019428080931a72018c009801b0bfa01fa00ac01100de000c32c80010d2a027c0188023003a005c2fe8015003600b400c81c7003d00b658d8a870a322cca00fc0af084a196434a809f0032081c758802d04c23b6c224819680332a0c0498a8a802f004403780010006125c32c8695013e00c424380190bfe006c05780590a561f343e587b10832005a00cc06f0cb2024403c8ad722e620cc0098bfd0dce2dfc064861f03e1005604887928007000434a809100de2e346448005171236dc2808b7928020844431400180020014001803d012242bc00a809700022a2458e813501d500560008003007a024412280391b12034c3198693262e2ce45e68a8c8003005400c83a70001006604f80110046003c04880030422218c644805a8003027c0088023001e02440018211084a000200ac079013e0044011800f006a0aec001803100de001c24780ff061900069a68d8922e612540208015173e00045a286ab165d000e04f80110062008c0378079090e000c00380190396003c8fa82d68033027c008803100de121c00383a704c2008c00c8005003e00cc31d8043026a30f48b9403380de121c04f80110062098400383a70032007c9a38c3d05022c5a00fc06f090e027c008803104c2001c1d38019159e017c8b9401980de1a4c0664003813e0044011809100f202bc00c82bb29164c2c121800f0066007c1838003008a13fc0ef81510bce012c00280470091012e05f80db0491012601c806f000a01240258097268e500458d404b8072267440a8b1b00e6) (ReplayFast.packedGroup 4 0x1a4c5468211170900260038027001e02dc0048a88801f00245c040078002001c11a80270b6e004c1dd889714aa04ac00a8a8d00121a540074015a69a0022009c027166a2a24001812b00262d2c34b835b19661a9c69b401380aa003a008c007000200bc0408087002e004400a80130106007404085b707761d1cab888208027020401785b70c3620843b68cf700ee008c00d4011802a021c008816d00250076013801a8027181405184ff00de01941468081005e16dc311851d05921fbc3f88de50eda1ebc12e8cf70026006a00bc06f00ca020464480010b6e014c2fa8003026a01dc00b8019a91a500430284ff0145005e037800100421a5c74b804f0176121a006c02f005616dc04e86c30c0a13fc9fd4007803200040178007001a01dc00e80170d2601c200bc03b1262013c05d807f010216dc00b80230106007c0384023805e16dc036871d00c6008c038401d80761a642f9801b002d0036003800d002b17a4038400d8102009c01d400780de0064000800d000e2c6c00e8015005b17a45d8401d80de2c6c05b80df0039005600a80258d262ec2003c00d000e02dc0128a7524d232240e487ee804b0034003801900020c2475e87710ee61b9c3fa8025005327bc05b806f000216dc05186050c3617a40664025805e00ac1d6876e800f))) (q (ReplayFast.packedGroup 3 0x3c6448005004216dc00180bb01ba003405c800b0025000e0378c890b6e000c580802501b1000e2db800d00060d6409a879514e5001600280bb00b5003e6448011000e01bc007806f000200842db848700273a5c00c400f80d600042db80cf090e1792003c06f000200842db800700da003c2438e97102a52343f78605014613fc28e8baf05462ec2007c0070bfe0004017800f0d2a00f40a8400f816e000403780070012205434d87ef10421dd400780290185003e5998cf7150d002603685b700122e441518b92800f00040178007000a2e3c1088b79172616dc5628a5480131a4c5c94007800200bc01380070012) (q (ReplayFast.packedGroup 1 0x2c542db93171945000e0019145000636840008c8900de00440018d89001217a405b8149005a2ce44eb87730fea45dc9348a82800700446448001000e) (ReplayFast.packedGroup 0 0x85b70006001458e806d163e322498b82a31641001658a80970be2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38022 : (runProg 6 (evenMask 217) (s38022,get4 s38022 0) p38022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h56 h64 h80 h84 h90 h91 h94 h100 h106 h107 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38022 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,Z6968,(R u1 Z4 1)⟩,⟨Z768,(R Z4715 u117 117),Z7630,Z768⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5250 u100 100),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u126 Z2818 126),Z6022,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4002 u100 100),Z7083,(R Z189 u100 100)⟩,⟨Z1060,(R (R (R Z4911 u20 20) u84 84) u106 106),(R Z7814 u44 44),Z1060⟩,⟨Z2024,(R (R Z5369 u90 90) u117 117),Z2024,Z2024⟩,⟨Z3105,Z6594,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7254 u28 28),(R u71 Z366 71)⟩,⟨(R Z1232 u120 120),(R (R Z5066 u20 20) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2402,(R Z5482 u91 91),Z2402,Z2402⟩,⟨Z3380,(R Z6784 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z581,(R Z4431 u106 106),(R (R Z7446 u28 28) u80 80),Z581⟩,⟨Z1650,(R (R Z5142 u20 20) u84 84),Z1650,Z1650⟩,⟨Z2613,(R (R Z5721 u107 107) u117 117),Z2613,Z2613⟩,⟨Z3594,Z6868,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3827,(R Z7004 u40 40),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4753 u20 20) u84 84) u91 91),(R Z7690 u28 28),(R u65 Z840 65)⟩,⟨(R Z1922 u117 117),(R Z5278 u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z6162,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩⟩,⟨⟨Z267,Z4055,Z7145,Z267⟩,⟨(R Z1101 u30 30),(R (R Z4940 u90 90) u100 100),(R (R Z7844 u40 40) u44 44),(R Z1101 u30 30)⟩,⟨(R u57 Z2102 57),(R Z5392 u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3202 126),Z6710,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4245,(R Z7284 u40 40),(R u65 Z427 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z5582 u117 117),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3430,Z6809,Z3430,Z3430⟩⟩,⟨⟨Z621,(R Z4515 u106 106),(R (R Z7474 u40 40) u80 80),Z621⟩,⟨(R u65 Z1701 65),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R (R Z5759 u106 106) u107 107),Z2651,Z2651⟩,⟨Z3642,Z6887,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,Z7037,(R u1 Z40 1)⟩,⟨(R Z887 u20 20),Z4778,(R Z7739 u28 28),(R Z887 u20 20)⟩,⟨Z1957,(R (R Z5316 u90 90) u91 91),Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R (R Z6335 u44 44) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z298,(R Z4106 u117 117),(R Z7168 u44 44),Z298⟩,⟨Z1129,Z4973,Z1129,Z1129⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R Z5433 u91 91) u106 106),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z6732,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4284 u90 90),(R (R Z7357 u28 28) u40 40),(R Z487 u90 90)⟩,⟨Z1464,(R (R Z5104 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u57 Z2512 57),(R Z5619 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3489,Z6827,Z3489,Z3489⟩⟩,⟨⟨Z657,(R Z4565 u106 106),(R Z7541 u40 40),Z657⟩,⟨Z1734,(R Z5195 u90 90),Z1734,Z1734⟩,⟨(R u56 Z2672 56),(R (R Z5798 u107 107) u117 117),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3675,(R Z6912 u40 40),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z88,Z3919,Z7061,Z88⟩,⟨Z943,(R Z4849 u106 106),(R Z7772 u44 44),Z943⟩,⟨(R u7 Z1990 7),(R Z5345 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z6489,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4145 u20 20) u84 84),(R Z7217 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5032 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2334,(R Z5459 u91 91),Z2334,Z2334⟩,⟨Z3326,(R Z6759 u40 40),Z3326,Z3326⟩⟩,⟨⟨Z519,(R (R Z4336 u91 91) u107 107),(R (R Z7413 u28 28) u80 80),Z519⟩,⟨(R Z1578 u63 63),(R (R Z5122 u20 20) u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2576,(R (R (R Z5668 u100 100) u106 106) u117 117),Z2576,Z2576⟩,⟨Z3545,Z6849,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z707 7),(R Z4615 u107 107),(R Z7591 u28 28),(R u7 Z707 7)⟩,⟨Z1773,(R Z5214 u91 91),Z1773,Z1773⟩,⟨Z2741,Z5855,Z2741,Z2741⟩,⟨Z3739,(R Z6938 u80 80),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R Z6978 u44 44),(R u1 Z12 1)⟩,⟨Z777,(R Z4736 u91 91),(R Z7639 u44 44),Z777⟩,⟨Z1885,Z5261,Z1885,Z1885⟩,⟨(R u56 Z2832 56),Z6049,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z194,(R Z4012 u106 106),(R Z7091 u44 44),Z194⟩,⟨(R Z1074 u117 117),(R (R Z4915 u20 20) u84 84),Z7821,(R Z1074 u117 117)⟩,⟨(R Z2078 u100 100),(R (R Z5375 u90 90) u106 106),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3115,Z6622,Z3115,Z3115⟩⟩,⟨⟨Z387,(R Z4190 u90 90),Z7265,Z387⟩,⟨(R u57 Z1239 57),(R (R Z5071 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2427 u63 63),(R (R Z5490 u91 91) u117 117),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3386,(R (R Z6788 u40 40) u80 80),Z3386,Z3386⟩⟩,⟨⟨Z588,(R Z4470 u100 100),(R (R Z7451 u28 28) u80 80),Z588⟩,⟨Z1659,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1659,Z1659⟩,⟨Z2629,(R Z5728 u117 117),Z2629,Z2629⟩,⟨Z3609,(R (R Z6874 u40 40) u44 44),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3831,(R Z7012 u44 44),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R (R Z4757 u20 20) u84 84),Z7698,(R u65 Z849 65)⟩,⟨Z1931,Z5285,Z1931,Z1931⟩,⟨(R u57 Z2938 57),(R Z6218 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z284,(R Z4060 u90 90),Z7150,Z284⟩,⟨Z1106,(R Z4946 u90 90),Z1106,Z1106⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5401 u90 90),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),Z6717,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨Z436,(R Z4263 u90 90),(R Z7295 u80 80),Z436⟩,⟨Z1358,(R (R (R (R Z5090 u20 20) u84 84) u91 91) u100 100),Z1358,Z1358⟩,⟨Z2485,(R (R Z5594 u100 100) u117 117),Z2485,Z2485⟩,⟨Z3445,(R Z6813 u40 40),Z3445,Z3445⟩⟩,⟨⟨Z631,Z4523,(R (R Z7485 u44 44) u80 80),Z631⟩,⟨Z1713,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1713,Z1713⟩,⟨Z2659,(R (R Z5764 u106 106) u117 117),Z2659,Z2659⟩,⟨Z3649,(R Z6891 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R Z7043 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4793 u90 90),(R Z7748 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨Z1963,(R (R Z5321 u90 90) u91 91),Z1963,Z1963⟩,⟨(R u121 Z2956 121),(R Z6382 u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4123 u20 20) u84 84),Z7180,(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R (R Z4998 u100 100) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2294 u100 100) u106 106),(R (R Z5443 u91 91) u100 100),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6738 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4294 u90 90),(R Z7373 u44 44),(R (R Z491 u90 90) u106 106)⟩,⟨Z1484,(R (R Z5108 u20 20) u84 84),Z1484,Z1484⟩,⟨(R u57 Z2525 57),(R Z5628 u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3501,Z6832,Z3501,Z3501⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4575 u106 106) u117 117),(R Z7548 u44 44),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5199 u90 90) u107 107),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u56 Z2683 56),(R (R Z5807 u107 107) u117 117),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3708,(R Z6922 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3939 u107 107),Z7065,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4864 u106 106) u117 117),(R (R Z7787 u40 40) u44 44),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1996 7),(R Z5350 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z6509,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7228 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),Z5045,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2344 u125 125),(R (R Z5465 u91 91) u106 106),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3337,(R Z6764 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4362 u91 91),(R (R Z7419 u44 44) u80 80),(R (R Z544 u91 91) u107 107)⟩,⟨(R u127 Z1589 127),(R (R (R (R Z5128 u20 20) u84 84) u100 100) u106 106),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2586,(R (R Z5683 u100 100) u117 117),Z2586,Z2586⟩,⟨Z3550,Z6853,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z716 7),(R Z4635 u117 117),(R Z7595 u28 28),(R u7 Z716 7)⟩,⟨Z1791,(R Z5220 u91 91),Z1791,Z1791⟩,⟨(R u62 (R u56 Z2774 56) 62),Z5962,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3756,(R Z6943 u80 80),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R Z6987 u40 40),(R u1 Z16 1)⟩,⟨Z783,(R Z4742 u107 107),(R Z7663 u44 44),Z783⟩,⟨Z1897,(R (R Z5268 u106 106) u107 107),Z1897,Z1897⟩,⟨(R u127 Z2869 127),Z6094,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4020,Z7100,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R Z4921 u90 90),(R Z7827 u44 44),Z1079⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5380 u90 90) u106 106),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3120,(R Z6653 u40 40),Z3120,Z3120⟩⟩,⟨⟨(R u1 Z398 1),(R Z4206 u100 100),Z7269,(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u127 Z2435 127),(R (R Z5504 u91 91) u117 117),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3413,Z6794,Z3413,Z3413⟩⟩,⟨⟨(R Z595 u80 80),(R Z4490 u100 100),(R (R Z7463 u40 40) u80 80),(R Z595 u80 80)⟩,⟨(R u1 Z1674 1),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2640,Z5736,Z2640,Z2640⟩,⟨Z3615,(R Z6878 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3839,(R Z7018 u44 44),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R (R Z4761 u20 20) u84 84),Z7710,(R u65 Z856 65)⟩,⟨(R Z1949 u46 46),Z5290,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2942 57),Z6269,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z289,(R Z4082 u106 106),Z7156,Z289⟩,⟨Z1115,(R Z4952 u91 91),Z1115,Z1115⟩,⟨Z2200,(R Z5410 u90 90),Z2200,Z2200⟩,⟨(R u127 Z3245 127),(R Z6721 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z453,(R Z4272 u90 90),(R Z7300 u80 80),Z453⟩,⟨Z1439,(R (R (R Z5094 u20 20) u84 84) u91 91),Z1439,Z1439⟩,⟨Z2497,(R Z5604 u117 117),Z2497,Z2497⟩,⟨Z3454,Z6817,Z3454,Z3454⟩⟩,⟨⟨Z644,(R Z4537 u117 117),Z7510,Z644⟩,⟨Z1723,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1723,Z1723⟩,⟨Z2663,(R Z5772 u106 106),Z2663,Z2663⟩,⟨Z3656,Z6895,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R Z7049 u44 44),(R u65 Z64 65)⟩,⟨(R Z915 u90 90),(R (R Z4803 u91 91) u106 106),(R Z7753 u28 28),(R Z915 u90 90)⟩,⟨Z1969,(R Z5334 u90 90),Z1969,Z1969⟩,⟨(R u121 Z2963 121),Z6406,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7194 u80 80),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),Z5010,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2316 u46 46),(R (R Z5447 u91 91) u100 100),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3303 126),(R Z6744 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z497,(R Z4315 u91 91),(R Z7398 u80 80),Z497⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5113 u20 20) u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2547 121),(R Z5639 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3517,(R Z6839 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z687,(R Z4591 u107 107),(R Z7559 u40 40),Z687⟩,⟨(R Z1763 u106 106),(R Z5203 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2714 u84 84) u120 120),Z5821,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3715,Z6926,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3976,(R Z7073 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R Z4899 u117 117),(R Z7803 u40 40),Z1032⟩,⟨(R u71 Z2012 71),(R (R Z5355 u90 90) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3046 121),(R Z6519 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4162 u20 20) u84 84),Z7240,(R u7 Z336 7)⟩,⟨Z1196,(R (R (R Z5058 u20 20) u84 84) u91 91),Z1196,Z1196⟩,⟨(R u126 Z2377 126),(R (R (R Z5469 u91 91) u106 106) u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,Z6773,Z3353,Z3353⟩⟩,⟨⟨Z548,(R Z4383 u106 106),(R (R Z7434 u28 28) u80 80),Z548⟩,⟨Z1606,(R (R (R Z5132 u20 20) u84 84) u100 100),Z1606,Z1606⟩,⟨Z2598,(R Z5696 u100 100),Z2598,Z2598⟩,⟨Z3568,(R Z6859 u44 44),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z725 7),Z4644,Z7609,(R u7 Z725 7)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5238 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z5990 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3760,(R Z6949 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3821,(R Z6994 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z4747 u117 117),Z7671,(R u1 Z817 1)⟩,⟨Z1908,(R Z5272 u106 106),Z1908,Z1908⟩,⟨(R u56 Z2891 56),Z6138,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4036 u117 117),(R Z7123 u40 40),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R Z4928 u107 107),(R Z7834 u40 40),Z1088⟩,⟨(R u57 Z2091 57),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z3181 62),(R Z6682 u40 40),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4219 u107 107),Z7275,(R u65 Z418 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5080 u20 20) u84 84) u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2449 u107 107),(R Z5557 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3424,(R Z6802 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z4506 u100 100),(R Z7468 u80 80),Z599⟩,⟨(R u65 Z1694 65),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,Z5745,Z2645,Z2645⟩,⟨Z3619,Z6883,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R Z7028 u40 40),(R u1 Z36 1)⟩,⟨Z881,(R (R Z4766 u20 20) u84 84),(R (R Z7723 u40 40) u44 44),Z881⟩,⟨Z1953,(R Z5303 u117 117),Z1953,Z1953⟩,⟨(R u57 Z2946 57),(R Z6322 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z294,(R Z4088 u107 107),(R Z7164 u40 40),Z294⟩,⟨(R Z1124 u94 94),(R Z4967 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2213 u44 44),(R (R Z5422 u91 91) u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 Z3255 127),(R Z6726 u40 40),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z461,(R (R Z4279 u90 90) u107 107),(R Z7305 u80 80),Z461⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R Z2505 u80 80),(R Z5610 u106 106),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3469,Z6822,Z3469,Z3469⟩⟩,⟨⟨Z651,(R (R Z4554 u106 106) u107 107),(R Z7518 u44 44),Z651⟩,⟨Z1727,(R (R Z5181 u20 20) u84 84),Z1727,Z1727⟩,⟨(R u56 Z2667 56),(R Z5789 u107 107),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3668,Z6899,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,Z7056,(R u65 Z68 65)⟩,⟨Z935,(R Z4838 u100 100),(R (R Z7761 u28 28) u40 40),Z935⟩,⟨Z1974,(R (R Z5340 u90 90) u100 100),Z1974,Z1974⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6418,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4136 u20 20) u84 84),(R Z7200 u80 80),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R Z5019 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2323,(R (R Z5454 u91 91) u106 106),Z2323,Z2323⟩,⟨Z3319,Z6753,Z3319,Z3319⟩⟩,⟨⟨Z512,(R (R Z4323 u91 91) u100 100),(R Z7404 u80 80),Z512⟩,⟨Z1553,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1553,Z1553⟩,⟨Z2563,(R (R Z5659 u100 100) u117 117),Z2563,Z2563⟩,⟨Z3528,(R (R Z6844 u28 28) u44 44),Z3528,Z3528⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4598 u107 107),(R Z7583 u40 40),(R (R Z702 u80 80) u94 94)⟩,⟨Z1767,(R (R Z5210 u91 91) u100 100),Z1767,Z1767⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z5839 u117 117),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3733,(R Z6934 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z163,Z3984,(R (R Z7077 u40 40) u80 80),Z163⟩,⟨Z1046,(R (R Z4907 u20 20) u84 84),(R Z7809 u40 40),Z1046⟩,⟨(R u71 Z2019 71),(R (R Z5361 u90 90) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6543 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4170 u20 20) u84 84),(R Z7249 u28 28),(R u7 Z342 7)⟩,⟨Z1222,(R (R Z5062 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u126 Z2390 126),(R (R Z5475 u91 91) u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,(R Z6780 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4399,(R (R Z7440 u44 44) u80 80),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5138 u20 20) u84 84) u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2608,(R Z5710 u106 106),Z2608,Z2608⟩,⟨Z3574,(R Z6864 u40 40),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z748 71),(R Z4679 u117 117),(R Z7618 u40 40),(R u71 Z748 71)⟩,⟨Z1828,Z5245,Z1828,Z1828⟩,⟨(R u62 Z2790 62),(R Z6010 u40 40),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3764,(R Z6961 u28 28),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,Z6969,(R u1 Z5 1)⟩,⟨Z770,(R Z4716 u117 117),(R Z7633 u28 28),Z770⟩,⟨Z1871,(R (R Z5254 u100 100) u117 117),Z1871,Z1871⟩,⟨(R (R Z2821 u117 117) u120 120),Z6029,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4007,Z7084,(R (R Z190 u84 84) u100 100)⟩,⟨Z1070,(R (R (R Z4912 u20 20) u84 84) u107 107),Z7817,Z1070⟩,⟨Z2058,(R Z5371 u90 90),Z2058,Z2058⟩,⟨Z3106,Z6602,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4182 u20 20) u84 84),(R Z7255 u28 28),(R u71 Z367 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5067 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2405,(R Z5483 u91 91),Z2405,Z2405⟩,⟨Z3382,(R Z6785 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z582,Z4447,(R (R (R Z7448 u28 28) u40 40) u80 80),Z582⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5143 u20 20) u84 84),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2619,(R Z5723 u107 107),Z2619,Z2619⟩,⟨Z3595,(R Z6869 u40 40),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3828,Z7006,(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R (R Z4754 u20 20) u84 84),(R (R Z7692 u28 28) u40 40),(R u65 Z843 65)⟩,⟨(R Z1923 u117 117),(R Z5279 u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z6179,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨Z268,Z4056,(R Z7147 u40 40),Z268⟩,⟨(R Z1102 u30 30),(R Z4941 u90 90),(R (R Z7845 u40 40) u44 44),(R Z1102 u30 30)⟩,⟨(R u121 Z2126 121),(R (R Z5393 u90 90) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),Z6713,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4248,(R Z7285 u40 40),(R u65 Z428 65)⟩,⟨(R Z1312 u28 28),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R Z5588 u100 100) u106 106),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3433,Z6810,Z3433,Z3433⟩⟩,⟨⟨Z625,(R Z4516 u106 106),(R (R (R Z7479 u40 40) u44 44) u80 80),Z625⟩,⟨(R u65 Z1703 65),(R (R Z5165 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2656,(R Z5761 u106 106),Z2656,Z2656⟩,⟨Z3644,Z6888,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R Z7038 u80 80),(R u1 Z41 1)⟩,⟨(R Z888 u20 20),(R (R Z4784 u90 90) u91 91),(R Z7741 u28 28),(R Z888 u20 20)⟩,⟨Z1960,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1960,Z1960⟩,⟨(R u121 Z2952 121),(R Z6342 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4108 u117 117),Z7170,(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z4975 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z5436 u91 91),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z6733 u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4288 u90 90),(R (R Z7358 u28 28) u44 44),(R Z488 u106 106)⟩,⟨(R Z1469 u30 30),(R (R (R Z5105 u20 20) u84 84) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2518 57),(R (R Z5621 u107 107) u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3491,(R Z6829 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z663,(R Z4566 u106 106),(R Z7542 u44 44),Z663⟩,⟨Z1735,(R (R Z5196 u90 90) u100 100),Z1735,Z1735⟩,⟨Z2674,(R Z5800 u107 107),Z2674,Z2674⟩,⟨Z3677,(R Z6913 u44 44),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3923,Z7062,(R u7 (R u1 Z89 1) 7)⟩,⟨Z956,(R Z4860 u106 106),Z7773,Z956⟩,⟨(R u7 Z1992 7),(R Z5346 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z6493 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4147 u20 20) u84 84),Z7219,(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R Z5038 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2336,(R (R Z5460 u91 91) u117 117),Z2336,Z2336⟩,⟨Z3327,(R Z6760 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R Z540 u91 91),(R Z4339 u91 91),(R Z7415 u80 80),(R Z540 u91 91)⟩,⟨Z1582,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1582,Z1582⟩,⟨Z2581,(R (R Z5670 u100 100) u106 106),Z2581,Z2581⟩,⟨Z3546,Z6850,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z710 7),Z4623,(R (R Z7592 u28 28) u40 40),(R u7 Z710 7)⟩,⟨Z1787,(R Z5215 u91 91),Z1787,Z1787⟩,⟨Z2743,(R Z5858 u117 117),Z2743,Z2743⟩,⟨Z3741,(R Z6939 u80 80),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,Z6980,(R u1 Z13 1)⟩,⟨Z779,(R Z4739 u100 100),Z7641,Z779⟩,⟨Z1893,Z5262,Z1893,Z1893⟩,⟨Z2838,Z6051,Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4014 u107 107),Z7092,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1075 u117 117),(R (R Z4916 u20 20) u84 84),(R (R Z7823 u40 40) u44 44),(R Z1075 u117 117)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5376 u90 90) u106 106),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3117,(R Z6634 u40 40),Z3117,Z3117⟩⟩,⟨⟨(R u1 Z389 1),(R Z4192 u90 90),Z7266,(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2429,(R Z5492 u91 91),Z2429,Z2429⟩,⟨Z3388,(R (R Z6789 u44 44) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z592,(R (R Z4478 u100 100) u107 107),(R Z7454 u80 80),Z592⟩,⟨(R u1 Z1663 1),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z5730,Z2632,Z2632⟩,⟨Z3611,(R Z6875 u40 40),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,Z7014,(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4758 u20 20) u84 84) u106 106),(R Z7707 u40 40),(R u65 Z851 65)⟩,⟨Z1934,Z5286,Z1934,Z1934⟩,⟨(R u57 Z2939 57),Z6226,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z285,(R Z4063 u91 91),(R Z7153 u40 40),Z285⟩,⟨Z1108,(R Z4947 u90 90),Z1108,Z1108⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5403 u90 90),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u127 Z3242 127),Z6718,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z440,(R (R Z4266 u90 90) u100 100),(R (R Z7297 u28 28) u80 80),Z440⟩,⟨Z1361,(R (R (R Z5091 u20 20) u84 84) u91 91),Z1361,Z1361⟩,⟨Z2486,(R Z5596 u100 100),Z2486,Z2486⟩,⟨Z3446,(R Z6814 u44 44),Z3446,Z3446⟩⟩,⟨⟨Z632,Z4524,(R Z7491 u28 28),Z632⟩,⟨Z1714,(R (R Z5170 u20 20) u84 84),Z1714,Z1714⟩,⟨Z2660,(R Z5766 u106 106),Z2660,Z2660⟩,⟨Z3651,Z6892,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,Z7045,(R u1 Z45 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4794 u90 90),(R (R Z7749 u28 28) u40 40),(R (R Z912 u84 84) u90 90)⟩,⟨Z1965,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1965,Z1965⟩,⟨(R u121 Z2957 121),(R Z6386 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4124 u20 20) u84 84),(R Z7183 u40 40),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R Z5002 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,(R (R (R Z5444 u91 91) u100 100) u106 106),Z2295,Z2295⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6740,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4305 u90 90),Z7375,(R (R Z492 u90 90) u106 106)⟩,⟨Z1485,(R (R Z5109 u20 20) u84 84),Z1485,Z1485⟩,⟨(R u121 Z2535 121),Z5630,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3503,Z6833,Z3503,Z3503⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4576 u106 106) u117 117),Z7550,(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5200 u90 90),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R Z2690 u20 20),(R (R Z5812 u107 107) u117 117),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3710,Z6923,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3967,(R Z7070 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4866 u106 106),(R Z7792 u44 44),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1997 7),(R (R Z5352 u90 90) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R Z6513 u40 40),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4152 u20 20) u84 84) u106 106),(R Z7233 u40 40),(R u71 Z333 71)⟩,⟨Z1182,(R Z5047 u117 117),Z1182,Z1182⟩,⟨(R Z2345 u125 125),(R (R Z5466 u91 91) u106 106),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3341,Z6766,Z3341,Z3341⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4364 u91 91),(R Z7421 u80 80),(R (R Z545 u91 91) u107 107)⟩,⟨(R u127 Z1594 127),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2587,(R Z5685 u100 100),Z2587,Z2587⟩,⟨Z3563,Z6856,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z720 7),(R Z4636 u117 117),(R Z7596 u28 28),(R u7 Z720 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5231 u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u62 Z2777 62),(R Z5970 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3757,(R Z6944 u80 80),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,(R Z6988 u44 44),(R u1 Z17 1)⟩,⟨Z784,Z4743,Z7665,Z784⟩,⟨Z1898,(R Z5269 u106 106),Z1898,Z1898⟩,⟨(R (R Z2874 u117 117) u120 120),Z6114,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4023,(R Z7102 u40 40),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1080,(R Z4922 u91 91),(R Z7828 u44 44),Z1080⟩,⟨Z2083,(R (R Z5382 u90 90) u107 107),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6666,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z401 1),Z4211,Z7270,(R u1 Z401 1)⟩,⟨(R u57 Z1251 57),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u127 Z2437 127),(R Z5538 u117 117),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3415,Z6795,Z3415,Z3415⟩⟩,⟨⟨Z596,(R Z4491 u100 100),(R (R Z7464 u44 44) u80 80),Z596⟩,⟨(R u1 Z1675 1),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2642,(R Z5739 u117 117),Z2642,Z2642⟩,⟨Z3616,(R Z6879 u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,Z7020,(R u65 Z33 65)⟩,⟨Z859,(R (R Z4762 u20 20) u84 84),(R Z7713 u40 40),Z859⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5294 u117 117),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u57 Z2943 57),Z6271,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z290,(R Z4083 u106 106),(R Z7158 u40 40),Z290⟩,⟨Z1118,(R (R Z4956 u91 91) u106 106),Z1118,Z1118⟩,⟨Z2207,(R (R Z5413 u90 90) u117 117),Z2207,Z2207⟩,⟨(R u127 Z3246 127),Z6723,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z456,(R (R Z4274 u90 90) u106 106),(R Z7301 u80 80),Z456⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z5095 u20 20) u84 84) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2502 u80 80),Z5606,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3455,Z6818,Z3455,Z3455⟩⟩,⟨⟨Z646,(R Z4539 u117 117),(R Z7512 u28 28),Z646⟩,⟨Z1724,(R (R Z5176 u20 20) u84 84),Z1724,Z1724⟩,⟨Z2664,(R (R Z5775 u106 106) u117 117),Z2664,Z2664⟩,⟨Z3661,(R Z6896 u40 40),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,Z7050,(R u65 Z65 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4805 u91 91),(R (R Z7754 u28 28) u40 40),(R (R Z916 u84 84) u90 90)⟩,⟨Z1971,(R Z5335 u90 90),Z1971,Z1971⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6409 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z7195 u80 80),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5015 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2318 u46 46),(R (R Z5448 u91 91) u100 100),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3306 126),Z6745,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z499,(R Z4316 u91 91),(R Z7399 u80 80),Z499⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5115 u20 20) u84 84) u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),Z5641,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3519,(R Z6840 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z696,(R Z4592 u107 107),(R Z7562 u44 44),Z696⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R Z5204 u90 90) u117 117),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z5824 u117 117),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3716,(R Z6927 u40 40),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3978 u20 20) u84 84),(R Z7074 u80 80),Z141⟩,⟨Z1038,(R (R Z4904 u20 20) u84 84),(R Z7804 u44 44),Z1038⟩,⟨(R u71 Z2013 71),(R (R Z5356 u90 90) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6526,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4164 u20 20) u84 84),(R Z7243 u40 40),(R u7 Z337 7)⟩,⟨(R u56 Z1197 56),(R (R Z5059 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u126 Z2382 126),(R (R Z5471 u91 91) u106 106),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3355,(R Z6774 u40 40),Z3355,Z3355⟩⟩,⟨⟨Z551,(R Z4384 u106 106),(R Z7436 u80 80),Z551⟩,⟨Z1614,(R (R (R Z5133 u20 20) u84 84) u100 100),Z1614,Z1614⟩,⟨Z2599,(R (R Z5698 u100 100) u117 117),Z2599,Z2599⟩,⟨Z3569,Z6860,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z742 71),(R Z4660 u117 117),Z7610,(R u71 Z742 71)⟩,⟨(R Z1817 u107 107),Z5239,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z5998,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3761,(R Z6954 u40 40),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R (R Z6996 u28 28) u40 40),(R u65 Z21 65)⟩,⟨(R u1 Z819 1),Z4749,(R Z7681 u40 40),(R u1 Z819 1)⟩,⟨Z1919,(R (R Z5273 u106 106) u117 117),Z1919,Z1919⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z6142,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨Z247,Z4042,(R Z7129 u28 28),Z247⟩,⟨Z1089,(R Z4933 u117 117),(R Z7835 u40 40),Z1089⟩,⟨(R u57 Z2093 57),(R (R Z5388 u90 90) u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6686 u40 40),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4220 u107 107),Z7276,(R u65 Z421 65)⟩,⟨Z1296,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1296,Z1296⟩,⟨Z2454,Z5560,Z2454,Z2454⟩,⟨Z3425,Z6806,Z3425,Z3425⟩⟩,⟨⟨Z609,(R Z4507 u100 100),(R (R Z7469 u40 40) u80 80),Z609⟩,⟨(R u65 Z1695 65),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2646,(R Z5748 u117 117),Z2646,Z2646⟩,⟨Z3620,Z6884,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R Z7029 u40 40),(R u1 Z37 1)⟩,⟨Z882,(R Z4768 u90 90),(R Z7725 u40 40),Z882⟩,⟨Z1954,(R Z5308 u117 117),Z1954,Z1954⟩,⟨(R u57 Z2947 57),(R Z6323 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z295,Z4091,(R Z7165 u40 40),Z295⟩,⟨(R Z1126 u94 94),Z4968,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2214 u44 44),(R Z5425 u91 91),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3256 127),(R Z6727 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z462,(R (R Z4280 u90 90) u107 107),(R Z7322 u28 28),Z462⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5100 u20 20) u84 84) u91 91),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2506 u80 80),(R (R Z5613 u106 106) u117 117),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3470,Z6823,Z3470,Z3470⟩⟩,⟨⟨Z652,(R (R Z4555 u106 106) u107 107),Z7520,Z652⟩,⟨Z1729,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1729,Z1729⟩,⟨Z2668,(R Z5790 u107 107),Z2668,Z2668⟩,⟨Z3670,Z6900,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3903 u20 20) u84 84),(R Z7058 u28 28),(R u65 Z69 65)⟩,⟨(R Z938 u20 20),(R (R Z4839 u100 100) u106 106),(R (R Z7762 u28 28) u40 40),(R Z938 u20 20)⟩,⟨Z1975,(R (R Z5342 u90 90) u106 106),Z1975,Z1975⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6430 u40 40),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4139 u20 20) u84 84),Z7207,(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R Z5027 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2325,(R Z5456 u91 91),Z2325,Z2325⟩,⟨Z3321,(R Z6754 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z514,(R (R Z4331 u91 91) u106 106),(R (R Z7406 u40 40) u80 80),Z514⟩,⟨Z1554,(R (R Z5119 u20 20) u84 84),Z1554,Z1554⟩,⟨Z2566,(R Z5661 u100 100),Z2566,Z2566⟩,⟨Z3530,(R Z6845 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R Z703 u94 94),(R Z4599 u107 107),(R Z7588 u28 28),(R Z703 u94 94)⟩,⟨Z1768,(R Z5211 u91 91),Z1768,Z1768⟩,⟨Z2732,Z5841,Z2732,Z2732⟩,⟨Z3735,(R Z6935 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3986 u90 90),(R (R Z7078 u44 44) u80 80),(R Z164 u20 20)⟩,⟨Z1049,(R (R Z4908 u20 20) u84 84),(R Z7810 u40 40),Z1049⟩,⟨(R u71 Z2021 71),(R (R Z5363 u90 90) u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z6549 u28 28) u40 40),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4171 u20 20) u84 84),(R Z7250 u28 28),(R u71 Z361 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5063 u20 20) u84 84) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2394 126),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3375,(R Z6781 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z574,Z4415,(R Z7442 u80 80),Z574⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5139 u20 20) u84 84) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2610,(R Z5711 u106 106),Z2610,Z2610⟩,⟨Z3589,(R Z6865 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z749 71),Z4687,(R (R Z7623 u40 40) u44 44),(R u71 Z749 71)⟩,⟨Z1834,(R Z5247 u100 100),Z1834,Z1834⟩,⟨(R u62 Z2792 62),(R Z6011 u40 40),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3775,Z6963,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R Z6972 u28 28),(R u1 Z6 1)⟩,⟨Z771,(R (R Z4733 u20 20) u84 84),Z7636,Z771⟩,⟨Z1874,(R Z5256 u100 100),Z1874,Z1874⟩,⟨Z2825,Z6030,Z2825,Z2825⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4010 u106 106),(R Z7085 u28 28),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1072 u117 117),(R (R Z4913 u20 20) u84 84),(R Z7818 u40 40),(R Z1072 u117 117)⟩,⟨Z2071,(R (R (R Z5373 u90 90) u106 106) u107 107),Z2071,Z2071⟩,⟨Z3107,(R Z6610 u40 40),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4183 u20 20) u84 84),(R Z7260 u40 40),(R u71 Z370 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5068 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2406,(R (R Z5484 u91 91) u117 117),Z2406,Z2406⟩,⟨Z3384,(R Z6786 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z586,(R Z4453 u117 117),(R (R (R Z7449 u28 28) u44 44) u80 80),Z586⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R (R Z5144 u20 20) u84 84) u117 117),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2620,Z5725,Z2620,Z2620⟩,⟨Z3596,(R Z6870 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,Z7009,(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R (R Z4755 u20 20) u84 84),(R (R Z7693 u28 28) u44 44),(R u65 Z845 65)⟩,⟨Z1924,(R (R Z5281 u107 107) u117 117),Z1924,Z1924⟩,⟨(R u57 Z2935 57),Z6202,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z269,(R Z4058 u90 90),(R Z7148 u44 44),Z269⟩,⟨Z1103,(R (R Z4942 u90 90) u106 106),(R Z7846 u40 40),Z1103⟩,⟨(R u121 Z2128 121),(R Z5395 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),Z6715,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4255 u90 90) u91 91),(R Z7293 u80 80),(R u65 Z430 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5088 u20 20) u84 84) u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2481,(R Z5590 u100 100),Z2481,Z2481⟩,⟨Z3441,Z6811,Z3441,Z3441⟩⟩,⟨⟨Z628,(R Z4518 u107 107),(R (R Z7481 u40 40) u80 80),Z628⟩,⟨(R u65 Z1704 65),(R (R Z5166 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2657,(R Z5762 u106 106),Z2657,Z2657⟩,⟨Z3645,Z6889,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,Z7041,(R u1 Z42 1)⟩,⟨Z897,(R (R Z4787 u90 90) u100 100),(R (R Z7743 u28 28) u40 40),Z897⟩,⟨Z1961,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1961,Z1961⟩,⟨(R u121 Z2953 121),Z6358,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4115,(R Z7173 u80 80),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z4987 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R Z5439 u91 91) u117 117),(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z6735,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4291 u90 90),(R Z7359 u28 28),(R (R Z489 u90 90) u106 106)⟩,⟨(R Z1470 u30 30),(R (R (R Z5106 u20 20) u84 84) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2521 57),(R Z5623 u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3498,Z6830,Z3498,Z3498⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4567 u106 106),Z7544,(R (R Z675 u30 30) u46 46)⟩,⟨Z1744,(R Z5197 u90 90),Z1744,Z1744⟩,⟨(R u56 Z2677 56),(R (R Z5803 u107 107) u117 117),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3679,Z6919,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3931,(R Z7063 u40 40),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4862 u106 106),(R Z7777 u40 40),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1993 7),(R Z5347 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),(R Z6495 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4148 u20 20) u84 84),(R Z7222 u40 40),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),Z5040,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2339,(R Z5462 u91 91),Z2339,Z2339⟩,⟨Z3333,Z6761,Z3333,Z3333⟩⟩,⟨⟨(R Z541 u107 107),(R Z4343 u91 91),(R Z7416 u80 80),(R Z541 u107 107)⟩,⟨(R u127 Z1583 127),(R (R Z5125 u20 20) u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2582,(R (R Z5672 u100 100) u107 107),Z2582,Z2582⟩,⟨Z3547,(R Z6851 u40 40),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z713 7),Z4625,(R (R Z7593 u28 28) u44 44),(R u7 Z713 7)⟩,⟨Z1788,(R Z5216 u91 91),Z1788,Z1788⟩,⟨Z2744,Z5954,Z2744,Z2744⟩,⟨Z3752,(R (R Z6941 u40 40) u80 80),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3795,(R Z6982 u28 28),(R u1 Z14 1)⟩,⟨Z780,Z4740,(R Z7645 u28 28),Z780⟩,⟨Z1894,(R Z5264 u117 117),Z1894,Z1894⟩,⟨(R Z2851 u63 63),Z6074,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4016 u107 107),(R Z7097 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R (R (R Z4917 u20 20) u84 84) u117 117),(R Z7824 u40 40),Z1076⟩,⟨(R Z2080 u120 120),(R (R Z5377 u90 90) u106 106),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3118,(R Z6638 u44 44),Z3118,Z3118⟩⟩,⟨⟨(R u1 Z392 1),(R Z4194 u91 91),(R Z7267 u40 40),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u127 Z2430 127),(R (R Z5495 u91 91) u117 117),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3390,(R Z6790 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z593 u80 80),(R Z4483 u100 100),(R Z7459 u80 80),(R Z593 u80 80)⟩,⟨(R u1 Z1666 1),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2633,Z5732,Z2633,Z2633⟩,⟨Z3613,(R Z6876 u40 40),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,Z7016,(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4759 u20 20) u84 84) u107 107),(R Z7708 u44 44),(R u65 Z853 65)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5287,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u57 Z2940 57),Z6245,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z287,(R Z4076 u100 100),(R Z7154 u44 44),Z287⟩,⟨Z1112,(R (R Z4948 u90 90) u117 117),Z1112,Z1112⟩,⟨(R Z2161 u46 46),(R (R Z5404 u90 90) u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u127 Z3243 127),Z6719,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z450,(R (R Z4267 u90 90) u100 100),(R Z7298 u80 80),Z450⟩,⟨(R Z1364 u28 28),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2488,Z5600,Z2488,Z2488⟩,⟨Z3449,Z6815,Z3449,Z3449⟩⟩,⟨⟨Z635,Z4530,(R Z7502 u28 28),Z635⟩,⟨Z1717,(R (R Z5172 u20 20) u84 84),Z1717,Z1717⟩,⟨Z2661,(R Z5769 u106 106),Z2661,Z2661⟩,⟨Z3653,Z6893,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,Z7046,(R u65 Z62 65)⟩,⟨(R Z913 u84 84),(R (R Z4795 u90 90) u117 117),(R (R Z7750 u28 28) u44 44),(R Z913 u84 84)⟩,⟨Z1966,(R (R Z5325 u90 90) u91 91),Z1966,Z1966⟩,⟨(R u121 Z2961 121),(R Z6387 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7191 u80 80),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z5003 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2306,(R (R (R Z5445 u91 91) u100 100) u107 107),Z2306,Z2306⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6741,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z493,(R Z4306 u90 90),(R Z7378 u40 40),Z493⟩,⟨Z1487,(R (R Z5110 u20 20) u84 84),Z1487,Z1487⟩,⟨(R u121 Z2541 121),(R Z5634 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,(R Z6834 u40 40),Z3505,Z3505⟩⟩,⟨⟨Z683,(R Z4583 u106 106),(R (R Z7557 u40 40) u44 44),Z683⟩,⟨(R Z1761 u100 100),(R Z5201 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2694,Z5818,Z2694,Z2694⟩,⟨Z3712,Z6924,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3974,(R Z7071 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z4876,(R Z7798 u40 40),Z1023⟩,⟨(R u71 Z2007 71),(R (R (R Z5353 u90 90) u100 100) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3034 57),(R Z6514 u40 40),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z334,(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7234 u44 44),Z334⟩,⟨Z1184,(R Z5052 u117 117),Z1184,Z1184⟩,⟨(R Z2346 u125 125),(R (R Z5467 u91 91) u106 106),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3351,(R Z6769 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z546,(R Z4375 u100 100),(R Z7427 u80 80),Z546⟩,⟨(R u127 Z1595 127),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2589,(R Z5691 u100 100),Z2589,Z2589⟩,⟨Z3564,Z6857,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z722 7),Z4641,(R Z7607 u40 40),(R u7 Z722 7)⟩,⟨(R Z1814 u100 100),(R Z5235 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 Z2780 62),Z5978,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3758,Z6946,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,Z6989,(R u1 Z18 1)⟩,⟨Z811,Z4745,(R Z7668 u40 40),Z811⟩,⟨Z1899,(R Z5270 u106 106),Z1899,Z1899⟩,⟨(R u56 Z2882 56),Z6126,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4026,Z7107,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,Z4926,(R Z7829 u44 44),Z1082⟩,⟨(R u57 Z2086 57),(R (R Z5383 u90 90) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6674 u40 40) u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4216 u106 106),(R Z7273 u40 40),(R u1 Z402 1)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u127 Z2441 127),(R (R Z5547 u106 106) u117 117),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3417,Z6799,Z3417,Z3417⟩⟩,⟨⟨(R Z597 u80 80),(R (R Z4498 u100 100) u117 117),(R Z7465 u80 80),(R Z597 u80 80)⟩,⟨(R u65 Z1689 65),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2643,Z5741,Z2643,Z2643⟩,⟨Z3617,(R Z6880 u44 44),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,Z7026,(R u65 Z34 65)⟩,⟨Z864,(R (R Z4763 u20 20) u84 84),(R Z7714 u44 44),Z864⟩,⟨Z1951,Z5296,Z1951,Z1951⟩,⟨(R u57 Z2944 57),(R Z6318 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z291,(R Z4084 u106 106),Z7160,Z291⟩,⟨Z1121,(R Z4960 u91 91),Z1121,Z1121⟩,⟨(R Z2210 u44 44),(R Z5420 u91 91),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3247 127),Z6724,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z459,(R (R Z4275 u90 90) u106 106),(R (R Z7302 u40 40) u80 80),Z459⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5096 u20 20) u84 84) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2503 u80 80),(R (R Z5608 u106 106) u107 107),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3456,(R Z6819 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z647,Z4545,Z7514,Z647⟩,⟨Z1725,(R (R Z5178 u20 20) u84 84),Z1725,Z1725⟩,⟨Z2665,(R Z5777 u106 106),Z2665,Z2665⟩,⟨Z3663,(R Z6897 u44 44),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,Z7051,(R u65 Z66 65)⟩,⟨Z928,(R Z4806 u91 91),(R (R (R Z7759 u28 28) u40 40) u44 44),Z928⟩,⟨Z1972,(R (R Z5336 u90 90) u117 117),Z1972,Z1972⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6410 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4131 u20 20) u84 84) u91 91),(R (R Z7197 u40 40) u80 80),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R Z5016 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2319 u46 46),(R (R (R Z5450 u91 91) u100 100) u117 117),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3317,Z6746,Z3317,Z3317⟩⟩,⟨⟨Z503,(R Z4319 u91 91),(R Z7400 u80 80),Z503⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5116 u20 20) u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2556 u117 117),(R Z5648 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3521,(R Z6841 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4595 u107 107),(R Z7568 u28 28),(R (R Z699 u80 80) u94 94)⟩,⟨Z1765,(R Z5206 u90 90),Z1765,Z1765⟩,⟨(R (R Z2716 u84 84) u100 100),Z5830,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3718,(R Z6928 u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z156,(R (R Z3979 u20 20) u84 84),(R Z7075 u80 80),Z156⟩,⟨Z1041,(R (R (R Z4905 u20 20) u84 84) u90 90),Z7806,Z1041⟩,⟨(R u71 Z2016 71),(R (R Z5357 u90 90) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,(R Z6537 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4166 u20 20) u84 84),(R Z7244 u44 44),(R u7 Z339 7)⟩,⟨(R Z1203 u20 20),(R (R Z5060 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 Z2384 126),(R (R Z5473 u91 91) u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3357,(R Z6775 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z557,(R Z4387 u107 107),(R Z7437 u80 80),Z557⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2602,(R (R Z5703 u100 100) u117 117),Z2602,Z2602⟩,⟨Z3570,Z6861,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z745 71),Z4667,(R Z7613 u40 40),(R u71 Z745 71)⟩,⟨Z1821,Z5241,Z1821,Z1821⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6002,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3762,(R Z6955 u44 44),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R (R Z6997 u28 28) u44 44),(R u65 Z22 65)⟩,⟨(R u1 Z821 1),(R (R Z4751 u20 20) u84 84),(R Z7683 u44 44),(R u1 Z821 1)⟩,⟨(R Z1920 u117 117),(R Z5275 u106 106),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6149 u40 40),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z262,(R (R Z4051 u20 20) u84 84),(R Z7130 u28 28),Z262⟩,⟨(R Z1098 u30 30),Z4935,(R Z7838 u44 44),(R Z1098 u30 30)⟩,⟨(R u57 Z2095 57),(R Z5390 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3200 126),(R Z6694 u44 44),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4224,(R Z7278 u40 40),(R u65 Z422 65)⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R (R Z5082 u20 20) u84 84) u90 90),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z5562 u117 117),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3427,Z6807,Z3427,Z3427⟩⟩,⟨⟨Z615,(R Z4508 u100 100),(R (R Z7470 u44 44) u80 80),Z615⟩,⟨(R u65 Z1698 65),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,(R (R Z5754 u106 106) u107 107),Z2647,Z2647⟩,⟨Z3633,Z6885,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R Z7030 u40 40),(R u1 Z38 1)⟩,⟨Z884,(R Z4774 u106 106),(R Z7734 u28 28),Z884⟩,⟨Z1955,(R (R Z5313 u90 90) u91 91),Z1955,Z1955⟩,⟨(R u57 Z2948 57),(R (R Z6330 u40 40) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z296,Z4095,(R Z7166 u40 40),Z296⟩,⟨(R Z1127 u94 94),(R Z4969 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2287,(R (R Z5431 u91 91) u100 100),Z2287,Z2287⟩,⟨(R u127 Z3257 127),Z6728,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z467,(R Z4281 u90 90),Z7337,Z467⟩,⟨Z1447,(R (R Z5102 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2507,(R Z5615 u106 106),Z2507,Z2507⟩,⟨Z3471,(R Z6824 u40 40),Z3471,Z3471⟩⟩,⟨⟨Z653,(R (R Z4556 u106 106) u107 107),(R Z7523 u28 28),Z653⟩,⟨Z1730,(R (R Z5185 u20 20) u84 84),Z1730,Z1730⟩,⟨Z2669,(R (R Z5792 u107 107) u117 117),Z2669,Z2669⟩,⟨Z3672,Z6901,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3911 u90 90),Z7059,(R u65 Z70 65)⟩,⟨(R Z940 u20 20),(R Z4841 u100 100),(R (R Z7764 u28 28) u44 44),(R Z940 u20 20)⟩,⟨Z1976,(R (R Z5343 u90 90) u107 107),Z1976,Z1976⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6442,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4142 u20 20) u84 84) u100 100),(R Z7210 u40 40),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),Z5030,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2330,(R Z5457 u91 91),Z2330,Z2330⟩,⟨Z3322,Z6756,Z3322,Z3322⟩⟩,⟨⟨Z515,(R (R Z4332 u91 91) u106 106),(R (R Z7407 u44 44) u80 80),Z515⟩,⟨Z1555,(R (R Z5120 u20 20) u84 84),Z1555,Z1555⟩,⟨Z2567,(R (R (R Z5663 u100 100) u106 106) u107 107),Z2567,Z2567⟩,⟨Z3531,(R Z6846 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4608 u107 107) u117 117),(R Z7589 u28 28),(R (R Z704 u80 80) u94 94)⟩,⟨Z1770,(R (R Z5212 u91 91) u106 106),Z1770,Z1770⟩,⟨Z2735,(R Z5843 u117 117),Z2735,Z2735⟩,⟨Z3737,(R (R Z6936 u28 28) u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z3988 u90 90),(R Z7079 u80 80),(R Z166 u20 20)⟩,⟨Z1051,(R (R (R Z4909 u20 20) u84 84) u100 100),(R Z7812 u44 44),Z1051⟩,⟨(R u71 Z2022 71),(R Z5366 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z6551 u28 28) u40 40),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4172 u20 20) u84 84),(R (R Z7252 u28 28) u40 40),(R u71 Z363 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5064 u20 20) u84 84) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2396 u106 106),(R (R Z5479 u91 91) u107 107),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3376,(R Z6782 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z575,Z4416,(R (R Z7444 u28 28) u80 80),Z575⟩,⟨Z1637,(R (R Z5140 u20 20) u84 84),Z1637,Z1637⟩,⟨Z2611,(R (R Z5713 u106 106) u117 117),Z2611,Z2611⟩,⟨Z3591,Z6866,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z751 71),Z4688,(R Z7624 u40 40),(R u71 Z751 71)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5248 u100 100) u106 106),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u126 Z2815 126),(R Z6014 u44 44),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3776,Z6965,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,Z6976,(R u1 Z7 1)⟩,⟨Z774,Z4734,Z7637,Z774⟩,⟨Z1879,(R Z5258 u106 106),Z1879,Z1879⟩,⟨(R u56 Z2826 56),Z6031,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4011 u106 106),(R Z7090 u40 40),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1073 u117 117),(R (R Z4914 u20 20) u84 84),(R Z7819 u44 44),(R Z1073 u117 117)⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5374 u90 90) u106 106),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3114,(R Z6614 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4184 u20 20) u84 84),(R Z7261 u44 44),(R Z386 u80 80)⟩,⟨Z1235,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1235,Z1235⟩,⟨(R Z2426 u63 63),(R Z5486 u91 91),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3385,(R Z6787 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z587,(R Z4455 u117 117),(R (R Z7450 u28 28) u80 80),Z587⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5146 u20 20) u84 84),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2623,Z5726,Z2623,Z2623⟩,⟨Z3606,Z6872,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R Z7011 u40 40),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R (R (R Z4756 u20 20) u84 84) u100 100),(R Z7694 u28 28),(R u65 Z847 65)⟩,⟨Z1930,(R Z5283 u107 107),Z1930,Z1930⟩,⟨(R u57 Z2936 57),Z6206,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z270,(R Z4059 u90 90),Z7149,Z270⟩,⟨Z1105,(R (R Z4943 u90 90) u107 107),(R Z7851 u44 44),Z1105⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5399 u90 90) u117 117),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3207 126),(R Z6716 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4256 u90 90) u91 91),(R Z7294 u80 80),(R u65 Z431 65)⟩,⟨Z1355,(R (R (R Z5089 u20 20) u84 84) u91 91),Z1355,Z1355⟩,⟨Z2482,(R Z5592 u100 100),Z2482,Z2482⟩,⟨Z3443,Z6812,Z3443,Z3443⟩⟩,⟨⟨Z629,(R Z4519 u107 107),(R (R Z7484 u44 44) u80 80),Z629⟩,⟨Z1712,(R (R Z5167 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2658,(R Z5763 u106 106),Z2658,Z2658⟩,⟨Z3647,Z6890,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,Z7042,(R u1 Z43 1)⟩,⟨Z909,(R (R Z4789 u90 90) u106 106),(R Z7745 u28 28),Z909⟩,⟨Z1962,(R (R Z5319 u90 90) u91 91),Z1962,Z1962⟩,⟨(R u121 Z2955 121),(R Z6363 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4116,(R Z7178 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z4989,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5441 u91 91),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6737,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4292 u90 90),(R Z7372 u40 40),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1472 u30 30),(R (R Z5107 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2524 57),Z5626,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3500,Z6831,Z3500,Z3500⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4570 u106 106),(R Z7547 u40 40),(R (R Z676 u30 30) u46 46)⟩,⟨Z1757,(R (R Z5198 u90 90) u106 106),Z1757,Z1757⟩,⟨(R u56 Z2678 56),(R Z5805 u107 107),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3707,Z6920,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3935 u106 106),(R Z7064 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u84 84),(R Z4863 u106 106),(R Z7778 u44 44),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),(R (R Z5348 u90 90) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),Z6502,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7223 u44 44),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R Z5043 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2342 u125 125),(R (R (R Z5464 u91 91) u106 106) u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3335,Z6762,Z3335,Z3335⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4352 u91 91),(R (R Z7418 u40 40) u80 80),(R (R Z543 u91 91) u107 107)⟩,⟨(R u127 Z1588 127),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2585,(R (R (R Z5676 u100 100) u107 107) u117 117),Z2585,Z2585⟩,⟨Z3548,(R Z6852 u44 44),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z714 7),Z4627,(R Z7594 u28 28),(R u7 Z714 7)⟩,⟨Z1790,(R (R Z5218 u91 91) u117 117),Z1790,Z1790⟩,⟨Z2772,Z5958,Z2772,Z2772⟩,⟨Z3753,(R (R Z6942 u44 44) u80 80),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,Z6984,(R u1 Z15 1)⟩,⟨Z781,(R Z4741 u106 106),(R (R Z7647 u28 28) u40 40),Z781⟩,⟨Z1895,Z5266,Z1895,Z1895⟩,⟨(R u127 Z2868 127),(R Z6083 u40 40),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4019,Z7099,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R Z4919 u20 20) u84 84),(R Z7825 u40 40),Z1077⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R (R Z5378 u90 90) u106 106) u117 117),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3119,Z6646,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z395 1),(R Z4196 u91 91),(R Z7268 u44 44),(R u1 Z395 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2431,(R Z5497 u91 91),Z2431,Z2431⟩,⟨Z3412,(R Z6791 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R Z594 u80 80),(R Z4489 u100 100),(R Z7461 u80 80),(R Z594 u80 80)⟩,⟨(R u1 Z1672 1),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2634,(R Z5734 u117 117),Z2634,Z2634⟩,⟨Z3614,(R Z6877 u40 40),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R Z7017 u40 40),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R (R Z4760 u20 20) u84 84),Z7709,(R u65 Z854 65)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5288 u117 117),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u57 Z2941 57),Z6266,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z288,Z4079,Z7155,Z288⟩,⟨Z1114,(R Z4950 u90 90),Z1114,Z1114⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5406 u90 90),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u127 Z3244 127),Z6720,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z452,(R Z4271 u90 90),(R Z7299 u80 80),Z452⟩,⟨(R Z1365 u28 28),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2491,Z5602,Z2491,Z2491⟩,⟨Z3451,Z6816,Z3451,Z3451⟩⟩,⟨⟨Z641,Z4531,(R Z7508 u44 44),Z641⟩,⟨Z1720,(R (R Z5173 u20 20) u84 84),Z1720,Z1720⟩,⟨Z2662,(R (R Z5770 u106 106) u117 117),Z2662,Z2662⟩,⟨Z3654,Z6894,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R Z7048 u40 40),(R u65 Z63 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4797 u90 90),(R Z7751 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1968,(R (R Z5330 u90 90) u106 106),Z1968,Z1968⟩,⟨(R u121 Z2962 121),Z6394,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z7192 u28 28) u80 80),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z5008 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2310,(R (R Z5446 u91 91) u100 100),Z2310,Z2310⟩,⟨(R u126 Z3302 126),(R Z6743 u40 40),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z496,(R Z4307 u90 90),(R Z7379 u44 44),Z496⟩,⟨Z1490,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1490,Z1490⟩,⟨(R u121 Z2542 121),Z5636,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3506,(R Z6835 u44 44),Z3506,Z3506⟩⟩,⟨⟨Z685,(R Z4584 u106 106),(R Z7558 u40 40),Z685⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5202 u90 90),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z5819 u117 117),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3713,Z6925,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3975,(R (R Z7072 u28 28) u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1024,Z4877,(R Z7799 u44 44),Z1024⟩,⟨(R u71 Z2010 71),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6515 u40 40),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z7238 u28 28),(R u7 Z335 7)⟩,⟨(R u56 Z1191 56),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2347 u125 125),(R (R Z5468 u91 91) u106 106),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3352,Z6772,Z3352,Z3352⟩⟩,⟨⟨Z547,Z4379,(R Z7432 u80 80),Z547⟩,⟨(R Z1600 u91 91),(R (R (R Z5131 u20 20) u84 84) u100 100),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2590,(R (R Z5694 u100 100) u117 117),Z2590,Z2590⟩,⟨Z3566,(R Z6858 u40 40),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z723 7),Z4643,(R Z7608 u44 44),(R u7 Z723 7)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5237 u106 106),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u62 Z2781 62),Z5986,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3759,Z6948,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,Z6990,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z4746,(R Z7669 u44 44),(R u1 Z814 1)⟩,⟨Z1902,(R Z5271 u106 106),Z1902,Z1902⟩,⟨(R u56 Z2885 56),(R Z6130 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4030,Z7120,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1083,(R Z4927 u106 106),Z7832,Z1083⟩,⟨(R u57 Z2089 57),(R (R Z5384 u90 90) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6675 u40 40) u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4218 u107 107),(R Z7274 u44 44),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u127 Z2443 127),(R (R Z5555 u107 107) u117 117),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3422,Z6800,Z3422,Z3422⟩⟩,⟨⟨(R Z598 u80 80),(R Z4505 u100 100),(R Z7466 u80 80),(R Z598 u80 80)⟩,⟨(R u65 Z1692 65),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2644,(R Z5743 u117 117),Z2644,Z2644⟩,⟨Z3618,Z6881,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R (R Z7027 u40 40) u44 44),Z35⟩,⟨Z869,(R (R (R Z4764 u20 20) u84 84) u117 117),(R Z7718 u40 40),Z869⟩,⟨Z1952,(R Z5299 u117 117),Z1952,Z1952⟩,⟨(R u57 Z2945 57),(R Z6321 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z293,(R Z4087 u107 107),(R (R Z7163 u40 40) u44 44),Z293⟩,⟨(R Z1123 u94 94),(R Z4964 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2212 u44 44),(R (R Z5421 u91 91) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3254 127),Z6725,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z460,(R (R Z4276 u90 90) u106 106),(R (R Z7303 u44 44) u80 80),Z460⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5097 u20 20) u84 84) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R Z2504 u80 80),(R Z5609 u106 106),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3458,Z6821,Z3458,Z3458⟩⟩,⟨⟨Z649,Z4548,(R Z7517 u40 40),Z649⟩,⟨Z1726,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1726,Z1726⟩,⟨Z2666,(R (R Z5784 u106 106) u117 117),Z2666,Z2666⟩,⟨Z3665,Z6898,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,Z7055,(R u65 Z67 65)⟩,⟨Z932,(R (R Z4809 u91 91) u117 117),(R (R Z7760 u28 28) u40 40),Z932⟩,⟨Z1973,(R Z5338 u90 90),Z1973,Z1973⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6411 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4132 u20 20) u84 84) u91 91),(R (R Z7198 u44 44) u80 80),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R (R Z5017 u106 106) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2320 u46 46),(R (R Z5452 u91 91) u100 100),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3318,Z6751,Z3318,Z3318⟩⟩,⟨⟨Z509,(R (R Z4321 u91 91) u100 100),(R Z7402 u80 80),Z509⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5117 u20 20) u84 84) u106 106),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2560,(R Z5657 u100 100),Z2560,Z2560⟩,⟨Z3524,(R (R Z6843 u28 28) u40 40),Z3524,Z3524⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4596 u107 107),(R Z7578 u28 28),(R (R Z701 u80 80) u94 94)⟩,⟨Z1766,(R Z5209 u91 91),Z1766,Z1766⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z5833 u117 117),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3719,(R Z6933 u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3983,(R Z7076 u80 80),(R Z162 u20 20)⟩,⟨Z1044,(R (R (R Z4906 u20 20) u84 84) u91 91),(R (R Z7808 u40 40) u44 44),Z1044⟩,⟨(R u71 Z2018 71),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6539 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4168 u20 20) u84 84),(R Z7248 u28 28),(R u7 Z340 7)⟩,⟨Z1210,(R (R (R Z5061 u20 20) u84 84) u100 100),Z1210,Z1210⟩,⟨(R u126 Z2388 126),(R (R Z5474 u91 91) u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,(R Z6779 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4391,(R (R Z7439 u40 40) u80 80),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5136 u20 20) u84 84) u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2607,(R Z5709 u106 106),Z2607,Z2607⟩,⟨Z3572,Z6863,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z746 71),Z4676,(R Z7614 u44 44),(R u71 Z746 71)⟩,⟨Z1822,(R Z5243 u117 117),Z1822,Z1822⟩,⟨(R u62 Z2789 62),Z6006,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3763,Z6957,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R Z6999 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4752 u20 20) u84 84) u90 90),(R Z7688 u28 28),(R u1 Z823 1)⟩,⟨(R Z1921 u117 117),(R Z5277 u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z6151 u40 40),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨Z265,(R (R Z4052 u20 20) u84 84),(R (R Z7132 u28 28) u40 40),Z265⟩,⟨(R Z1100 u30 30),(R (R Z4937 u90 90) u91 91),(R (R Z7843 u40 40) u44 44),(R Z1100 u30 30)⟩,⟨(R u57 Z2100 57),(R Z5391 u90 90),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3201 126),(R Z6695 u44 44),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4231,(R (R Z7283 u40 40) u44 44),(R u65 Z424 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5083 u20 20) u84 84) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5573 u117 117),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3428,(R Z6808 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z620,(R Z4514 u106 106),(R Z7472 u80 80),Z620⟩,⟨(R u65 Z1700 65),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R (R (R Z5757 u106 106) u107 107) u117 117),Z2649,Z2649⟩,⟨Z3635,(R Z6886 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R Z7032 u44 44),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),Z4776,(R (R Z7736 u28 28) u40 40),(R Z885 u20 20)⟩,⟨Z1956,(R (R (R Z5315 u90 90) u91 91) u100 100),Z1956,Z1956⟩,⟨(R u121 Z2949 121),(R (R Z6334 u44 44) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z297,Z4099,(R Z7167 u44 44),Z297⟩,⟨(R Z1128 u94 94),(R Z4970 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R Z5432 u91 91),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z6731,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z477,(R Z4283 u90 90),(R Z7338 u40 40),Z477⟩,⟨Z1461,(R (R (R Z5103 u20 20) u84 84) u100 100),Z1461,Z1461⟩,⟨(R u57 Z2509 57),(R Z5617 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3472,(R Z6825 u44 44),Z3472,Z3472⟩⟩,⟨⟨Z654,(R Z4559 u106 106),(R (R Z7526 u28 28) u40 40),Z654⟩,⟨Z1732,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1732,Z1732⟩,⟨(R u56 Z2671 56),(R Z5794 u107 107),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3674,Z6909,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3915 u91 91),Z7060,(R u65 Z71 65)⟩,⟨(R Z942 u20 20),(R Z4843 u100 100),(R Z7768 u28 28),(R Z942 u20 20)⟩,⟨Z1977,(R Z5344 u90 90),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6450,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4144 u20 20) u84 84) u100 100),(R Z7211 u44 44),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),Z5031,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2332,(R Z5458 u91 91),Z2332,Z2332⟩,⟨Z3323,Z6757,Z3323,Z3323⟩⟩,⟨⟨Z518,(R (R Z4335 u91 91) u107 107),(R Z7412 u80 80),Z518⟩,⟨Z1574,(R (R Z5121 u20 20) u84 84),Z1574,Z1574⟩,⟨Z2570,(R (R Z5664 u100 100) u106 106),Z2570,Z2570⟩,⟨Z3534,Z6848,Z3534,Z3534⟩⟩,⟨⟨Z705,(R Z4614 u107 107),(R Z7590 u28 28),Z705⟩,⟨Z1771,(R (R Z5213 u91 91) u107 107),Z1771,Z1771⟩,⟨Z2740,(R Z5848 u117 117),Z2740,Z2740⟩,⟨Z3738,(R Z6937 u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3995,(R Z7080 u80 80),(R Z188 u84 84)⟩,⟨Z1054,(R (R Z4910 u20 20) u84 84),(R Z7813 u44 44),Z1054⟩,⟨(R u71 Z2023 71),(R Z5367 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3102,(R Z6562 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R Z7253 u28 28) u44 44),(R u71 Z364 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5065 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2401,(R Z5481 u91 91),Z2401,Z2401⟩,⟨Z3378,(R (R Z6783 u28 28) u80 80),Z3378,Z3378⟩⟩,⟨⟨Z576,Z4427,(R (R Z7445 u28 28) u80 80),Z576⟩,⟨Z1639,(R (R Z5141 u20 20) u84 84),Z1639,Z1639⟩,⟨Z2612,(R Z5715 u106 106),Z2612,Z2612⟩,⟨Z3593,Z6867,Z3593,Z3593⟩⟩,⟨⟨(R Z754 u80 80),(R Z4714 u117 117),(R Z7625 u40 40),(R Z754 u80 80)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5249 u100 100) u107 107),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u126 Z2816 126),Z6018,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3778,(R Z6966 u40 40),Z3778,Z3778⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38022 ok38022)
