import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30633 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12886007872) (lf 1044939579503476798) (lf 155653)) (node (lf 1368103) (lf 900805694897848348) (lf 1368103) (lf 1368103)) (node (lf 14027448523) (lf 1117018059967332406) (lf 14027448523) (lf 14027448523)) (node (lf 958549) (lf 16845684774) (lf 958549) (lf 958549))) (node (node (lf 1155211) (lf 105562176880704) (lf 1155211) (lf 1155211)) (node (lf 62125695672337) (lf 13690830906) (lf 62125695672337) (lf 62125695672337)) (node (lf 51133398278171) (lf 7896125307828606435400) (lf 51133398278171) (lf 51133398278171)) (node (lf 3178765) (lf 6272523563778688778248) (lf 3178765) (lf 3178765))) (node (node (lf 1237139) (lf 868376) (lf 1237139) (lf 1237139)) (node (lf 106115691389089) (lf 15033303136) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564941984) (lf 1117009263874359380) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162439) (lf 936849886958714892) (lf 3162439) (lf 3162439))) (node (node (lf 6375612447) (lf 10469457948) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453641) (lf 1026915280154820652) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835899593) (lf 1130494775330652172) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408249) (lf 999887084515278880) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1204363) (lf 737291) (lf 130857454469224) (lf 1204363)) (node (lf 96218878664867) (lf 963856088204754972) (lf 96218878664867) (lf 96218878664867)) (node (lf 123709085573325) (lf 918844280247222330) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 1130507971886301232) (lf 2039929) (lf 2039929))) (node (node (lf 7526974222789667537028) (lf 1008922874092453972) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466533) (lf 125357211287616) (lf 1466533) (lf 1466533)) (node (lf 6241820701) (lf 9150593976835685220424) (lf 6241820701) (lf 6241820701)) (node (lf 3522841) (lf 96766150443016) (lf 3522841) (lf 3522841))) (node (node (lf 1237015) (lf 105557411708952) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 1116987273641377836) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 123152416637018) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391829) (lf 87970996813846) (lf 3391829) (lf 3391829))) (node (node (lf 14966841503) (lf 7527046286976412385308) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 125351036928054) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 1130514567211335702) (lf 7315742797) (lf 7315742797)) (node (lf 3383707) (lf 104464611000356) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 16644137080) (lf 1044942872669372484) (lf 11074084997)) (node (lf 97318390292621) (lf 85769424027676) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586579) (lf 116555749425210) (lf 6107586579) (lf 6107586579)) (node (lf 761917) (lf 1130525565012131902) (lf 761917) (lf 761917))) (node (node (lf 1695879) (lf 125353386180708) (lf 1695879) (lf 1695879)) (node (lf 11584834534455804051482) (lf 117661435084876) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6376087639) (lf 1008918473160212556) (lf 6376087639) (lf 6376087639)) (node (lf 3227943) (lf 114358336749576) (lf 3227943) (lf 3227943))) (node (node (lf 1261025489527685128) (lf 963880277192015896) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 112713432342723) (lf 8265006130714777223212) (lf 112713432342723) (lf 112713432342723)) (node (lf 1062975421309026468) (lf 125351842627684) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375457) (lf 7010483408616565243930) (lf 3375457) (lf 3375457))) (node (node (lf 123708011454609) (lf 1026906483658768412) (lf 123708011454609) (lf 123708011454609)) (node (lf 51132458688581) (lf 963880277192015926) (lf 51132458688581) (lf 51132458688581)) (node (lf 131407076245678) (lf 1130517866014703642) (lf 131407076245678) (lf 131407076245678)) (node (lf 94560952975371) (lf 122056931524646) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 1122313) (lf 105557411708935) (lf 15973613648) (lf 1122313)) (node (lf 4228243499) (lf 136350985551916) (lf 4228243499) (lf 4228243499)) (node (lf 14832804037) (lf 7517061178) (lf 14832804037) (lf 14832804037)) (node (lf 3162371) (lf 16845979722) (lf 3162371) (lf 3162371))) (node (node (lf 9731940489) (lf 1035913683047514136) (lf 9731940489) (lf 9731940489)) (node (lf 4228341807) (lf 14362034262) (lf 4228341807) (lf 4228341807)) (node (lf 53332690051105) (lf 1117004865827897420) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391803) (lf 7010501415318493364236) (lf 3391803) (lf 3391803))) (node (node (lf 51129505521691) (lf 1117010363385823256) (lf 51129505521691) (lf 51129505521691)) (node (lf 8412634141899923931268) (lf 9150503889449974857772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365787996326) (lf 1130493675550572552) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3441003) (lf 96767761055776) (lf 3441003) (lf 3441003))) (node (node (lf 15235080355) (lf 7379562406379015110684) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323533) (lf 117653784674358) (lf 130306155323533) (lf 130306155323533)) (node (lf 811091) (lf 138004682506272) (lf 811091) (lf 811091)) (node (lf 864776894657298439) (lf 15973302314) (lf 864776894657298439) (lf 864776894657298439))))) (node (node (node (node (lf 548883) (lf 13422911560) (lf 1044942878038360132) (lf 548883)) (node (lf 95668720124038) (lf 918820091930968092) (lf 95668720124038) (lf 95668720124038)) (node (lf 16040714443) (lf 136347495825462) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 138001058709546) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155085) (lf 918844284475113544) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 15033172026) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765570287955625000986) (lf 9150503904843137646664) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326221) (lf 6272568599774962565128) (lf 3326221) (lf 3326221))) (node (node (lf 10403111059) (lf 864785690750451736) (lf 10403111059) (lf 10403111059)) (node (lf 141300197744801) (lf 15301738596) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040483) (lf 1117010363385856086) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 1071961174314565644) (lf 3342663) (lf 3342663))) (node (node (lf 4228112407) (lf 116558702215196) (lf 4228112407) (lf 4228112407)) (node (lf 57729259970569) (lf 1035922479812231212) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 137998105100300) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506553) (lf 127554087092256) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597587) (lf 15301927012) (lf 12751257662) (lf 1597587)) (node (lf 95668988559498) (lf 9150548916650155622428) (lf 95668988559498) (lf 95668988559498)) (node (lf 1008921229322191048) (lf 1008916274136809530) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956300009) (lf 1130517867491098672) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 385055) (lf 1008923970718318603) (lf 385055) (lf 385055)) (node (lf 11437512784544503578662) (lf 136352327729216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305037) (lf 1035937872975020104) (lf 15101305037) (lf 15101305037)) (node (lf 3391773) (lf 936849886690279432) (lf 3391773) (lf 3391773))) (node (node (lf 47832447000599) (lf 125351036928024) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161584323) (lf 954857684640153644) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304034852) (lf 125351842578522) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3539285) (lf 96767089967126) (lf 3539285) (lf 3539285))) (node (node (lf 53330676293661) (lf 8412490002516081475612) (lf 53330676293661) (lf 53330676293661)) (node (lf 99739700883462732043010058) (lf 918839882200645686) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194605) (lf 1130525562327777302) (lf 7584194605) (lf 7584194605)) (node (lf 3506559) (lf 11006427172) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221601413) (lf 864785690750451723) (lf 122058944790596) (lf 13221601413)) (node (lf 130304007577765) (lf 11543199788) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 117655261069370) (lf 14295916691) (lf 14295916691)) (node (lf 2056413) (lf 1130517868833275972) (lf 2056413) (lf 2056413))) (node (node (lf 7600842271574581133446) (lf 7517061131) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362575931) (lf 126457528238156) (lf 4362575931) (lf 4362575931)) (node (lf 6376054815) (lf 1117004865827717196) (lf 6376054815) (lf 6376054815)) (node (lf 3244331) (lf 15973023752) (lf 3244331) (lf 3244331))) (node (node (lf 50031738740763) (lf 1117002666804314136) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311491) (lf 864785693971841068) (lf 125907840311491) (lf 125907840311491)) (node (lf 56631493189671) (lf 1117019159479058534) (lf 56631493189671) (lf 56631493189671)) (node (lf 3514795) (lf 6494019610548032061466) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453079184) (lf 864776894657544220) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 100344827939109294114947084) (lf 1117002666804314166) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454063665) (lf 138004682457114) (lf 62129454063665) (lf 62129454063665)) (node (lf 123154362794008) (lf 96768432144426) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 9740205138888510980100) (lf 117653516009483) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819243183) (lf 13690830902) (lf 12819243183) (lf 12819243183)) (node (lf 65427317907527) (lf 8265060184905422045248) (lf 65427317907527) (lf 65427317907527)) (node (lf 3318163) (lf 1130525566220091472) (lf 3318163) (lf 3318163))) (node (node (lf 10805715081) (lf 11543085080) (lf 10805715081) (lf 10805715081)) (node (lf 12886466734) (lf 14362165334) (lf 12886466734) (lf 12886466734)) (node (lf 12986944728738600452128) (lf 963886875604074580) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522875) (lf 7010528436916257636364) (lf 3522875) (lf 3522875))) (node (node (lf 10478164998020239958028) (lf 7114276888) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 56629748359235) (lf 9150539918246993887276) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500755045) (lf 138001058430984) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375473) (lf 855785095008075808) (lf 3375473) (lf 3375473))) (node (node (lf 1351717) (lf 864776896402423836) (lf 1351717) (lf 1351717)) (node (lf 8117504253868195217548) (lf 117655261069366) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023651) (lf 1130507971080994852) (lf 2023651) (lf 2023651)) (node (lf 1116978478823964700) (lf 104465416306736) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 1138821) (lf 14228185172) (lf 936859785516154954) (lf 1138821)) (node (lf 1400875) (lf 9150503880653881835548) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 963875879145439290) (lf 53331750395977) (lf 53331750395977)) (node (lf 974903) (lf 1130514568553513002) (lf 974903) (lf 974903))) (node (node (lf 81000834017446539126980612) (lf 112156226453515) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564995960976) (lf 917562) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510321755) (lf 9150539933640156676168) (lf 6510321755) (lf 6510321755)) (node (lf 3260687) (lf 7453205256490795139080) (lf 3260687) (lf 3260687))) (node (node (lf 1286291) (lf 1026915279751708696) (lf 1286291) (lf 1286291)) (node (lf 141300197630113) (lf 136354877866086) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504023779) (lf 1026938370301657174) (lf 15504023779) (lf 15504023779)) (node (lf 3375437) (lf 1071967771384430604) (lf 3375437) (lf 3375437))) (node (node (lf 10805829783) (lf 126454307012636) (lf 10805829783) (lf 10805829783)) (node (lf 128106595131529) (lf 1116987273641852972) (lf 128106595131529) (lf 128106595131529)) (node (lf 58830516477995) (lf 1130525561656688652) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375485) (lf 1071984265401270304) (lf 3375485) (lf 3375485)))) (node (node (node (lf 872488965) (lf 1106026) (lf 114361960628286) (lf 872488965)) (node (lf 26941055131661) (lf 1116978477548650524) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322158224) (lf 1117002666804314170) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140754200477928) (lf 104465953628222) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1302673) (lf 123151745499147) (lf 1302673) (lf 1302673)) (node (lf 16644571321) (lf 13422510152) (lf 16644571321) (lf 16644571321)) (node (lf 14832738461) (lf 954875277229064268) (lf 14832738461) (lf 14832738461)) (node (lf 3178785) (lf 882780298453483528) (lf 3178785) (lf 3178785))) (node (node (lf 84023517546408279781031942) (lf 900825483422728216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1017928978064244931) (lf 1026915279751823404) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 125909316706469) (lf 136347495776346) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359067) (lf 104463671476246) (lf 3359067) (lf 3359067))) (node (node (lf 87046201075363972919787536) (lf 9150359765465805717532) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 113263389532298) (lf 1008911876090232886) (lf 113263389532298) (lf 113263389532298)) (node (lf 15906676941) (lf 1130494776270176282) (lf 15906676941) (lf 15906676941)) (node (lf 117656804573195) (lf 15973253156) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 1105927) (lf 1116987274916986924) (lf 13959299142) (lf 1105927)) (node (lf 1062946280693907596) (lf 116559775957036) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1744981) (lf 7114276922) (lf 1744981) (lf 1744981)) (node (lf 140754267504860) (lf 138002265882694) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 3288473613) (lf 10469212184) (lf 3288473613) (lf 3288473613)) (node (lf 4362575901) (lf 117661971955796) (lf 4362575901) (lf 4362575901)) (node (lf 123160269340878) (lf 1026932872340865100) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178801) (lf 8559964867118130970636) (lf 3178801) (lf 3178801))) (node (node (lf 85232590957989897477251082) (lf 1117004865827602456) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125908377215173) (lf 900814490588217388) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777123) (lf 138001460928574) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424613) (lf 8560145018799807512602) (lf 3424613) (lf 3424613))) (node (node (lf 2885984291) (lf 963856087936090140) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323595) (lf 1026932871938015286) (lf 130306155323595) (lf 130306155323595)) (node (lf 13577312604388730732592) (lf 138001058627616) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 9060614168) (lf 104465013653546) (lf 9060614168) (lf 9060614168)))) (node (node (node (lf 900799099506311300) (lf 9329000506) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452267) (lf 15033172022) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631447) (lf 1008911876090445888) (lf 122609976631447) (lf 122609976631447)) (node (lf 3514795) (lf 1949813) (lf 3514795) (lf 3514795))) (node (node (lf 14027071633) (lf 13422362648) (lf 14027071633) (lf 14027071633)) (node (lf 12819218590) (lf 15301640282) (lf 12819218590) (lf 12819218590)) (node (lf 123710025212065) (lf 116555346821204) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408193) (lf 8191120057635816423436) (lf 3408193) (lf 3408193))) (node (node (lf 10805813389) (lf 123152819290136) (lf 10805813389) (lf 10805813389)) (node (lf 98530627489893313900199942) (lf 1026915279752085548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 1130517864806744072) (lf 66527500755017) (lf 66527500755017)) (node (lf 3482023) (lf 12349341728) (lf 3482023) (lf 3482023))) (node (node (lf 11611185315) (lf 864776897476165660) (lf 11611185315) (lf 11611185315)) (node (lf 8707854109071898083468) (lf 7516930102) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056403) (lf 138004682539044) (lf 2056403) (lf 2056403)) (node (lf 11543863340) (lf 11811733552) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 1138823) (lf 14362402902) (lf 15570763880) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 8412670146501176623132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553310987325458780586000) (lf 1035933474257109050) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 1130531061228175402) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293049477) (lf 112157300195339) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466531) (lf 116561118134336) (lf 1466531) (lf 1466531)) (node (lf 6510321749) (lf 1008916274136957000) (lf 6510321749) (lf 6510321749)) (node (lf 3227927) (lf 90169080578056) (lf 3227927) (lf 3227927))) (node (node (lf 14295474309) (lf 105557411676184) (lf 14295474309) (lf 14295474309)) (node (lf 1153027620231053472) (lf 94561892745260) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15504007331) (lf 1117010363385987158) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 15973056524) (lf 3178833) (lf 3178833))) (node (node (lf 12819095707) (lf 774704901438930972) (lf 12819095707) (lf 12819095707)) (node (lf 1044949476249731208) (lf 116553870164022) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13355929156955920744490) (lf 1130496975025029142) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3473789) (lf 7010555471708161441828) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630618117) (lf 1138800) (lf 8560289153779092930622) (lf 4630618117)) (node (lf 26941055082509) (lf 1008892085954936860) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 963886874261880890) (lf 6107603027) (lf 6107603027)) (node (lf 140754200363192) (lf 138001460543550) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1433739) (lf 136348770959450) (lf 1433739) (lf 1433739)) (node (lf 34638576115755) (lf 13422641224) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690034767) (lf 9150539935839179931724) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227941) (lf 936823494653034504) (lf 3227941) (lf 3227941))) (node (node (lf 117658348609670) (lf 1035933474257109016) (lf 117658348609670) (lf 117658348609670)) (node (lf 55531042054213) (lf 7527136367765052981292) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 123152819372128) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490139) (lf 114359276273686) (lf 3490139) (lf 3490139))) (node (node (lf 123708011454623) (lf 918820090991263772) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535388921925) (lf 105560632983606) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040902862) (lf 1130507970409906202) (lf 16040902862) (lf 16040902862)) (node (lf 1105944) (lf 107763280150566) (lf 1105944) (lf 1105944)))) (node (node (node (lf 581639) (lf 112159514787894) (lf 130857453813830) (lf 581639)) (node (lf 3288719403) (lf 125355869110316) (lf 3288719403) (lf 3288719403)) (node (lf 1531287650685304900) (lf 1117015860944044090) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 210014640521278) (lf 138003608223814) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5435957257) (lf 900805692213133336) (lf 5435957257) (lf 5435957257)) (node (lf 4362592315) (lf 126458065109076) (lf 4362592315) (lf 4362592315)) (node (lf 1008928926440472734) (lf 1035940071998275660) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3408183) (lf 7453178237092054122508) (lf 3408183) (lf 3408183))) (node (node (lf 85772310036618) (lf 116555749425176) (lf 85772310036618) (lf 85772310036618)) (node (lf 125907840311429) (lf 918828888023990316) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805324288167) (lf 1130480481410842632) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424615) (lf 6494001599448057430048) (lf 3424615) (lf 3424615))) (node (node (lf 12013838499) (lf 1035913683047759900) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301381) (lf 1026937269984591926) (lf 121510062301381) (lf 121510062301381)) (node (lf 958515) (lf 1130517866417356832) (lf 958515) (lf 958515)) (node (lf 10469212171) (lf 11409080362) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 106507) (lf 963875879145439243) (lf 106507) (lf 106507)) (node (lf 8781505959783715651750) (lf 917558) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135254360342678) (lf 8486511185782886891584) (lf 135254360342678) (lf 135254360342678)) (node (lf 3211529) (lf 138004683096168) (lf 3211529) (lf 3211529))) (node (node (lf 3422740499) (lf 737304) (lf 3422740499) (lf 3422740499)) (node (lf 1441187619047702576) (lf 16643981402) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123709890896033) (lf 1008922871877861460) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522881) (lf 96766418878476) (lf 3522881) (lf 3522881))) (node (node (lf 1302559) (lf 7517061144) (lf 1302559) (lf 1302559)) (node (lf 44535120453701) (lf 8412724198492798189612) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 138004682309640) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424627) (lf 107762877497376) (lf 3424627) (lf 3424627))) (node (node (lf 15369347237) (lf 7822320292945868685340) (lf 15369347237) (lf 15369347237)) (node (lf 6376005711) (lf 1117015860944044086) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 1130511269750145062) (lf 1728691) (lf 1728691)) (node (lf 1105978) (lf 127555160834096) (lf 1105978) (lf 1105978)))))) (node (node (node (node (node (lf 286725) (lf 12885426187) (lf 909834889216999492) (lf 286725)) (node (lf 10846928735012479320070) (lf 9150485866255372320796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966989007) (lf 1117019159478976566) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 1130525563401519142) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 105560632983563) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681342992) (lf 14227767354) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909905995) (lf 918844281186779208) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195149) (lf 630578719320277000) (lf 3195149) (lf 3195149))) (node (node (lf 1269907) (lf 917528) (lf 1269907) (lf 1269907)) (node (lf 141300197744825) (lf 136354475212896) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746397716005126304) (lf 1117009263874408532) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211591) (lf 12349177868) (lf 3211591) (lf 3211591))) (node (node (lf 2080595991) (lf 105563585773596) (lf 2080595991) (lf 2080595991)) (node (lf 57729259986953) (lf 1026915280557473836) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425608) (lf 1130496974353940492) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424633) (lf 114359947362336) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1335435) (lf 1138778) (lf 107764890763326) (lf 1335435)) (node (lf 783720904639398026) (lf 8265105201110486532124) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085573321) (lf 954873077803057210) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264583272) (lf 1130511270421233712) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7527046280383705464964) (lf 116557293158484) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515685) (lf 126456722931776) (lf 1515685) (lf 1515685)) (node (lf 6241755165) (lf 8486529204579442917448) (lf 6241755165) (lf 6241755165)) (node (lf 3162395) (lf 855785093397463048) (lf 3162395) (lf 3162395))) (node (node (lf 30238247673875) (lf 109955995090968) (lf 30238247673875) (lf 30238247673875)) (node (lf 5570601027) (lf 864785690750566444) (lf 5570601027) (lf 5570601027)) (node (lf 59930162274341) (lf 123152819290202) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424597) (lf 90170020102166) (lf 3424597) (lf 3424597))) (node (node (lf 1318945) (lf 7822194192156302082076) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 126450682773558) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742765) (lf 1130517865746268182) (lf 7315742765) (lf 7315742765)) (node (lf 3408255) (lf 8191210142822503530532) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221568645) (lf 94561624227851) (lf 111063828348996) (lf 13221568645)) (node (lf 95119232770189) (lf 1116978477548781596) (lf 95119232770189) (lf 95119232770189)) (node (lf 102157552558725185994768402) (lf 1117009263874179130) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1711431637323710524) (lf 1130531062570352702) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1433759) (lf 125351842578443) (lf 1433759) (lf 1433759)) (node (lf 11584834534455803985946) (lf 13690945612) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6376087631) (lf 1035940071327088716) (lf 6376087631) (lf 6376087631)) (node (lf 3309863) (lf 8560226073697495678984) (lf 3309863) (lf 3309863))) (node (node (lf 153933775577096) (lf 1008916274136809496) (lf 153933775577096) (lf 153933775577096)) (node (lf 117111478853827) (lf 8412580083304722071596) (lf 117111478853827) (lf 117111478853827)) (node (lf 1062977070777794724) (lf 1117018059967381604) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3408225) (lf 720660607472500762) (lf 3408225) (lf 3408225))) (node (node (lf 864779649745649808) (lf 85769020948508) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 42336231399437) (lf 109957203165238) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 16845586458) (lf 131407076245678) (lf 131407076245678)) (node (lf 3892510731) (lf 127554489745446) (lf 3892510731) (lf 3892510731)))) (node (node (node (lf 40133852209157) (lf 105557411708939) (lf 127558247841886) (lf 40133852209157)) (node (lf 4228243495) (lf 475190) (lf 4228243495) (lf 4228243495)) (node (lf 120960574963908) (lf 136347495776314) (lf 120960574963908) (lf 120960574963908)) (node (lf 3187075) (lf 1130525565817438282) (lf 3187075) (lf 3187075))) (node (node (lf 10805715085) (lf 85769020735512) (lf 10805715085) (lf 10805715085)) (node (lf 4228309039) (lf 123159664394326) (lf 4228309039) (lf 4228309039)) (node (lf 53332689952801) (lf 963886874530332756) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440955) (lf 90169349013516) (lf 3440955) (lf 3440955))) (node (node (lf 51129237069837) (lf 123151745499160) (lf 51129237069837) (lf 51129237069837)) (node (lf 8412670170696942895236) (lf 7896161321232462676012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 1130494775062216712) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457387) (lf 8191147090228696973344) (lf 3457387) (lf 3457387))) (node (node (lf 12013887651) (lf 7527136358968959959068) (lf 12013887651) (lf 12013887651)) (node (lf 121509793800333) (lf 1008923970718318646) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 1130494776941264932) (lf 679987) (lf 679987)) (node (lf 900805696709787676) (lf 855785096081817648) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 548899) (lf 13691314252) (lf 114361557975110) (lf 548899)) (node (lf 1035923583015338118) (lf 8265060165114212745244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 900825483422728250) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 1130507971483648042) (lf 8121147447) (lf 8121147447))) (node (node (lf 42334217805837) (lf 109960491647048) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995961004) (lf 15301640250) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765570287955624935450) (lf 8265096218100487585864) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3162383) (lf 82472499068936) (lf 3162383) (lf 3162383))) (node (node (lf 12013723795) (lf 918828887084204056) (lf 12013723795) (lf 12013723795)) (node (lf 106115288670369) (lf 136354743648356) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181475939) (lf 8412724221582542372950) (lf 7181475939) (lf 7181475939)) (node (lf 3162443) (lf 107761535320076) (lf 3162443) (lf 3162443))) (node (node (lf 6375596055) (lf 10469720092) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874249) (lf 9150620983040286703660) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093896) (lf 1130514566540247052) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539321) (lf 15973220384) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597603) (lf 15301959780) (lf 999903577189695550) (lf 1597603)) (node (lf 1417261) (lf 1008892084881145884) (lf 1417261) (lf 1417261)) (node (lf 8265082710607389065360) (lf 1026930672914726970) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303956299961) (lf 16845766704) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 81605370723245044590002182) (lf 117657073172566) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578646) (lf 112163608428616) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101304989) (lf 9150620998433449492552) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 12349145096) (lf 3440925) (lf 3440925))) (node (node (lf 84022336846697872777953286) (lf 7114014744) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235326147) (lf 963864884029112364) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132963) (lf 1117018059967332442) (lf 130307766132963) (lf 130307766132963)) (node (lf 3359063) (lf 8560081966206000955414) (lf 3359063) (lf 3359063))) (node (node (lf 53330676293657) (lf 8486276978811053899804) (lf 53330676293657) (lf 53330676293657)) (node (lf 113813212455107) (lf 954868679756480566) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315693645) (lf 138004682424342) (lf 7315693645) (lf 7315693645)) (node (lf 3539327) (lf 114360215797796) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1351813) (lf 900814492802809900) (lf 127556503011396) (lf 1351813)) (node (lf 130304007577741) (lf 105564659515436) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 1117010363385823290) (lf 14430134467) (lf 14430134467)) (node (lf 2105581) (lf 16845930564) (lf 2105581) (lf 2105581))) (node (node (lf 1187857) (lf 136348770959466) (lf 1187857) (lf 1187857)) (node (lf 4094124077) (lf 13691076684) (lf 4094124077) (lf 4094124077)) (node (lf 105784551419033653416149022) (lf 1008918473831350348) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 5682272791614206427148) (lf 3309867) (lf 3309867))) (node (node (lf 50031738707987) (lf 112156226453528) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377182403) (lf 9150449846254446313516) (lf 125908377182403) (lf 125908377182403)) (node (lf 65427854647335) (lf 136347495825514) (lf 65427854647335) (lf 65427854647335)) (node (lf 3539297) (lf 93468823470106) (lf 3539297) (lf 3539297))) (node (node (lf 1008911880453062800) (lf 900805692213379100) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 100344827939107644646129676) (lf 954875276826345526) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1657386792527921232) (lf 1130494776672829472) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 125353386082328) (lf 8560081977201117233194) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 9740205143287027277830) (lf 9328869434) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16040468655) (lf 14227767350) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 918839884616663104) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 138004682899536) (lf 3326211) (lf 3326211))) (node (node (lf 11879456905) (lf 442392) (lf 11879456905) (lf 11879456905)) (node (lf 12886466718) (lf 14362214486) (lf 12886466718) (lf 12886466718)) (node (lf 1585320401457250336) (lf 963886876006727764) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277119) (lf 765688907164893196) (lf 3277119) (lf 3277119))) (node (node (lf 10805813403) (lf 136347495645208) (lf 10805813403) (lf 10805813403)) (node (lf 56630151028807) (lf 8412679162496524402732) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498697) (lf 1130507969201946632) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408241) (lf 882806692772347936) (lf 3408241) (lf 3408241))) (node (node (lf 1315075282931302404) (lf 8265006121918684200988) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8707800064226900869260) (lf 1117010363385823286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023635) (lf 1130514568150859812) (lf 2023635) (lf 2023635)) (node (lf 11543085063) (lf 8191210149419573297200) (lf 11543085063) (lf 11543085063))))) (node (node (node (node (lf 1204357) (lf 14227767307) (lf 13960151120) (lf 1204357)) (node (lf 58827831877675) (lf 7896161312436369653788) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843418185) (lf 105559156588602) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798679) (lf 1130517867088445482) (lf 7986798679) (lf 7986798679))) (node (node (lf 95118293082253) (lf 112159514902604) (lf 95118293082253) (lf 95118293082253)) (node (lf 105564995944592) (lf 16643981370) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241869909) (lf 963880277460566088) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 87970057289736) (lf 3293455) (lf 3293455))) (node (node (lf 14295474323) (lf 94565516541976) (lf 14295474323) (lf 14295474323)) (node (lf 869299194036617376) (lf 917610) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789635) (lf 9150611998930776129622) (lf 15369789635) (lf 15369789635)) (node (lf 3391821) (lf 114358605185036) (lf 3391821) (lf 3391821))) (node (node (lf 12819112095) (lf 10469851164) (lf 12819112095) (lf 12819112095)) (node (lf 128107132035209) (lf 105557411708982) (lf 128107132035209) (lf 128107132035209)) (node (lf 1630362445917470794) (lf 138004682342412) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3391869) (lf 7010528450110397169700) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483101701) (lf 868363) (lf 122058542137406) (lf 2483101701)) (node (lf 33538124898341) (lf 8412724189696705167388) (lf 33538124898341) (lf 33538124898341)) (node (lf 1008921229187940496) (lf 112156226453562) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1153058410315186360) (lf 138001461477438) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1433745) (lf 7114276875) (lf 1433745) (lf 1433745)) (node (lf 34638710399027) (lf 123158724870216) (lf 34638710399027) (lf 34638710399027)) (node (lf 1008927826794610844) (lf 8265096220299510841420) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3244321) (lf 7674728314962298044424) (lf 3244321) (lf 3244321))) (node (node (lf 86871553228934) (lf 963875879145439256) (lf 86871553228934) (lf 86871553228934)) (node (lf 1613893) (lf 1035922479140782124) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 136347495825498) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391835) (lf 107762206408726) (lf 3391835) (lf 3391835))) (node (node (lf 87046201075363972785569808) (lf 85765799723036) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 112163810721930) (lf 1026926274868150326) (lf 112163810721930) (lf 112163810721930)) (node (lf 15906676909) (lf 1130496975293464602) (lf 15906676909) (lf 15906676909)) (node (lf 123154362793995) (lf 12349390886) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 73735) (lf 3892756491) (lf 1044949469739221062) (lf 73735)) (node (lf 1062944631225090188) (lf 117659287601196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51132995625029) (lf 7516930106) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986733119) (lf 138002668585030) (lf 7986733119) (lf 7986733119))) (node (node (lf 5435957261) (lf 774704900767711256) (lf 5435957261) (lf 5435957261)) (node (lf 4094009373) (lf 14227816532) (lf 4094009373) (lf 4094009373)) (node (lf 1008928926440472734) (lf 1026932872743518284) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211569) (lf 6051225687487578062860) (lf 3211569) (lf 3211569))) (node (node (lf 85232590957989897410068490) (lf 1008922871206674456) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111478853765) (lf 900814490990870572) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608643239) (lf 16845283398) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457381) (lf 127553684439066) (lf 3457381) (lf 3457381))) (node (node (lf 2886000675) (lf 85767947239452) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082829) (lf 112157702848566) (lf 114912724082829) (lf 114912724082829)) (node (lf 974965) (lf 1130507970812559392) (lf 974965) (lf 974965)) (node (lf 136348502523928) (lf 8191210146121038413866) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 109960357789828) (lf 7516667915) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819226791) (lf 15301640246) (lf 12819226791) (lf 12819226791)) (node (lf 135254830145746) (lf 1026926274868363328) (lf 135254830145746) (lf 135254830145746)) (node (lf 3547567) (lf 2056430) (lf 3547567) (lf 3547567))) (node (node (lf 14027202705) (lf 13690830872) (lf 14027202705) (lf 14027202705)) (node (lf 1581121) (lf 15435874394) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 116555749474388) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440961) (lf 8560054939110678544396) (lf 3440961) (lf 3440961))) (node (node (lf 14832378013) (lf 125351439925272) (lf 14832378013) (lf 14832378013)) (node (lf 98531217785703672605851654) (lf 94565114265644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 16845438984) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539313) (lf 999900283084193824) (lf 3539313) (lf 3539313))) (node (node (lf 125905692565667) (lf 864776897878818844) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 136347495645238) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 1130496976098770982) (lf 2056371) (lf 2056371)) (node (lf 1105974) (lf 111062486171696) (lf 1105974) (lf 1105974))))) (node (node (node (node (lf 1204359) (lf 14362435670) (lf 1949880) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 954848890023739420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901283135817486237712) (lf 105560230330426) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130775) (lf 138004682588202) (lf 16712130775) (lf 16712130775))) (node (node (lf 112711552835717) (lf 112159515033676) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466515) (lf 117660629778496) (lf 1466515) (lf 1466515)) (node (lf 6510321741) (lf 109958277054536) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 6272640657369000624136) (lf 3293463) (lf 3293463))) (node (node (lf 1745053) (lf 109955995058200) (lf 1745053) (lf 1745053)) (node (lf 1153027619828400288) (lf 864785690750533676) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1035953273856082082) (lf 1117010363386036310) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244369) (lf 84672461881366) (lf 3244369) (lf 3244369))) (node (node (lf 14966579355) (lf 774704901707366428) (lf 14966579355) (lf 14966579355)) (node (lf 127556839309448) (lf 117653516009526) (lf 127556839309448) (lf 127556839309448)) (node (lf 1941613) (lf 138001058545686) (lf 1941613) (lf 1941613)) (node (lf 3506557) (lf 96768029491236) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630814725) (lf 16643981319) (lf 1071984267414536254) (lf 4630814725)) (node (lf 33538124849165) (lf 9150593952646429409308) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107619411) (lf 116554273030202) (lf 6107619411) (lf 6107619411)) (node (lf 958525) (lf 1130514569895690302) (lf 958525) (lf 958525))) (node (node (lf 1695883) (lf 123152416636939) (lf 1695883) (lf 1695883)) (node (lf 34638576050203) (lf 13422690376) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338139) (lf 8265105227498765598796) (lf 6510338139) (lf 6510338139)) (node (lf 3309861) (lf 9127378952) (lf 3309861) (lf 3309861))) (node (node (lf 18143619768329) (lf 105560632983576) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042086981) (lf 7822284272944942678060) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062977070778040516) (lf 1117015860944175200) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3178845) (lf 122055857782806) (lf 3178845) (lf 3178845))) (node (node (lf 106113677893777) (lf 954848888547098652) (lf 106113677893777) (lf 106113677893777)) (node (lf 51132727140427) (lf 1116998268757737526) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040902830) (lf 1130511268944838682) (lf 16040902830) (lf 16040902830)) (node (lf 196619) (lf 11140644902) (lf 196619) (lf 196619)))) (node (node (node (lf 1122439) (lf 9329000502) (lf 1071984268219842634) (lf 1122439)) (node (lf 3288719399) (lf 126455380754476) (lf 3288719399) (lf 3288719399)) (node (lf 1531287651155091524) (lf 125351842578490) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 17249018081) (lf 138004279394374) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288604689) (lf 963856087935844376) (lf 3288604689) (lf 3288604689)) (node (lf 4362592311) (lf 14227947604) (lf 4362592311) (lf 4362592311)) (node (lf 122609909481630) (lf 9150621000632472748108) (lf 122609909481630) (lf 122609909481630)) (node (lf 3424567) (lf 84671790792716) (lf 3424567) (lf 3424567))) (node (node (lf 86871821664394) (lf 1117009263874179096) (lf 86871821664394) (lf 86871821664394)) (node (lf 125908377182341) (lf 8412634126500250615852) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365787996386) (lf 1130485978969063432) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3457383) (lf 8191120068630932701216) (lf 3457383) (lf 3457383))) (node (node (lf 15235063971) (lf 85769020981276) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323589) (lf 116555346772022) (lf 130306155323589) (lf 130306155323589)) (node (lf 974947) (lf 10738376736) (lf 974947) (lf 974947)) (node (lf 10470121500) (lf 111062083518506) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 221195) (lf 105559156588555) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 16643981366) (lf 1450033) (lf 1450033)) (node (lf 135254830145686) (lf 1008911877164236864) (lf 135254830145686) (lf 135254830145686)) (node (lf 3227913) (lf 5534653800828964536328) (lf 3227913) (lf 3227913))) (node (node (lf 5570224147) (lf 15033171992) (lf 5570224147) (lf 5570224147)) (node (lf 1441187619047702560) (lf 125359358771296) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 141302345375905) (lf 9150593983432754987092) (lf 141302345375905) (lf 141302345375905)) (node (lf 3547567) (lf 8560081960708442816524) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 136347495825432) (lf 2214846491) (lf 2214846491)) (node (lf 57729259987013) (lf 1008900881645305900) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835916005) (lf 1130488178260787212) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506547) (lf 8191237162221244547104) (lf 3506547) (lf 3506547))) (node (node (lf 125905692565637) (lf 900805693421453340) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 1035953265466703926) (lf 5302214727) (lf 5302214727)) (node (lf 1126035161941164210) (lf 137999849930790) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 475147) (lf 15973351472) (lf 475147) (lf 475147)))))) (node (node (node (node (node (lf 548869) (lf 12886040640) (lf 936856486981271620) (lf 548869)) (node (lf 10847144907794593103878) (lf 7822338307344378200092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040730831) (lf 7517061174) (lf 16040730831) (lf 16040730831)) (node (lf 991351) (lf 138004682555430) (lf 991351) (lf 991351))) (node (node (lf 1400971) (lf 105562445316160) (lf 1400971) (lf 1400971)) (node (lf 106114751783085) (lf 14362001466) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909840411) (lf 918844282260521032) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 7453115184498247565320) (lf 3244301) (lf 3244301))) (node (node (lf 1466515) (lf 16643981336) (lf 1466515) (lf 1466515)) (node (lf 106115691323553) (lf 126459138850916) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214564843680) (lf 1026938369496268886) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3227975) (lf 7453340366678639755276) (lf 3227975) (lf 3227975))) (node (node (lf 4228112411) (lf 109961632350236) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874309) (lf 9150611975841031946284) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093924) (lf 1130500272888872972) (lf 136355080093924) (lf 136355080093924)) (node (lf 3449251) (lf 1071971071261540384) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 15033491552) (lf 8191237178713918963774) (lf 1597579)) (node (lf 95669055742090) (lf 963856089278496796) (lf 95669055742090) (lf 95669055742090)) (node (lf 123709085556937) (lf 963880277192015930) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988264583272) (lf 138000521019440) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7527046286980976582794) (lf 117656804606038) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12349489316) (lf 12885770304) (lf 12349489316) (lf 12349489316)) (node (lf 105180088500219139439820828) (lf 1026930673720262728) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3195163) (lf 882806691161735176) (lf 3195163) (lf 3195163))) (node (node (lf 30238650343447) (lf 6040272920) (lf 30238650343447) (lf 30238650343447)) (node (lf 5033746499) (lf 900814488306401324) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280644) (lf 1117015860944044122) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473749) (lf 91269531746326) (lf 3473749) (lf 3473749))) (node (node (lf 35736342732825) (lf 774704903854850076) (lf 35736342732825) (lf 35736342732825)) (node (lf 58829979639883) (lf 136347495383094) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194661) (lf 10067288086) (lf 7584194661) (lf 7584194661)) (node (lf 3441023) (lf 1071961175925178404) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1155205) (lf 94561892663303) (lf 114362363281476) (lf 1155205)) (node (lf 130303739125901) (lf 1116978477548830748) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430150867) (lf 117653784674362) (lf 14430150867) (lf 14430150867)) (node (lf 2105595) (lf 138004682752062) (lf 2105595) (lf 2105595))) (node (node (lf 1695903) (lf 1117018061242564708) (lf 1695903) (lf 1695903)) (node (lf 11584825526706189451290) (lf 123158993305676) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376087583) (lf 112157300310092) (lf 6376087583) (lf 6376087583)) (node (lf 3162411) (lf 122054918258696) (lf 3162411) (lf 3162411))) (node (node (lf 1269787) (lf 109958276907032) (lf 1269787) (lf 1269787)) (node (lf 125907571876035) (lf 8486367059599694495788) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 1117018059967430756) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 6272631660065350516762) (lf 3440993) (lf 3440993))) (node (node (lf 1008894837821505680) (lf 85769423601692) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 59928820162629) (lf 1026930672914726966) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722695761) (lf 1130525562596212762) (lf 62129722695761) (lf 62129722695761)) (node (lf 105562176487448) (lf 15973269542) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 9739988966106397196292) (lf 109960491499578) (lf 15973728350) (lf 9739988966106397196292)) (node (lf 11879702699) (lf 12885426230) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 136347495825466) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 138004682850378) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 85769423388696) (lf 11879456909) (lf 11879456909)) (node (lf 96111964126363120197550110) (lf 125358687682646) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457348688) (lf 8265105231896812109908) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473723) (lf 8560027917512914272268) (lf 3473723) (lf 3473723))) (node (node (lf 10478164998020239958042) (lf 125351037190168) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8412670172895966150788) (lf 954857686116761644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 1130496974085505032) (lf 1908841) (lf 1908841)) (node (lf 3506539) (lf 8560081971703559094304) (lf 3506539) (lf 3506539))) (node (node (lf 15235113123) (lf 7822284264148849655836) (lf 15235113123) (lf 15235113123)) (node (lf 130305886822541) (lf 1026938369496236086) (lf 130305886822541) (lf 130305886822541)) (node (lf 13651122103079349665842) (lf 1130496975964553252) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 918820095219302428) (lf 12349472816) (lf 918820095219302428) (lf 918820095219302428))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13690830859) (lf 1507398) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 918820093004709916) (lf 126455045701766) (lf 126455045701766)) (node (lf 1712209) (lf 918839882200645690) (lf 1712209) (lf 1712209)) (node (lf 974951) (lf 1130511270018580522) (lf 974951) (lf 974951))) (node (node (lf 80999653353768227677749252) (lf 109960491778120) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318457409680) (lf 15435874362) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765561280206010400794) (lf 954873079279550536) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211535) (lf 5903651732698609958920) (lf 3211535) (lf 3211535))) (node (node (lf 14161207443) (lf 954857684640038936) (lf 14161207443) (lf 14161207443)) (node (lf 141300197695665) (lf 15435907174) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181492323) (lf 1008923971792142422) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 9395814412) (lf 3195211) (lf 3195211))) (node (node (lf 6375858207) (lf 123155772080156) (lf 6375858207) (lf 6375858207)) (node (lf 128107132035269) (lf 94565517049900) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080077512) (lf 1130517865075179532) (lf 136355080077512) (lf 136355080077512)) (node (lf 3187075) (lf 8560289137286418513952) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 15436144742) (lf 130854634963006) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 85769021243420) (lf 26941055131685) (lf 26941055131685)) (node (lf 941365585509941392) (lf 109958276907066) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136905775456441) (lf 1130525564072607792) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187979) (lf 117656804786262) (lf 1187979) (lf 1187979)) (node (lf 11437512780695877238806) (lf 116561655005256) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832804045) (lf 109958679838792) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 1044936277747367944) (lf 3490077) (lf 3490077))) (node (node (lf 84023517438318590189256710) (lf 7516667928) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161633475) (lf 94564040261676) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425541) (lf 1117019159478976602) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424599) (lf 855785094336987158) (lf 3424599) (lf 3424599))) (node (node (lf 87045020344130017658339344) (lf 774704904928591900) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 927853687049044106) (lf 963875879145439286) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693613) (lf 1130491477735243802) (lf 7315693613) (lf 7315693613)) (node (lf 94567060045835) (lf 122056797306916) (lf 94567060045835) (lf 94567060045835)))) (node (node (node (lf 1613957) (lf 963864887317676076) (lf 13556596806) (lf 1613957)) (node (lf 792728653582860428) (lf 109962706092076) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 123151745499194) (lf 14430134419) (lf 14430134419)) (node (lf 2105565) (lf 1130525565414785092) (lf 2105565) (lf 2105565))) (node (node (lf 1140957193) (lf 136348502524016) (lf 1140957193) (lf 1140957193)) (node (lf 4094124061) (lf 13691125836) (lf 4094124061) (lf 4094124061)) (node (lf 123710025162959) (lf 1008918474234003532) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375405) (lf 6272568601973985820684) (lf 3375405) (lf 3375405))) (node (node (lf 85231410240267290920763402) (lf 1008918473160097816) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747322053) (lf 7822320301741961707564) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400238713586335814) (lf 137997837049864) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3375461) (lf 12349292570) (lf 3375461) (lf 3375461))) (node (node (lf 1335331) (lf 918820090991296540) (lf 1335331) (lf 1335331)) (node (lf 100344827939109294114897932) (lf 112156226453558) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1657386792527921200) (lf 1130496975696117792) (lf 1657386792527921200) (lf 1657386792527921200)) (node (lf 125353654517784) (lf 12349423658) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 79174032212100) (lf 123151745236999) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452199) (lf 14362001462) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248672278) (lf 954868681635692608) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3449251) (lf 16846143582) (lf 3449251) (lf 3449251))) (node (node (lf 14026940553) (lf 475160) (lf 14026940553) (lf 14026940553)) (node (lf 105565935485086) (lf 136353804124246) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585320401323032608) (lf 9150548947436481200212) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3350935) (lf 7453250294686092181516) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 1026943867054456856) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630687899719) (lf 963864885371519020) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642343) (lf 137997836664840) (lf 66528037642343) (lf 66528037642343)) (node (lf 3441009) (lf 101165807747104) (lf 3441009) (lf 3441009))) (node (node (lf 10773348923200854310916) (lf 8412580074508629049372) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8707854109071898132620) (lf 125351037190198) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023603) (lf 1130517866685792292) (lf 2023603) (lf 2023603)) (node (lf 11543830572) (lf 1071961176730484784) (lf 11543830572) (lf 11543830572))))) (node (node (node (node (lf 1335429) (lf 14228217940) (lf 1044949475108126800) (lf 1335429)) (node (lf 58827831894059) (lf 954848888949997596) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192781) (lf 1008911876090232890) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798647) (lf 16845717546) (lf 7986798647) (lf 7986798647))) (node (node (lf 112710479126669) (lf 1008918476045942860) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 109964048269376) (lf 1466419) (lf 1466419)) (node (lf 6241869901) (lf 8265105225299742343240) (lf 6241869901) (lf 6241869901)) (node (lf 3326223) (lf 8191075019440519381000) (lf 3326223) (lf 3326223))) (node (node (lf 1745043) (lf 1116987273641295896) (lf 1745043) (lf 1745043)) (node (lf 1153027620231119024) (lf 16643981418) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789603) (lf 9150621006130030886998) (lf 15369789603) (lf 15369789603)) (node (lf 3457357) (lf 122055186694156) (lf 3457357) (lf 3457357))) (node (node (lf 14966595743) (lf 10469900316) (lf 14966595743) (lf 14966595743)) (node (lf 127557309112516) (lf 109955995090998) (lf 127557309112516) (lf 127557309112516)) (node (lf 1630362445917470762) (lf 1130488178931875862) (lf 1630362445917470762) (lf 1630362445917470762)) (node (lf 3416479) (lf 93469494558756) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630585349) (lf 1138794) (lf 127556100358206) (lf 4630585349)) (node (lf 24741897609229) (lf 8486511165991677591580) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 112157300195386) (lf 1728595) (lf 1728595)) (node (lf 140754200477880) (lf 2056376) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1695889) (lf 9329000538) (lf 1695889) (lf 1695889)) (node (lf 34638710399019) (lf 125357748158536) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826911) (lf 954875278302806092) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 107761266884616) (lf 3277089) (lf 3277089))) (node (node (lf 963857191810515078) (lf 105559156588568) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 46734412161093) (lf 94565114003500) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132901) (lf 1026943867859796064) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440987) (lf 10066903062) (lf 3440987) (lf 3440987))) (node (node (lf 106113677910173) (lf 864776894657511452) (lf 106113677910173) (lf 106113677910173)) (node (lf 113263322349706) (lf 1035933474257109046) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906480301) (lf 1130500273828397082) (lf 15906480301) (lf 15906480301)) (node (lf 9060614155) (lf 104464745218086) (lf 9060614155) (lf 9060614155)))) (node (node (node (lf 188423) (lf 105557411676171) (lf 14898937926) (lf 188423)) (node (lf 1062946280693858444) (lf 11543461932) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308438262509879364) (lf 123152416636986) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 25636552798) (lf 958534) (lf 25636552798) (lf 25636552798))) (node (node (lf 2214731785) (lf 85765799510040) (lf 2214731785) (lf 2214731785)) (node (lf 1564735) (lf 123159530176596) (lf 1564735) (lf 1564735)) (node (lf 123160269340830) (lf 9150611993433217990732) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244337) (lf 6272586616372495335436) (lf 3244337) (lf 3244337))) (node (node (lf 711654513434574986) (lf 1026937269984591896) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907571875973) (lf 9150485875051465343020) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726957799) (lf 138002668888144) (lf 135805726957799) (lf 135805726957799)) (node (lf 3506533) (lf 90170691190816) (lf 3506533) (lf 3506533))) (node (node (lf 11208532131) (lf 1008892084880883740) (lf 11208532131) (lf 11208532131)) (node (lf 130305886871749) (lf 1117004865827602486) (lf 130305886871749) (lf 130305886871749)) (node (lf 958563) (lf 137999447277600) (lf 958563) (lf 958563)) (node (lf 136348770959384) (lf 1071961176327831594) (lf 136348770959384) (lf 136348770959384)))) (node (node (node (lf 109960827576454) (lf 136348770959418) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040452263) (lf 15435874358) (lf 16040452263) (lf 16040452263)) (node (lf 122060220809366) (lf 105560633196608) (lf 122060220809366) (lf 122060220809366)) (node (lf 3383707) (lf 130856782831710) (lf 3383707) (lf 3383707))) (node (node (lf 1204243) (lf 14227767320) (lf 1204243) (lf 1204243)) (node (lf 35738356162593) (lf 868442) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025113761) (lf 1117009263874228308) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473729) (lf 1071950179198124044) (lf 3473729) (lf 3473729))) (node (node (lf 14832345229) (lf 125351842578456) (lf 14832345229) (lf 14832345229)) (node (lf 98531217821735768159698950) (lf 94565516918828) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227529) (lf 1130525561388253192) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359091) (lf 104464342564896) (lf 3359091) (lf 3359091))) (node (node (lf 15369281699) (lf 9150449837458353291292) (lf 15369281699) (lf 15369281699)) (node (lf 5436465227) (lf 1026943867054456886) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 1130500274633703462) (lf 1859795) (lf 1859795)) (node (lf 442379) (lf 114361021104176) (lf 442379) (lf 442379))))) (node (node (node (node (lf 1335431) (lf 737287) (lf 1044957171689521246) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 954848890426392604) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 101553901350691461298454544) (lf 105560632983610) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781975) (lf 101166881873968) (lf 16577781975) (lf 16577781975))) (node (node (lf 112711552966797) (lf 112159246647372) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416606373) (lf 12885639232) (lf 12416606373) (lf 12416606373)) (node (lf 6510321693) (lf 109958679707720) (lf 6510321693) (lf 6510321693)) (node (lf 3424537) (lf 91268592222216) (lf 3424537) (lf 3424537))) (node (node (lf 1745029) (lf 6040240152) (lf 1745029) (lf 1745029)) (node (lf 1597507) (lf 1008900880973873196) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1026943867054456922) (lf 1876069) (lf 1876069)) (node (lf 3342675) (lf 6493974572352735019030) (lf 3342675) (lf 3342675))) (node (node (lf 12819095703) (lf 7084324429206577840156) (lf 12819095703) (lf 12819095703)) (node (lf 127557309112456) (lf 6040272950) (lf 127557309112456) (lf 127557309112456)) (node (lf 7584194667) (lf 1130507970141470742) (lf 7584194667) (lf 7584194667)) (node (lf 3539325) (lf 8560081973902582349860) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9463472261) (lf 16644104312) (lf 936856480001867844) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 9150611967044938924060) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5839151171) (lf 1008922871206674490) (lf 5839151171) (lf 5839151171)) (node (lf 893021) (lf 1130517868430622782) (lf 893021) (lf 893021))) (node (node (lf 1302663) (lf 123154631311456) (lf 1302663) (lf 1302663)) (node (lf 32439015923739) (lf 136352864600136) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034719) (lf 963882477960216652) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162407) (lf 1044909887320539144) (lf 3162407) (lf 3162407))) (node (node (lf 153933775577110) (lf 918844280247222296) (lf 153933775577110) (lf 153933775577110)) (node (lf 97926090784102505085681668) (lf 7896071249239915102252) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1062977070778040484) (lf 1035953266137808996) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3277151) (lf 127553416003606) (lf 3277151) (lf 3277151))) (node (node (lf 123705863938193) (lf 85767947206684) (lf 123705863938193) (lf 123705863938193)) (node (lf 59928820162635) (lf 918844280247222326) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407076245678) (lf 137999044624410) (lf 131407076245678) (lf 131407076245678)) (node (lf 1138712) (lf 1071967773129261094) (lf 1138712) (lf 1138712)))) (node (node (node (lf 1237127) (lf 7516635147) (lf 122059750096976) (lf 1237127)) (node (lf 4228259887) (lf 11543593004) (lf 4228259887) (lf 4228259887)) (node (lf 14832804051) (lf 1117018059967332410) (lf 14832804051) (lf 14832804051)) (node (lf 17249018049) (lf 16846274630) (lf 17249018049) (lf 17249018049))) (node (node (lf 5436088337) (lf 1008892084880637976) (lf 5436088337) (lf 5436088337)) (node (lf 34638576148511) (lf 14227996756) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 112157703094348) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 1071941383104970764) (lf 3522871) (lf 3522871))) (node (node (lf 1286173) (lf 117653784674328) (lf 1286173) (lf 1286173)) (node (lf 8412670172896167502018) (lf 918828889097732140) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1071984270166999206) (lf 1130488177992351752) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3359083) (lf 792721500045443104) (lf 3359083) (lf 3359083))) (node (node (lf 11476983971) (lf 85769423634460) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 116555749425206) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 16845635616) (lf 974931) (lf 974931)) (node (lf 774704906874748956) (lf 114360618450986) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 352267) (lf 1008911876090232843) (lf 352267) (lf 352267)) (node (lf 62125695688749) (lf 12885426234) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568553951382) (lf 1026926275271098432) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260681) (lf 5903588682303826657288) (lf 3260681) (lf 3260681))) (node (node (lf 3422773267) (lf 15301640216) (lf 3422773267) (lf 3422773267)) (node (lf 1441187618913386528) (lf 126458870415456) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1153045214564942032) (lf 9150611997831264501844) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178821) (lf 882806691430170636) (lf 3178821) (lf 3178821))) (node (node (lf 2214846487) (lf 94568469331996) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 1008900882047959084) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608659657) (lf 1130491476795719692) (lf 128108608659657) (lf 128108608659657)) (node (lf 3252619) (lf 909815090625691680) (lf 3252619) (lf 3252619))) (node (node (lf 15369281669) (lf 8412616103305648078876) (lf 15369281669) (lf 15369281669)) (node (lf 6375989323) (lf 125351439925302) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 1130514568285077542) (lf 991349) (lf 991349)) (node (lf 1138746) (lf 12752191550) (lf 1138746) (lf 1138746)))))) (node (node (node (node (node (lf 286739) (lf 13422878792) (lf 13154844740) (lf 286739)) (node (lf 88859811120685952352403462) (lf 7896125283639350624284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 136347495776310) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 1130500274902138922) (lf 8121147495) (lf 8121147495))) (node (node (lf 1663115) (lf 1116998269764829248) (lf 1663115) (lf 1663115)) (node (lf 106114751766673) (lf 737338) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765570287955625001034) (lf 918844282663174216) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260685) (lf 76974940848136) (lf 3260685) (lf 3260685))) (node (node (lf 1728659) (lf 94561892663320) (lf 1728659) (lf 1728659)) (node (lf 141300197744817) (lf 15301689444) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214430625952) (lf 117655261102166) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3293511) (lf 104463000387596) (lf 3293511) (lf 3293511))) (node (node (lf 6375596059) (lf 112160655638556) (lf 6375596059) (lf 6375596059)) (node (lf 44535120437257) (lf 1035922479409578028) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 1130507969470382092) (lf 128108541542600) (lf 128108541542600)) (node (lf 3473785) (lf 122056528871456) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1335443) (lf 15033524320) (lf 936853181466984510) (lf 1335443)) (node (lf 94569476931722) (lf 963856089681149980) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085524113) (lf 109957203165242) (lf 123709085524113) (lf 123709085524113)) (node (lf 206716307161204) (lf 1130514568956166192) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7527046286980775231620) (lf 1008923973335646294) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638307581975) (lf 12885819456) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305045) (lf 9150611991234194735176) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 101164197134344) (lf 3375389) (lf 3375389))) (node (node (lf 47830836387863) (lf 123151745237016) (lf 47830836387863) (lf 47830836387863)) (node (lf 13624713411) (lf 918828887084318764) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 1035953265466703962) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490133) (lf 7010555464011580047382) (lf 3490133) (lf 3490133))) (node (node (lf 53328528777241) (lf 8264916049926136627228) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979607107) (lf 900825483422728246) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584194637) (lf 16845553686) (lf 7584194637) (lf 7584194637)) (node (lf 3473791) (lf 107763145932836) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11074117765) (lf 94561892663307) (lf 8560226106682844512324) (lf 11074117765)) (node (lf 97318390243469) (lf 11543167020) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 1026938369496236090) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 138001863196740) (lf 2056429) (lf 2056429))) (node (node (lf 1695919) (lf 9060614250) (lf 1695919) (lf 1695919)) (node (lf 11584834533905444192282) (lf 125358016593996) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6376054863) (lf 112157702963276) (lf 6376054863) (lf 6376054863)) (node (lf 3195179) (lf 127552476479496) (lf 3195179) (lf 3195179))) (node (node (lf 50031738724379) (lf 109958679560216) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289283) (lf 864785693569187884) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 126451354255462) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490145) (lf 6493992588950267789338) (lf 3490145) (lf 3490145))) (node (node (lf 1008911880453079196) (lf 1116978477548355612) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535388872717) (lf 109958679560246) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722695729) (lf 1130531060154433562) (lf 62129722695729) (lf 62129722695729)) (node (lf 117656804573208) (lf 7010555475006696325162) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 79791760533807327459983364) (lf 112159514787898) (lf 15973810280) (lf 79791760533807327459983364)) (node (lf 11879702695) (lf 13422362678) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470535) (lf 918839883140268096) (lf 52232641470535) (lf 52232641470535)) (node (lf 3252619) (lf 13959602256) (lf 3252619) (lf 3252619))) (node (node (lf 14026940557) (lf 1116978477548142616) (lf 14026940557) (lf 14026940557)) (node (lf 105565935485086) (lf 126458199326806) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585320401457348640) (lf 8412679184486756958292) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3506491) (lf 6272640659568023879692) (lf 3506491) (lf 3506491))) (node (node (lf 85837127663781805736280076) (lf 126450683035672) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412670172896167501956) (lf 954857686519414828) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454243941) (lf 1130500272620437512) (lf 62129454243941) (lf 62129454243941)) (node (lf 3285391) (lf 1071953479075233824) (lf 3285391) (lf 3285391))) (node (node (lf 8338730055520019054755) (lf 7896071240443822080028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898132676) (lf 1035945568885194806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056439) (lf 1130500274499485732) (lf 2056439) (lf 2056439)) (node (lf 85771235967004) (lf 7453340386469849055280) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 1106053) (lf 13691347020) (lf 127555697705030) (lf 1106053)) (node (lf 126455515504774) (lf 918820093407363100) (lf 126455515504774) (lf 126455515504774)) (node (lf 62127843434569) (lf 954868679756480570) (lf 62127843434569) (lf 62127843434569)) (node (lf 974935) (lf 138000118366250) (lf 974935) (lf 974935))) (node (node (lf 81000833945388945089052676) (lf 954875280517398604) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 864788446912544912) (lf 868410) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1810525) (lf 954873079682203720) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 84671522357256) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 1008900880973791256) (lf 14161240211) (lf 14161240211)) (node (lf 141300197695649) (lf 15435956326) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181459523) (lf 9150593984532266614870) (lf 7181459523) (lf 7181459523)) (node (lf 3342667) (lf 111060070252556) (lf 3342667) (lf 3342667))) (node (node (lf 10805829787) (lf 125354795368476) (lf 10805829787) (lf 10805829787)) (node (lf 114912455598217) (lf 1116987273641803820) (lf 114912455598217) (lf 114912455598217)) (node (lf 59930564976683) (lf 16845471756) (lf 59930564976683) (lf 59930564976683)) (node (lf 3219847) (lf 1071978767843049504) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 15436177510) (lf 8560199081786545356862) (lf 1089541)) (node (lf 33538393350187) (lf 85769423896604) (lf 33538393350187) (lf 33538393350187)) (node (lf 1008921229322190992) (lf 109958679560250) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956185273) (lf 138004682637360) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187975) (lf 1117010364392734806) (lf 1187975) (lf 1187975)) (node (lf 16711688377) (lf 117661166649416) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 1117002666804641864) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 104462731952136) (lf 3522845) (lf 3522845))) (node (node (lf 84023517546408279848181766) (lf 136347495383064) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 15235375299) (lf 1008900880973905964) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425509) (lf 7517061210) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490135) (lf 12349259798) (lf 3490135) (lf 3490135))) (node (node (lf 87046201075363972919820304) (lf 774704905331245084) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 927853687049044106) (lf 105559156588598) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315497005) (lf 1130493676758532122) (lf 7315497005) (lf 7315497005)) (node (lf 105562176487435) (lf 127554355527716) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 13221798021) (lf 1008900880973791243) (lf 130855440302150) (lf 13221798021)) (node (lf 1062946280693907620) (lf 112161729380396) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 963886882651390098) (lf 126450683035706) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1941725) (lf 138004682801220) (lf 1941725) (lf 1941725))) (node (node (lf 2214731789) (lf 136348770959472) (lf 2214731789) (lf 2214731789)) (node (lf 4362575917) (lf 136353133035596) (lf 4362575917) (lf 4362575917)) (node (lf 123710025162911) (lf 9150593979034708475980) (lf 123710025162911) (lf 123710025162911)) (node (lf 3457325) (lf 82472767504396) (lf 3457325) (lf 3457325))) (node (node (lf 85232590831888008332066826) (lf 112157702848536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840344261) (lf 900814489514475564) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400238713586335782) (lf 137999045009434) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3391845) (lf 7453340374375221149722) (lf 3391845) (lf 3391845))) (node (node (lf 2617548835) (lf 954848888547131420) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082885) (lf 1008918473160097846) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792527724592) (lf 1130500274231050272) (lf 1657386792527724592) (lf 1657386792527724592)) (node (lf 126452897726488) (lf 7453340383171314171946) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 900799099506311300) (lf 7114014731) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226795) (lf 737334) (lf 12819226795) (lf 12819226795)) (node (lf 12618104419007622332438) (lf 963875879414054976) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3482023) (lf 16846225512) (lf 3482023) (lf 3482023))) (node (node (lf 11879587985) (lf 12885426200) (lf 11879587985) (lf 11879587985)) (node (lf 105565935485086) (lf 15033172058) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025212113) (lf 1008922871206723668) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375425) (lf 93467883945996) (lf 3375425) (lf 3375425))) (node (node (lf 10537361549) (lf 1035951066443415576) (lf 10537361549) (lf 10537361549)) (node (lf 56630687948871) (lf 9150548925446248644652) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243913) (lf 1130514566271811592) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457393) (lf 936849888300892192) (lf 3457393) (lf 3457393))) (node (node (lf 1315106069256880132) (lf 8486367050803601473564) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8707854107422429315212) (lf 7114276918) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056419) (lf 1130525563267301412) (lf 2056419) (lf 2056419)) (node (lf 11543085067) (lf 107763951239216) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 1597573) (lf 14362001415) (lf 14899675230) (lf 1597573)) (node (lf 58827831861283) (lf 8265096193911231774748) (lf 58827831861283) (lf 58827831861283)) (node (lf 62128917192777) (lf 1026926274868150330) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986667575) (lf 1130525563669954602) (lf 7986667575) (lf 7986667575))) (node (node (lf 112711552868493) (lf 1026932874287022156) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959873587) (lf 112163071557696) (lf 3959873587) (lf 3959873587)) (node (lf 6241869853) (lf 9150548940839411433544) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 6272631650169745866760) (lf 3162391) (lf 3162391))) (node (node (lf 1286277) (lf 3892756504) (lf 1286277) (lf 1286277)) (node (lf 1153027620231119008) (lf 16643981424) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15504007363) (lf 117655261233238) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 127552744914956) (lf 3490125) (lf 3490125))) (node (node (lf 10671579287) (lf 136349911810076) (lf 10671579287) (lf 10671579287)) (node (lf 114362699776136) (lf 112155286782006) (lf 114362699776136) (lf 114362699776136)) (node (lf 1630362445917274154) (lf 1130494776001740822) (lf 1630362445917274154) (lf 1630362445917274154)) (node (lf 3441021) (lf 8560054952304818077732) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2483134469) (lf 1106032) (lf 15973466174) (lf 2483134469)) (node (lf 33538393350181) (lf 1008892085552283676) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839167571) (lf 112157702848570) (lf 5839167571) (lf 5839167571)) (node (lf 136905708339384) (lf 1130511271360757822) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1302667) (lf 7516930059) (lf 1302667) (lf 1302667)) (node (lf 33539064422427) (lf 126457259802696) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690034775) (lf 954875278705459276) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 8560172030501967134728) (lf 3195173) (lf 3195173))) (node (node (lf 117657878806662) (lf 1026926274868150296) (lf 117657878806662) (lf 117657878806662)) (node (lf 55530505183301) (lf 1116987273641410604) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474179749) (lf 9150612004428334268512) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473755) (lf 111060741341206) (lf 3473755) (lf 3473755))) (node (node (lf 123705863954589) (lf 900805692213346332) (lf 123705863954589) (lf 123705863954589)) (node (lf 1679437) (lf 105560230330422) (lf 1679437) (lf 1679437)) (node (lf 130307430383788) (lf 138001058578458) (lf 130307430383788) (lf 130307430383788)) (node (lf 136348502523915) (lf 1071961176059396134) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 319495) (lf 105562444922934) (lf 15570108486) (lf 319495)) (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 1531287651155091538) (lf 123152819290170) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 25636552766) (lf 2056262) (lf 25636552766) (lf 25636552766))) (node (node (lf 3288473609) (lf 864776894657298456) (lf 3288473609) (lf 3288473609)) (node (lf 35738356244535) (lf 125358553464916) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269275294) (lf 1035940071595622476) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359031) (lf 6493947545257412608012) (lf 3359031) (lf 3359031))) (node (node (lf 86871888846986) (lf 116555346771992) (lf 86871888846986) (lf 86871888846986)) (node (lf 125908377247941) (lf 7822338316140471222316) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777063) (lf 16846274677) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359079) (lf 8191093047033168429088) (lf 3359079) (lf 3359079))) (node (node (lf 11476967587) (lf 1026906483658801180) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 1008922871206674486) (lf 112713566560397) (lf 112713566560397)) (node (lf 958547) (lf 1130514567882424352) (lf 958547) (lf 958547)) (node (lf 10470088732) (lf 107763548586026) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 109960827576452) (lf 963875882433953856) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040583343) (lf 868406) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951382) (lf 8412724209487914467392) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178761) (lf 138004683014238) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 14362001432) (lf 1812127763) (lf 1812127763)) (node (lf 35738221944865) (lf 917594) (lf 35738221944865) (lf 35738221944865)) (node (lf 141302345490593) (lf 8412724220483030745172) (lf 141302345490593) (lf 141302345490593)) (node (lf 3506497) (lf 7010555458514021908492) (lf 3506497) (lf 3506497))) (node (node (lf 990879889489084556) (lf 1117018059967332376) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1646665) (lf 1116987273641672748) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 1130531058946473992) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391859) (lf 8191210140623480274976) (lf 3391859) (lf 3391859))) (node (node (lf 11611185285) (lf 7527172387765978988572) (lf 11611185285) (lf 11611185285)) (node (lf 5436465223) (lf 123152819290166) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 1130507971215212582) (lf 1859763) (lf 1859763)) (node (lf 1138742) (lf 122057602613296) (lf 1138742) (lf 1138742))))) (node (node (node (node (lf 1597575) (lf 1106010) (lf 130856783380574) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 9150539909450900865052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461164236816) (lf 1116998268757737530) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 136356019618006) (lf 855780694075883568) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 6346382602072256233604) (lf 1117004867103031372) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515699) (lf 123158187999296) (lf 1515699) (lf 1515699)) (node (lf 6241820749) (lf 1117002666804461640) (lf 6241820749) (lf 6241820749)) (node (lf 3490073) (lf 93467615510536) (lf 3490073) (lf 3490073))) (node (node (lf 116558702723204) (lf 136347495350296) (lf 116558702723204) (lf 116558702723204)) (node (lf 4765294659) (lf 1026915279751790636) (lf 4765294659) (lf 4765294659)) (node (lf 57731139264549) (lf 1035951066443415642) (lf 57731139264549) (lf 57731139264549)) (node (lf 3375445) (lf 828750302432985110) (lf 3375445) (lf 3375445))) (node (node (lf 14966579351) (lf 7379472334386467536924) (lf 14966579351) (lf 14966579351)) (node (lf 1044949476249731208) (lf 123151745237046) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742821) (lf 909809595953266710) (lf 7315742821) (lf 7315742821)) (node (lf 3359103) (lf 12349374500) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1122437) (lf 16643981323) (lf 13153910852) (lf 1122437)) (node (lf 97318390292645) (lf 9150620974244193681436) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151123) (lf 116555346772026) (lf 5839151123) (lf 5839151123)) (node (lf 892989) (lf 16845881406) (lf 892989) (lf 892989))) (node (node (lf 1433735) (lf 123152819290123) (lf 1433735) (lf 1433735)) (node (lf 11584834534455804051498) (lf 116561923440716) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510338135) (lf 9150548943038434689100) (lf 6510338135) (lf 6510338135)) (node (lf 3211559) (lf 111059801817096) (lf 3211559) (lf 3211559))) (node (node (lf 153933305790472) (lf 954873077803057176) (lf 153933305790472) (lf 153933305790472)) (node (lf 97926681079912863791333380) (lf 864785692495446060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1044961022799544484) (lf 9150621013826612281444) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3318163) (lf 15973138454) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454621) (lf 1008892084880850972) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535388921869) (lf 954873077803057206) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040706222) (lf 1130514567479771162) (lf 16040706222) (lf 16040706222)) (node (lf 94567060045848) (lf 114360350015526) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 1368199) (lf 136348770959414) (lf 127557308317776) (lf 1368199)) (node (lf 3154468903) (lf 11543642156) (lf 3154468903) (lf 3154468903)) (node (lf 14295916741) (lf 1117019159478976570) (lf 14295916741) (lf 14295916741)) (node (lf 17248821441) (lf 1130517869235929162) (lf 17248821441) (lf 17248821441))) (node (node (lf 5436219409) (lf 1026906483658555416) (lf 5436219409) (lf 5436219409)) (node (lf 4228341815) (lf 136353669906516) (lf 4228341815) (lf 4228341815)) (node (lf 53332690051153) (lf 1117004865827848268) (lf 53332690051153) (lf 53332690051153)) (node (lf 3359035) (lf 828750301761896460) (lf 3359035) (lf 3359035))) (node (node (lf 18143888236557) (lf 1008923970718318616) (lf 18143888236557) (lf 18143888236557)) (node (lf 7822338331541218279556) (lf 918828889500385324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108013067185963174) (lf 1130491476527284232) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3391851) (lf 7674638256163890004000) (lf 3391851) (lf 3391851))) (node (node (lf 12013854883) (lf 1116978477548388380) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301325) (lf 1117009263874179126) (lf 121510062301325) (lf 121510062301325)) (node (lf 974899) (lf 1130525562998865952) (lf 974899) (lf 974899)) (node (lf 774704907143184412) (lf 127554758180906) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 614411) (lf 105560230330379) (lf 614411) (lf 614411)) (node (lf 62126769446957) (lf 13422362682) (lf 62126769446957) (lf 62126769446957)) (node (lf 52233044189259) (lf 7822338331533634011208) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293449) (lf 6051162634893771505672) (lf 3293449) (lf 3293449))) (node (node (lf 5570256915) (lf 15435874328) (lf 5570256915) (lf 5570256915)) (node (lf 106115691389105) (lf 15033253984) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714698912) (lf 116555749605460) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195205) (lf 909828289194442764) (lf 3195205) (lf 3195205))) (node (node (lf 4228128799) (lf 10469425180) (lf 4228128799) (lf 4228128799)) (node (lf 57729796874311) (lf 9150593961442522431532) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915977) (lf 1130493675819008012) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375481) (lf 10737991712) (lf 3375481) (lf 3375481))) (node (node (lf 1026915284114751620) (lf 900805694495195164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 125351842578486) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 1130517866820010022) (lf 958565) (lf 958565)) (node (lf 12885426183) (lf 999903583229689918) (lf 12885426183) (lf 12885426183)))))))
set_option maxRecDepth 524288 in
private def p30633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eda8f5c1bf063147a610f86c90efa1b048f3d19723cb15142dc51e38c1e12fc32c51738106089c1128027018642220cbc18f22e504260cb8108a3c3020c081816f02b1477e14b82df0581452e071914aa3bb10142df51cd80824732278c4f11ab9476e20585bea3b3101406451d7864a00328ead1c505e1474e0709180a3a309dc2df51cf820645928e6c05b00da02d42df51cb80ba067409951c987e616fa8e3ce73238709dc8e191c5818a16fa8e1ce73238309dc1784de5815645ac3634d7f9bca35fc6c151bf88f2136a8dec77d0d81379611c82311bc946ee35991b98efa19ea8dbc0e100d904c602a80ab230604c28dac0df015546ce3d086dea363035c068917d22be35628d7c0c505e146b604383b11b120f4c72951ab81b6035c6af4d7f845a35fa341c78f0d0542762f28643213a1dd28d4c6590f3f190c84e879ea34f420c3a651a58a4e45862f291610e99468e0738047808e027a10dc07d00ae074c8cb821b0d7e1e3c36351a182f6057c055808f233f1a2c3c68680a303020401e809ea2bf10048af46678cce1a3c055466381561a2c34786630cce19dc382918100d1467605583730d1e466e3be8704a333015c02c8dfaa32f074c102515f8102457a8cac32508d60dd28c9cb1304262a428c8c065000204aa8c7c04121954636046918b85061a0c8c4c78f0da5461e01f806ca30b02ac8c1c6990efa1a3a8c0c00506e545fe03d807d1b6545f606f80d71ae1452e04081712295454602a803301aa04ec03280ab22a219da8bdc27322f3017c104517785fe0ba28bac473026945ce0b69166a2df191c1288255010a09bc8b7517184aa45be0eb8228a1770edc1eb83d31cba393c735805907ee0c7c1bc916d1cee101c26b84db09ba119485d47018f1a1c028b6c3f700b2061c055868b0d1e198c33387190e0a106425b8370a2d71e3c3465169832609a418282eca2cf020c0ab514da29a057c0408d92a2cb06648445163820204ca34bc12b00ca1a5c3c68676a2c31e843ba5157810a455a8afc3d30761437e04390de8cd319a4361515d807a01b28adc7950ebd456636180ab0cd21a4a8abc26f044904260418108a2ab074c10141098212056a8a9c28301561b448a8c78d0d15453e06f82830da2198c34580ab07ee39728a6c15d02be364c8a5c045013d45261ff8e5ca28f02f405f82f0a28b297c2b68a5aa28702c48a0c0b305e144fe02f8273227b0754104407380b601ca3b7c5cd0cdf19bc3b7513b8c0a195c8428622a273010c85551358c9217c489a513781d201b289ac35108c544ce20683e6a113020c0ad42eb8c0a4222174c2eb01860ba2898c4170af243fa36ec34d0ce712b423141e18ce61b720efc1df03c217ea04ac4b1012944be2bf86308c4f115c39386270ce319c43c4512d893a069c273512b8dde0bea0b2c14702c919d63bf86750f3e181432c510da21a1b7a88bc64309d2445c3c951298bba1962893c7470ce21bdc17d512583b200b2891c6ef0cea1e7c890c6110cb1447e17d82ab223b1bbc36bc7a10dad446e27291198e42445e3ca8742a22b17f4313511382520aaa888c6ab0e471e14391469f8ce21a7a887c7390e921b9a398c7a10e6144363d0877e8cdb19b436d82aa8ef312242f287350f0a1de2885c71f0e571e84395451b804e00a428d4095837602540bb51098c2e441e094846c8eaf17bc85044418c861e443cb86750cda1cc43ab8751090e149429385dd064600ec2a781cf088144161368222a207196c31844418872110419e800d0dfa1e3433051018caa172c3cf87a10ed143fe31190fd89ca10ce3c187850e8910a621480b5086543ee29d864f08c543e6300843708a943de009802906bd43d678582391fdd43ce1378222a1e3016c877c0eb00d943b632684a7038e07140c98314a1d73b041bf8ebaa1d3196c31c50e7816202d426b50e5816a03140e250e38176030401650e18c861d443c2879683b307640ed85faa1bf101c1da50dd8c36134286dc40b0191113e083844ea1b312a41f650d78cba18e286ac6190c6d434e25d84e8a1a303a4867c05b00d94336080811e839712a41f841c7839602c40e350cb80b60e4c03850c98b6a1942863c4f5218b100c21850c38b1a161c30c86350c8a17ea860c05b072201c285fc0ef217b0c2c14850bb86e2106438090b98f1a1c6223dc47b0bd611d285bc6450c92141a27cc4fb09f2194285ac4f309de1942859c403216310c405884d689e335bc2428d7489ab06540e181c50cbe13c432843ad810e0c9c1d644d189aa031426850af832a13d4856c40309ad42ae02d80ed071e01ba1d6c3cf08020eb2854c44b089a17e485282a4a14f190c17c87930f2a1bc2852c1fd03ea00b2851c5b50be242862588650a13f121c3218731213b1e843c8509b84e2089284cc5a10746165a84bc5fd0c4a149c84ac7810e9f1e543a750938be242462da908f89521942846c4910911422e21184270191422631290878cae42163bf90838f421e7a840c5fd0c12189a83fc5f50bd6157c2ad8275041141f62fe907b8c16189a83cd07905920b444ee507993e60b3460e507785a20b4c5a449af93e60b3c4d74449888e11240165073a0e641d62d18b12a0e707e452f50718b5209fc2e8506f852e0b5c16482bea0db124425b906b8876121a311c5fd0c4541a62098417199d) (ReplayFast.packedGroup 6 0x37f406b8662a3af08bc84e466383a616e42a284c3245905260a5827704ae031c05c8485029238e471d8e3d07620ed41db831d24b105260a5827504d6095c06380b9090a061c03d814923ae0ec41da83b7063a0c9c8f28662a4670df4918d2510155106e38c841a8cc7061c03d92311c52394c72480d707fe0df43315231830e01ec02980d907f249649198dfaa3af014c72f8dfd01b20fe40e9916da3ca48b20a5c5bf02961214911840905e238ea0a5d1dd02951a6e0428229003a48c20a5d265029209848eb8485030e023c03d80531b42397c07b80d907f202ac345868d0d1e1e343c7877d0e321a943638705029a16fc72f83f901b202ec06080b51ca20e0434d916d04310526242818700f605240a580870812007c1da51d7a3ba475a92acd8b04a248e61189236a463191c0428225045203240eb9262a3af0174047814b04c249942df807b090a397c06c818700a60fe4055868f0efa1c14346878f0d8e1a94345878d0e32017491180bb016a39441c0869b043245b40a680f500120dc48d0c46502691a6e02981cd0016074c1b9869b1bf945b60ae86490c8e08ac8b6809f014a01241f3516d9cbe0fe46c5808b097610620a5c485030e01ec0a492611c1e49548d041499cbe0fe46f58e50811f05240a5808f22da09dc8eb8e40a2db488c8eb82f11c81023e0a3814900f6014c047916d081a499c12b826b04ee09c491c8e0b246238840668031046249a68cf808ca48b007c064516d811e01ec3248647248a021c20483b1076a0edc18e832707e20224933825704ee48e48b68e38a4cf4994922c08f090a488c8e08e3a811f121415d808f003a006400f80bf018208a492251d780f60aec70b808504da09c493082291c06398c0e681d704c637bc01991d723ba39a28ebc05301b20fd4055868d0f1e19948eb8e58a4cb10242df408f890a0aec0478e0f24c23942931c0e704a949860428271045200ac20483b4a4af1514916408f857612140a3814900f6488c02983ff2342495420680f1080a4974708914d010e0ec4066803101920edc0478257233d49561ff848500f6488c32486471bd6021c20483b1076a0edc015831d064e0fc492b80e324b203241388e129bd7014c7088e5f010a09b413880d91bd546861ff848500f6014c92a840d080a49747088dcd229a021c1d880d500620edc8d0925f84ae16fa92ec40524b709c42df525587fe121403d92230c92191c92a808708120ec41da83b700560c7419383f10112495c92c914d04e208a292cc07b22db03641c0916ca4af095c12e80c904520394703525580a6375c7088e5f01aa021413682711bd708a41c08dfd03ae098c6f59253815600cc928c68f237201a2736c4851cd9493e73b846b1b5549366c9915f1cd5492e2428e76a473390471e8d87090a48e28a6ce171b06384c242915f1c2139166f08e45229a0aec1158153000e086234ac695015536866d484851b414926061828ca48f00541055245876a384285cc4e32171490e0af89caa4830b4c84e43a784c20aec004800b02a60e9c10f523f8706198e0298662826311ac098523d9cba0fec732523b8d1602aa91cd15f1c7548de17a82bb164548d68c8825d1c1548ce0e9922ca4630ffc71c522f9c0a098c722522da2b208123bbc7950eee1792915c2d914c548a60e982bb04560862913c2db1735484e16d9212a44b2ebc16f8c12a447031406192218b7e39ca71ad1771c694866029921885cb0aec172521f818a030c2df521da3721b5290dc46509ba134290cc03300c9485e09d80d504b61a5a90ac5450b8537c670d823f1be122a632485e70c8a17c403e807900fe37346c18e111c1e457c235847d0a06384c27188a8a323098412c8e208d371514105469780a61a6c39f86c30406001c00186968d37014c33f869b2321484e16c8b9ca42302c40618290a41f0b7c431520d87fa02aa8b5c00d015645ac33246938d260864365c73f0d95482e9058dc8847f075c11f520b8576386a8e5c101239548263768708a40f02041208224a40b09ac2df519fa33e02aa901c68d015542e6055841d21721a2a900c08504d90a260728288847f021411f8226835b46ec0d651ff80a60334046806723721a128fec491087612dc244473380be1cca8fdc07d043144a689480aa8dbf17f436f51f984ca08a28fbc7a30dc31e5437051f580b647c601f9136a3df016c8f7468981de0a42123c6ed0d11011e04080e5048e011a89ec7830de509b60ee826d0451082613382088c4b1894895c6430f021e543c951298ece1a426eecda71bba04ec6b94db7816202f48c346278bfa10e424986268ce319c4393473384ce44f236fc6050c490bde3ca873282af2a3c17b81a302ae2a9416c82c914ee477c36f87a12255055e17b91f102ae36e41808db682af47c417b81a315ea20d40c78157037e2bfc25d849109ce12ec3a187470f2a1d2439987a9225242328f8d1f1151d1e0e3c28782a3e71a4c055516fa2d245ba17bca8f05ee47c616f8a768e5f1cbc3a487a885ef0bdc8e78dc28e431e5439042f79b72374c0848d9d05ee20c4480813b1ad647be075918685ef374c6dc86450632388455282f7045645cc705823123c2361a17bce2105ee36e43238a5d23de478412851ef951e084416186e90df61eac32b861114ed47b659a82d9168d2ede60d82df05b2)) (q (ReplayFast.packedGroup 6 0x2d405d807b076e0ee41df8e471b1245340248e0f2452028a33dc0530cf5052e0a5841e848f0dc418e8325067e39920a5c14b1c8237dc0c38e73018e0fdc01a807b00a6102471d8325048e198c6f742478e061c143c7877d0e1a1a3c1d480ab077e097c6c3914d1c15052e1fb807b2446014c0c2814b245e02ac35e8465048e493a35ec68f0efa1c14346878f0d4a06141c083f7006a01ec02983710012054c15d826c8297061406380c101760fdc03d922300a6052c23286bd015609841318e031be611ac1148d97004e04d2123c0c10271052e2048185018e02ec1c083f700f6014c36180ab04c2098c6f58df3064a453411283711b0208ac38483bf048e052a361c0530d1a1a3c3c7877d0d4a1c1409683708d7b102406383f70d1a1a3c3c7877d0d4a1c1409686631bf104b60c2803500f600241928153057637aa047c0ab230604b201ace73011e00d48e88e3e8cf7001403446799c7a42bc6e9425787020fdc02985bf04ae09dc1388e0b1bee074c33c8371063a0c9419f8e3a8cf31c1c39f86c323ca0812220c17b05e2374a20fd2051ce50ed685791691c790cfe04383b4843b451c064408f811e102c7394035811e00d406a80d901ae0cfc10e92051cd642bc6f0433f9b9e42bc714421f9b1a4534709421d806a0364935808e806b023c6f88261057608742038e23006a498c72e4035810e023c20383b5064e391c6a9922309ae137418e83b1076e0e8410884b500f6051432486471bf639749028e25006a46b47298089046242bc1288dd502ee057c4cd403583a600d4029838700d219dc33c867b0f1a1e3c3be86bd0d8a1bfc38d8205043e086419e833f083e14342d1822f0926159c2204e239cc2023c10e84071be20aec13083f71c9e498c330c087080e0ed4193831d0052007c91184d707620aec10882d50c8a191c902866122be42bc21282510632388c7258c2f164a09fc6054e238c9205140bb8e231b0a373c1be92428cc301ec91180531bfe39240e9803506fa01a433b878d0cc2003407b81331b45393e043808f080e0ed4193922309ae0ec403d81450c92393c85d924d1cd60df485784251bc205dc9214e61843a021c0478407076a0c9c911831d09b611946f8826100f6061402980ab0d1e1df43828e5700a60dc4725c37d1c950876730808f1be2087470082bb07ea0e941f99275240a48f293ac2d50c8a394c71290af1baa0c6417a8c1a9c030fec730421d843a023c9388e7324c63802939c2670b7d380604792711be2098403d81851c02074c8b68e5ca4af014c92b52718816397290dc0b5018e0a3210ec08f24360874937ce65248f102c931421d843a09d4739521ba43637c4130807b030a014c055868f0efa1b04346878f0d8e0aec04784b5248e37f40e9821f0432465c2d1850d0b26152c3afc75f0f2a49b63d18654a48f37c4130807b030a014c055868f0efa1c14346878f0d8e1a94345878d0e320aec10882d5011e488c1d3926f24d649b426d827908ca47941ba521b811e49c4133821d23b6399210ec05f1be2098403d818500a602ac347877d0e0a1a343c786c70d4a1a2c3c687190576023c91183a724da0e046f7921b06e215141db83a3077e11949238871043a136c11580b50816028c6c95271811e49c48f48e64a4e337c4130807b030a014c055868f0efa1c14346878f0d8e1a94345878d0e320aec04783a724de49b41358e72a4df488c029838124360dc41d18465043e136c0e9840b1c0949b6911805324d6136c23283750a8a170c739526b8806102c735521b80a60e041b8921b0831499e0438407076a0c9c91184d707620b540a286490c8a383c70683f706fa386c709915f24ca42bc2128d8302ee09ac6e6831902be381c17a89e0a4b3100c26d4df1811e4964739426d8d1e1df43608e1b010a09b470282d5245e488c0298df104ca073c1148203003a009c15381331b55498e13a85bea4b3102c92d8e148d2f0a9c34b5251a48a394470783f524ba394a922c3fb07ee384492e8e5ea46309741318df4a40f014c6fd8e0f010a09c411481cd040937ae708925d1bd547a62059204a29b09949034e4d816a0a42364c087080203cc92283b4811f023c739414b806202420a4c4650271023e03d8053011e05240a58087081249841da8e591c2e0c9c726803506fa4534734915f1b220334932825704d609d47168e030462074c10c806923721b228a6c07b00a603641fb85bf04ae09dc72081852461052e0a4808f00f6014c731814b080a453412b826b04ea09dc1388e2d1c06390470b80d703a6061492883a523d14946202916d80a645b28a6d1dd02970524731807b00a639a406c83f50296031c12b827504ee09c47018e411c2e074c0c2916c8297052c2df4def87ea014c1928dee9bf3014c6f7c38106e5052e0a48e631cd2052c720922305e1052e0a48e5907020c9405d83f501b201ec02981850296385c130866781561a3c3be870506e6198e2a285ba8297014c13682291c06075c13192531bdd05260a4840d029609c413a826b04ae031c05c8485030e01ec92883b122be0f3c1da831d229a48cc02985b90a8a199c3318dfa8ccf014c1ff86671bf148ce06b80cd1b0937e602987050d820dcc1be91971bf145360c3807b00a645347078e0d019a00c41ff9232a4a309c413a826b04ae031c0298e111c4e) (ReplayFast.packedGroup 6 0x12c05a809e84af09d49008e13080a170c2a285571c1e48fc70c40fd810a02ac345878d0da248b40e69213044e08ac141406b9ce60014096800900f603f4384825723220b84136806b1bed09b603d805301561a343c786c70d4a00143848163006a0aec435815302a2001c0ae8219045608c4116916d04d90b86002812d00f6002412b919101fa1c240358dfe84af001409680fd0e12496c707412d830a05ec33c867a81fb03f409680092322058c01a807b00a602ac346878f0d4a1b1c12b8df7057621ac0a98151000e057410c822b046208b4136cd812346378a12bc68f0efa1b04202805323cd04b60028035088238f207ec03500f6014c07e840524ba497c705818501561af4346837706fa1e3c70686a50e1a0eb409685bf1bd602cc1d483b7085903f60b180051bfe384c71e8263010a09c411281850456095a002c00507e60fdc72e91d107ee0fd472e8681006a38e472892610882499a002c0fd000a397212bc07b00a600d4909915282c7002471540fda44647040028009006a01ec029816304ae480493192350816102433d8d531ca2396471c8e0f01560aec3468c510f1e163c2c886530d4a1b1c38683a702a60ea400380ff01fa0eec8eb821884af0014362800502c6095c03d826d1bee496c12d806b1c1509b603d8053000a058c12e80ab0d1a1e3c3528257006a16e413682bb02a6001c92b8dfa84db001412b85b90a8a01ec02980ab0d1e1df4360920684af01ec02980c7081619ec6fd8e3904c602ac347877d0d82198c6fd8053232e481a0b1c0091c4901ae0e9916c800b39cc13691d104da498c9118005030a19ec26d846504ad00161368381001201ec911805302c64644055868b0d1a1a3c3c6878f0efa19dc35287050d820b8415d8df70d864554034806b0a8a00142e18371017e119409481391b39058e00483b502c648c412d8df682c709b41c0807b00a602ac35e926104e248540b146bd80f637cc8f286c2876b00247108e0724c209c435e426d84da39ca170c03500f6014c0a9800100d109b6063922308163554063922305e21024063800900f6014c1da840905c24804063800900f6014c7058e0704ba09b2170ce73018e488c20582e11aab0bc433d42e1818e488c17882e0989f031c178444185762a1a170c409018e02ec1c0800900f6014c22082e10452075c35e8df71c4237a412d92528d7b002403d8053246209b2220c409018e002403d8053076b4644136c26d01550b86063800900f6381c7058df304ba198c36140098012099c17083f324410b86004826724460b8435e8185088245a41da867a8d7b1af4170800904ce488472e8709880a394a35ec00904ce488c17886bc81eb02ac07a868c8d7b002413392210d7a0b84383926b1ced1c1e20584051cd11af61708009240200d40298e7300f610242028e5f1c7a3554709832504c20aec0558c510d1a163c2c886530f1e1a94363870d02a61af40a842e19ce60b8493980088dff12d410a90b885c30b84004922304ce0bc2364cc4d097e3112362c1851c710b867398009240200d403d80530816102433d82e11c72354c7078e591ca20aec1308c510156163c2c886530d1a1e3c35286c70e1a05440a983a70d7b0ea4251800701fe03f492082188cf706140c38e4085c301ec029867b01560b8435e82611c651af6004920105c2382210ac40d0c9219140d184e30a06085233dc4090cf50b86204840b016a0024133920100f6014c170867b015642f46e982611b990b862068009240200d403d80530c9219140d185030cf602ac10a84e31c82098470b4215989a348410a82e11c1519ee004826704db198c0b1c68f0efa1c14346878f0d4a37bc6fc812d1c75052e911826905da0bfc8b48dd0801338d4004414984d20bc2004c41f0012052471e84051ce50526004814907e6052c9028e5707e6488c26b8035028a48f4735808707621b241d6842504ca392c9058c268297052c8a48e7682970fcc902414982920024935841e829305249028e05030a01ec0298149240a48bc055922f001217bc2f385631cba1a343c786c70d4a061401a807b1cee355c735826d01e60aec0e98c5102a2054c10c8c4f0ca6391407f80fd04560b4c2d18549213a058c8a58d92829300240a4922f1c0a061403d805301561a343c7870d0d8e1a9401a8e771aae39ac13684011cca0aec0e983a718a205440a982190752163c2c88653094603fc07e92408293031c0608185001201ec91180530812101472f8e691bfe394c192826301561a3c3be87050cc646541ba81491b4500260048e3e81eb1e3c386400980120fcc1fb86c48013052c0049205245e488c26d8465240a01ec0c2805301561a3c3be870501ea395a123c087076103d60298381048d00260a5840b245e3814004838124e1002603d818500a602ac346878f0e1a1b1c345878d0cee102c20380c1006a002472886bd0cf60ea2004c07b030a014c055868f0efa1c14346878f0d4a00d491186ff0576054c07a800901ee0dc48d08daa8dff01ec0c2805304da02aa340c3f91cb1052e340814b0d8b481472e46c380a602ac345878d0cee01a4001922c8d03052c71c814b00a600d472e818507e6031c05d807b081239446fd826301561a2c346878d0f1e1a0435286c70e1a1af41d48005074e383c8a682251b1208ac04846bd84c6))) (q (q (ReplayFast.packedGroup 6 0xaec17a80db10c2306c60983a3074a121460680ab1c061a2c26b878d09ba109435881af02be3604022806e988b19140038319029a101491886bd09ae13743628707164d2f862128070964f00146b946c580ae061403d86490c8e09440bb8b270576074c5f086c5188a35f411880d1166a08641d28de4988b311415d86c50c92191c17a9237183635fc1d18041181a42ac1f74c45800a357c91c8d5897c300146b3805b01da461a593c18500f6381c6c18dcd02be034417a89f1835e27c44f486b5074a44a2435c69101551af632280070632002438386998c92191c12881770d320aec35e86c5090a377c91c8d908d8b304c59682f5046235f235ecdcf1b0a38b40af848513a51a667038d831b9a385c0af82f5090a27a2004c0051aca359c6af84f1057600220a6c0070d7a05346f982bb0d321c246fa8df31bfe1924323825107da36041df8231164d1a660a68df30576001c6fa86490c8a0c646e582f51826121434c8e02829b001c35e814d0d8a1c244354b9d87ea46d2492c55f0b7121ae20584d709ba48c4324864704a20fb470a82bb10d638a46c68231166a2cb41d18b2690d7363c1fa82bb01d2015c02d818500f6034c1df80ab164e1a2c11882350f1a379c38c804108321dce1bb806e8d8b1b14384c03d21a11c1e01e805b236d1b16324864704a20fb436282bb083e1c1c7148e6904621214596441f8c8e09446c28d91090a107c5964707877e2c9c6198231090a38b2362c64704a2381c6c18e171c2612141df8b59083f35fc0a8c04121a1053600386bd246219243228319083e1a640708057030a01ec36182bb03a61b44346878f0d4a1b1c10c822b23021b140ae8151029a03dc6d046d18d9238a46ec8e6901b64832364c3f50156037c06e8dce8d8b016c2f385f1020245d2361c6450c92140c7038dcd1c2e384c17a848509c631c220fc645000e0c64324864707da05dc34c864704a2192432285030d860aec20f848513a630cc6268c13165a022c0d48d7c8d87191432485031c0e360c6e68e171c260efc17a84e318d11af6918818500f600146b18d711aca359c02b80df07ea0aec0e980ab0d1a1e3c3638219045608c46ac914b05761924322812b0d33102c33cc50709ad194e02090f08907121433c441f9b22377c734815f077e2732095c6450c92140c00284f11aea35c46af84e31899001e00380c5083d001e095808504ca08a400e80070cc203ac329423f81e6100c0644007825602141328229000a08fc05a80070d323572003c12b047e02d404282650452001400386991ad508fe13285be800f01ec003806b0256021413282250456453411f8211233249442419205016a021413286990451120e00284831add1a6600e8653802a01b2241c0051ac635c46b08d5904c600dc1df80d30573467c048412b825639cc003c2b91b7247a400342b9a3d219ea095c12b1ce509b62f385f1237d058e4d982db139104ae233812b1b7236fc6d98db11b2a0a9c0ab85910b1e353c2f385f123d236f423e8dc508d62e6c5f081318ca60ad415c826c8257119c35e85e702c645fc2f891e908fa04ac71d8e391c823674235848515c104ae2f885e723d211f4902806b057604ac0988da11cda37f47288e63054e11ac5cd413184ae2e74622830b124a04a46cd412b8be2179c23e83f32332192432285030d32368409580f71bfa3944731848302611a665ce86c91c060a9c6d4412b87e612146d08e031bbe1c1c07b82a701ba2e7c055868d0d1e1e3c3be86a50d3205340d3812a8d7b382c7088df31b320a9c6cc85e70be247a4707847d1c2e11ac2428be08d0339046e986490c8a140c71e84e31a4119e673b86490c8a140c73582bb189a138c6f04661800a35e2241ce5f01ba375a23fce3d01ba374a234c0051abe03746b84077808601da0b1c16304c2097c6fb416382c6382a233c05d22c505161fd8e38800b00140418144876b292c1d8c2d9149109b6241847f213900160028dc2843f464491a8e06828b488c0a2421d88d2119c84e416384c637ca0a9c15b004e0822098c2a70261052e04181458206056a065c7010ced01ae2029204800f06240c68da902123712002d223000a032c06b80d9000e01ac9198e29010238bc13b8405043901ae003800501aa052a003c0071ce500d63b986fb0df20bf2003c007080a481400280d7244600d406c806b08823882003c00501b2033406b80351c5238f4220821e800b39cc002800707e64742004c2f5182500167398007000a09d48e44005800a38e40a982bb006a2a1a002c26d02c6054c00383f3000a00d40a292230c920fec1ff80091c8238ec26b8679215e021c8af83ad076210940bb8d871c96057c4fd4009800e0ffc1fd8005001200d415d83b50cc238021dac2110c8e398c8af82511b220b861188b2c84db054c0028e3d1ca6001c1f99263000a0fec1ff8e5f0cc239a20b1c00707e6498c0048e2102a6058c7124257a42648920b1c007000a00241fd83ff1c4e198471641539ce6001c0968e0b1c1e0ffc92292671c2d04b61f9925a80d738a470382710d35001e73991c31ce60014096807b00a6058c004806b240248d4055868d0f1e1b1c352827504ae001c71e84050b8615142ab8e39247e390a003c275000a00d403d82bb10d6054c0a8800702ba08641158231045a47746c68ded24c6) (ReplayFast.packedGroup 6 0x146b18d671ab6357c15382f514c90026004805f000e020c035818f02a501ae004806b000a35ac01f805f21dd01ae004805f000e082400a8027211202c40368009000e00146b78d79000a357c0bf807f04ce480402f808300d604ac10a85450b86082c062802702b5002600380090157063c0b59166805f00146b44009801200148f78d6a8013001c8f78109010600146b18d6f1abe356c131817f054e35e403f8057000a09ac0358d7108d20fd4055868f0efa1b040048207039a074c1148d64801309ac3314007800e00246df8dc91b7a01641fd8145029a36d46dc80051aba03a49008db304c245fc02f815100da36bc009802f007a010c116821d1af636ec6ca80d10786062415c414d9b7236b46da82f50c8a0c6413a80051aba47346da92011b66191c6d7824f045a292a0a2c0091b7e001c9008dc91b7a0c941fd82751b7236cc13080051aba45fc02f80eb00d604ac6e08dc706fe05340a28dac829b01640bf80dd0ccd00260a68007001200146b580e9043d0536004814d01d2001c10fc05f230d087602f8219832204ca0a6c14d0576001c3308a87000a491c278414d8012001c900805f000a47c46b24145a2ba03bc13392010c8e09e402f8041226d04ae13385570b750026003920122fe04ac0048e3b1ce609d48ee81451ba605ec71080db2402087c71c805901561a443b3873d0d1a1e3c38683251c16354432286491c7a498c20585031c821214271868107523134265858f0b220eec15b82bd04390026322812b0632001c90080091c4e375c70882f5057649bc1704009800e04ac32283190012053401f805f04ad0536003812b0c8a0c640049201043200fc0a6805f00da192432280b1016a19e20a6c6c309060aec7168ddf05ea053210cc00704ea477410c425781da01b210cc00704ea04ac322831900120614900821f22fe017c93180bb016a031420586990d86095c20f803d0da21a34347878f0efa1a943638705074e16ec9008257030a017c2a285570ee60b941b98e591ca6375472d848501be172437f4009a402002492386608257001c10c812b000e099c8ed42e587f60fd47294215800a35942348d711ada35dc13083f500b20c941bf919c8257001c900917f0cf604ac71d8e41090a39cc72083fd000a35ac0758dd32402017c0358e3d08fe38e410a8059064a02ac346878f0e1a0ea41dc8e37008601b2095c0070256086610c866084f3094c146412b800e480403582190255095e32286490a0601647078e591ca6375415d84e310d9086632980eb04ce480402f8647051a4574129412b800a359415d812a800f001c6e140fd810a426a003ce3f000e47d4593406f80b6461a003c06f1cca03f406180b70c8a001c18c806f0432067c13c82251bc208ac12b9231030a01ec71782f501b62edc1d28e0500ae454a13cc645063248c47178de104ae061403d82f501b62edc1d28dab00aa02ac34887670dd606147028e1b054e0b9210cc00700de0864717414da496304a07ec06f1cca1914003831900de03f47178219029a09e400287071abd09e69188e0500ae036c17a8085030a01ec00286490c8a35e413c84d70a0e1a2c35a87670d2202ac1fd8e5c8d171374070803d00b606bc0ae8be1014109e602b8085018e49ac112822b229d0536918864902ee053406384d709ba37840c2807b05ea036c13c8d8102be1f844f84279830a01ec02b89f102be364a10cc00700de086438386608433191418c864902ee378417a8e771b2612140af89e8829b02143239171044903f63228007063201bc918818500f609e471786bd0cc2016c07e808101c2032420191991c360aec7358b9d0d1a1e3c363814d03a638120a6c0e1007a02043248647043208ac0518de107ce0bd48608c1d0b9239e207ec00700de191418c8e2f0c8e094470d814d0d7a19140038319246203f420184d709ba1b1207ec00700de38bc70d81d300ae48c40c2807b01fa1e3c34686c91cd503f615d807b0d8e08641188d9280df03f40378271238903f6323800700de021413882250452075c12a868b01c6007400a9231030a01ec09680c9080a102c8cc8693236e09c40028d6309e245f433180fc8d2700148db8d668d1701bc1388085044a08ac0039231030a01ec3458dfd1c4e375c02b82f501b604b48a9468b800e01bc13891c50c8e021413882250452075c12a801d002a08ac918818500f60014096869308160324070868b1acd1a4e32283192462061403d841f236e1a2e0028d631abe46ac02b82f522a5107e00286490c8a359c6e78e2d01c2121406484050a0638a42718c7105b23132037d21f00dd05366e592391b0101be0039231030a01ec002806f1ade37f4708805703a60aec0a687091c22389c32382511b1608c40688b2d04321b1c3c7868d0156130c73190af1cbe0fdc728414d9c220aec0028d6f00b6389c32486450632375c17a814d01c200f4170840b09ae141c20f8070888315bc880441f8bde179c1c9892485c3304c32486451cc612ec2808c14829b3844713864724a901be003814d00de42bc70a8e2b05c21c24857800509e21102170c2bb000e48c40c2807b0c8e0944170841f046203445968845166a12141d28e030156074c34942e1800a13c41708d5880df053420280072462061403d80050c8a0c646228d631be637d46e5805b01da)) (q (ReplayFast.packedGroup 6 0x36c73e4df1839e07aa0aac19902a937be30686569bdb064c0644deb89520f543284de9a00e0e1c8094de784ca0a32654c5770ae632a26f2c5a51b6132962b685710ad232926f1d0950c45378616782fa9bbf017423d4dd98bfa41f4167912a9baf0b3c13f90a69bab354c2ca4dd38b9a374633787869b9f12141d44dcd84b2096c7734dcb8dd61a8a047c055011d081e12c8283040e47ea6e3c5410b6216cc053412f82fa461409747a98da21ea439b86c70b26176c32a429384960394051428b852602cc1454dc584263f52261c4c30ca9370e16f907d210a19626dccdb9063537063208daf097e36f638f8dbba10619526a8c2d51aa136e611f85069b6b273c1688c0e9b6314242934daf886e115a6d1c4371b4518ee31f863b0a1246926d6c4bf23c636ae2738da98dd61ea26d1d1e308ae1c8c3d24da18cba19426cec4a718d1366e25384629b2f179c3284d9588c6364e2fa853a9aeb0b246ba4d918a4a363e382876086cf360422d435d86ba005c1b34d8d8d2219bc2e84d8981ce028a6c3c6310bd214f26c2c5f70a81360636786a29afb196c3284d7b897612442734d4d8b3e35326bcc7210e9e14946bbc5e108a9165e2ce85969aeb0b641614d738b461a4c35e85969ae3197c27e4d6f86ae15026b6c5730c451b8e39186e29ad7197c0df83169ad31ab43514d678d7a1c426b2c35121f5358e28a802c891712ec2454d618d9e1e2488a4d5f8e46115a6aec6052229356e3c184570bba44521e4c4150b4e0f226acc5150a2600b26abc6bd0d2531362498c4c837b44f417d41b7837a06dc064423d84fe08f26aad1b30d4d353603f807d1a99354e3c187609aa3068c18b4d4f8f0644526a6c50b0b3131a632f8650858f0a5c16f82c6989b10e4246409589620254064808102ed311602480a08e07091c19f832703951a0e34187028197032c0344c1d81a20f0c01c82b898370df47f74c13807a02825f0c4050b792ede2da83ee973b02d405985be8a0b141432684fe967f03ac02190c081a7034c01c83c701212cb614680c7085927c60d084d8935f03cc146492586560d7a454c3110ca121b6222846290c30c3432847e181e60a423d0c03100c91e760cf81328f37447417c479984d60a323cbc0c303851e56077842c8f2712b4328423f84d2068411f477583421dd23c8c11f020a0a923c7c4450db91e3618f83708f0b0cac1b1477d8062057c0d6477b893e190a005c20500160dca3bac27721b51dce0d084da8ee303b4865476781da433a3b1c3630b62436212bc0e304ad1d76073817507be02823adc02b06c1106e37d841a8eb3010486747578dda190a3a9c509212d1c662d2869888331c6420c4751869e16c43ab853a8e93039c1ee80a28e8f190c39fc6ed05f50cae19583290bf51cf613b82ee8e77096c39cc0d1006e08e4393472d81e210aa12bc43104ae10b2393c07923190ae603c82b88e3b015c916471782fa454238ac4b511511c4e03c91fe8e1f12bc876425f82fa485a10dc25f043513c600284f080d3014c034406580a60192033c05300cd080e02b8202812301e4048414f80f6053a1b9c05906e5023603c808c86e301641b8437580b20dd2102c057040904be02a812e875301fc1d444598c02116222dc60108b5115e300845688ab180422a470da0ee26ba294c5ff0a5114962ff85248a4f17fc293470b8f0a1d62384c7850e591b6e3c286da8d3b1e1434e47058f0a1d4234cc7950d311bfe3ca87128d531e5435446b98efa1ae237dc78d24751be63c6870a8ddb1bec37c46e98df61ba2357c6fb0d5d1a8637d86a08dd71d243a346d18e921ce2367c7490e4d1b263a487168d5b1d2435646c78ee21d8a362c7710eb51b0e3b887148d831dc43a9466b8f4219aa35ec7a10eb9110e37684428d771cfc35d46b78ece1cf235ac7670d6919963c786648d4b1e3c35b46438f3a190a351c79b0c851a663c986428d271e4432146918f32190a347c7970c8517963bd85e48cd71dd42f244a58e761292221c71d08850036335800c8ccb199400641ad81aa014c0d6420980be0822346c619225d1a2e30d86348d0302148824679810a43ca333c0f1218d029e04080a68147020405143af810e0eba1d9c0870765083602f820c8417017c105420f80be083a114c0850451088e0428222844b02141124227810a089a099c05d026504e602e813880eb016c03a40a18102028204fc081013d029604080a4826f017409b413580ba04d2038c05b00e10556041815482b3020c0ac4663810a47e22e1c0ed231d16460028d748b1f00146b84483800a35ba23fc0051ad911a60028d66883f00146b143a7800a357a1d2c0051ab50b960028d5c85c300146b542bd800a35da0d6c1ad00c90ade0c8846684f31dc4367425787c213e210fc65f211d086602e8218843b16d412742158c3618c2103d1890d8d074e32f909082b702cc2e04153832a136a0a6c0f108590516326831482631bb4387412b805e45dc003406b8f1a1a8a004c07901a208e401b808c800f001c0558007000a051400380050256002403592010c8a0c64003806d000a359c6af82f5000a35946b38d4d0c8e47840818d5904a2422411891ed167e066c591858f0b2204c46ba406b800e0014035814580da35aa095c06d1add01ae003864500120c64035806d820636dc844406b8212) (ReplayFast.packedGroup 6 0x160a176c0bf017a0bb4003517587b610b28b8c231057145b6060805b003e0cfc0954e37892638da8b5c0c1015e0f442165169803e003c1b185b106bd152e1b1835f0b62152a6ddcdbb0efd457605e80af038a07240ae817105e61cec786514980be3eea89bd0510716415a878c12310493ace1bb871c8247137409148c186f63aca275c50b0b3e149a091c4eb06ee030405784310245228e288853c8fa712b42a545618bea17a423c454b8036003c850811e8247228c02d8ec081f716342c585110a8103e612d8051240647cc0c286650cd2152c2a480f901f6080c33581230efe188c3e944eb8ac2159446088a306ee44dc36f87890dd613ac272849d0546030405f80af00ba10c479c8fab027605f401981ad05e643c41488ff4a1e3017c7df805d1e7243c412f5137a1da20f2895c05f1f7e096c02e8f39017a02bc09d8f83038a07240ae817105e61ce478951138c3a444a2b0c8a306ee03040578561086241422b0c38311460ddc06080af0862417a2aec5610bd21572460c8a306ee030405788c0918f3cbc09d8f70918310c480948a3914640348ae83870716104420b912b226e452487680bd015e07140e48173061e231c4608650918f19442d8889c9183166c46388cd1182142c77086dea2c7181432a412f854e098c097515d9146454602d8ebaa29f16d404e83f09147105c876837f06f2233436f87810efe1c84841914f1146126422a85dd0ca9453e8a790ed082e104444e837907020ddc02d91511d69455618081c8a2a30d5c2c6514f86fe0e0402d8ec6a29b0bbc7575149818202f402d84d70b21394e24c84e6824b185c21b8e5308b1048e092812322d5451e2d986508f9344dc3e4513d80b63b141c09054a26f01741c08f3502763dfa3e4c7c92257105c3e851298c36444a878c0bd00ba3ce415390310e7a4182876d0ed21e1447e7918e9902763d52889c05d088a11e2878d0f1055e017479d90f3017a02bc0e48f8702761ee2882c7e11fed43ce02d8ec4a1df017487750f1a1da405a877c47b103143b606080bd09ad1d066dd8740a1b70b6c89090d185f2432e37687aaa137426c88450c787b21942860c0bf015e0a4285ec7b9103204a43f950bb8b6607e46c2cd85054942e62d98542a15714442af509b8e561d0238ec0c1015e10c20c2c25b0e39060e0c18185223d41ee88e82faa0ef17d42fc81e69e8b12bc231403d807a3d120adc0b502b53e6619383ae9e9b077c8bc4f4980aa062c8f9432f865e17ea7a3c04d073a0d827a2c0e100e13bde0d581bd0dbd1bce39186f2836f06dc2814ee78d221b1c2c947378d8e1cda770c7810e9e14923bcc497052e051c3bc4e698b5639a276bc03f00e53b4e19c8e778a161492281c4ab0a0539a619b85770a491d7e2ce84bb1cd217842ee875f0b2539b673982770b7539a625d859d0f5239a26d1c4991b4539ae1698e6a9c9f14447274e6b8b5e022c361c6910d860f326c8c5a50a1636442c94e69892212ec2434e658a1a164a731c5b5013a0942730c34506aa00b26f0c2db1bc1397e02480a69cbb0c5413d85cc9cb71c143b6482f8ada20ba72cc6191caf197431942bb85761ff2729c71f0e5611b23b1c08701020094008876307d139462508dae9c9f15f429d4e3d8932180471e4e4b8a7a17dc15248bd917a12ec45a4e498826172a3bec17b0ef9391e16f8ffe9c8b02ec05684309c87372c27342bb80320aec05c80b705e138f614b8e3c9c8310942834e3fa106195a71ec2df03c917962f28e3b8d9e1152717c49f112938b625883ec9adb1a643edc7810dbd0066157884100321ff43ed87f09ab7190c37491de8fb71fdc41c8e131ab6182c2fe8e2d0b3616d43ed82cd1c5e1a6441587811ad938be2518497112538b604080850546094a709c081010a16cc7094d5b854638b200cc0190ff9025604080830129353e30e8478913717f416f82ea912b353c3474815846a08b477b4019855e210400c88150fb6051c41148159136205444a82a31c5d226e05c822b015a020404280831daa0a8c7a28239051a3d2244ac081010608d41168ed6911f3b841188f98904f142c2934815845637fa00cc0810106006404ac4ab037e05da00cc0b9059602ec05b8019010e020c44a888f09620254180830f0236001c328859b102a209c24c889a912b0b2c2fe85af112a228634787831ab9226e2fe86a30d1e1b3c6ad4895893e126c08d88a0911f0b2c2fe8859112a41ec3c1889b0d1e126408d888e9137168c44d4e398746121a71bc43908ad38d625b8f3a9c67185c8894e2f810202140418ed31e8a08c47a34e2d81020214041824d04a60c2c714c64f02ed389e09082aa9c4b15442fd4e238d2219bc2e54e218d8e1b923b7c76f0d21386e34886c10a49386636385949c2b094405c80ad0521384e0fc82529aaf355c2ca4e078556381c3114e0f8f3e195a0f2c2cb03c9173e348866f0b9d38362b988389c13182c704466d8cda1e92705c2490519382615591151c0f07843c54e0588620fb215dc08501063d347e682bb1ff9380e33884569c03008405b81329bff02e4056828c9abf357c3474d819b021152312c5fd0c4937f61c48521156937ee56b8abf066e2ab20f2c5a304261a4c8d982be83c7078c0f285fa9bf30bdc3a184e69bef01f412c91f29beb1364058842e9be703cc21740db81a2)))) (q (q (q (ReplayFast.packedGroup 6 0xdfc46041858dbe03e66e885ca81b70a9c12f4091842641ba047c6710dbd014616d8dee800b17e42f6847c8003000400d800f000a0004324864f06ee014406080af085619343e9405180020244028808f01b641447bf84e31049036e028808f096a377c02e826d07020f3c79c408f817a02bc0b981c480a3006c00780058956129c08f4001812212d46ef805f00ba016c06d800505ea00048a883ff1d423b047458e9d01be096c23587b105463d2474c8669039e080c1538eaf00a2023c27e4051817a02bc8aa826c80030bd40009149096a01748288ff11e6a03641fc825b03160a8c7d4803300a245747bf84e30f661c5a028c0bd015e014427e84ff0cbe070c0ae81711e1a01e411c926880030bd425a8ddf00be01741ff812307060e047df8f391cce3fd4151818b08d6035c0008fab0f62018c0e7912b030a13f41b4862f01f1001606d809106ee0304057805d00a2152c002869b1d6613cc1be838309de13ec7948f3301ae1eb415184f91e4610b47908033076e0f740c0836b1d9d13ee04884fb09e513be25a8ddf018202bc02f805d1e4a3ee47e1846b09dd13ce02f8fbb00ba3cd406d84f31fe113be21684ef115913ce048818b0a963acc0028377018202fc0578051003a096c279813b1efe13e43d6903f04ae45ac2168bb71e1a41341fe8223183a08c47ec44f384b6152c06b809103161a6c75984b50d2e00141bb9029011e140432883010f8a0304057842d0b6a13cc3e8408f817e02f432f82ee80030ffc028818b08d61ec406b825b0df6023c33b800100c91a6e04884b51bbe017480683cf1e5d152e048805b1d76017474584fb88d613de25a90ee89df103406080bf017a016c3d682a307ba095442684ef0ca21a6c6bf846889df1594317865f115e21dc8388dd10dbd0f3e235881881b7024402d80db1d560bd48b68377018202bc218900d05ea12d46ef837700ba0df4797900708d61eb427c88c70f8d0bd61e7900d05d70e0480940db8122036c18690c0825f40fc1c49056824f0df41c1904a81b712d41bb80db0a0243041bb871d05fe049c097826d896a377c02e805b1d263b0474584e308d6229a097c3ff096a377c02f805d00a20e047c18fbf1e7240c406a813b08d61ec4097412786ee1c748a887c920a1048e1c0838320bd036e8b68651018202fc05e80af0616072427e87950b6a0a3a048c377017e43c404880db02460e041be826d024e0bac80990bf0a0d0bae1bb838106fa09b406d8005018202fc05784fb085909b6369904909de4112093c091024643c406d812706fa00141bb80c1017e02bc02f805d00a2007432887ad20923ccc7dc8c1b09ea45ac06b825b1ef210b4821817d076e16d41f083fb04463c2c27b8fd6824f0e0c1be8381000a0ddc02f805d00a2007c007905f1f7e41148098f391fea194415180d70a6645a47d58361225200cc1db85b507ca3c4c11c812706d5048e878809101b6048c8a49137000a0ddc05f805d00a2007c007900d1e6a41441c380d9207e1b4c15185071f5200cc2a586510a6642fc1b091291fe20edc6f585b507ca096c8268f0d07ea09b2091c09100ba3cd4878905509ea3dfc09d80d5201a048c17a921905d50bd602e8f3509ea3dfc0be813b01aa02fc05e867d0d6a06c417987e11fe20bd417790288f5b0304057917489f7432414644f7806245c2279c27f0f7d103e41b827f1001036e32f80db081e43047f8440f8cbe02fc1c0840f09e643047fa440fa20a417206dc377018202bc02f805d00a2035c06d838106fa103c27b90172092417479d82a309f610b47d68f87076e0f74019817d06d63c5227bc65f017e02f402e84f709e63e0c79c825f054e0bbc818440f9f8213cc7df40dba01a452406d82eb85463ea206dc2eb0cb6197c06d87af039e096c06b825f0f5a1c5c3db87b50af21b7c842912085d7017479a40db8cb6197c06d87af081e2204443857905d51ebe82a84f71efd103e32f80bf017a0bd4177902709e640aa175c88705731b7c3028dba81b7196c32f838b227a103c72a84f7110223347bf82f505d50246878805b01b6024475d426d8472049c15c4091879e016c87590f304da0ddc05f805f00ba014400f800f1d163a747608ec706f20fdc75a86d305463a640e787af0a0e152c3288533217e0d848948ea1076e0f942da80df04b63a1c01b82390122049e3df812710991ebe02f805b1d3a073c02e8e8b017e02f432f84f721823a4c75080dd229a1eb612d817d00a20a9c17a82030f5e456233ac6750dbd152e00f800f0a951b4e00f800f08c212a41af43cf80b63aaa06dc05b1d560ddc06080af01b610b2176c6a50da5036e87890f301b60bb21b5c25b039e08e4048c2b901220dac34291bd04090bb615183b709ea13cc277826d06ee02fc057805d00b6014400e8ebb1d163a4c74c8eb502fa00ec328916b0b6a0f8475f828d04463a1c1fd8ea11cf6033c74b82b884db030405e805d04d9036e1ed83dd079e0edc87890f309ea0a8c17680db216a016c8b6846881b70bcc13d82551cfe016c06d80bf003a088c3d68dcd1cf63a6401b918b012139ee02f805b04b6096474d4dcd80b6036c02f805d00a23a0c73e8e851cf637340be83fb22a539fe05f805b003a08ac1118e971cfe08b474042ed87b60f3c87890f305da42d274bc23104723a5a894d1132252) (ReplayFast.packedGroup 6 0x1004123476f84fe1dba91cc731091148de32e9235855e18e2647c4150822323a884c43b096e4422919c33522ed48c613f85cca45f0d5429f522d94ae09fc54f522983aa157a912c6110ca9488e34c926ca4430cd487c52178a22452290ac27522f13306288853e99673304659521384fe0bf287ed0fd2229483600a802b06bd32ce659849b092232c2659ccb3092a33ba6eacdd50c451f163e2859d0b462d9a905c6110cad023e0478458a40f0adc23a4e058102021c05680bb1c09481624c845aa40714342ca48958bfa22528ffcf752062138c81951fb8a2a079a8fcc60b0c122eb28f9c1c902ed028e00a80a2a3e309941114b8d971a16842d1859d16bd2dce5b98d2f0b462dd25b9c59d0b522dca8f6d1ed0b42168c5b051ed971e16bc66f51e98af618da868d0d10cad479e2ce85a316f9479621a8462a3af13048b151d39ba61b7a7a4c5b11e91473682082db21a147262c985db0cad4716391876ca3871a6437882fca383474c1cc51bf8932124467851ad897e44b25c6d1ad19ba16bc5c651b7893a126c50647358e6a1c2488451b5864e0eca8d6c5a70b522d726a0c7090e692e066a085a90b4a2e026a0cd410b5a2e328d2c045013d468e24e84911459341625d8d04a343130425d8d0ea33f467c69284971475467e248849d1461467620884e4a33312444c551978982342a450c5fd1141465630e85faa303167c8c04ccf999e284424d8a3a999f128c24e8ccea247448c17d5191894626328c7c2db214d285e8c78491092e285a8c7ccef093a28526f1c59f1bc639da8c6c5ad0d31462e19c8e771c7738ec3aa5189887210dc6845185894246128c3c493093234828c2c493093228aa8c1c33b1af13306249849f093233028c0c5a3168545468a88754a2ff12fc32a517d893e1a424dfc499137d358e2a1853d06b2358a729c4bf1ca545de3008d80a2eb02240b451718c3a11ca8a6c60722990cbe196832e96b7167c5ad4cd199a216b42d58b5c99a32e042d78cd096b7168c2d08b5aa2db10d422b4a0b941645b4502849b142d45b624e84a31965282e24f84990942282a8b5ca1f094632e28b4c1a90e8d457616d82faa2b309ec127515581ce02828a8c6cf08b5453e20083aea29b15a431151498c3a156a721c4bf1c8544f61ca804307391cfe39f87aaa26f142c2cf912ba1c2149a773c50b0b3e3b9a894c30b219e00ba882c6190ac53ffe05980b51ffd25b60d481a512d943ce30784c1235143c66d484e4940315cc2bb8a00926f24dc4f650ef80520cfa682c4bf1a0943ae3b087051ced434e88782c4a16b182444a505d804e00a411480c7067d413606180c51ffd4126225802ca083184416d8656a07b176c311502b886203c40bb50278d9e1d527ffc2291faf00ac19f48878c0e221c6a94e658ada3acc73287a49f8317d42f484729e930d3c7274f358ada44ea789c0f108613b8628485670b4a386a769d15b1d9f1dac2e54eb38c1a195274dc6190ab5338e25d84bf19c51eb622685fa8247048c3d645239eae148c7bd4e9789823ffa745c8d91bd337a47554d619ac2116a743c28704a910ce21986de9d0b0db42a64e838ae60ae2729d1e31b52394a740c0bf005939fe21284fc9cfb0d3c2a04e7b8d8e1e9c32b4e6b837a41f20fdc35903f61502732c7830dbd39560d484ee9bef142c6f54df59b1e149a6f8c59d1a8937ae30290969bcb09941484dcd8f02188a49bc1a7126d372e2ba8dba9b9347dc32b4dc39a9616946a14dc1894639aa393c6111b85034606887268cd315a4334488f81d201d240ac815111d36fe3078dc08f67100c6fa418b881a1eca0b2c2cd02c904be1c1818a824f049c097476389521d8a6ddc59f1da51ea62ce87a8995315a4654448b8922122a38ac1210e291c4e01887129b6b1244869432187ea0c826d9c19b0b7535fe258914e9aa716747324d3f8ace3792669c2db224132ae03d807f1b7e01f46d992611b9132960ac802922ce031419f8199000d007e05f80bd003e030419f82f1000d328e0cd810e983b196c345475d808a1d7260dc64f0c9613f2609c40b04e203224f2c27b063119c63389080919b06fc28148c783aa45e2460c64f0c96118c2f5863480c301841998398915f099c10748ad83aa0832453c5a50a49221e6a99114910317dc2af487781ce0292426cdb505920b344f247d385920b344f347bf89261efa3e4c7c90fa6169c2d28cd08fa71f246a085ab19b91f262ce85a10b3e334a3e2cb650b5233fa3dfc4a1093e28223dbc975129e0cec4ac471d8aea1c723dac5750ade15e469f47b387020bd23d8cabd0ada2ada091c12321d51ebe07582908f5b3b1c091c123226d1e5655a871d8af22c2a38bc33b06722aaa369c5670aea15cc65546cb994e329465140e181c2304a35cc03f21991a6e0cd916682cb125c0b246978bf60cac1d4c51900590c8619083b907511a060ee8680821f043c84445bb880e135a2dcc5b9018e16ea342c1ef0d4a1afa33bc5ab0a4919a630385091dc2188a2dec5ab212d152e06080bf0b7913fe0b680a089f7124c21c845489e71954842911489df372c276442ba3f61b2c6fb43ff85fa13b437586f6879f16c4850436b84720dac34286b91be10dae11c808c86d309fc16782fc85eb0bd41c3838920a50bd681e838b208109b629a858c8407017c30e855e8317)) (q (ReplayFast.packedGroup 6 0x36dc09948c7918e010405990ce926704e409b80b1002601c246dc933035606a446d49339266069c4f352ff80aa015c15643218b960c846b752fd8c96093a97dc101026d4be613a820e833b067409c52f7894222523a9c6070ea54bd632d8214a5e7186c31b52f1886e08ca895c5ff0c4a176c895515d85a24572977c56d113539768b1922517f136c66d88d3f0e9e0b543b58e5ca5db195c8c2c2d5230942561fc818d21294bae0c682e325c94ba622684789a7f37bc8d38d3ea5cf0b3434c4d6d8bfa0b342518d6ca5cb037c1fc9152a4bf142c36086c724be149a971c5fd09460b446b64ed39da6164a86fd0df08e51226887848899cf17fc67352e18b4e2b2a96fc59d0b422b32336c6110cda448296ec5b505154b6e0428081049a1fc21b8c3fb064a0dc27b1c3090ca13c767b18f5d08d63c72791c13b1e453c8602e8f2108d63dfa96cc60f0cda478a3e3c7c721d94b5e86592aaa5ab126c34c51fd828e47f28ddd1bb00cd4b4e1be9046914b209425f84bb11491f1e25f87c69ba3374431152d19c06188a93cc29705ae0aa292fcd2503d2084412752518e4243e28c2c27b062939fe2548e7e976f02745db4e778952497a6b7c59f24f134962cf9250919b197c4664a17a30a285a0fdc5b503f50fae2cf8e7687d316c46b7436b8b663492066c0cd06d5060e0bd818280cb0fac32783e8800701940018204a31b17fc8c652cf89ca36a432c52cd850e0a1406452cb892a1a3a945c04d21ee047a910c49f24410d7e026835ea3b303c48ec41bd837a188a888c56d2515115e24b843908ae44440b24cdfa596352c2d38cdea59716742d08ce0a593095495cc253050a08a2953c4bb22413a1e0498e869f93020c0408fc8a3e7020404383eea0ab049c75a92a71d8d3b16831905507063b128d0c513069614ea740c0b91d01245e16c89169a4b14540f9853c99df46846778d249f8f079468c47ad8c3a1eb27c9c8151f8e3ba411c8f929f9302b405b91f29f5b42240bb4f95810e4ae2777cfa11fd208e47834ee39dc63f2477c82351f353b8e771822d04723bba771cee304623e5278acfad1e2a08e47fb52c7a38e001a962ca81093e2a0a0e4c0ef03914b0e1328224a583010c03952bf859e43420ebc1d7044d4af6398848aa577007c0bb80832566040c8e7804d000e4ae6193802ca56f0ecc28983270a814ad61378228a56700ac013908922ca0314958c33f000d4abe19683aea4bb02c492e425f9f123b1c7fc8f3d04be3f0a956c5fd1ad94aae16482d905f54aa616491dea54f0dec75d5293822242925ddd29317754a8616c8b94a4574a849158a649fa33fa47d0822d1fa1043608685fa9d4f0dfc1c58ea6a54b14f4289851525470444016474985320a6c016404980921d22950c2db05be29f294fc001100d37ce3028df289e718142794bbb983e0b7c5dd4cef897e3422671cce319dd4a7616c82c90cb247dc1614e6b85ae0b24735529b83f2095294cc09d1c59489e16c922699df33942608cee92bb25744b184c112bd4a5e25f84bb15c14a5660782df17554a4e16d82d9174930ee61c84c118754a462558d7ca51f041408385faa4cf18149334bb789622eda3d8c7b115754a3608584789b1b104c6c6528988224a22879c49521e536362d38d8ca517169c3124e2f8bfa38ba944c33520894a1e2558c688e07436438183ab21bd4a168419040a50710e424992389a83185c21d83a3092a13048838d41090d4a0623c879d08e544f61ce913d219d49f6108927ca4ff17ac231527d8742166293dc0b301620bba93cc50b0b2535262b58d48a4ef15dc2b98abaa20f13048835275886e2b824f2d13b23a60b544f2527382523cba883c43b220d495e19d9256a4db197c9364ecf8e9e3b3a938c65f24df06fc2558506a4d7184416d926aa1eb43d47d3526d8b6e194291cd2390d251cbe25a85008cab183c3978654a4d709fc868526985620a92933c60f0c222faa931c2af062d44be30c865b225d497e32d8e40a4bb02d426d479f85b61e7c6f752578672322292ac567045d484e30e85fb0753145c1d451e58666479289bc04f06c200ac0ff50eb8c1e04a4669872f8e5e11b284ac25d01be454a71fc49915a521ae2cf886a8ed310ec3b448278ae608ba119ce030dbd08be2d685ff045e1a6434991370ed61af42e6822d24a108be117876b0e9e456c413823324a13346875925088570964215486b8c46425441347698c2e04a425b8cd109111ade71f8768899721ac35b84caa317167c2ba918aa0db1c1469f4df98cba0abc3454dab9b5619626fac4911bf241b23abc2cf0eae3782277c41509dd2e0e0f482a4845f142c2e6822f046e37d49284b818d321bc49094741970216742d1859f1705139e307874109cd494e25d84bf1a0d257625d84bf12b939ee73d92518a161652927d0e11ced41c624c849119e500d601a85d09e5709fc83886f505f138660948f2a99cf1a442858e1899a3350423647378e6e164a5adcb5b19a125565ec89550252339a39ac43b096e1cd48fe524d8bfe44da821c335208a410c1df8f0aa49709d47a646f38de6116a843c0b509b137ce84391148deb19bc37a428f9be603cc063828ea137426c2725247818a10ba922c27f1531490e6a0906ca2670e84899524188960cc22e7c27f059e173a91fc27f153948f62038246a477) (ReplayFast.packedGroup 6 0x2b8c6ae8a71124e13045774927886e1dfc395860308da04a4493495399ca30f44a98ded85be0a5c0948e089b23084c14b82df05960afa654c2cb1511245e21b833b093e11523c6cd910942127467d409f81ce027a38dc60125051b4e2da9298820b0a94082804502ea0284256811e8d9709dc6f646bb87ae46d233fc91705b60b7c490423184623f2c11a8f9c846308e41188f96883b1b2c65486d3195d07b6216878d086216d46344069839e00cc03481ed0d7619fa021c043219d002e12d83f706fe151c20e871b233646f4005510d87263b9a3c6c42d095210c2086c3790f19042e085810c80d30364034441d81be172420e432d880e0cb2712c5551c4939562be85b301f5305660a8eb50702411260ac37906fa3b025d1c04b023d2e865d08bb305be305a5d0c2db05b22e82359c6b305b60b645d1441b97620b7c60a426184c2106a1ffc2d1093a0ffa48cc2d11ca9245e48b89189ed33fac7b44b9f85b20b6c5cf4feb9fd606ac0d389829fd72a7c0d2898c9ed323ec47781a911a13b9e07680749dab0b6c9504eb785a20b244e54e9787020de475b4e0d870a41426ebc445232936d66d48db49ae7182471744ef893613ba173cdd71c260b9a3fec5b10ff920be83e910d20dd203e1098809810e0204042808301163bb476a83a3028e21c23fec4ad06ae47ca3f8c35110d90b9e17385fd104620d441c87fd0fe2084c4178579059620247a4880f074612546b94dd79056383417347378746168439b84869b8b17fc77348bd8b6a4282420c5ed0bee156a40dc5a91bad1fde7b4813b1e59034601880d085eb15941c182f485cf21043fe881b054602e415d80b705ce20143fb82d7015a0a446e292da903702dc05c82bb0aca0bbc45e86330c3602dc05d84db01720bbc40287f70ffa208c40d82d71d2d22f605d80b9016e02b404080850c96196c2df84d70522094405680b9052220143fe87f1117a20e27c9c5b11c0a0d3c8f94e55893a39526e2c081010a3e4a45ec2d9010a09fc6e288bd1fd522062f6888082ff48240bf4d638b62358a98cc5ed05494c362d8853a9e5f144479752b18b42128c34c49d5a562275424c89cea56312742508c3c9b23287c24c8a3a9433127424c8a1887db0fc41f683330742364292fc253249f039405051a3a34628dc24b8d20a43b167444a521985a6127434c51d986760faa8b0c65306350f4e1e980e7080210b2221c1bf0a010036221800c8e03458429246fd8e021bf28ddc3dd1889469e2d291598a12386a880c59f249d06f630581bca1ff184416f82cd1c1d429e32b91a709d53756286856d1ba90be616482d720de0be41089158a0b70b5c827c2c9214d3ef613d925e9ebf4a349404f2fa402158a196c32d067d3c8e6bc8dcc9e37158c0ef917a8eb700543ad4e9f808a029a744c29905493a162d981f9114538e62d9853c85db12b41ab846284b315bc74241eb81ae09640e88033045a0a0c17681ea89c7138c0d74de781b203547af41b1836248626e8c4bb22c5306630484b721fd2ed69588327000d28d625387df809a118a3eec43b1c711e8620591d08f3b16c42a147398ace18348804271810a09c48ec46b398320b7c5da417f82fe037434a45d184e208a219bc3370ced05e627e80f10a01057e30084a10d31033e82d8fbd0a8e413a054c06716162c5c2b38b10811b37442e8406780ce2c242b68b0480cf15a42b98b0e806f046c51a879d00ce19f40af82f309ba02a41158739019e00dc04686870d6a06bc0bc817b22ce4c32054ca350f3a019c33e80a90e7119f6755813b1e5d02a626e82f3019e28d40af81a30cbe129c28385010f3a019c05480370fba08d407987a10cfa04ec6f38e9e8cfb19f46f38e888cfb0bcc79782ff00d23cc433e817f0d651f7606787dd0fbe023411f86870d6a06bc0bf817d1e6102a6033879d02be28d40544ddd85460c6a3d0c1a3146a1e74033865f094e141c280815f0f4202a239cc2a30e711e861bb81a31bba100c98840a986e6197c0d182f309ba0c6c15180a90e733c8c74c40a9819e002439c868701521ace35a81ae86e73ca409d8ea080cf28d4033865f094e2c9c328406780ce068c1b94025804a0d821b9c4a70cbe140428384030c8e4c4418c83db0367100c21680b303420bc2033c7a105e613740af80cf03661acc8dc81a30cbe129c2838a3506ee0d441c6806709ba0bcc0d986b32336240c1bb8ec711fa159c75d83731d7d1e86253865f03460eb4283479d894e068c32f850102021e7234dc1e3045106c690e828282bf129c32f81a30a02057434d80cf146a057c8dd82f309ba472c9868f1b02fa06c435991b90f423a3a98bc6210b194c5617880b308594c36747813b1e3546ee0d1865f094e14040ae865f0346129c98691bb06ee28d40af931308064c4418c5313994a0b92988c65107b60fea8ddc15f02ba28d40d1865f05e6129c26e8501022a1a6c3ce91ba87f703cc2164373864a0fec1b940678062019a8ddc0cf1d1e3c6c018817d027646ec0d84bc18c1618245e0530f81620314216530d83464c2e32f9309894e141a983c297058132fe0cf813897ab01f403d8ed4840f0744116820692a3254465f812917a94c1603e8259045a454a51ac1a30cbe129c89c850691c328d447081ab13dd4c0e32d8506a15b067c85653018a2215ec29e49e78202))) (q (q (ReplayFast.packedGroup 6 0x4c326cac58106a218c4325864d1b29449631885e90a7d0f161e285ca9c93169c7244d8fa51e117c8924d6f87d6363c6b74a2b9456130451151918b923fea3cad19124ee1e545845191962e1c7455e4e0d86f6383282bd04b20ae0de482f4ed980f201fc76c516ba4ba141267ec5ff0c0233f2887c07d00f201fc7765101a06611ac81450ef9a6e35146a1875f1a5542d626b847a940f16d498d4a05940a284450387bf2169423616d82d10e8d421658b8a6104fe2aa2775c7e1018e1aaa768c507032a13f26ead203000d35a622f844e8ea7188c3c0915b1ba608b42ca42078c0e453466687531ba61e1c103866f01be172a1e0c74f22b61a641f583c11aa50f8e1f18c44999b181c6ea4c13893646425c2cd35097e3442341d383141e127466640d3821a1a0c0694b61810a304a2c9c0b1018a10c21e2c3c50772164a4fcd07d210a41024e7c71720111d2e251849f13f1160e20e858320311cfe8b584a1093e2842398c9bb1bda273a357c08b1da11aae07984308d4f01f403c8eea8d3b127c19d9151264d171639f8dee880f066c20390ef211112f625e8cd50b5e2e1225ec5ad0b562d8225cc5ab149d0ef617685f507d10b0630684bb0cb109862ff85a525cd05962ff910082871b8417b82c10bc6423206cd10f091501560d385fd028e05946b486ab0d4e1abc3c1869d0e6246cc3a591150dbe01540a1912d09da17742ef85c50716036425e84b9091a0b04162807f077a0982012c01100494e462be88a2a71f33fc2d08cb6a71b105c48c538b81020932244c489260d4abe9578478a2470b6c891416382c60b6416f89b4a70f42bc9c35389888a366a0bcc179038614029c3c44508e94e160d1872ea2d312748b453838936128c51c5381852209329bfc1a922b94df616b9306a6f706ac955537983524aaa7c2cf850b923d9a9bbccb50b3a32da090c4b5024219b29a5cbff0b3e30124b9c97312ea167c4bc49738b4a16744b9493b92e224ec0d488e4a66f17b42f985f90d35448616f9120a46316a491851838b56460a365c0f10d951ed62b787b4a2ff183c8bf4e9786fe3a5a8e4c59d0b291f7624a87dc8e73169439c44438cbe110a086c3f70219379e06b8de69cff196c73f51bb82e24cda5eac07917a928d62228a3481cf039c8dd51118c0e444285ac6012169179630085e49cf7167c73d4f2b859e3caa883c59d2391173e2d485ce9c83183c8834cd1895239021e4c49b079132662cf8cd09927324c25f8c9881c7038c62244ff81c613fa892c04b2249414629b8587220a163260acc1520a240fa8cec4a7207b196c27e41198232044c1d44f238cba4d2a1c8c393072235fa734c49b06763c8a219c43322591d168ce87430e8a1d3c3c1903d1cd10ffe0d483fea04f142448b8567204e4c9a9bac4bf259d4dce16b9360a63f04a498f537182523ce29b7c3d910c14d8e0949362a6db12ec967536b895e21b29b4c609093244543c093678e4236ba9b2c57f1cb113660ca84d8a6c70b7c14b92d8a19706a4865532b8b4e4caa9b0c2971c65357e3008d5e9b73197c2558db91ad548e624b81472471374e6e98622a6bf1634091535d8666116a9adc1a52555460e24f91829de7180477944438956110a941c2d30b521a3a365c4050d954386168868e866f17fc2b585090b56438419b50cb99a6432c8ae5051a50641429acc179085a13f2751c59d23a51fde3fb8ea2a6af10142184b478b3e16b45a34ecf8b4a3b3c1f553558d6e172a903d2070a014d4e23c810125014d460948f30829309a414680b102914d3e1748fe2a69b14cc2c3534b855e4d2a6aac147059a069416b81651aaa4c1a9a5c2a50bda18d29a4c5f108ba19429a3c44508c601341b0802925014d1616f8b3682830a5c3bb405580aa014c0a051e385b2478a9a1c49f2351467624d919ca68310b428341ad827605f40d652638cba498a97cc55725f127261a7879c933727244ce82c91335272616782cb139148ce16982cd166d37ee203923286cf18041b347178e2e37ec563533f802a009c08f479781661e5a99ec027005648346b183629bf737ec38b83351569373e08b811107511e1602687848e2f1c5c6fd40a581c602921fec33f00c90dc61fe8dce8197032c1b8504984263e72083c10720914cee266847a9c43165471082bea67335640fc8f969ad30b346b48164a2ab01148aa533781c6352602280a0975b489c5d64d3d9a7a159c2b78ab49a7b2adc2ba8b048f6b15ac584441d883a1ed46a485770ae234f26a4c7b51a8a14743da8d48a66b00ac1135333804e004c0ff5331808201ca997c2cd11293d567aa85211ef14cb66ac853ea65710542e54ce78b3e339a994caf50a162bc20dec2d7034a06f2993c33b0ced48be288857d245d4c9632683f0a647069417d86ed0946190a990c5dd1de54c7e36f813d0d3e1e22919c327067d3bee2d392329de712846af4ee597222dfc20a8b609beb12dc6fa423184623bec772822d1de54c763258314a63710940e552a1a4a6348a94cc19b2111136687284d8a50730541c38ebaa41316d421652038f4239ca72dc5a50ace14242e58e5b0a49431607990c4a33719f47b84fcb888a0bb27cec59d24053e5e2d9854099cb17a42f58d64924f046c4934c3d9f860a9c79e4927924e29c416f8df292a70ccc1d08bb6924f187453889530c3a) (ReplayFast.packedGroup 6 0x309a400c8010ce92f0e36f877f21061e045df860b0cad2efe3908bbf1c6e2f0a1e1cbc7078616949564ba79daa2e9c76a82df181537967988eaf02763dd2246c2130919377e0f182269b9f17fc70d448d874610ec0a390d30919373624e86248ed3051c3b44db9888a20da6d8c5f91b35363e32782549adf125c2518c8293ef12544fb43c3936e125c5e141619d6e05846054191832204e21dfc0b5018a070a1dcc3c31ade0efc1dc8efc9adf400c1e38efe87873c0480883c32009358e9878d891f5935666c48506994f36248b28176991f12dc88b4c8b892a22521b9c3731ec1306616b81ab20f64d825b0c58d13c31e5480c46f58dea30c20dbc5f50ac503de05b80c3018a06640c980f7036e0f8471440018002363a453c00116c1046600081188d97000436548a5800236e244ec0012659225e0009338907b000499e41078002041a0dbc001036d0ea600083a8906f000490948318002373a416c0011ab109c6000827090530004966482580024a9240fc0011f29206600092928e9300043a448118002358a34bc0010d2d202e0008e608eeb00043ba423f800208fa3fcc00121491fce00090a88193000406447db8002422a016c0010059112600084488faf000483f47d185a2069417e44a585a24c8a069ccaf1912034c3e88ca083070b2c44a416185920b344f0414f8942127c4fb40f78002031498781b680d70a5c9be82d71c12060c17d80f702c2053c03584a48cef16d46d045dd893e0cec73485db0bba38ec33b47d1882a41123e7d1831b991f2e30588948dc7051c71b86e3260d1f1e14a82a48deb30ac2b98c2e8cb316d404e82528a9719bc2d28fbd0b9913de5e385731791103e3058624878306ac3a3433d874635ba0c7cc8f191504d68c187da8217103425a88cc81f3162c29e40d39922495c65340bf84fe293205ec3690dea48c2057d12709d9017e0c7816b038501761a3867280b711ac069401f8002045c951401b81de3792007c10b0269000607c800f1e460002007c00101f20abc007801a803b159c6d8401b800203e432e868b1031003e0f4800101f2197400f80bd015e017402d800f003a006c05f863521ae466c2f586030aca046c0e284a71b361944199853700be103c36e84b503fe092418a82d50cb21e8c3a788971051017e00080f90cba006c05780bd00ba02fc02d919b0236071486b86350bd6366c30c85e900be152c82840bf88ca03e405f87c7104902fe00080f921ae159432e86350c3217ac00d81e9003e129c6cd86510a6e166c19e401b8036209407c84bf21d9006e000801b001e02fc0df811e84b3143412c433d800203e432e87cf0f9636c43e840bf800203e432e80bf0c9e129c969431f863e0cf2101c4371abd04960fc85b31c9503e694f80f9107a0f0409287f30c1641f43c08721104a103402d839b066648144088351069a20a440585ab0cd2126c41690fd22262292092c40d0aca209445386230f121bac40f8491183213dc27240f9907a0f0420681250aca4a7c21288371016169c45380f90c45049694f805d106e049440c8ddf0ac212d41018e651059049641b805b21021e043a7872107360ccc09287d7272a20441a888290ae60fac418412588ca000422184b50fe642f408d812510210f0602d929f073a1fe441e929f06ee227441483c11e42202c40f883710620e8c4434f218002007c705c5b1043d227694f883d0aca22744538de31061227602d8333072d225e29488970b5622723fcd29f107a016c3fc839c914f182c3f947f98aca209436f881f0efe420c3f992a705be1fe2403c64d0635200625a8442890f0ee424347ed886e050205fc001003e02fc05786511c160c6a3dcc2cd2471015616680548eab0c0c32845c18c1e429a2b4c2cd02bd05a63aa808b0d5a05a2240c4372315103e000919d071a48d21ddc56d2735030625a84f2800303049c98001077620b4158857f100d0f06416857d100d03061e080bf00be157406085be878320b41ddd02d10520eec05f8545018217048338567106d0eee240883d253e159481693931002007c05e80af0c5e1ee4414850907821fb41dd88bd03861f5c73b81a521da12d46ef8f2110310f0641b85a5017e02bc14887b91002017402d82cf081e15a41b980350de210343a783970666229a1ddd29f101640b441488371002159441883bb05921fe21ddc5a50bfe016c1e0876b0b9610341cb8333234e0eec6b7502d8902000481688070b0220f2816c481107a4a7c02d839b069e0e7405780c1085e151405f805d25ea170485e8f3e9f6f40ec7db8547205912063dc90c10c0e20dc2b686230f161bb43c0915b0ad212043f681f90b66093c1088f9d1061120624088288ad3200402e805b04fe0dcc1b444818ad220da006c481001915a60008807229a1e043a785090ad2229c199851d0c42151402d8585073542762ce909ca737181c2ce8dd2912f16942d38896a73302742da8254a72f11ac7944e698b5639a2338c671272b128487c5393818202fc9c1c5bf20354cde30c8634a5a7007c00d800f2522047a729c1a91ca549de206808ca497129c27e51018b3a172a829c49725cd3b868808f309d8714242b385249d7b17fc7704e9785960b344d8418b83163b0c9699052908317dc2f685f30bf2157c925884084df09bc99b418b83163a5c75e5203869e)) (q (ReplayFast.packedGroup 6 0x182c536508ba10241f4536503b83fa48ba805d28d0bf53dce1a683949edf29441b48a989b2716c46c94a058f7e2814251849719613db67b68987092a262a7b6c4a3092e2b0a730ce611436127c5064e618942128c65a4a058c821efc7308a04996f449c65b4f6ba42e309c7afc27523b93c7e4c784a3158d3b7e2ce92e09d6f0b341e14d05834e13b265bccb70946287202dcf731ede3b7c7b58f6d00b63c7a5a2cd051d6d25be8cd896e96870ac40924b33a1da2d0a1b3c60706cd276616f8a86935727644d582cd1665276616982cb13b127be5a289ab059e27ba5a2c2d105a62d126b7c97f05a6291a63ec35306861d22609c61d17af11149a94bcf893e2ea25e5cbcb179e127c5eb4bcb893612645e54b1b8bf23d7a58cc2a5022e1d224dfc9bf059e0b2458c49bf97260b2c58d49bb937e2f5c24e89ba8ce3304c562849d130d13ce3028df309e619c46b782cb05be2662338c63f265e0b4c61d867116552d1e5a3918118f92e8e152933317453c0691487d69d7346dc51b4cf799ee2f2c25189ba99ef128424f89b8957f1efc55f4c278c3a42aa50cca19184e33da758cacb0946264a089c1130ae13a9e1ac882497cf3c044c843678c12182c5f34183866a0d9a089c6210aca044c0c18e8502c137661ad834b0059060e6ec811b030537662b28183022618840b08ea70e96044c7588dd90c1632b444a4eb1949a0b4c4c24dd98226299a5e3c2d31141044e08985651d0a2f1a6b1c5b50f25322e6358c8b18e9327664e8a0f092a28ba64ec4a3092e331a089cdd91d6232742bc81831d72044c53c8a91120637b45754113837e197c2538a3524de044c6b14eb99d622e342bc8acd229a265425188a09d6315e42bb81830aca2c24753c511211532762b28bc71d0a32726ecc57914f240ec553882f152132762bc8565178e060c288908b171a29e45808acd14be2a4424d9182990f0d2c14c8c7e978f15e42bb8b0885eb133c5ca412f85ea04bc75883851d712d4e7538ea90706402a27dc4a3092e2f320c1c56521f23a140c18aad030615e456e4183a1f214448b2818309f62d4c54a8cad178e29345338aab093e37625e3c2e70aca42a440c4183a2ca060c27d8b53178e30be15188a4978f299c3058ab9149a2acc53f8499059648725a9d16521f2159466088a3066616c45338aab0c16127c6b044fba2ca32b45268a67130a182c8604183a2ca2f1c87c860b0a2215945a98cad222a1e0439084fb190e127c0c144fba61a0ccc27d8c9c8307060c61751658af2297c54882cb22ca124c57b51658af243e453c860b0aca459444a51838c16060a8b2c59b20e6228a8a6c99505a6297a656d14d195a168c5a9514d8b3a16a45a851278942127c507448d852e12324dfc4a1137d445e57f8a8f1326050c57a5113859a0b2c4be50f98c421e52876c2c9059e2cc2869c213105d430616992f6a17b07e42a150a986924c32072c253049e03946a450a5a51e047a6a3cb870ada3ef266cd3770b4e4e3a5c4c2cf059229225c3cb871711335e66b856d25be2c4a66bccd71a8e168466c4d5b8b62356a845c3572619421e2248462a0ff144c22390fa969331ac2d78b48a0f716cc6344b878b3a16a45c34cd78b3a169c66b5075a3ea141c213806ea0e326542b68990a0a313ec5708ac3093e43e281dd03b0af2293455c821314fd40ee8c98a5ea05b2b642b68adc847f0c5c280823f0a0d2afe55f84a3131140462d9929a982f0b9c2b2853f0a26305a622c0b31889400e801856d15fa126456c5003a0e22c027ded07514bd2e266a385a317113e5605980c7085d15c62b886210f6115c62bc8571161d3dd61658a4a9c13382429f4f31973a4d5a790ca8305962942780c4970946330a77fc5651d093bf64ae906492df257480b48c7918e42aa39ec8e1034a06a44b7419983321cf2779d3312582150a6c9c3571b260bb26adc2e70aca150c1a48810982f145463f451b8a364a3a5a1cb430596305a4cdc5ab25a923364cd8d5b059a0b4c59140c18182233275bd1971a39398624a8a149c9702c484349d185a2274271dc353007e0e7a70dc7df00593826463839898ff047463f4d6f93a213044e94361894e17d428b87df06c2366a6adc2d11335327e3028491097643f264ac59f16250566081815899272a444e58a5e98ff04540164c31886e3bca615c5a7259530a62d384ee984f28642508a32984b0b440af49fb820e4652225c44b106d27de224805c8e9735bc4fb89fa829f053c3a58c7e831f063c63f4c239052302a5e2c605095606fc32f8bc5181609ec046840d0a0d2f1616a880082870b3416f92a70976051c0a187a2977f1d1c9c291a8972b1114253920694030b4c8c649fd8952141a4e5c2cb231926de64984bb09823252491c09d096205da37ac12925b119b609484c10cd9058655e879502c213de44d8a7e8787051c24b8d5a82c32e540b08bc509ee0f0a0b0cb95136e058416689fd1402226a0b0cb950dea26dc5df816112461b7c3c486eb139630bc615863f184e182c32f8c23184a4c7c0d189e49847308c9c44c27985244b425d8c2698470ccc6f18c2c9817197c8f54b9582362efa4dbcbbf02362e5416689b6977f1e545df48a5837e02544528442977f2efc5e48c31193e0b7c90587a319222f0e3908e36977f1b7c3c08bc3177e0b7c3908c231c6e) (q (ReplayFast.packedGroup 6 0x2cae03d8ed8946717f467e432184aa198c12940cd8b4a0c82018c0310199289630d9346837b0b240de45d38ba64c824f6c4990c4920f62ce8ed28e6f005441e44e3892a1cda0d8c0d7036106060c084e2912f384c44b42598c26096240cc8191631276e9a585a50b3a2ff24e8c65924fa2eda46fc9ed11be06ac51949ad809a1e42490c92105a60b2c4ed4921966a0b344d647d38fa6274451248d592420b4416488d491af235c169890896472e4c16689b49243235c1668920944b1f4c60849c3943636bc51249bf897e10ca3f6c9c30c461dfc36b8781137e2334320850b02362cac3f682cb181e4d9c60847ed8bfa243459e87ed16452cae46689c30236188c3bf86d70f0226fc32082cf059224349b38b2a93c72e6c4f182d316712e6e16782d11341270e304860b23f20b245cd484d93861f3c42649c39386303416689e29c070b244fc8b9893870b4416489cc813716d404d804d04aa0fc413d927691c7238c4e18a251c8228b26fdd1bb06350d9602683649ae71b7c2a587869acb10142164d618c3a11149404d478bf60cac22f835e999710f46cd4b67888a28d408a883696c70efc0a94b5f86660faa229c5fd0a16378c229866a96772df469c8bf71b22315a594ccf9093a286a56ccdfb08f910fe4e0849717d90ab614b8141087e0ab2542d1871509243659d8b2916c64dcc4864a85a37e33e2531c2df26c1230e3b587a325da17323e5d1b71d72128c665443d868631fa089c46301d7111c63f40618226018421e80eb0f9616cc2b281f90a860ccc1a88a6314f2230c8164a638ada29d456c88c38c1619923e5c43d1dfe03ae03080eb228a0b2c54880eb00c24514165856d15191a7e34f8bdc81d7044c21e8b5f00c215946a387cb0cbe046c075860519820ccc3328f208f97044c21e80610c8215944618f210fae41f43c087210f9607d49ae8cc08f971f2c6a3492791d20b2c47647d794c60b2c52347cb8226018421e88c31e4240ec28882e70aca2e146b08e4f0fae00b43e5908b124e1dfc3958a85059623a45238a5322122952542c8ed14c62a1c8848a848faf3d2428887d716cd35867a4833320a21b3c3c4908a9a8f32540304cd793120b4c5284c95a22626041698a48982f1e043bf87210e56414447a8ad515a644245684bcb82a245825afc43d0aca1884158812516be01825b3c40906612d7e5c48f7514f92cc68c89060961b06fc255810302ed1f2e323928e8ccb19046b0443d8cca18140308641087a26541668a90887b046c56e91150f021c8421e8daf15d510f633286050c4244543c0843d015119962b98a730c16199408d8ad7222a1e045e18af08ccb15cc030898f059a2a2a287ca0f05a62d7a277c4ef13ae0b4c59844ef85960b344d4443d98262b745e18af680cf45b42fd406180ce01842b68a750aca044c0308067087a15b458684ef15823d245358a69093e35ac85544ef80ce01842b68a7509de019c21e81131e922f2c2b28e8500c215b458685fd0d261af453b8a69148e298c109909914dd1026288923b048e3824204855c89df10f408980610ada2c3403385fd023629c44bf8a7511d6069c7a484ef14d110f603380610ae629ca033c0670f9601842b98b6715f6124457840c195f612744c7406781821f2c03080670236044c2b985650879019e03085fd0aca044c06087cb224e1a643c0857300ce304c8408ae4887b3dcc78f42ad8dae04a471982ad039e098c10286bf0cca143c21e866a818303043e580610ae62d9c56b857309322bea060c7cb00c22d9c2b9811315ae128424f898f158e10944fc80c115412d9e3e5860b00c215cc90e8b068f971f2c0898b67118715941a88cc105ce40ec0fa84491ac91f2e0898b671e92230c659811300c215b458687ca970b309c90a921696cf01842b68113161a230c57e860b1a8e225424e811b20e12c362ce8b0d1e923b7a461ccd70226230c560c2e706a2366c60b88c7822a111c3fc48c380c2044c2b287cb11863d246b58ac115a2231c47a4ac1893e23cc56088c79bda4b12461c56d205a124c579469f99fe2d9c6c88c4080c32e1408d806088b323246a688c280c3231c56e8a790c160184580849920fa225464a8e03087234a2030cb850c4202a408982e70aca01845758459084a44f45ce88312291116653c860b0f9238bc5664061920629e4089907d0f121a7c3c087210aca10dc0948d73084a1164030813e9ae71f246b98acc9ad7485c7b58b9d2279231e3028113118e3d2466b8895159a127c56e48c7918e40b26a3d0031129231e53c860b170a044c173856519ae225424f8acd069e4c344e48513103103ae25580eb18d2179c4638b2681d73a1429c81bf054637746b58269051a03ac07983988faf00ac3eb4b85970a351c0898351182e07d40fe82e7089215946b2cd650a2631fa6a3cb8519ae044c3028d4720e23d2465b88949a8f18145c28cd71a8e4bdc8164d47970a335c0898f49196e228266bc1130aca43b466b8d4703f22722876cf491d0a2e325c2c903132a43b45c28b130c4202a408985650bfa304c57590810f024ac47b98acc970b29e430581131602127483e88950f121f2464a86eb0f1e2e1489651278f923dce2128f72944f27746f68a26a1f310ec2609238a1db18144ca8add0942225464a8b08a183491452850ab8bfa1a3c3c19081112a) (ReplayFast.packedGroup 6 0x4a825b2c0c7235d27c60d08c4f13e12d766758c4123fa33ca5abc7a11e352d46078842e96830d442be82a31981274e58a82af26ca274a599d19b21ca091c60a83b919092ca655289f916292c8e29a8533162736c41524b07a1ca3c4a1c4d0151d520e248024a3793260b345474a058b361e4c5c645258c021a4436083390a4a17848bb49f98cba27b615789db8c6a18644e9c5b9203526f618d814982920c5a4dcc7210e8646b234ec5670a121a722e9c4a10b3a174a4d2ccf3092e28724d1c9a309462d5a4d0c9a1094612544d249a19342125c5ac49b39366128c24a89d2936730cc24b89cc935b262c24989889307263424b8aee8ba7174c31249738c12189227dc4fb137212544de492993662c8a485cb5d16ca2db49108b50918f2ca424c84a1146d221604280811c29215e042808104a521362d192ac904b15f45c247ff8c7a28123f6c5f705360a642a0834906b200b23e3c0b304511e2e01e8b3f04a91dde285874f0eee13ac14a8b828cd7142c29291e50cd5199659e87f9102116862d880fb0f3915a625387f08a37168c2d0890a85db1ff41de88c705d9114e16882cf11a50dbe1a8896c81ff0ccc1b7400d801a03fc53b440f95964b2c57a40ff93f203fa16bcb070b4a2c4a07fcaa5001b03fc006806105ae003453242d794f2291c13f8ea281ff188415882d701fe018420782d7001a26cc4ed92ad12fe125c537440f85ae003403085fd136a2ee436f859d0f022e4c8298bae85af003431082b100c20b5c36f87810e42103c08d8e1321762064199834908a618f422d8cd888a742ec19986df0f0229a4229849f22760b645cc44538e4217f422d8e030d31103e030800d0dbe1e048ad874f14e6167c2858deb07d607a4199811b13a229ac34e8a6885af003431082b100c2215c36f82d70f022ecc390811b217620645d5833306922f3c22d42d78a16167c36f8deb0f0207a43a7915b02360fac5d583330d3a146a006c00d13f223ba006c9f9001901ae3a482a4801b0b5c0358061001a182c31187830bfa260c5259283092e2a72191c1a716810b5e553806b001a018430586230f161bb44ca8a5f034a3782156c5111bad0036035800d0c420ac407fc0ff037b07e44d690ba830306944f940ff9c2607e485d8c87054901ae4fc806a813704a4529406b823601ac3058aa71532292c53e8a9d0596124c90e406b801a018430586230f0e19bc31082b100d6384c85d881906920d1489d82df174e3924606406b8c42003408d860b056231b444290bb103219941a480ff191500ee30e928080374e6400d8658801b00344fc8aa0801b0c8c030860b0c461e043a786210562167c27581e90076003447788d5081e123c035845301362092035c959184a2392006c03b00c2182c31187810e9e13ac0f4859f06460b5c31082b100d600340c0921d091e182c311878b0dda1e0455f809b037a06946128f6e837b2604869897c801b182c31187810e9e13ac0f4859f20f2103c3e3800c80d700ec030860b0c461e042cf832300d50606466884d0952026e04d879080d7260c53e8569153100ee030860b0b3e0c8c16b84dd08a200ec477818111aa487430586230f161bb43c086e111a223b4971849700d5060630586230f161bb43c086e10bfa239416892e3125a103c829806a80770b5c03081bd13f2182c31187810e9e0fac19993890c16188c3c0874f07d613ac01d915b1a9a142c3bf85fd0ffe2a6c53e8181055906f60308323154e26540de8a9088a7182c47a87cf11e50c8e4fc87ec801b182c31187810e9e0fac2fe850b0eee0c8c275803b22b635343bf86d708a631049b9800c8fdb2a84030860b0c461e043a784eb03d21884158811b054a0a5431187810e9e0fac19984eb03d2142c2cf915b0efe24a454c8a7d13a2114c599436f886a366a16bc62105620b5c0e38f691ee10b5e030860b18ee0b5c4b9811b11f623d44f6831d859223b216bc11b18ee1884030860b0c461e048ad874f0efe0ac41b7874105ae2e2428584eb07d6353420781e90076123c9348fc9052a2c643f68453063a11940068a8286df182c1b78afb035639ac545436f8c461e048ad859f06de32cc44a82c915061f3c5404c7780c2182c311878122b62a8454f811b153224a453e849906de2cce4e58a4a904b23b486988e885af018430586230f021b84599882505ae2a2a486cd7f103e1b4a3f6d07d0efe1b5c3c086e10c16167c3f6840f08a624340488a8298d71274956492995321f3c54b482f8b3a3a8c89d9163212a172a28dc9d11751085e28d811e81ff16742d08c6a801b41f43bf86d70f021b8430585fd052e4aa4417821702824bfc07f800c85af434c16b8ef716f121ae2f68b1a904b2444048892886df167c1b742079c2616cc1034665a1760ccc33243bb82520b721b7c86b0a16378c0f4833313a10b7697d8f3c840f045c41241818c461e1c362850d0a9e015c33791010776037c0c0859d06de1dfc36b886b040e4c1416e936093670b4416489b28a9b168c90c436f8a1a0dbc2a649f393e606ac51c496d822a047444b49379c2616cc8d0836b18fd237e46f896d126e31da666c62102c130661648c188e8b15dc3a2473780461cda0c0c59d1999037606e818090232cf44084c278afa309a607c5a51d852ff62c08ce486530ca46b44b9b8c924aea59ec5132151)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cac48582d311c5268e1fe865f014a2c9c15786350bd617b42f490c303f214d429b89bd09f2068c60a89a287fb02941fe83e3a46e0f8c4ddc06116290ff615183fc928b248495643fd814a0ff455c858d0a6e2cb460a89af02920c4a1fec0a5055e197431a92fb0bd617b42f490c30096047c0de8537005226f48728b07165a452c1fe8b331289268e64d89ff191a115c616495987722b2a4aac4a125e1174e16690f885070fc412341ed8e6644fc18a40a59dae02920a7c4290245029614181ed00c20294593814f12aa1cc40a781ed00c2029414185d312ab3304483c5b920cd1cc6705928a87c70a8c80c428387c602940f68b27199a0a0c1ae821f0a370f6c091428383da029414143e383da01840528ccd0c0a0f8c82a44f38052005c08f43e38c461e0439083331bc6286497d845b12aa3cf2141d0551999053e15180a503da03be0309018814b07b4030862101de18143118783262e2c9c3988e0b0cbe146c2c58511267e17f41f18b8d044e029419985330ca2123c279868e814b2e3403086210c0a188c3c3866f0f0203ec32787990616029477182830c82053c65b8cf71346057c724889b13991e6632f85070a021c749878403262a0c621f1cf970b6631a496480e301ce45ac1f1473183da4c5c310858b0a361cc403087990c4203ec2d0859b14163254956479980c21b7c3c0872106661e6431e845b0f891e6636f83330bfa1e644dd889b13a91e663c087210f06116c3cc4067853e019a3ccccd70d1d1cc62888f970ba70ccc0f680610dbe1e0417b87210c0a285c22d8ad50ba61cc45ae859d0f311cc63988a128f3310cc9978c3a8ba7257449f913112b1146e15180ef83da4c5c310858b0a224cfc593806125f606f411380ef054a1e444f685f90bda013402280fb0c96193c28d8ed10a0e07046b88b2316ae4c7228dc64b0b36146c771831b165a293228dca0304f6466c60a8bc11ba6251a077c1ed262e06f459380ef1c16174a077c0ef21ca4e0c183c0b30a3503be07792fb23360c6c189865f13b627c477e414996ca164c8a0843081df07b498b85350a6e06f43108061008e26bc183865f029203bc3cc901a860f280c183451b81860712183d2fb23363a2c18383170c9a0fc43028a0b0a36189416982cd120d0c1e18389bc85e309a498782f08ba7018464a8abf0daa29e453585d312fd2cc62148e450cc91b563058b8d0507018406bcc950c49000e06b825b05061b548dc91bd00052cb65838c1496470a3406384da940703bc92481c493db0a942f685f30bf214443c881bd002201346c285a10c961c7418d83150d963c6a4d7c58d03f226bc38e80c70d562c9c70549db84ee47524bdca67155e2ac45558d4111e1170655785c1156924ce18289bc825f04bc0c54877a38e0c521c4c65f06164c441c3c4030a010d6e253865f0b1a0d5c2998c69236a001c180914316ca4d02093c1271d59003e0f689f9001e0d6c76b8389070e21dc82a491f8bea17ac7804877870e103419980e7022a04dc43b8357126e2414576899714f6298456781291b4a370243bc4a71dae197c3ca82bd0ca20f6c2db8f17006e3e240e09209080a419a1c3c4a71dae162c2c68387054604544b685a1026e4c3c43b871d1b3617ac223914f0f1a3b8c79782718cbe09c420284db0a011e3648a8b6f12f62c8238ec0f316590e2e5768a7b1a822be21c4c1ed13f23b5c1c48ed702450e262c6800f182a0e1e2538533164e31a21adc00f1dae00bc1c390551dae00bc1c3865f094e19444f0853906960d6c15282bb0e910e1e32f84a70ca22c8c2c6438587120e1c1c583851d490e1e75683872011120624085750aaf344c2608d2a8903346c2608d3286f72d4c240400f86f63b5c58b800f024610a47988d930e3a419a007cb170f1a167459385650b1a14444ed842920d224cc7608b9d243e15542ab81c5001e3efc93393551f063ce4153813b123d276e15183e8926710a483490608f1b16e42c5878d20cd0dee1bd90190b1a3b5c755900d07020df480990070d8b0d5c214437ba01a0e0c1bf837b1d56404c89c90068a2f16c43c944d99662419a240cead202a0e0480743bba4a62db2135c5170a3231fa0f6c26b09b207b455e42599292325c97d9273179107b613584d90d8a0eec12c890515be07b4576859d14f604a424089970aca30c4742923283db197c09c819d197e24cc06180b1018a06e418c8505164e07b414644819b4e382c4cb8acf1ca2471472442598b162b7c12c890487771c742c683bb25f612024dcca7b02522bb2473cced02522f7a240c71d09023cf44dc812911cd26e64e38309180125ee0948f3712c32b3c1d18af884b31e3416e8aed025209644e348e794520c24689448191ce25844bb84a109010eee4ad8ced07762f7a3c6c56f16211b161358b1709b3197c4f642599ca21c94362825914e90c26250833922a236ea135c26b055e2c5c56f8aed1606265c2ce830884d725ec2ce89db04d6325c5018c9119420c266df8c3084d725ec4ed830909b20c4c80d826b23b61e3226cc4d90f1b33bc80b43098f1a3dc4182830913711e3616a878d20363cc4809900d082e0de467d8b930c1e195c92887a293730c6c87291d1203525ee4ed8d3b12f6291468d8d03137239424edc65d13b52e4e4b08d0f034e28a25c2c4a1092628c25b6cd0d0982) (ReplayFast.packedGroup 6 0x7d42c69054801f02940128037004e04dc157800f08c207bc13880e703da1d6c3ca83db057a218412a809a83db003c13880e703de029401b8027026e0dac1ab871d03da026e78b8ff91f5e3cf411c809a84e3048c0f7c0a5004a00dc007846108be0abc2c6858b0a3a14cc1ab81dd0852076a0eec2af06b5076e2a28299039a009c00a8019164e203c34b8e2510c215641b380eb81d61afc35281ef00663b22075c20504b63fea007d055006e005401282af014a16342c58e55077a029c00780eb03ba305438e8ee3148e268436a40eb804a0abc07d864f014a118c01b858d077a162c295829903ce17ac60a8563261e09c4214403781d600dc0ed4347928e24f420a894283b702940128019055e04546ec8160806f009415180368327316c4ba8bff1bda344201bc0a5004a006463f80a5004a03ac0c98037055e076c3ca82bd053e187c1954037814a04740528025003204540758193055e076c3ca82bd005a0d1c09180e7085211841c48c69006e48041f4c24d0b6d00de09184290cbe157420293591e2e199c01b8f8887b328dc20741ed80c2003a0edc0eb014a00941a5801918fd064e00c82af020a1632075c02500320abc0528193022a076c1dc8161004a029400c80eb0ce6076c01280a50032064c08a83b903d90d861b089948773047444e43618bfa2bdc8298a9083db03ac05284630c9e07b2175c2df052e19b20f6c025055e02946cd84290315076e0528193004a006415780fb0c9e044a0c9c2a30049003e179800f1651009676b8024824f120476240e388520baa027c19312e2104c4a64025809e029401282bb054a049c64380e3094e17cc634829918fe0d1c2db41459a86290c63181451a61049e07180a51626013e0528127057607b401280a501c6049c02784a7226e07fc150845f03b6430c8748795057a31a4136c3db1215049e05280e3022a366c22382bb0ff2366c2f5865f0c6a129c2f88c6904da1e540938160862b16e409787b12041038e05280e3054a0a6415d8c7f062a321c1a38f2302c210a49af4327a33e24545bb8b21166e2dfc5b7876913610c560718f23014a0a942fc86730852118c32785f70a8221920c5c0fb0f2a062a12cd0e50e59038e05289f904b200942c580e30b0607d46c9834b08520c9a071c0e303ea41fc15d8c7e84b30294012831504b214e40fa853706960d5c1ec832798fe048c1fe4315814a047408a825903ea144418a85bf21f50c5612c81f5014a047418a853509aa30544bd8ab8862b19cc3fe844884b3268c5b041ed83ea04161a58c7e804b029401282a50be604140f6865f094e451c2c388890b05082698e8209063507b61528299057631fc791858b024a038c0b08347029d04160528025054a17cc082865f094e451c0f64105814a009415281050b6607b2104d1bb04de09320f6cf23038b163442041458bfe3ada082c2a5053217b42f985f925920414127826f0d360c1c1894105854a0a6408e85f70be60a1c104924f020a22041f486770b19009601281f90b0e48dc20e890681c748dc20e9055136e13448314025814a009407181f703e2021c63f83270892366a071c025014a038c05281f103ee021c63f83270892118c33982470c9a439418d40e3850a07c40fb8087089209ac0fc82a124ca430c399855c804b0ee40fc80a5028a038c32585b5263a0c6c01281ed038a268c2c6855d0d9609dc8ed924a838b0ee40a280e303f216d498e82d503d210a44d1858d0f2a048c2e08ab88327104420b894e81c707c405281930cbe367418d831522de0204071834718fd064e0f881f9014a268c2c683d9134607e40918ccd04b105161dc81f703e207e405281450c96193c2da931d0636064c0e281151182366c1b0858d0b7f17ac223844921c602e42df855a838b07dc0f881c5015a421a0a2c0a5028a36742f88d9a828b0ee40fb81f1014a13540a280810892118c339864d1bf505160fc89a30b1a1e540fb81f103d2273412880850892118c0a282d512b20e142e044d5814a10a425691f3210d0ee60f881f9014a092414389c31cb21e5415e8d9d07720f640fc890a87b310a41ec83471c0a31fa1dcc0a51cb21e5415e8047139a10a497d89d523360ee418284d520aa25ca4eac79509a2257480e49cd895a0fba4e1c1f90b1a268e32e933692e72ef46108e4719061304640495591ea0ce447e41ada5f63cf409d81ad11ee23d44aa8904928b2414476889b11d50bae80682eb1d55242e0918160918f16a4997488da66e161a04dca47013623a2445cf891d8e04ec79e4889855e4c6472b48659bd20582425c20922f60c62407ce991f560e047d447e3809a0d8a184ca5914ba25f41848a508e630b4c4b943fd911a2224432884b0fc6203c44543e3a22e29da1b3ce9d1f760e047df40a59dae029216ec3670c49029605282f307c63c8c4dd83fd1d8e2ca44808a7715d20b7409d931e87fb02941f18f2313762c9c179858d16521cc41fe8e0b1cc22e344a243fd8dbe1e2437587810e42231c2c683fd138603ec2d0859b1216238e16992ac8e630f8c791858d0b1614445938f970e620f8c791858d0b1614447cb80a505e62ca44dd86df0f021e2439086eb07fb231c199845b1386255c67491ad19f10f8e05283e307fa029459382f30aca268c2c681f91c162ca45c68e610dbe4ab43c0877f0e42)) (q (ReplayFast.packedGroup 6 0x1e5415e865f014a424410f8037024e4cfc0b9914b02c2089c118830882e712a43ca858d0cbe0bcc18c85010a0e472c26783e122ce03ba093c21f055e00dc1369388814b0abc2c680030cbe00dc093933f06ba029415b8161025e0556333847a814b0d7417983191096472c38b80a4824f0a7c157858d0f2a0af4001865f003200dc179811505ea2e542538a35271236e40558467024e039c33380ee814b05cc0aa80450456029a001c019055e00dc00180a5077a4cfc59380f98b6216841a483590e9200b408085610f5a03e20c4c5f50bd24d4a052c2af05e602943258303061e16343ca81891d8e3fe47d781eb02c23f7c90081ef08ce04042c9811f009a062a0c4c2af006e04542c681610246164c09990b308f505262cf859d16110296052804d0292047c01483628293000c05282af0b1a1e5415e826d0f25029615780a5160e16341e940a5855e029418c91cb0b1a1e540b0904b1f123b1c79e813b12a902960018037088a19ca029c0530822105c56640539602104c56240038362000c872872d23760adc1838301055e0bcc0a4933f25160294029901104463b8c5288a57149e4a2452640538e2e3ad478590f5208a408c7998fef1f72014c03c826303120a9c9728a6714d229c453d874514e505260d8800321ca1cb48dd8301053e00641578037088a045408e81db105a40440f68bb5035a20dc2cd8533024605220d6c1b1000643941808037088a1cb40ed81150032047441681ed176a0a7c15781ac83db118c327854083b7047408a8037053e006415781270c3a36e4324934683630a7c00c82af006e192c32281ad885206b494580fb0a86034e09780d2835b111408a811d106e162c093882d0a79049e2c5890a80070c648e5803705e6049c99f928b014a000c02280a70456055438b85611f2d05567998eb51f723fbc0aa8f7880074a2c8e5803705e6000c0b987170ac214fa0b9cf331d6a3ee47f78f7921ea05567d3825b027606c2001c2af164e4a2c99f91cb053e006401b82f3000615847cb858b085227ec00b83b30cf23b8c5278a5120862932001c5890e2e15147998eb51f723fbc7bc90f50276000a093c319024e450c6a44127823a045401b84450632472c14f8019055e0bcc8e388370b1616e42148155024d05263d881ec824f03bc26c8571162d03de139820e81df3b1c79e8f891e2e3d4c09d877c806f3b5c01b409b834203da01bc00f006e0abc32e90d71e4618d445292fb0bce026c29a8da102e643744b7409b806e0abc4d1858721ad00de007814901de12c404d88a5006e0d247c98818806f003c04d88a5006e40640b084d11d8a049c2bc83ba81370a8c00780ef096200dc04d88a5022206b47c98810835b052404d800f006e044497d88a5164e03bc258816102460f741ed8593211205dc4549399081d026e0078149006e03bc00c809b0b623a9a04dc00f023600dc07787951d8e3ebc01982f325f606b47c4830b02e24e6404d40ef8652003c0a48175023600dc0ed8b270a724a1c0a790f7026e03bc13843298546076a138c4290a55076e007814902ea00dc10383ab001e00dc08d814f04e105d608d835c806f05240078037114a05d4258858d0a6e0d247c98b1882eb00dc00788a5085205d4478804f202505d601b800f0292163429b804d023643dc906881f026e14cc4528b270666466c0b991bb115240441138ee30aca05d201bc149001e163408d8533164e4a1c138800f029216342998b27250e00dc258853710c200641a4801f02220f3c187851d0b16156419481da87033a847fa83811fe115669cc84b1009215562c98fac839f0e047ec40eb9d8207ac7ee403782921634299800f02362c9c9438271001e163408d81490a662c9c94384290a6e14742c58037061a2c9c2a28117053e24942ac8555101e0d9c0e780ea82eb05d436f878d171d05d660b8a46806f003c2c6811b164e05242998651250e483429b8565066605d401b92b9202100de2478b8d006e422c9568c170fad05262408149001e160c45292fb057620640148b3d166204bc077852b8a5625222c1c4810292003c00c82a30a7e135628a8513003d08d675590131f3e3f347818fb3046a01a20a4c00f0236052493884d504e114ae64b8bc907164dc226acc150293120400781490956197c5938e0b07df451c1d5c4ab037e1e620a4c48109aa003c21485b109623e4c6c28819135e05241d5831302e20fba26ac429090216c415180fa87a704bc0b040d3999a034a1d5c593085200a41e983ab211240aa240c58d083b41540b0440f8f2a026a069c42901a50e2e6578c89082a32821adc4af09620d72138cabd155e2acc9b48aac801f3b5c00740a590960c1c8bc4037959e24141c58b14804b26e4482400f86b609c400780a5004a00dc157816106d60d5c1fe8061157902ae0559167261e141a1feccad03d90d6e138800f004a0abc052856503ba2af44c28aaf11e226fc5594271801e00dc01282af04e20d6c0fa816086b70094013801500320abc44e816084e300dc0528025055e16340fa83bd001e1d2c2c58e55195a15945268abd130a1cc4557425f83ce229c2b141ed9556293455e89850946238a007c0a5004a00dc0138137055e003c0fa81d50b1a1e5415e81ed0eb612b409183db043e1d544308b0703df40d461e825e83db00941578037001e) (ReplayFast.packedGroup 6 0x3ee15b847881f3129c0c54033800600bc01940eb8c92191c0038bb50505034e2c682228067000c01b80530065032e74b923313bd018e51e8d2b18ba3adc60040338576018c065858b0066000c07c866503f2040404d8123160e03ac8cd80d28137162c04d40f98576018c2c5800313c103ae90d86aa80c700dc031800301f20a94025933f01d503e601b861d163503de0a28c0681d71874083935280c7000c01980630576162c08a8665000600cc0318161022a162c01b844502462c1c2c9813308ea466c86280d386260b540ed40cb806e000c052c86b0549018e2568037088a187403181d9014a16344208dd7023a09ac0ff85b51c09029615082ac80c70a941de81c48067000c01b803300a71974345404788521c5c0299044806700cc031804681371ec480c40478b1610a4001809b024a0dec0234033806600dc05285110196012c15081f503f237fc4fd40cb806e18740198003054a17e409380a500c60a6428e842925161e440de804523e237a411a40a581a6018e031858b0066000c01b811d022a02940928dff105a032c1508c870771032e2c581251bfe111415287f9069643ea052c0630b160a9a031c1151ac200da023ca0b03b900ce0198003008e018a04dc4290f2a0d7438b816100a6411a031c58b141610a4945812f01a606f40ee4047806e187401980032516034c85d8511057642943f9804b008a17ec18480fb263a09bc16a8ee302e500ce01985ed17ae00da019c42900060a9401981f90f2a16340b0805320bd00ce00182a5022a047401b82bb1b72162c21480a50ff20d2c18a403182f605f417281090749000e5938003006e011c018821f0066018a047c29f0f0900ce32f81bf0962141c28081fd099e00ca031c047000600c410f865f1816026c32f81bf0962141c1f08033961a42247144031803200c40238037055e000c1e7830f01ee0d241ab8333061a0c0c2d8846505e60444151801f0cca356c0e6858b007610d407c817502de0f5c2c585450a3a05fc6f3803324024be47fd806314ce13dc55e4063901e07ac0e780ea806715144a2803300c62ab40478abc80c7203c1b3806304b61a1410240339f363fcc7f883810066032a0bfcea11d5e3a4c7478ebb1d7e3b0412e807b00b20fdc192817f06e905d62588e2d02ee36cc084847a81f312c41ee855481ef0a8c2d04031808e000c157858d00620c3445e816124361aac091403181ee0abc02380030f2a163401b8ff90b1a1e54763811b02ba0a8c14f87851f5e1cdc30e8161041a048c7e183dd00623c5a07bc2af0901011e001804706160c340c78037055e006400180f90852044408d8117053e0d7c22580f681f300dc15780190006011c18580f90222045c151889d0b1603ec01d864f052605dc0848ca308f503e600181750006011c07c830b061a063e255818b8a0e14040798189880610b207cc03700064dac15780d38b1a062a023c003008e034c255865f07dd034e06980470006006415780370236483487b8117053e20b44fd842901ef162c09187b1120d034e00180470236006415780370222045c151829f113a20b444b85410b16193c0d68837086a03dc9388003181606fc06940f7885203dc0da81bb043205c42c5861d0aca305423d825f096a480477182b916a903de65984290c961594179831922ae472c60a88f106e6447c075818f04660e2a069c111022e329a023c003055e046c023927101ee034a023c003085206fc255865f181606cc2804003806e000c17f80470be2179c077c00701574a0401490de808f00dc07780ab008e16c41518188808f000c055804701f203bc157890a81f30f6c9b74047815603bc0018019006e03e43328b3d1c161e74986844d008e17a42b090df00ca42b47e041fd87c20f7c430412784ce3d32055c0ef00320abc01b826d024e0ca414e81fd03ea07e40d680aa8653049c194826d01de0abc01b81890b660a7c94582ad0155049e194826d01de000c01b81270c9e06240fc871c8313062429e432981de00dc13682a30613062429f42a78852242a136c0ef00060abc07c835d08c2242c093c389085103e607782af083903be00c82af006e03e414e80ee81f303dc00c82af006e0a7c136933f01f2049a138c9611629049e07b8037055e000c186829f04da4a2c18585650b1603ec72a859b0c9e1c742838c15024d09b6156858a846318749a940038546000a111c7950579077655e8ab715562aec64a911083b7240c4828f3511fd06c60fa81ad8a2227ea0c5c42901a502ae09180aa814b44dc0524127957a261464a8c6b156503be07b81fd03ea14bc07740f7855e1632069c35d01a503be4fd858a81572af42b883fc814b162421483d2800700dc00180a50156382c2d883bd0be2179c2f7854106b2047c0808ad9258d02ae14f80a5024e000c32f8019055e00dc05582b70ac214fc29e81552516191c9258b67096a048c3d882b9157902ae01b8003014a049c14f865f00320c648e58561267614fc29e8e391f324a2c72f86470c9e2e545b380ab0f4203dc07782af137615c44b080cf162103be17980ee82e72954528897d148e32543718a48824f000c01b80a5024e4cfc157858b0a22187494585411caa191c32790a5044e1e6402281a3056e055460a8ee3169e2d345928457133d049e01b81dd2711029600182af0b1a))) (q (q (ReplayFast.packedGroup 6 0x1614054837b015218141c44367a4d2197c182811d094e1204253858501520af49364305860a0c4e1b38374860b49a432f80030a5e3a7c08e8ac106a207ac416913523f615045028201115e083c06180c709b6306c2068c95000614d44e9838b08960c14189850d0a9e1c2c3b691008a6b18143128ee3134114be297933f044d14be9348003042204745608351105a15042cd8c9506ea17f43028625193a188c3c0878322b60f647ce8be685af02c492342178102085a0a4c14905ad085e77192da81cb16cc99f82170cc6039210bd33f2022085c295c7c71a91085e127824d0b66011410b4525810a020405680b9270112060ff8ed686cb16c4240853c86570cac1b245059f2a1f8227bc903082a23ca26cc2d122d1133658b8b110ade2af2246ccd51a560e8c6a144819cfa162a23acceb02522f721c2ca83151239a4540405588ea015450b86df255a1e041668721131238dc4c540558b3a285c36f87810e42015450d8e371459015639085b100aa0e1471b8968870b1c84354863f1c6e0e1469081f9034e45d4964405599f233c402a895688eb2a1c36f87810e4238dc541443398ae2774219892c88cb182c14b8e0688af1054682445386de162c49b40af882e02ba225c44b14621254508444b8946125c66444278afa3a1220ecc57059a28e220dc57d108110462d485a514b1103e1098ce687fb29245448a8f0a9a26021fbcbeb1ca2271a1f7ca9115124cac54043d7887249d21e9c38b162a2c4453d8a9315da2b7c58b850d052e10dc300909c837b0ac40de43b9841a22b474443ab850a0c2c3ed8506874b0a940f88c7e87170e2c5f5861318050e2e30a86171a290e263ff8b5b01ad0e165b98e370f890c5e58b8a61062e2b7a178c2f11a5631740a38a3c870322bc1078273060d0dfe4d6849709422b4a1bdc025159e2984357899683ff47d40ff90ce8627032c18943758196298457c8997092e2be458a899715da29ec549848d159d0c1e183831886cf1ffc5c682dd80c2325416e435f823a36e217cc5750a4909be17c89f5059a307a102c20504dd0d6613f8b6a846b16a411a43499b86167c6f843479a1204a44b54329947a127469b431ba0da1a3a18bc5a90c021a4c35e82031a2a312c8248d18854f129c153924a862b46246c0431398be28fc68a8d2d1806336c2468b8a861318044ad860119ea34044738cb90746367a182cd4b19c2302468d8b91148a3274699848d18c90c0e8dd91550a0d0be616882c913bd0bc669b8d2b1a2625dc39a8c00856f0a7c6a3404f809e0d1a0c4c17924ba06240fe40db9f163f147648f3f1ff6036c81b4179a6b203140bc42ad823a27dc63f4113822a0474016832b02250a9e92e81fc813706ac04d429da20244cc44342938a12153a146c9a50942124c5174283882a2462137cd350b522de2136cbd9093e2f4204dc1a5134d014e029809a84d316ac3214267973e106a0e7c1ab015d063e0c781cf1695097e2ff9158839f063c0e7424982be1bc211fc2c90d32190c37886e905f108d6167876e846731744bb8c0126c2344a111c09d0682281a104c4f30fc508162d685a516f907fe213850683fb3b440e1850683d704740ba4127824e408a029c0530b4a24420eec1890a0107160e282df05b630320e2cb9705b22ea20bec17d038a35120edcbad05be489c60841cf85a226c20e6d0571c1a41141bf903e838b16942d58ce08377497c12741b5970a33d424b8a1e83674a5416c82db173106c6428821310e906b66258fc716dd002e81a8fe91f6a40c40059028831f0b4c16789f482ff16943cf417d8b4e169466a417b8a42237a0bac449199505ce26d850482c3196c31a41558bee17e464381ec828b114c46b412f8e7a24e2093ceaf06fa40a2045ca1f18862da465c8cf511ce022c0a38eca824b1f6c1ce410796de2dfc590861726e903ee306935481e70d0c1cd40d38c9a0c440bb409b9226014e2d485ad12e900de8a684ef124249544d54033a2860c62001ced70066000c452803680772c640f8801e806f00ec32e803700061a2a01dc2bb0066000c0298819006e1fcc06980291662000c01b803b0246026a069c2bb0066000c0298819006e1fcc2c5803b805200ea029c003006e014c5b04033800600dc0198c1d01e617cc15280fb000603cc2f982a5009600cc32f8037183a21dc06981f51bfe05142f385f1219a11e207dc1f901a503e6266882881e700cc32f8003006e307407c80f3212207e42c6879501f60c6c0b082b7020e049207dc003006e00cc60e80f901e607e42c6865f212209246ce835d024e03ec18b4127800600dc60e84f9121503ce001803301e6197c18d82b7057603e401b82a10096049c70581f5036205149458155025d0516082938881e703e415d8033000600dc150804b028a09a4182828d01e605cc5d18e0b03624a2c09741738cbe129c11f414581f2012c15082bb0066197c0018037062e0adc0938e0b03621c7409785391b3a4a2a097cc1d0b160c52093cc1d0b1a2e8c0b08107a70e048a07dc16105e20e1207cc0330cbe000c15280fb212203e418d91bb0412095207cc0330cbe03ec8488003006e3074083830501f206f4001858d0f2a04961ae89ce81f7000c15285ed0bf200cc32f8037024a03ec18d4125800600cc32f8933020f000c15285ed0bf200cc32f8037062e) (ReplayFast.packedGroup 6 0x81e0fc820680bb111c02e42f197fa365215cc6450c92134428384252476001c2118772856b168c3a942b38afa1022136c5ff0e0106f62ce89e4803b169400e413589424b42046c2f30e79018e8e78176806710ec271400f80c2018c01b80330236003c04686df0f021d3c1f5850b0f921dfc84187870cde456c3028cb3255a09b46928657078a0ad4540408d80c600cc007811b01f1003e001811b006e1f2436f87810e9e003c32f81bf011a0fac4f287b7026a06f48ec8bd3186e37b465e41bd98822f7423a82df08c904d604a92711002110c21182d5099e308a046c11b006e1f243028bc519fe1f3c66e4033806e018c3e486df0f02456c3c3800f011a06f409a854b23a63494325827b042200ca09ac0370f9202343e58a37255900ce1268d49237600ca07ccaff1596177456d408d806e1f240018605001e197c178827b0572129c08e848101f204d4046840d2496141c0a9830b01760a9463e8396826b197c25386df0f020bdc3a7877f0c0a17f464e8135255a0bfc33585e30eee0c2c28084b50cea0acc62987dd189103e632f82f5172a0aec07c42b984f600dc3e491d305710bc6178800e85ff30144bc8c611bda345a178c65f0dbe1e043c182f1049e0934327830285e300dc3e4915b0bfa084469283d885731b7c3c0874f0bfa32dc09a82b91ada31848ec8c40857329048ec8a1c84db181456e87cf159906f636f877f21061e042fe8683255a107413692e7138a06f4517426d98a612ec219423b8c0a314c3138c40826b283c9738c3680c7018401b8ac700c61b7c3c3866f006e2a2c09a932b161104d644d8bf480c7018c01b8ac680c7018c01b8135178a0c145ff413580c600dc09a89c11136275a09acd6d1515018e01b87c8801f018417f800f047632cc01b860500c604d416583848477003c659803714b2018c1658a8a801f188415d823b0236003a11dc03716b609b409a82b904762f14566423b806e0ae436f87810e9e2d6c178823b061214a2178c49f060d08ee01b82b90dbe1e0437f8b5b00c608ec178830986760c1e5e28adc85e30f34206927085731b7c3c08605157e018c5008cd70f9e261a09aca4f026a2942136c03714b20ae415d803705e20c1c136830590020b7c182430785760ae41788037255a0b2c182cbc518b50bfe15d811b05e3188400742dd930e4a0c52742b9806e2d6a0dbcb9d036d0aae2d485a716710a6e1c38506852b1f2c50692e7186908ce2d78cc681cb01140724201800e0bfc01741e1a56e001a0d6c351035906f616f92a6835b15f4660415589be172a08fc1db174e0db435940c98336032201bc03700aa081c70984d5001a3e5c0018605071a49c408d91150f0e19bc3c08721069e0ccc0308cb32276116c53582df07dd039629581ba80ab01843108037023e25b42d98f970bea17a428885150bde06f49648045112e039470581550c0a44543c08721020238dc15c84b508ee0154950415582020ae425a847719c5047e01b800d00060dbc99f85b306aa0d3c0dd92c9188a08a201bc60500c200dc31187810e421b8408d808b1c6e029e5378af514aa3644543408b94d629445418d9115b500de01b862100c2003c1de800d00063d2430283650bde382c31187810bfa325450b83fd255a3ef45c385a925de291a01bc2bb0019003e0078037192a022c5ad88a0811718f42478abf1e3e21b41998c130cd22f9a031c6050dbe18943c080a7231a12e201bc00f001a0b74001844506a20454609938903da05542f48306804b2e34956400f811600dc012800f019628cc25e873f0d461b3c0318295019628cc25e873f0d461b3c32181e124ce0dd41fb82df055608cc4a889170359018e4ef8c431ca2312a012c0370116003c14c85f9004a000c66584bd0196018c2ff82f080c7333c35186eb00c6277c4978c4b235a3162012c08b001e0a6c5dd82e9026e0ac40124037811600dc39f80cb001e0c14001841b07a5040e16f8e0e806f022c00780370609029e52c85af158d022e0458327001e022c00680030bf20a6466586050625022e007800d05ba00de2fb829b0532000c40585f903d9003e0078037023e49a41b38013014e04048f6800302061cfc0658029040215f466083330766022c18483148117022c4ad42018e7e032c18b411f85ba00de08a800f806e08041a3811f001e0d9e25e8a330e7e032c347872306cd0dd64ad8ced14c62f7a1b3c99715da394456f400fa45e003c1824347840200dc08f9269000640ec193cabf16b63254450430585d20ac4145830486272d6c64a867111290c168428bbb1fc50aa615882e924563ff2100c3050402032c25e8a9300c7112c0318a3d1462271c5148a110bfe0b7c8794063a4ce018c2ff86930dae0aa45f590f917e50aa614b82df07860d1c155406380c6300469585570bae0b7c0a38488840300dc1829269023a0ea40018313192a2d6c30288a109f63c7c4d98c9d052e15cc31187810efe1b8436b82bf0552084410081e703d619c2189cc9516b6228427d82df13650c1601b926900062d041524025804a3cb216ecb8d0c0a018406bcabf01ad050e5148c4b02862faa01bc313060a2d6c33880a905ba00dc956837485bb0b741934313860a187c1898307823a49a4416800306a21504323864b0bf60e042249077044a4b0c8ab8306860b3a7c182813706ce)) (q (ReplayFast.packedGroup 6 0x16e476b8c1505d22e9c81b406980060ac415183c51dae108c89280690c5a10a41de85b1267e19441ef83cd0516113c05e43c58c9618bc2a1406988460a8c76b851d00060ac42dc8c15017a08ac1e2820d20c23b247d880691f8902f68928565000602f2211c2a300060ac432d91250c5a10ac224842322aa16cc808825304ca1f82211c65b0892000c2198ed705163a7c211844f89e6113c6ef845785d2049c77183b48847196c22485b908462932224c5b1211d108e74f84228867129c28b81888857000c15882a30cb6449476b82a7267e305421585b321220392215c0030562196c21982a30c5a10aa219d14b13fa3a7a215ca4d00060a2c2dc842389e6113c6ef82e9174e20547ea40bd9ed202f220ec41d11e102f655d8a95017a293220ecab314ce2a5453f8c19155d106e3878806883316e42688cef203d10262058562836306c446543fd8af618ca1fbca5904fe2c221f7cf851f210f8e24690ee80672c4458a850d00650f6648188e904fe23ba1e9c49f1df501de05980c70862073403b8122879b16cc1904175897605d21e2c5b30a2a07cc2a043c38976446c71b428d83b20a321c8cd7b223238da155c2ab169100ce5768acf15f200cc58a438b884a16c41a791c103950e262b78e48870f14346ab4385a21638da1c0c4bf06f713946d48eb286eb069451143679f7a16a42ce8a5c86bf04541af4365932e0b3454943478bfe266a193c32715aa124c5774327892238fa18fcecf12a620f218bc60d0c1e2b9a18ac4bf0c1e390c6a891a8862716942d68a5e862323cc19d88f486172dfc48a81a713610c260e0930a860f0b6417f43058bfe169414a42ff8d6e48c217cc5a505f10a5630984bf24450a360f181ba84a3234424b88f883ef1bf418f4081810a020412841d181da0fc207cc5f3117903be042938a81a3084464c408b801a007e03080a7003e003c61780a70236007c00781e90dbe1e043a784eb01f100a60df865f054626f200fc0a701161b7c3c486eb0f021d3c181811b01a207440d180ef06224e6473181e903e207dc04284eb003e00a4486840d150a13b457f40ef813a16d425888bd2146365c8b780ee83a30c0c04e84b1000605dc0418109051a19140e8803b06822edc6d9847a851b16d42588d9705fd0346001809d0b6a08ac258837705e605741468391164e0a54328830f11523d8c7818eab1fca03447fe4303813a16d4001865f212206fc5cd931a85ff22f485191cf000e101c23e4295964e0274115815d03a24bec7558f0323361c4a146ce6f03a24062045c0a70006022c12ec65f037e3342045c0a702361b7c3c086e101161a7c59d84991925022e28e87410dbe1e0437083b700060ddc179808b0f02097414689cb104e2a3a146c49909260c1457f425d8efe420c3c3866f14ba1fbc3f5882e84770e5c2c640d184ba03420e8c5b509622184151939882af192c18c41358dbe1dfc84186050cae461475140a7814e0032098c2b10749029e03080a6819b1094254834d2496366c283832d22960192053c135014e18140668de30666000c09881570f1e1b7c3c087870b6a152c2cf85ff03a20a541dd92e7086507464e28a2711c9055e32f90931b3504c609a80a7019a1b7c3c385b50a9604c436f87810b3e17fc14692e7047504c609a80a7019a1b7c3c385b50a962652066c135014e264c1f180030dbe1e04302865f2122424c0ab86dd019a051c3138c3e819b34bc6288cf109420982053c6df0efe420c3c08135076e17fc28e874105fe000c1bb80a70606074452f80cd20a6374459740cd9d061b7c3c3866f0b960fe4302877f2106195c0c691d304ba037c3c0915b1a9a378c2ff8305019a127409892e7108a1a520e8c6df0f021d3c18184eb0a16029c00182ff0a3a1d043bf90830f0e19bc8ad86050bfe0c1c82984c314be3a0c8e991c90b96131406f884503a210aa183c13509ba0ddc28e8741076e297c182c6051bc61b7c3c3866f0f02456c74191d30b96033406f83f90df21062181ca5d014f0bfc36f87810e9e280424b80a70a1613ac1818af6814f0bfc36f87811402125c1698135014e468c2478003084a2fbc16f8675096a35c2181c60505690bfe36f87810dc2260417f89931b2225fa17fc89b1331029e36f87810dc2029c24b918d255a167c59a42dd930612748cc4295852a124424b8a38852b348c24e8a2e826b147416e82ff05ea07a4181863f0a3a0b7409a85ff0c0a1b7c84b87810a160a52181c51d05ea07a409a8305060644aa182c51d0f910c0e17a81e91bee1f2a16ec06105ea07a42d581350c0a1b7c2de87890a161bac3e589931ada3154495845718c105d625f8a20826b0c0c17f800d00060c0c17a85fd05ba07c40fb87c9026a05d442c88930fca3adc433413586060bd40f487c90c0a425c2f0850b196a04d450642dd85ea0b7425381e916b61b7c3c0874f0a520ccc6cd85f124d90b7618185fd0dbe1e0c182864105ba143a182c2f503d22d6c55f912a8607003403083030c16000c2d582f503d217f42de86230a161e043a7852906660cec758912b124207c40fb8305271205d445588b50fce174c438430594360b3461f4303800616ac17a81e909f644ac6b781f103ee16ac30286df0b7a1e04285874f10b614a40ba833b17b5039607283208067130401942ff8ae62b3217ac00f0019) (q (ReplayFast.packedGroup 6 0x193432d865d1fd601b40bb4077801640d42bf8ed6801705cc0d18ed7007e01bc8f780b301da083c10b809300ee186c3168e4b23fe002a03bc1731dae00fc10b809300de279c318820d00ed085e3838173034604446db864d1f590836873847a82e708340d1821725ea01bc6db80b501da05ca10bc20d0346196c8868507094e42dc3168217007e42942b08076842f068c32d910d0a0e129c35c420d8346498c7f5408d91c202340d38c78830327cc0d3818118f507fe2d2831a83bb167c2ff8165249a1a4419981e90d8e27420dbc4270005062e3009342831310dc1e94161893245fc9b387a2826f18048be412785d2001a072c61902c1030e09b8139002602c4867409f9c46240a03bc065055e01da049c4ab03fd01de2bf85b905d248ac81b406991b6257a032c0271dae2c9a024c3e10a0d011e5298a9b04fe2baa013c04902363b5c151829f00060ac40138619008e18c432588a30f0a4154034404780060ac4013804902363b5c97d82a3053e18642bd862f0f0a01dc0328047240230540498429117a0f1485040938c323b5c08d8785182a48040019291012622f41f0920108ad011e032811b0c3215ec3c28ed70006027c02384b1117a42847e48831182a158c1f080fd1dc60834474409f823618643c28ed700064a4460a809f08420f8445e8127044e115a04fc6191dae046c3c2809f182901962bd85650006030c9008553083a18642fd811b0f0a4a4404988bd149a01941f08ee280cb12ac4fe84fd02e20cb4032409381ca16dc255824d02e2024c0ee40e589564c0c0b883e88187000c20e86190006030c45e8a4d01ca10345d38abb1e562a52093c51903ce496c88240e58956046c3b184fd1da220c420484da8187046c1e6409fa52216dc30c80030a4a20c42fd8563036e359203bc0490236000c15880270c320a7c2bd87850c5e3b5c14583cf117a01dc1fd8c1480ef01240138003056218bc14588bd0236186414f857b00ed01261518003042e3b5c151829f00060ac40138619013e18c4325865b1146030c13585fb08be415402440c38546009c00182b10c3218c432588a30cb63b5c14f878520aa071c76b92fb076a222c55a8f691ea9027e00182b1004e0a8c14f86190c5e039408a811d075217ec04f80c300063b5c30c8115023a0ea42fd845f2692049c0c4842907c2358c22b8f31240244120c4c619022a04741d48ed70bf6117c60a41279dd63052061c0030562009c14f82a30c5e039430c8115023a0ea42fd809f269211740938115023a0ea42fd845d08be3b5c001818b0a02141c0c48d6307c2496422b80c3044906262fd845d000606220c5c3bf0f2e305412b80f12412089422b412780064b74093409f800610749a4845d023a000c0c482a71ac64b7404f8a4d174e0ba477740e580060ac4317802725f60a8c14f80e480ef1e1497d8076824f062c3cb90be81cb15ec30c87851dae000c07281c7083a0d6c17481270cfe058c0d38266879f031c72640e58af618643c2933f1dae000c1e780e509524324328828b044e30541e2c3e108ad03963c28ed70006062499f864f078a30548aa80e5089d0f3e99f8003174e0ba41e684a921920a2c52682271fa10f3630c878500ed0f16145864f01c9009e00180271dae0ba4170811f08fd085e05c80ad010a0a4410b43b59286236449f891b1262250416d8e5286b73de47bf837d1d25083652b8a53148e292c60c8a4883df09445df40bd85b6129203bc8f114ce2abc38b81291e65009e03b8027017a4b042c38003056207bc1ad829f02361e141ae862b0a36365a0f7c35b00060ac414f92fb02361e141ae862b1b2e22f496e81ef11e107260e480c30d11082690088af049907be52685871576299c54a8aaf1a7a09fc70c40778546009c1da80770179053632d909080ef4b042c3800305624bec10484610246039c0a681ef041a01dc21487e107b60952106c5872582048c06d80030cb635f42808d6308061d6c0c5820d241107be2c392c10246082423080db05160f1403b8593041e0bbc0f743c58516161c960812301b6196c6be850107b6100c3ad842d041b083493d81ee829b071c1df84f907b605321dac003130a23c45338a95156e0ebe16881a505b61712197c32f075d08b646884a111e905ee2ff860115ad036e3da8d3d161d012617484d1038e26dc5d380491f4640940bd9038817b009c1518ed70b0e4154001806985d22e9c81a90231f4237f475740499ef63d5c74a8dfd1f19009e013811b00d2000c15882a3045a081c960828b0e6e16e4174822701b6048c02480bc845b013414f862d0c5e0f3c49240db85d20a2c2dc8ba7149a3e947ea822d1fd902f677183b5206d009e2dc806900060ac415180270b6602f406d83cd1b0d036e02683c4817b24dc230862f228d009e03492fb0b724b0400182b1051602f41ef865b0c5e071c598802705d2083406d43df87be4a2c2d890c687bf000c1ab8461031210a205ec0030b7201a415880bd079b196c0e38f691f1502f602682a300060ac405e928b0b62361c1e2c62d0a5a429205ec00305164b041ab84611d3e19449a68123149a0a9c26889b71e2901a600182b105463b5c1e28069079e044408b8897051602f46c483cd05d2049c1da86b303b60db47868fa904723fc21e6c28b0b7229341748ba71fda3e9411c8f08817b) (ReplayFast.packedGroup 6 0xa458b8df915d60abc53c890325f649ca014ca791aba1dfc8418af700522c0495382df15210ace7a482b2869316c43f6403986f200e2104c8ad0411036e1bb80da82d30b3c0b440f7869203da1b0c59d11850d6e18683aa847b00fc24041698b5208f2072c59d26a900a653c8029154e01560728902805305a458b8055003e2c2401b82a7005105a602a82af1149015648189950cbe20e402a8df9055e04ac0018b0f21d23c8c31a8a7925f615942c081e9179617ac1ad867d16122b74284806b0dba297c189914d159a149c251816880ab2c5c1b88b171aba01543c0907306c10dc60538b0881cb03941b88adc81cb03940d58b01034a265425581a305e60e9c32d8501096a2bdc6698bc30f450dc607281a5079903961dc8b0106e22b7407283ce87730ee425a912305922a421dcc3d307722bac1ee8b171cd62a421eec4ab0c36196c10c850087a72bdc1dc8aeb132a4574378872107a638dc56e43d385e62e5432d83a6879f432c1e6c11b13290f1e37a85e321d50ee654892ab223a4dca1d3c00d162d0dc616d861108a22c0419381ab01ca36aa1adcdf900060abc0958aeb25f62c3c1dc81290c2e0d6c71b8af686b710dc392871f0d821cac236846f096a12fc58090e91cfe3c942b28581159a15249938b08821b0b2c086434581ba18ca072c4bb15ed037689792f500c902fe1ad8003152a02fc55a80dd03d2299c76a861101ca01941a292f50aca429c55c434586e2046c47880bf00062a5476a8ab5157616941e3834481cb0dc41d388f1017e000c54a8ed5156a2aec2d283c708a203941a2cab3064e06ac1e6874681cb0d6c06e81e9017e2aec55a8003152a3b5469f80e5156d037655d83451556037405f8ab50b4a299c3088003152a3b541e38e0f079b0b2453f4345868a293405f837114ce18440018a951daa2ad432c82111cf62ae21a2ca6700062a54167926a81bb0dc424f83a6817f000c54a835b14ce037455b8345149a02fc1e5c2cf030d0d161b8834514ce2aec08d8aad00062a541e3801b0b662aac24f85a7047e29fa1e3c3710c020e9e08d8aac86e323c40018985152a2ac45338d5514fd0dae0d48ddb05050d6e55e83558006003206ec57b068a4c0432582150af618641a293010c9603721a2ca670c22000c0fc8a95017e293416d92be85ff1ea43ee41d18c2a0b6c17f418185be0602005c34d0f1e1094066800b234a452c8b540bf957602fc54a40758ae2133201ec03d00ea4b040e8424185a60902192c57b1d090c7e607874f0ed61d3484185a51bde396c759805125d6173215fd2432211095e1c0863d0881010e2c08042812f15ec04b41cb884a072c38383968487144c2a04241894616bc34741f780ba386a0f9c4b10b6a07ca0f2c4bf09cd0606109818103c901ae08e81eb005607c403541858b3a061207ac21301e907662548d7c821b14340864137a3ce2dec2d48d38821b168c109829704ad04064e480370086337c0808b15162e2b3c5308d6b162204342a1864f0fe22b7c4b08d530d8e2a4c1658136821b010c4e480371ad62c441a88adf159e127c1998b15162e2be44b084391aa61d8439184548203010c4e48037217238e42d9833306aa0d442888b110202043410381ba821b022466f8211162a2c5c5678adf1f3a127c3b286c912c20f2a080c5b306d60c82021c61b008604049744043a5ea0854325810d03b2158410680430a75076610a864b021a076402090cf016204ca0ecc5430a7a0d5402180ad1059043697a861b042a192c322810d07360d541a7839d080610bc056820d101620b423881d90a7904361cd8345042a192c7e0847b0a7a38043fc4039821a00e41e381f6843b33bc0458b4483f704a44da41f38a1602741f6840d063d061e30a82db21a1060631e8641057e388437485db0f56195a0aac65d0b021d42097c63d02aa458a095c2af134503d6285863d0c8239ec2ef8e2081bf09ec10e40978c3218c2046c1811275021e046812e810b17bc04281f91c71021632485b3010e02140f98537048617441f885c30cc10216043801b194a32ac2f985ef0bce17c42d9835b069e1e2c989808504aa04ac9308660810b480420f8057010a0edc35d809707ba090400384830b1e11a41fa80df04b619843ba847f0b220c941b8818701e9021e2f781fb003616cc0fc82531b8e087435d8b3f025500c601883a68037006c49180830799006e04381f9003502ee8269088810f0f3404380ad017602543698bb7069e10c21e6c09d0b6607e4808865909aa1504132834f00061f841488fff1c590a0e2d38282878b387c82743b589224db211cc61104710d6e2a086470bf50866239847b089a0862138c4bf21e245fa076c425073903ae0078270802f005c5938071807a01c405a80ed228603aa196c61923d10c6e30c83fc86174b5c8f142a783f200da12bc2df1c4108e66c882df1b91085e0308dea82e7167403091d281bb0194319409387ee2a8203bd345164101b600182b08017192c9924009a3de3fa47fe800b05460ac403681a323de0c64326870702ee057403780ed0166279c32f82f31f423c1c004873b0d0e1ad47da903101ba083c8198e4b1946353a036c1a31ffa002c15891ef0632192c38382a304aa197c7d08f071fd208e418580a700aa26a40d38b7880173ff403b85650016186438381a30c62))))) (q (q (q (ReplayFast.packedGroup 6 0x186c14f8785007a08c42c340fb8bfe1c6207cc581040d03d624f8d8c81db0b7c9054091a3360002027c65b007a366c25391030c6a019415b852d144900f62f5844500ca18d200ec40d096a4672000c00111fa013c014814f003a03b448280fb007a0abc32e812b054a240447f80f9031100f602788eb003a03d4014814f000223f42d2803d0bfe23bc480850b03ba190c47486e9012223b207dc01d01ea000447e803d03d2493448040ed803a03b4014401d803a23ec24888f881eb00a400088fd0ae624142b388ff025623bc00e85a5009e00f42ff811b064e1a640f7401d8052000447e8155003a159c07d861911fd00760148155003a23bc0a7800111fa013c476890103e60b6447480f5045d055600088fd1202142c0a780290b4a013c48285730c0a07cc10b82b511d1053e014804f11e6055448081cb11f6053c08d803d000223f42d285ff0d1e1c1447a83111b963af405f912f11fd072e47981cb11de00f400088fd068e07be3d1904111d5072e0aa8029009e000447e8df90256046c47b88ff204e23d20aac00111fa00a42d2803d0bfe24142b986df0f064b2c47c414f892a23e2027c041045a00f400088fd0bfe00a42d2804f029e23ec0aa82af1bf2197418a88f683134954474417385f202fa0aac029029e23ec00088fd0b4a234401e804111ea057c37888ef26f223b20a7c029009e053c00e88ee809f000447e85a5008208b401e804f1209007632f800111fa0abc09588ff1e4607a400e414f800223f401485a5008208b447a803d01da24140a78619225e02fc19c80fb0bfe1a8c3678d771b9d053e020822d0052000447e85a5007a17fc47f879f11d503ee2b2910281db000447e85a5007a013e2b992ac8083234400088fd0bfe010405f800311de013c2bb86df0f0600a42d2825121c1013e48288eb0082000c47788d1007a000447e85ff0052169416d861109b223ec253865b03dd01061288041009e241415788eb0052000447e85a511de234401e85ff02fe423447f912f1ed1013e00080a711f90106128800111fa010405389048083000447e804f008215fc2fc88ff0dba0ddc4794041809e2e0c020404f807a000447e92f321d2435447b88fb00520c1447f4041807a000447e85ff0afe00a40ff88fe807b00f447a811b11a20b34476403d807a000447e804111fe159c0144041807a013c482812b0081013e00088fd0ae600a201ec4510c8218fc00088fd007a241402783110dbe35e43c0404f924e00f448285b5000223f40148d73120100f602084510c7e000447e8df90cba04ac15788f711d623fc18b84370a1223b416582cd052e23a4468863b04da07a418880f90549000601e80010006010618e88ee807b00040208029007a241415388e905a60b3c46888ef037e197c4808061037900f62c08001246e23bc16882cf11a2081c4744001800223dc01e89050c1200a42fe91150f06013c4798c2b11f1013e020804f01bb16c41a781ca809f00f44828029054e000c1ec8173120100f602788f30b62010425480ed007a02fc00088f70c1e196c06e85650af623fc1b6847f008216c40149091043e23a4477830711d9037602080ed0cb603ec06e831a81f723dc05f802911fe0db42b785b920b103b62c08e7713920544076404f808200a400088f70b4e013c47a86010312127c05f86990b021e8c87488eb20820c2a027c0410052169c30782f1017e104c027844111fe027e30c857b2205013e26088f880030104014804f0ad23f2c05f88f30826169c000890525ea15942bd88ff01f601ce47682df11d50006020938906963f2c4798a350ad201cc05f80290f7a00dc2bc85370a621b7c15e8787000219bc30e838911fd013e02788f5013e053c479849f114224120a7c901009e24140308041013e00a495681731be608b413d82d50036302c1ec409f920a00a42d483aa809f23d43008029013e013c2ce8900813f23d424988f8809f010497a857b11fe010c05f8029009e103420988f3095240f425a860d2445013e02092f50aca027a020c029074e053c47b8041050609c447f801b11d20de447d804f11ea180419383a704ae0a5405f82cf02aa23ba141c04111f6013c47a8601064e0e9c27b82830c3215ec318865d040e0dea020c8fb074e234402088f3050618642bd86310cba23bc0e3836a850723ec27b804f029e23dc193838111fd010647d814f11ee0e9c13888ff050602fc2c0834f139216e425f839b20ca010472590ce8507095c47d42719e920194196414f91f60e9c02180bf082e013c47a861b0c020c9c138857b0c62192c32e8ef311de0a0c468837b0036053a1bdc8ef0b9e23a21bcc5a70b5223cc00d88e88507105c0ae81a9271a0ffc0e385c71f1109c605f841711fe0de41bd404f874e23ec178827111ee3f2c4798429009e00a4733811b11a20a0c1dc427191f6046c468849d00520e9c17880bf11f6105c1384257882e183c25f8256877337e447743a7920a23ec1d384f7193e23e21d5c2a711d10e9e48288fb00520eac05f8f49074e23fa1d5c579082e061448043a79cca0de625d88f886ef24041bb88f70052159c1db850906f223ec27b883d074623e21bcd38906660cf447c4377805223e41b8c4950876130439c8eb30f461d3c17b8487181d0c2e15788ee80ab06ac185402980522a9c02a8a788053) (ReplayFast.packedGroup 6 0x15ac57940c995860cec56940c59a4e44bc68e40bba47e295203ec5a90352486403e40b993b229ba059c403019100ce1b7811b00661ff442887e91172227c0d88808806704540598447088a1fe417681ad006502ce1a88d9b01662be425d8b028167045408e882d06a2366c059878f03da1fe4920820d072e0b5c2008467216902ce1a8811d105a02cc3fc81ec81670d446cd84d10236467c1b780b9162202cc30683bd23da16e473a80cb244502e61a882b3066102ce1a88d9b05461062051c225044e02cc051407f800a0c7a03ec6f106d101ee300877a80f3167434c4005800a01e403d862300c2001203dc605000901e63c0915b00f211643c08005054e1b84439807b00fe210a03dc07b00fa0b2c162829710b901fe03d807d058d01e63c0915b00fe01f42cb8832800b02e4401800500f206943dd4079800a0b4403d80790176059c24b882081771ab437b87f522ba001600287d8816f069400040498bfe09a2002c83f0172012405b800500fe01e403e82e901760314423885305b63f3c782887304fe3f9c1328288818b001405b80bb05d201ec03f807905b23d3c0b78f04817701ec03f884910c621f442a82cb23be1b9c368848b10f502de002807b016e12d405d884910c6215416591df23ee448205dc0b7096a001403d807900fa02ec3fd8d75253a1b94308827902d2217205dc07b00fa033c42340b7800a02dc03e80bb01a2031403c8ef102da3d6c06c886303561f0a06cc07d01a202ec06c82e910aa0b7c7e940d9800a0344062807900fa02ec778816d1eb6036416c80ea81b3213c42481ab0f810346002807b00fa03444278849108e35d437086f126f61f02068c0d100fe01e403e80d910c621cc0b486cd21061af4883886e81b3001405b80d100f601f416582c30dc21bc437286c704f21ba407280d901cd03ae03d807d05960b0c372827900f205a401440e780f201f4464816910fd039603f807d09c20bec441859710fd036603f807d0b4616642ea864281a3034416d920e81a3215416c8852817702ec062c00501d6089411380c71fad02de03d807900fa21f4544884f1aea1b9413c8169117d001605b807900fe3c3c06280b701ca03645ea807900fa066477480051cc648440a5400580fa01e45ea81091d9a3bc46c180050d4e11ac06840d9816e0362072d261017602dc03d80791db9031605b90dd01ca03140cd8195033e2cac49192af09a1039605b85bb09ae01e403f840b1e21036603c807d1de9034643c82d910d102de06c809d00f601fc03e80b7116222ec2cb80d10ec902de03f80b711221d7c44c40d9917e01ec03f807d110621cc45b80d91ae902de03d807f00f20f2405b8711257a22ca068c6d1189a046c56a40058212186c002847d065e0314087404980fe01f402480e5252203441228fdb01ca196c45e84ab01cd03ae03d807d1e95034632d80e5117a12ac068910f0cb6039a068c0d100f601e405d8eda81cf48f491d84fc81cb01fc03c807d195603946c180bb1b15039665592b3013a065c07292b50452001c063824681cb32ac084807f00fa36647088715080e385a024c65b00fe01e403e8049195645cc6c18e11032e457c2038502809302e4948865b01ca03ac073804919a20f540b58b2a81d7039408d8117252201fc03c807d01d60d741b183d507ca4cd477640eb8cb614cc29c92f500ca4c6431940e582364a442cd80eb01ca02fc3f7880d1026200c167849f030503be1be80be81cb4a4432d84ab00fe01e402480e502d6141c1e88f0e809312ac0b8804881d712ac32d907501ce10941cb40e78cb612ac08b811101ce03940b592990a01039e8dd8d5881cb01ec03c8eda81a301fc03c8f0e819f210c308929c8177417405d40b993f220fa05bc07f00f201f41e48d670b2d02c6837821b24f1029630880e4804303cc1a98351088a046c0528021015a02dc8678133057608b405680b70386008409982b123361f5405387cc814b02940f8843d01e5029605880f30686029463f40b1815a02e407782bb0521029608d80f306a61e3c22280a5019e493c6a491bb0162119c12891431826046c3c782f501ce03cc1a8833313f20c6418483e325fa02a406880f6819f304c08a811b01e60d443c7844505320ccc8da820905ea4a042f4861b03ce2c441088585015216e407b80cf19321232073c11b01e60d0c3c78445071a039c435821705ea0a9408a8c13250208242f4861b05622c4400c8c7f03ce08848a791dd01d6033a10bc1f101e60d44199878f088a4d4c21e82bb001a085a079d38910da304c327864d04ae0a841388081050609b4158896d074a08342c280f2841b1d644f3820c850721b413882570c9a0a8c6ee8bcb083603c41cb427184ae304c329827113f20e6c1b7858484e321b4326825704da194c60993890f1e25b42828585073d09b6151868a84af21b4326844504ae09b4138868b022a4844099825084e309b415880a484db095c60989f9050e114c2c2806f0735095e436864f26d61e3c12a80e10eba0e5a128c2b1045b186c23c421785ce186c44f88c511720cf446541ff911600020fdc191197e14020f9c5811b0d07be226900a83d3236c0d381fa83cb00a47b483ee83bb07e415241cb949e09fc54b409b8136234c48481a9121d026e04d83231339062658f801f164105560d381e4829f)) (q (ReplayFast.packedGroup 6 0x46c10f8131001501465448bf905d6343a027c68f0d321c243a187a31cba44b44e38e41145100d669b8d13147a0ca40aa401f8e4e311a00bc01f002e27e454e4017806a005c578403d8c32196c1a24017802e007c01e832514aa0b3c0ca4017802e007c08d8a6f05b6184401e809f0a2215ec19280432406295403c8ad315862e34167818a807b29bc02782f315e600a402887a70cde01b401e83cb14a901b600f80170036081c07c8ac30aca392405f404f95e200d653780350bfe29545438af5052e060201ac029006a169416d86110bfe383c1648a86806b005c08d848f009e007c16d82f3002e0c9c32d8ac3006a0ba40b690c8809f005c027849f02362b4a027c3b7003e0b6c3088029009e01ec03685650ace2bcc30c910315de01e420a92ce80f7005c08d80c880db16ac28e8a8705924ca46e7404f903a00a42d583b7002e08ac308811b0192013c03f8a870bfe0b2434c869302ca1b648d980b0809f032400f861b05e600a416d851d0aca159c57982150c8a210419582e9204501262b780be806b02742da8e7f084a1c0a00fcaf9001a2be400f8af1150e012457c80610dbe1e04370803516ea34bc6c88bf080932be4030801700922bd457c80610dbe1dfc84187870cde00d45778a55025e05d2024c65f037e06f457a4035854e2be200ec5ff02fd005e0cb89f900da005c0cb898b006a01242ff912f003a29bc54e8a5515de0b6c2d684d8809301ec5f6403580da2bc4024818306fe00d2024c04f002e17ac36e801d00da060c01e804918e6349c0c38bec809f065c00e806d009e18c42b2807d00522a745378af302d6295203ecb7118e634a469381d117d9013e0cb865b00da060c57882dd006900760cb8017003a44bc095807d145e2fc463a804f1a4501f60cb8017003a44bc0958f6900fa16940cb801d0256005c897807d0bfe060c54e82dd01721d1a00ec19713f2065c03e801d0b6a005c0c18035091e0b7432d8e7f029a39dc6cb80ab16c501f60368af0803b01b400e8af080f7151409580c518e6013e9bf92850ddd007600e819713f201260c18f6d006b17fc0148a9d14de05fc579401d832e005c89786711586065c00b912f03060124376801d13162bbc9bf8a6e803b04ac54e4017814e2be400b8003017e01b44c58af1153a2b4c1bf8a6f0002069419c86f322b9005e00e8565002e000c05f806d131629545788a9d14de00042d685ff019e06943ab861922060b7200ec017000601b40c1828b000200f40278e1d131629540148af1153a0c4c537807d034a00d486d801d15dd013e027806d0b0e18640018017007a0a2c03280ab00f6071c4c580d11ec101ee032814f271101e694b8aee809f005c001828b1ff200f605d8af6802f000400b806d007a0b9c05f80db0c3218dc30c800300ca02ac14f835e807b3b5c00b8003057a00f40e383bf029a196c25392f502a605e201ec88b02d2196c01e80650c562f5a01ec0bf25e604e42c98122802f208c03680170c96193c2da8a250b0e019499b4017807a07c463f801705460a84027933100f21934314811280f3000c05f806d03061a2c31a865125f6186424784a7038e466c4b2894b066e259a027c1f1055900f601e82a5053231fc02e82a50bda17cc76b804f01c602fa01ec11500ca18b4317803d250101b603d81f90b66384c03c893706de25b41de810f00060474643810508be0e941d981bb00da049c31681e280f300a403d81f9014e060c0448085084e27242b28581036a33d45888d310c0201e42ce83870ed6084406f85cc810b01ec0fc8e1301120d241528085064a01b2042c07b011202142d980d903b20c9c00180bf03062a745378aef1ed20b6c05740d98006162c5a1408980f6066406c80bf000603d40c4808915a503d62b2856f1d0a2bca044c60103061a643d1807b032e0c940448cc3179a014463340898c02104c19a80f50d8609ec0449010832f029c57c40d9814e03640218af881b3062406c8ad2831316742d38cc481b301ec0cc80a703061804347872301b216045188c311a1103662d990bd06660f5c22a407b814e2be40cb81830b020bc4021807b1e920e2c5b9832701b2180456940d995c21a643d180d922fe347a06cc29515dd01ee0cb804305e2060c06c807b145e06246798c311a0d03661788581055e19744448e5721d203642f384b30ca214e44de90e516a20e6203dc19705e2010c0c1807b055627a454c8c3118dd01ee05d819705e206640c1807b16b2282465885a90492066a03dc0bb032e060c4c585a705e22b4c03d86ed03370bc456986010fa2463c48e41998f7e32c42518a14832f060c0cac003005229bc54e80bb2399029e0ca80a7030600a452a85a9114106560ca80a705ba0dfc0058354832b3db40ca8183114106560538b8c831308cc5ba40a7854e029c578418393160b34543417580c20b2c426414f80ca18bc0a740ab8be202ac093416f8f46410207bc60d0d1e383c07d8e2324461c2c3b5818d0526173413180f682db3b5c170416b8ace07420b4c6310c72186c03241679382062421f9282829736d4160411782ea28aa088c4bb0e71043e1a5824282134cc49608540800b001426540f7800a4b92079c0050df503ae002915281cf3a0410540e58b6602140f040d98cba2f2c44440d181a2069c0d28c7081a324d40d48962819f) (ReplayFast.packedGroup 6 0x4ec76440bd95422f841078b050aca0b6c7db404182620d440a480a913f200a405e8aa102362c1402083af131d02f64fc85ff0ace1694551800b0236010456480bd132105260988351028729d409ac0290ace29ca098c56500ea4bd403290e880930124014412fa2724064755900d017f0e0c05f412d882e02fa095c575017d049e24e815480670bc401941238922323a08bc4930785044e25681f682230e8c26082fe81eb06dc08040d98552036407a800b0005043e1ca81cd017d041e09180be820b3d9478e8f590a8e2b9a006c39b001900160028b0a806700140194077800a01da080c005162103e6002836481eb001422540eb800a09ba072c005031d038e00291ec81bf00140be40db800a041a06cc0050369032e00280ca81af001484240d1800a3b92067c00517750336002885e8193001446740c5800a33b2060c00517d502ee0028c4a817300144cb40b3800a28ea058c00517bd02be0028b028157001441d40a7800a2da2052c00516fd02660028bf8812b001443a408b800a277a044c005152502160028ace80ff00145b7407d800a2bb203dc00514c101e60028aa880db001453d4063800a28a2030c005138d01760028ade806f15f4080402f800a2c52012cf5120721214817400f904a0754613400da0aa02fa002c00f001a0a9c08d8c9506aa002c00284dd023619c403082a70049003e006808b1516046c045898f000a0d540058ac7093618143e4932e801b022c0068ad70c0a44543c08bc3002d00360178d5d0f0e19bc006800f06aa00dc2d884b11e920d3c546806100520a745474037800a2a0402e8028805f003400782a7005e0b2c01b8a4f0052001402ec415193e005a01bcd5d0f0e19bc15383550b6212c47a4834f14b60184014829d14b900be30282a7000a1374193806106ce1892007c2a7000a13741938c9512fa003c450400d811605740068c95059a0a9c545400d800a1374193808b001a2a2c15388a11492003e2d48028801b00a400284dd064e00340a488a0801b001400684dd064e22842d3800f1e920d52006c00509ba0c9c045800d160a00bc30288c6801b0014303856d001a3732007c08b158e0a9c5c6400d82920a9c1b34005801a0d540458029000a2bec153860514ae16a401b800f131a19c41698894801f00a4002808b15f60a9c52b85a90236003a01bca570b52002c007c32719522282002c3550116001415380511056263c01b8ae521021e043908e5115ae002c03582a3001d00de04582a70c0a01444c7835500422b5c0a484a1265e2a2a002c00500c20d54014808b006e296420886df0f021e0c390805d131e046c56b8e37002d017604585fd05a609040af8ac700162b5a01bc03706aa018c617805c80c7197c2248cd11e9216e40a8866080bb18141aa8569171a035a002c65f06aa00a4002800b02362e34007805d03ea2b040f582a3026a20d202ec08b14b2263c78f8bc6800b0184014805d14a62b445368ae9102e181436f877f210648940c28ea3227606341fc828104fa189c002405d8dbe1dfc84191d7002d015e8f7870704a9014e9168b7c80631d0434c402f854e296a003c0530c8e017412a870700a6191c02e824f2402095404c939904560bcc234802f083e015c12d8007006246ac739812d01d5001e179830109fe001c1728247247a46c433d83f301d5017632380531d0e01741908063002a44a202ec285013a1c1c02e91e1002e13c4932866080c719243238321256605da029c0530ca61924322815106321c1c0314053854600ba028c00300a212ac83d85b3185e4e4473680e480a3197c255823d00a2302c4fc82d50606014c2b28c2f001e49c4206802914f6029458a405380a2302c22181a1000627e43d0809500a602a493887db04e61572029c051181606fc8e581fe80a3000c029805080bb48f41004053812a06fc25588a508860d6c26782b880a30a141438095037e12ac634824b02ee49c40598442809f1e6c7194035982a0e5c05f401fa25e2b9a005c78f069a002c17886dd002e10d44fc811b25f6007c73f81c7009e15fc86a82a305d2056403685ff00a2014c5448267006a27e40e387b91eee3fac46e40538f1e002c17889f90236007c73f806d25f6005c02e805280db0ba40e38b4511be2e847bb405d92521f4c46a81291c69014e00b84bb001627e400f8e7f002e12442ff878f069a046c027857f21aa0a8c02886a30dd61b74346864b095a10d484f83a107ce10347b484e880a3071c2d283bb011a148a027c00b13f2007c73f878f25f6046c178801702b2013c25d82e9038e014433f8163034e3e1a028c1c723fe3ddc20688df011a0444043404f85d2071c5448267006a3da47bb4035802e257408b8de5028e00247a0401f8016046c4fc84ad0f1e134492e865b084a07f2005c00b006a022c08d8017069a12b43c7860505da030410e91150f021dfc17b9083009e16d402890fd081a0f9c1d0906b003e2f92028ca8922422fd2027c605222a1dfc39587830f02064c00680c10bfa005c27781670d32007c0299109040900d6005811b002e0d34256878f233e00040198cef00a2050c02e859b0b6a032c02785ff0069017621d805d07420f9c20684e521361d0c6048c01138e09845d2405d857e37d40d389c68017002c32585b50199002e256834d23e6366c2fc85f100ba))) (q (q (ReplayFast.packedGroup 6 0x193c6cd86731e8a001c4fc800922aa005428280198546095200ac0050c9a00344fc86390ee2071c97d80908027001417884288013366c3398f4500120034268822b25f600d4070800513f2071c7b4805a802300144fc91ff023e4032004c2a30ce63d1400480e10069002600284630c9e19cc7a28007037627e46c782650f5e00d2003c00513f21f7c327800706a600fc02580451b1e094c13287e10069001e3ef84a7002a00440098113007e01342148034800b001c00680050012384c019896d190e01940ee40098012035c14582b100464d3a002c019005e001200cc037000e002c006802300321e542c68027200100de00482e8805f046c003402b801a0192002c02b0172022400480eb01be00142ff80d90c861bb4063402b801201e2011c009019d0066170811d00e1003e23580388013001c001800b0066037c00480050bfe000408d80d9001e2a2405990ff0131003e06c8007001a018c09380bb21fe0302004c007094e000c32f800f005e002411e81eb001600cc06f800d03f600040118075243e04c2004c65f000e003493380030066001417380c9012a0064066800906c1008e0dc81c1000e000c01980050a16129c08d800b002a008c0f880a100d60d6c1268211044216543ed81250ec208ec2b2870516bd003e00184a70066002c15d81eb005649b400583b3258d002628585ff0e9e050407f83ea800f01b40148089000e00dc065803b0012001407d87a301d90026044805105be0024003805d02020004001800f24ce00dc065803b015603b470787a50c021b6c53180c480a30024003805d0202000c0078037019602ac03080b11862030201bc0510012000c02e810100ee0014007c00f006d01de01780890076001c03e807a80bb1834044803b000e02ac03d805d00da0b2c300810280a300bc03b8051011200ec0048003015601fc165821300fa00147a485b91ce202fa03fc007014a029c0b0807e80fb0b2c207407780a20574044800700120bcc040808300ee01f40eb80a30d024b0c7d88f191f8a1cec7fd40778112001c07e827700ee034411c806c80ef3f74818821300ed020e0288009000e022401480810076000c112807d0b722e7489e85650afa0014117807701a2036a03ec00700fa3f8410980d08103001c2068f95044a477403ec03b000e3f84109807701b50146004865f095606fc017872f00760204028807c8103022400380a7047202c2028c60f1b7a36ba01dc009064e038c001825d01b1001e03680bd001202ac00380af00a2005c05c8eb70111006e08b8016800f001c0428029082a01b404482df00da18441da8016800f02f400b801b0742001c2da8009000600ec0e98425194a3754278870721b100ee00380ab011202e402e8147059a02bc25d871a803700a400380d9001202ac00d802f01120b343488dc50d8e00146a980f4803702e4003c5b50012000c0148051000e22f404e84b10036020401d801706822edc1d0802f0ebe02ba040c08301a60202045c3851c81018e030806326c6022a010d1710242353a00dc0070eaa0c3c18682a30041002602e8009017201e40558c250de2033c16880b705f50026044807900da006c00480e3810a127c02e4009852e0b2417480cf015600041588e310d321d1c36c81a30012184471387f680370ba406780ab01c6006c06b828b0789006e16480ab003628cc3088e0e81c70ba4067832701c616d400d8885056200ec111858d0f2a4002071c0d705924732063d35b000102ae014859d005d02a60e381e48043055c12a400d804200340014021818e0aa2006c0c7015615a4609800d020200149c483330042002c07180a902360364072825e8157111411880c70042002c07181010066046c06c80cb0c1a00142ff80170156488a063c61b17ad00b642b828d005902fe0808387005d02f6300805c815712ec05740758a020a6c26d400d801a1614054807503a616e473c4075820200bc036807b021a0222006c0df000a02a40068051005202ac06c822b0bfe040417980f901ed0036054858501be040400285090bfe197c014808500f601d4607932706660174253823d001901d63a6874f0e0a420c3b582411d66172c08580b88083159402080750c32440c05e8075022215940208619017e031c2028e9b0aba17bc7a640bf817e0104173811900ea04442b280410c32156c2af827522f200ac0ef833f258d044602080750c3215942fa855b1ebe157a05fc0bf00ea010400585650c32440c7ca82e723ba09ac74d40bf817e100c2b280750082186488190b0817f159403a80410c3244e4881813b002e044405f8259095a0f6c6d081c682230eb427840bf817e000c2b28075008218648818110817f04ec89c8017075a04bc0a480bf1efa12147a141499d1a1214748413b8aca01d402086192206164c8b3412f9d2a02fc7c0411191be04ac046407580ea0d440018565056204ba03ac0050bfe103419980290256002c03a808500f6370408d80b880eb0014014812b004201f400b802f001604440424041808201d41a880a8826b12fc16d83c6817b0d443624041805202f4020856714e9010605e804106a204d45fd4041808204ea05ec041017a04ee21483571a7902f60208351017a002c2b389f905ae3e541778be115460b6c81b40bd93f2002c16b8f9505de02f2098cf8b1e7e) (ReplayFast.packedGroup 6 0x420c39586a108da11bc09e813f097e131c264805901aa06bc35880f305c6195a006c00701060c9c24f80dd0101002e0148b89001a002c935804314d9002e0038029001a09fc2d48b8900ee002c007820314d5003e0038327013e16e47fd400b800e09fc2d4804305b6013c2ec881b091e0c9c04b80dd03f6002a006c0070086003c00b400b800e01740948f270176029424f8202800f002c26e8031001a002c26e84d10016011400b805b00160174006801525f600648ff80071bc90066006801525f6002c05f80271e7606ac08d80c8802b01740399032800f001c00c8393071e49fc04d400b80560034028800d002a0214019800b005a00940118a891a162f8c65d82c90bfe16ac3088e0f092a005a012c00d004a2b8a016c00d0032027402e803507264bec0008de5023602dc5f09036802b0174006802d002a016c97d800b001a1ecc7704035800e006404d85eb08c6010481a401580ba003400a8041206a0e34028401580ba00d400c800d1b364bec2f5809b002a0e4c6f28000802b3b9c00a403589ea0234770402d805a012c012c4a70032046c01280bd01d200d2025c02d00ba023400684d11dc100b6011800d09a2003497d805d1dc1008e984801980b6014c00c839b021e04743b34019801a025c029805b001600b4322804d06a60d0c00c804b022a117c01185fa805b1ecc725913c804714641d490e3015a10bc89e4019805a045402d83530c8a013422f800b00a6046c1a18025001a4bec019809700d6005c03b8023003201a4047402d80ae016c1a183530236002c322804d0c96018c08a845f0059015e02d80530c960e6c0318056811f04147ae407f97120f0201ec1ab17e900968fa8024802300f4008406780ce004202fc09500210136048801080970a7c0084025802e016c1a1800b004a453c025839c804b016c00583430066012c7a3804101e2017c857805d00560092025c38d0236003403f804b0171004e009807900b6004c03c888f009a01ec1ae8098809b004c03c888f164e0044026801300f201ec055808b011d02ae0098079111e026601a801300f2199c0458219002601e402840199fe24e5c7fb40138022004c045809b012e192c03f80c702e20062009c0130116026c04b8031823601fa009c0130116026c04b83270062011c308802b0116068c6d68dab010a12d410c40318116026c04b80ab064e068c018803994a229ac01c817b0ead00c6045809b012e0c9c0d18b890116026c05580310e8218041d887468063180404c82fd00621bc2055c0110c960a8c05740138116026c04b832703462b5430080d101a602ac009808b0136025c09b87568027004c8e640d3859e295a068c08b0136025c03a40ab97ee2c742d48b8080d3021403480ab06e9033652d8071013309fc014408d801a0642032c08314d62a0c066905a80a70264008403d811a0192009c01300a5001601e8004813f027c00240cf864a0012066c0132181032e009922c8193004c0f4404380860012049c0130125031e00981c8818b05340024069802601a2061c013168d03060098266817f004c0ed40bd802607f205dc0130389017e009805e8173467400240b780261e5a05ac013174102ce00986b28163004c7f540afa6020012055c01311b502a68818004814f4bd400240a5802606ca051d12f0009028610a8004813b1a34002409b8c62001204cc62f0009025e32d8004812b18b400240918c560012046c61b0009022e30c80048113004c550408780262012042c0131535020e0098a988103004c54b407f8026071a03ec013154901ee2bd800480f315fc002407780260a2a03ac013153d01c60098aa280df004c525406d802629f2035c1df01cd018e151801080c3001402192f515f5007e00292f5003d017600982e880b70034028c06500210136008800d00160192025c01316c5011e0098a64808b12ec00b403f800a16cc32d801100ca07e40f9403b825a073a01cca510b5a2b5a01bc1ab005f0e4400b400380060ba2008c0110057004c91540118026004200ad023205203bc757401393f20012008c2e91ff9003e5298a510116291a004c1ab14e1001e002864d13f2003425684a7095e005c00786310bd6180c30c84d1038e001c004840d00263e545f0828f002200542608f8e802b2a6c57380151a1a2fa416d814a802b3e447b3856706b1004624788df011a021c04d80110bfe159c11a8a9a8013003c004839d020d0026002864d001e18c42f58639095e001c25389f9001a186414580651c7600248674011891e237c043809b0bfe14242d684c1002200541679222802b130421d801503d2195200ac43b13d62ec43bc8a8880230514911400f801a005406180151b6e11740028011002a0e4c25684af01c211844fc84a705e219343468017001a1144003828b00de02d426980231fe23fbc7fa8ef91e52003c7fb4023800a2d6c4fc8047012617fc011870d13c60dc44f74023800a27e40114027896e3e1a011c0291ed2072c916841502450056002846113f212bc25381c700220bc4256800d08ba001c145803505ae04e400083731fd600a44668093039648b42ff8c28802300ac00280150c9e193431a85e90212003425384d1095a004c04b89f9095e071c048819d0022099c7fe4015800a1934015888c800f1184003400982b602a2003c00508c6)) (q (ReplayFast.packedGroup 4 0x2a240608009005200340038ad5064e29c45718daf0e4205ba006c00715aa180416483270142192c5388061052e00742d28afd047e247c010400b800e0c9c01481ab006e002c0218007001a0b2495586f101f62b5a006c0071505002e003800b173204d461c400b800e015456840098052002c00780770012029c051800d1ff2050c00a812925f63ca200ac0a7003e159c572400d801e0024051800b012603342b389068013001c03b800b0012020c00680cb002a005c0b08084802f001c0618083064e018c7d78017086a357c11b806e802f08c44834015800e0024041800b00ee003406585c900350036044800701060c9c0438075008e18447fc856700e2022c0178e2b016220c400b8067097636f2004c007064e002c00a860100321694006827f059e470c8c78008801b002c00a80190b4a180452382db00190066300809314b2001c19385a9059e463c01e91c2802b001c193800b15aa06ac01c400f800e004400580a9005605ec208832700ca003440d808900da0b2c0b9400d800e0c9c037807f14ad002e003802900ee002c0288003014e0c9c015800d1712003c01d8a56801f09fc70f881a801b001c041804700da01bc03a8e3d00f9002e005806f0052002c02380070b52010c042860f010610dc094800d040636bc169871f0e52) (q (ReplayFast.packedGroup 3 0x403c85b900ba0022000c0051dae000c0158001000e004c6f282e100a2017c0058551243e07bc099400b800600260159036800f00ac00180050b0e40dc002807b0b71001600080070052002402e8005002202a4193800d019e00ac81a812b15f602240058a8a801b00a400280110152003402e802b206900360038327009200ac546807115fa002e164803a800b002c00480a90bce0314053803f000a0174014800d206a4bec0a193510029003600380a5016602d434e80ba8017001c005808300ea0c9c02e8029008e00ac03686111b460a5c0428043011240d403185671f4201c4290851f004210d42f2400b8016) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30633 : (runProg 6 (evenMask 217) (s30633,get4 s30633 0) p30633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h55 h63 h64 h74 h76 h84 h90 h91 h93 h94 h99 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30633 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4138 u20 20) u84 84),(R Z7739 u28 28),(R u1 Z5 1)⟩,⟨Z917,(R Z4999 u120 120),Z917,Z917⟩,⟨(R u71 Z2007 71),(R Z5497 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6436 u44 44) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4458 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1198,(R (R (R Z5104 u20 20) u84 84) u93 93),Z1198,Z1198⟩,⟨Z2302,Z5654,Z2302,Z2302⟩,⟨Z3372,Z6719,Z3372,Z3372⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1638,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1638,Z1638⟩,⟨(R Z2503 u108 108),(R Z5784 u117 117),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3642,(R Z6996 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1825,(R Z5299 u117 117),Z1825,Z1825⟩,⟨Z2706,Z6052,Z2706,Z2706⟩,⟨Z3859,(R Z7471 u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4159 u20 20) u84 84) u109 109),(R (R Z7768 u28 28) u55 55),(R u65 Z28 65)⟩,⟨Z1050,(R Z5021 u109 109),Z1050,Z1050⟩,⟨Z2058,(R Z5521 u93 93),Z2058,Z2058⟩,⟨Z3071,Z6500,Z3071,Z3071⟩⟩,⟨⟨Z295,Z4564,Z295,Z295⟩,⟨(R u90 (R u74 Z1322 74) 90),(R (R Z5121 u20 20) u84 84),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u62 Z2367 62),Z5691,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3439,(R (R Z6835 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨Z493,(R (R Z4813 u76 76) u93 93),Z493,Z493⟩,⟨(R u1 Z1666 1),(R Z5220 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,(R (R Z5819 u109 109) u117 117),Z2576,Z2576⟩,⟨Z3708,(R (R Z7198 u44 44) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z751 71),Z4926,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,(R (R Z5425 u91 91) u93 93),Z1871,Z1871⟩,⟨(R u62 Z2780 62),Z6212,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3881,(R (R Z7535 u44 44) u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4184 u20 20) u84 84),(R Z7801 u99 99),(R u65 Z64 65)⟩,⟨Z1105,(R (R Z5051 u117 117) u120 120),Z1105,Z1105⟩,⟨(R u57 Z2102 57),(R (R Z5548 u93 93) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 Z3193 62),Z6592,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4682 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1470 u61 61),(R (R Z5139 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 Z2413 63),(R Z5725 u109 109),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3501,(R (R Z6874 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4840 u76 76),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1739,Z5240,Z1739,Z1739⟩,⟨(R Z2611 u122 122),(R (R Z5857 u117 117) u120 120),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3758,Z7298,Z3758,Z3758⟩⟩,⟨⟨Z804,(R Z4960 u91 91),Z804,Z804⟩,⟨Z1929,(R Z5445 u91 91),Z1929,Z1929⟩,⟨(R (R Z2876 u120 120) u127 127),Z6276,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R Z3983 u76 76),(R (R Z7627 u44 44) u108 108),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R Z4369 u93 93),(R (R (R Z7845 u44 44) u55 55) u108 108),Z141⟩,⟨(R u7 Z1143 7),(R (R Z5071 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u74 Z2180 74),(R (R (R Z5581 u93 93) u117 117) u120 120),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3317,(R (R Z6660 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z361 71),(R Z4746 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u63 Z1568 63),(R (R (R Z5157 u20 20) u84 84) u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2458,(R Z5750 u120 120),Z2458,Z2458⟩,⟨Z3591,Z6950,Z3591,Z3591⟩⟩,⟨⟨Z656,(R Z4874 u76 76),Z656,Z656⟩,⟨Z1761,Z5266,Z1761,Z1761⟩,⟨(R Z2664 u99 99),Z5976,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3805,(R (R Z7440 u44 44) u108 108),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z853 65),Z4979,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1966,(R (R Z5473 u91 91) u109 109),Z1966,Z1966⟩,⟨(R u57 Z2945 57),(R Z6348 u55 55),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4069,(R (R (R Z7684 u44 44) u55 55) u108 108),Z4069,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4144 u20 20) u84 84),(R Z7746 u28 28),(R u1 Z16 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5004 u109 109),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2019 71),(R (R Z5506 u91 91) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),(R Z6456 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z247,Z4472,Z247,Z247⟩,⟨(R Z1229 u84 84),(R (R (R Z5108 u20 20) u84 84) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2318 u61 61),Z5661,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3380,Z6752,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z424 65),(R Z4771 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1642,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1642,Z1642⟩,⟨(R u57 Z2509 57),(R Z5794 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,(R Z7008 u55 55),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4911 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1834,(R Z5304 u120 120),Z1834,Z1834⟩,⟨(R Z2716 u84 84),(R Z6076 u99 99),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3863,(R (R Z7484 u44 44) u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4166 u20 20) u84 84),(R (R (R Z7778 u44 44) u99 99) u108 108),(R u65 Z32 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5027,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2077 u120 120),(R Z5525 u93 93),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3102,Z6516,Z3102,Z3102⟩⟩,⟨⟨(R u7 Z314 7),Z4595,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1363 u28 28),(R (R Z5125 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2388 126),(R Z5699 u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3452,(R Z6843 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z503,(R (R Z4820 u76 76) u93 93),Z503,Z503⟩,⟨(R u65 Z1694 65),(R Z5225 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2586,(R (R Z5825 u109 109) u120 120),Z2586,Z2586⟩,⟨Z3715,(R (R Z7244 u44 44) u108 108),Z3715,Z3715⟩⟩,⟨⟨Z774,Z4931,Z774,Z774⟩,⟨Z1893,(R Z5432 u91 91),Z1893,Z1893⟩,⟨(R u62 Z2787 62),Z6224,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3885,(R (R (R Z7548 u44 44) u99 99) u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,(R (R Z7812 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z1115,(R (R (R Z5059 u20 20) u84 84) u93 93),Z1115,Z1115⟩,⟨(R u121 Z2119 121),(R (R Z5556 u93 93) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3198 126),Z6612,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4711 u117 117) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u62 Z1504 62),(R (R Z5143 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u63 Z2420 63),(R Z5730 u109 109),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3521,(R (R (R Z6880 u44 44) u55 55) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z615,(R Z4847 u76 76),Z615,Z615⟩,⟨Z1744,(R Z5244 u120 120),Z1744,Z1744⟩,⟨Z2629,(R Z5866 u120 120),Z2629,Z2629⟩,⟨Z3763,Z7332,Z3763,Z3763⟩⟩,⟨⟨(R Z809 u76 76),(R Z4966 u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1948,(R Z5452 u91 91),Z1948,Z1948⟩,⟨Z2897,(R Z6292 u55 55),Z2897,Z2897⟩,⟨(R Z4022 u76 76),(R (R Z7639 u44 44) u108 108),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4387 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1163 71),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2206,Z5601,Z2206,Z2206⟩,⟨Z3326,Z6680,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z5161 u20 20) u84 84) u117 117),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨(R Z2478 u64 64),(R Z5757 u117 117),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3596,Z6973,Z3596,Z3596⟩⟩,⟨⟨(R Z678 u10 10),(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1768,Z5275,Z1768,Z1768⟩,⟨Z2668,(R Z5992 u28 28),Z2668,Z2668⟩,⟨Z3826,(R Z7444 u28 28),Z3826,Z3826⟩⟩,⟨⟨Z864,(R Z4983 u109 109),Z864,Z864⟩,⟨Z1972,(R (R Z5478 u91 91) u120 120),Z1972,Z1972⟩,⟨(R u121 Z2955 121),Z6368,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4116,(R (R Z7701 u44 44) u108 108),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4150 u20 20) u84 84),(R Z7754 u28 28),(R u65 Z20 65)⟩,⟨Z1023,Z5010,Z1023,Z1023⟩,⟨Z2041,(R Z5512 u93 93),Z2041,Z2041⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6472,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z270,(R Z4523 u109 109),Z270,Z270⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2351 62),Z5670,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3386,Z6787,Z3386,Z3386⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4778 u76 76),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1652,(R (R Z5185 u20 20) u84 84),Z1652,Z1652⟩,⟨(R u121 Z2535 121),(R Z5804 u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3671,(R Z7026 u55 55),Z3671,Z3671⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4916 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1860,(R Z5310 u120 120),Z1860,Z1860⟩,⟨Z2738,Z6092,Z2738,Z2738⟩,⟨Z3873,(R Z7488 u55 55),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4174 u20 20) u84 84) u117 117),(R (R Z7787 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z1079,(R Z5034 u109 109),Z1079,Z1079⟩,⟨(R Z2081 u120 120),(R Z5530 u93 93),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6533 u28 28),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4623 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5130 u20 20) u84 84) u109 109),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u126 Z2394 126),(R Z5709 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3469,(R Z6856 u99 99),Z3469,Z3469⟩⟩,⟨⟨Z519,(R Z4826 u76 76),Z519,Z519⟩,⟨(R Z1706 u99 99),(R Z5229 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2596,(R (R Z5833 u109 109) u117 117),Z2596,Z2596⟩,⟨Z3733,(R (R Z7261 u44 44) u108 108),Z3733,Z3733⟩⟩,⟨⟨Z783,Z4935,Z783,Z783⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5436 u91 91),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2815 126),Z6244,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3939,(R (R (R Z7563 u44 44) u55 55) u108 108),Z3939,Z3939⟩⟩⟩,⟨⟨⟨Z88,Z4248,(R (R (R Z7823 u44 44) u99 99) u108 108),Z88⟩,⟨(R Z1126 u94 94),(R (R Z5063 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2136,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2136,Z2136⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6632 u99 99),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 Z1516 62),(R (R Z5148 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5739 u117 117),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3545,Z6915,Z3545,Z3545⟩⟩,⟨⟨Z623,(R Z4857 u76 76),Z623,Z623⟩,⟨Z1752,(R Z5254 u117 117),Z1752,Z1752⟩,⟨Z2640,Z5918,Z2640,Z2640⟩,⟨Z3778,Z7368,Z3778,Z3778⟩⟩,⟨⟨(R u1 Z817 1),(R Z4970 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1953,(R Z5458 u91 91),Z1953,Z1953⟩,⟨(R Z2904 u64 64),(R Z6312 u28 28),(R Z2904 u64 64),(R Z2904 u64 64)⟩,⟨(R (R Z4038 u76 76) u120 120),(R (R Z7656 u44 44) u108 108),(R (R Z4038 u76 76) u120 120),(R (R Z4038 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4408 u93 93) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1171 71),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2228,(R Z5625 u109 109),Z2228,Z2228⟩,⟨Z3337,(R (R (R Z6697 u44 44) u55 55) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z5166 u20 20) u84 84) u109 109),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨Z2484,(R (R Z5764 u109 109) u117 117),Z2484,Z2484⟩,⟨Z3615,Z6979,Z3615,Z3615⟩⟩,⟨⟨(R u74 Z689 74),(R (R Z4886 u76 76) u120 120),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1787,(R Z5286 u109 109),Z1787,Z1787⟩,⟨Z2674,Z6012,Z2674,Z2674⟩,⟨Z3830,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3830,Z3830⟩⟩,⟨⟨(R u90 Z895 90),(R Z4987 u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1976,(R (R (R Z5485 u91 91) u109 109) u120 120),Z1976,Z1976⟩,⟨(R u121 Z2959 121),(R Z6400 u55 55),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4124 u20 20) u84 84),(R (R (R Z7714 u44 44) u99 99) u108 108),(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4154 u20 20) u84 84),(R (R (R Z7764 u28 28) u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z1044,Z5015,Z1044,Z1044⟩,⟨Z2052,(R Z5516 u93 93),Z2052,Z2052⟩,⟨(R u121 Z3046 121),Z6488,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z290,(R Z4539 u117 117),Z290,Z290⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5117 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 Z2360 62),(R Z5680 u109 109),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3425,(R (R Z6802 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z4800 u76 76) u91 91),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R Z1656 u94 94),(R (R Z5208 u91 91) u93 93),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2548 121),(R Z5812 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,(R (R (R Z7033 u44 44) u55 55) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z745 71),(R Z4922 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1867 u99 99),(R (R Z5421 u91 91) u93 93),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z2744 u61 61),Z6188,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3877,Z7513,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4180 u20 20) u84 84) u120 120),Z7794,(R u1 Z42 1)⟩,⟨Z1088,(R Z5039 u120 120),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R Z5542 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6576 u99 99),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4644 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1458,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1458,Z1458⟩,⟨Z2403,Z5715,Z2403,Z2403⟩,⟨Z3491,(R Z6864 u99 99),Z3491,Z3491⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4833 u76 76),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1726,Z5236,Z1726,Z1726⟩,⟨Z2605,(R (R Z5847 u117 117) u120 120),Z2605,Z2605⟩,⟨Z3739,(R (R Z7283 u44 44) u108 108),Z3739,Z3739⟩⟩,⟨⟨Z794,(R Z4955 u91 91),Z794,Z794⟩,⟨Z1925,(R (R Z5440 u91 91) u120 120),Z1925,Z1925⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6260,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R Z7608 u44 44) u108 108),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4328 u91 91),(R (R Z7832 u55 55) u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5067 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2160 u10 10) u44 44),(R Z5570 u93 93),(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6644 u99 99),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4739 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u63 Z1557 63),(R (R Z5152 u20 20) u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2452 u127 127),(R Z5744 u120 120),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3574,Z6926,Z3574,Z3574⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4865 u76 76) u120 120),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1757,(R Z5260 u109 109),Z1757,Z1757⟩,⟨Z2648,Z5956,Z2648,Z2648⟩,⟨Z3787,Z7412,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z845 65),(R Z4974 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1961,(R Z5467 u91 91),Z1961,Z1961⟩,⟨(R u57 Z2937 57),Z6332,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R (R Z4051 u20 20) u84 84),(R (R (R Z7669 u44 44) u99 99) u108 108),(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4435,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1177,(R (R (R (R Z5099 u20 20) u84 84) u91 91) u120 120),Z1177,Z1177⟩,⟨(R (R Z2239 u99 99) u108 108),Z5633,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3352,(R Z6712 u55 55),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5170 u20 20) u84 84) u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2495,(R Z5770 u117 117),Z2495,Z2495⟩,⟨Z3619,(R (R Z6988 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z705,(R (R (R Z4898 u76 76) u117 117) u120 120),Z705,Z705⟩,⟨Z1819,Z5292,Z1819,Z1819⟩,⟨Z2683,(R Z6028 u55 55),Z2683,Z2683⟩,⟨Z3837,(R (R Z7464 u44 44) u108 108),Z3837,Z3837⟩⟩,⟨⟨(R u90 Z908 90),Z4992,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1986 7),(R Z5492 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),Z6420,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z4134 u20 20) u84 84) u93 93),(R (R Z7728 u44 44) u108 108),(R (R (R Z4134 u20 20) u84 84) u93 93),(R (R (R Z4134 u20 20) u84 84) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4139 u20 20) u84 84),(R Z7742 u28 28),(R u1 Z6 1)⟩,⟨(R Z938 u20 20),Z5000,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2012 71),(R Z5501 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,Z6440,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4459 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z5105 u20 20) u84 84) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2306,(R Z5655 u109 109),Z2306,Z2306⟩,⟨Z3373,(R Z6724 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1639,(R (R Z5176 u20 20) u84 84),Z1639,Z1639⟩,⟨Z2504,(R Z5786 u120 120),Z2504,Z2504⟩,⟨Z3644,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4908 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1828,(R Z5300 u120 120),Z1828,Z1828⟩,⟨(R Z2713 u120 120),Z6056,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3860,(R (R Z7479 u44 44) u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4160 u20 20) u84 84) u109 109),(R (R Z7772 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R Z1072 u117 117),Z5022,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2061,(R Z5522 u93 93),Z2061,Z2061⟩,⟨(R (R Z3092 u44 44) u64 64),Z6504,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z296,(R Z4578 u120 120),Z296,Z296⟩,⟨(R u90 (R u74 Z1328 74) 90),(R (R Z5122 u20 20) u84 84),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u62 Z2368 62),Z5693,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3441,(R Z6839 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z496,(R (R Z4814 u76 76) u93 93),Z496,Z496⟩,⟨(R u1 Z1668 1),(R Z5222 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2579,(R (R Z5820 u109 109) u120 120),Z2579,Z2579⟩,⟨Z3710,(R (R Z7211 u44 44) u108 108),Z3710,Z3710⟩⟩,⟨⟨Z758,Z4927,Z758,Z758⟩,⟨Z1879,(R (R Z5426 u91 91) u93 93),Z1879,Z1879⟩,⟨(R u62 Z2781 62),Z6216,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3882,Z7536,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4195 u91 91),(R (R Z7804 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z1108,(R Z5052 u117 117),Z1108,Z1108⟩,⟨Z2105,(R Z5549 u93 93),Z2105,Z2105⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6596,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4683 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1471 u61 61),(R (R (R Z5140 u20 20) u84 84) u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u63 Z2415 63),(R Z5727 u109 109),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3505,Z6876,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4842 u76 76),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨Z1740,Z5241,Z1740,Z1740⟩,⟨(R Z2612 u122 122),(R Z5858 u117 117),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3759,(R Z7300 u99 99),Z3759,Z3759⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4962 u91 91) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1931,(R (R Z5446 u91 91) u109 109),Z1931,Z1931⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6280 u44 44) u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R Z3995 u76 76) u93 93),(R (R Z7628 u44 44) u108 108),(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z156,(R Z4371 u93 93),(R (R Z7849 u44 44) u108 108),Z156⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5088 u20 20) u84 84) u91 91) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5582 u93 93) u117 117),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3318,Z6664,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4747 u76 76) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u63 Z1571 63),(R (R Z5158 u20 20) u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2463,(R Z5753 u109 109),Z2463,Z2463⟩,⟨Z3593,(R (R Z6955 u44 44) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z661,(R (R Z4876 u76 76) u109 109),Z661,Z661⟩,⟨Z1762,Z5268,Z1762,Z1762⟩,⟨(R Z2665 u99 99),Z5980,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3806,Z7441,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z854 65),Z4980,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1968,(R Z5474 u91 91),Z1968,Z1968⟩,⟨(R u57 Z2947 57),Z6352,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4076,(R Z7688 u28 28),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4146 u20 20) u84 84),(R (R Z7749 u28 28) u99 99),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),Z5005,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2023 71),(R Z5509 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z6460,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z267,(R Z4484 u109 109),Z267,Z267⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5109 u20 20) u84 84) u93 93),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2319 u61 61),Z5665,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3382,(R (R Z6760 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z427 65),(R Z4773 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1649,(R (R Z5181 u20 20) u84 84),Z1649,Z1649⟩,⟨(R u57 Z2512 57),Z5796,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3661,(R (R Z7012 u44 44) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1837,Z5305,Z1837,Z1837⟩,⟨(R (R Z2717 u84 84) u120 120),Z6080,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3864,(R (R (R Z7485 u44 44) u55 55) u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4168 u20 20) u84 84),(R Z7779 u99 99),(R u65 Z33 65)⟩,⟨Z1076,(R Z5029 u109 109),Z1076,Z1076⟩,⟨Z2078,(R Z5526 u93 93),Z2078,Z2078⟩,⟨Z3104,(R (R Z6520 u44 44) u108 108),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z317 7),(R Z4608 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1364 u28 28),(R (R Z5127 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2390 126),Z5700,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3454,(R (R (R Z6844 u28 28) u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z514,(R (R (R Z4822 u76 76) u93 93) u117 117),Z514,Z514⟩,⟨(R u65 Z1695 65),(R Z5226 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2587,(R Z5826 u109 109),Z2587,Z2587⟩,⟨Z3716,Z7246,Z3716,Z3716⟩⟩,⟨⟨Z777,Z4932,Z777,Z777⟩,⟨Z1898,(R Z5433 u91 91),Z1898,Z1898⟩,⟨(R u62 Z2789 62),(R Z6232 u55 55),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3886,(R (R Z7557 u44 44) u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4208,(R (R Z7813 u44 44) u108 108),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1118,(R (R Z5060 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u121 Z2123 121),(R Z5557 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3201 126),(R (R Z6616 u44 44) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z334,(R Z4716 u117 117),Z334,Z334⟩,⟨(R u62 Z1509 62),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2423,(R Z5734 u117 117),Z2423,Z2423⟩,⟨Z3524,Z6901,Z3524,Z3524⟩⟩,⟨⟨Z618,(R (R Z4851 u76 76) u109 109),Z618,Z618⟩,⟨Z1746,Z5245,Z1746,Z1746⟩,⟨Z2633,(R (R Z5869 u117 117) u120 120),Z2633,Z2633⟩,⟨Z3764,(R (R Z7339 u44 44) u108 108),Z3764,Z3764⟩⟩,⟨⟨(R Z810 u76 76),(R Z4967 u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1949,(R Z5454 u91 91),Z1949,Z1949⟩,⟨(R (R Z2899 u55 55) u64 64),Z6300,(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩,⟨(R Z4026 u76 76),Z7641,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4392 u93 93) u109 109),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1165 71),(R (R (R Z5092 u20 20) u84 84) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,(R Z5605 u120 120),Z2207,Z2207⟩,⟨Z3327,(R Z6688 u55 55),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z5162 u20 20) u84 84) u120 120),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5758 u120 120),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3610,(R Z6975 u99 99),Z3610,Z3610⟩⟩,⟨⟨(R u74 Z679 74),(R (R Z4881 u76 76) u109 109),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1771,Z5279,Z1771,Z1771⟩,⟨Z2669,Z5996,Z2669,Z2669⟩,⟨Z3827,(R Z7445 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z4984,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1973,(R Z5479 u91 91),Z1973,Z1973⟩,⟨(R u121 Z2956 121),Z6380,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4121 u20 20) u84 84),Z7702,(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4151 u20 20) u84 84),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z1032,Z5012,Z1032,Z1032⟩,⟨Z2042,(R (R Z5513 u93 93) u109 109),Z2042,Z2042⟩,⟨(R u57 Z3032 57),Z6476,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z287,(R Z4524 u109 109),Z287,Z287⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5113 u20 20) u84 84) u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2354 62),(R Z5672 u109 109),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,(R (R Z6789 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4781 u76 76) u120 120),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R Z1653 u94 94),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2541 121),Z5805,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3672,(R (R Z7027 u44 44) u108 108),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1863,(R (R Z5418 u91 91) u93 93),Z1863,Z1863⟩,⟨(R (R Z2740 u55 55) u61 61),(R Z6100 u55 55),(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,⟨Z3874,Z7503,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R Z7791 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z1081,Z5036,Z1081,Z1081⟩,⟨(R Z2082 u120 120),(R (R Z5534 u93 93) u109 109),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3119 u122 122),(R Z6536 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4635 u109 109) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1448,(R (R Z5131 u20 20) u84 84),Z1448,Z1448⟩,⟨(R Z2396 u109 109),Z5710,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3471,Z6858,Z3471,Z3471⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4829 u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1712,(R Z5230 u93 93),Z1712,Z1712⟩,⟨Z2598,(R (R Z5835 u109 109) u120 120),Z2598,Z2598⟩,⟨Z3735,(R (R Z7268 u44 44) u108 108),Z3735,Z3735⟩⟩,⟨⟨Z784,(R (R Z4952 u91 91) u93 93),Z784,Z784⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5437 u91 91),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z2816 126),Z6248,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3947,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4315 u91 91) u93 93),(R Z7825 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5064 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2141,(R (R (R Z5563 u93 93) u109 109) u120 120),Z2141,Z2141⟩,⟨(R u63 Z3230 63),(R Z6636 u99 99),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4734 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 Z1520 62),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2449 u109 109),(R Z5740 u120 120),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3546,Z6918,Z3546,Z3546⟩⟩,⟨⟨Z625,(R Z4861 u76 76),Z625,Z625⟩,⟨Z1753,(R Z5255 u120 120),Z1753,Z1753⟩,⟨Z2643,(R Z5926 u99 99),Z2643,Z2643⟩,⟨Z3780,(R (R Z7393 u44 44) u108 108),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4971 u93 93) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1954,(R (R Z5461 u91 91) u120 120),Z1954,Z1954⟩,⟨(R u57 Z2933 57),Z6316,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R Z4042 u76 76),Z7657,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4411 u93 93) u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5626 u109 109),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3339,(R (R (R Z6700 u44 44) u55 55) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1606,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1606,Z1606⟩,⟨Z2488,(R (R Z5765 u109 109) u120 120),Z2488,Z2488⟩,⟨Z3616,Z6980,Z3616,Z3616⟩⟩,⟨⟨(R u74 Z691 74),(R (R Z4890 u76 76) u117 117),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1788,(R (R Z5288 u109 109) u117 117),Z1788,Z1788⟩,⟨Z2677,(R (R Z6016 u44 44) u108 108),Z2677,Z2677⟩,⟨Z3832,(R Z7450 u28 28),Z3832,Z3832⟩⟩,⟨⟨Z897,(R Z4988 u120 120),Z897,Z897⟩,⟨Z1977,(R (R Z5486 u91 91) u109 109),Z1977,Z1977⟩,⟨(R u121 Z2960 121),Z6404,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R (R Z4130 u20 20) u84 84) u91 91),(R (R Z7719 u44 44) u108 108),(R (R (R Z4130 u20 20) u84 84) u91 91),(R (R (R Z4130 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4156 u20 20) u84 84),(R (R (R (R Z7765 u28 28) u44 44) u55 55) u108 108),(R u65 Z25 65)⟩,⟨Z1046,(R Z5017 u117 117),Z1046,Z1046⟩,⟨Z2053,(R (R Z5517 u93 93) u117 117),Z2053,Z2053⟩,⟨(R u121 Z3047 121),(R Z6492 u55 55),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z292,(R Z4540 u117 117),Z292,Z292⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5118 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2362 62),(R (R Z5683 u109 109) u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3428,Z6806,Z3428,Z3428⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4801 u76 76) u91 91),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R Z1658 u94 94),(R Z5209 u91 91),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2556 u117 117),(R Z5814 u120 120),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3691,(R (R Z7184 u44 44) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z746 71),(R Z4923 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5422 u91 91) u93 93),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2772,(R Z6196 u28 28),Z2772,Z2772⟩,⟨Z3878,(R (R Z7518 u44 44) u108 108),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4181 u20 20) u84 84),(R Z7796 u55 55),(R u1 Z45 1)⟩,⟨Z1093,Z5040,Z1093,Z1093⟩,⟨(R u57 Z2095 57),(R (R Z5543 u93 93) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3190 62),Z6580,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4659 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1461,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1461,Z1461⟩,⟨(R u63 Z2404 63),Z5718,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3495,(R (R (R Z6865 u44 44) u99 99) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z551,(R (R Z4835 u76 76) u120 120),Z551,Z551⟩,⟨Z1729,Z5237,Z1729,Z1729⟩,⟨(R Z2607 u122 122),(R Z5850 u120 120),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3742,(R (R Z7287 u44 44) u108 108),Z3742,Z3742⟩⟩,⟨⟨Z798,(R Z4956 u91 91),Z798,Z798⟩,⟨Z1926,(R Z5441 u91 91),Z1926,Z1926⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6264,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R (R Z7614 u44 44) u99 99) u108 108),(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4356 u91 91) u117 117),(R Z7842 u55 55),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5068 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u10 10) u44 44),(R (R Z5574 u93 93) u120 120),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨(R u126 Z3302 126),(R Z6648 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4742 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u63 Z1560 63),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5745,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3575,(R (R Z6928 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4866 u76 76),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1758,Z5262,Z1758,Z1758⟩,⟨(R Z2660 u99 99),Z5964,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3789,Z7431,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4975 u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1962,(R (R Z5469 u91 91) u117 117),Z1962,Z1962⟩,⟨(R u57 Z2939 57),(R (R Z6333 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4052 u20 20) u84 84),(R (R Z7674 u44 44) u108 108),(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4439 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R (R Z5100 u20 20) u84 84) u91 91),Z1182,Z1182⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5635 u120 120),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3353,Z6714,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5172 u20 20) u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2500,Z5772,Z2500,Z2500⟩,⟨Z3620,Z6990,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4901 u76 76) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1821,(R Z5294 u117 117),Z1821,Z1821⟩,⟨Z2694,Z6040,Z2694,Z2694⟩,⟨Z3840,Z7465,Z3840,Z3840⟩⟩,⟨⟨Z909,(R Z4994 u109 109),Z909,Z909⟩,⟨(R u7 Z1990 7),(R Z5494 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6424 u99 99),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R (R (R Z4135 u20 20) u84 84) u93 93),(R (R (R Z7729 u44 44) u55 55) u108 108),(R (R (R Z4135 u20 20) u84 84) u93 93),(R (R (R Z4135 u20 20) u84 84) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4140 u20 20) u84 84),(R Z7743 u28 28),(R u1 Z7 1)⟩,⟨(R Z940 u20 20),Z5002,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2013 71),(R (R (R Z5503 u91 91) u117 117) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6448 u55 55),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4460 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,(R (R (R Z5106 u20 20) u84 84) u93 93),Z1210,Z1210⟩,⟨Z2310,(R Z5659 u117 117),Z2310,Z2310⟩,⟨Z3375,Z6725,Z3375,Z3375⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1640,(R (R Z5178 u20 20) u84 84),Z1640,Z1640⟩,⟨(R Z2505 u108 108),(R Z5790 u109 109),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3645,Z7003,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4909 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1830,Z5301,Z1830,Z1830⟩,⟨(R (R Z2714 u84 84) u120 120),Z6060,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3861,(R Z7482 u55 55),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4162 u20 20) u84 84),Z7773,(R u65 Z30 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5025 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2067,(R Z5523 u93 93),Z2067,Z2067⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6508 u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z297,(R Z4590 u109 109),Z297,Z297⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R Z5123 u20 20) u84 84) u117 117),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2370,(R Z5695 u120 120),Z2370,Z2370⟩,⟨Z3443,(R Z6840 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z499,(R (R (R Z4818 u76 76) u93 93) u109 109),Z499,Z499⟩,⟨(R u1 Z1672 1),(R Z5223 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2581,(R Z5821 u109 109),Z2581,Z2581⟩,⟨Z3712,(R (R Z7223 u44 44) u108 108),Z3712,Z3712⟩⟩,⟨⟨Z770,(R Z4929 u109 109),Z770,Z770⟩,⟨Z1885,(R (R Z5429 u91 91) u93 93),Z1885,Z1885⟩,⟨(R u62 Z2783 62),(R (R Z6217 u44 44) u108 108),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3883,(R Z7538 u55 55),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4197 u93 93),(R (R Z7808 u44 44) u108 108),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1112,(R Z5054 u120 120),Z1112,Z1112⟩,⟨(R u121 Z2112 121),(R (R Z5551 u93 93) u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3195 126),(R Z6600 u55 55),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4688,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1472 u61 61),(R (R Z5141 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2417 63),(R (R Z5728 u109 109) u117 117),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3517,(R (R Z6878 u44 44) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z599,(R (R Z4845 u76 76) u117 117),Z599,Z599⟩,⟨Z1741,Z5242,Z1741,Z1741⟩,⟨Z2613,(R Z5860 u120 120),Z2613,Z2613⟩,⟨Z3760,Z7308,Z3760,Z3760⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4963 u91 91) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1936,(R Z5448 u91 91),Z1936,Z1936⟩,⟨Z2890,Z6284,Z2890,Z2890⟩,⟨(R Z3998 u76 76),(R (R (R Z7629 u44 44) u55 55) u108 108),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4376 u93 93),(R (R (R Z7850 u44 44) u55 55) u108 108),(R Z162 u20 20)⟩,⟨(R u71 Z1158 71),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,(R (R Z5584 u93 93) u120 120),Z2189,Z2189⟩,⟨Z3319,(R Z6672 u55 55),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4748 u76 76) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1574,(R (R Z5159 u20 20) u84 84),Z1574,Z1574⟩,⟨(R (R Z2475 u44 44) u64 64),Z5754,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3594,Z6957,Z3594,Z3594⟩⟩,⟨⟨(R Z675 u10 10),(R (R Z4877 u76 76) u109 109),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1763,(R Z5273 u117 117),Z1763,Z1763⟩,⟨Z2666,Z5984,Z2666,Z2666⟩,⟨Z3808,Z7442,Z3808,Z3808⟩⟩,⟨⟨(R u65 Z856 65),Z4981,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1969,(R Z5475 u91 91),Z1969,Z1969⟩,⟨(R (R u57 Z2948 57) u61 61),Z6356,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4080,(R (R (R Z7693 u28 28) u44 44) u108 108),Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4147 u20 20) u84 84),(R (R (R (R Z7750 u28 28) u44 44) u99 99) u108 108),(R u1 Z18 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5008 u117 117),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2030,(R Z5510 u93 93),Z2030,Z2030⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6464,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z268,(R Z4500 u117 117),Z268,Z268⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5110 u20 20) u84 84) u93 93),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2320 u61 61),(R Z5668 u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3384,Z6764,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z428 65),(R Z4774 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1650,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1650,Z1650⟩,⟨(R u57 Z2518 57),(R Z5799 u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,(R (R (R Z7018 u44 44) u99 99) u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4914 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1856,(R (R Z5307 u117 117) u120 120),Z1856,Z1856⟩,⟨(R (R Z2718 u84 84) u120 120),Z6084,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3866,Z7486,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4170 u20 20) u84 84),(R (R Z7781 u55 55) u99 99),(R u65 Z34 65)⟩,⟨Z1077,(R (R Z5032 u109 109) u117 117),Z1077,Z1077⟩,⟨(R Z2079 u120 120),(R (R Z5528 u93 93) u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3106,Z6524,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z318 71),(R Z4610 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1365 u28 28),(R (R Z5128 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2391 126),(R (R Z5702 u117 117) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3456,(R Z6846 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z515,(R (R (R Z4823 u76 76) u93 93) u120 120),Z515,Z515⟩,⟨(R u65 Z1703 65),(R (R Z5227 u93 93) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2589,(R Z5830 u109 109),Z2589,Z2589⟩,⟨Z3719,(R Z7248 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z779,(R Z4933 u117 117),Z779,Z779⟩,⟨(R Z1919 u109 109),(R Z5434 u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u62 Z2790 62),Z6236,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3907,(R (R Z7561 u44 44) u108 108),Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4218,(R (R (R Z7819 u44 44) u99 99) u108 108),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1123 u94 94),(R (R Z5061 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),(R (R Z5559 u93 93) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3202 126),Z6620,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4722 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 Z1510 62),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2432,(R Z5735 u120 120),Z2432,Z2432⟩,⟨Z3527,Z6905,Z3527,Z3527⟩⟩,⟨⟨Z620,(R Z4852 u76 76),Z620,Z620⟩,⟨Z1749,Z5248,Z1749,Z1749⟩,⟨(R Z2634 u55 55),Z5874,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3775,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3775,Z3775⟩⟩,⟨⟨Z811,(R Z4968 u93 93),Z811,Z811⟩,⟨Z1950,(R (R Z5456 u91 91) u109 109),Z1950,Z1950⟩,⟨(R (R Z2900 u55 55) u64 64),Z6304,(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩,⟨(R Z4028 u76 76),(R (R (R Z7648 u28 28) u44 44) u108 108),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4393 u93 93),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R (R (R Z5093 u20 20) u84 84) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2212 u44 44),(R Z5614 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3333,(R (R Z6692 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5163 u20 20) u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5759,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3613,Z6976,Z3613,Z3613⟩⟩,⟨⟨Z680,(R Z4883 u76 76),Z680,Z680⟩,⟨Z1773,(R Z5281 u117 117),Z1773,Z1773⟩,⟨Z2671,(R Z6004 u99 99),Z2671,Z2671⟩,⟨Z3828,(R (R Z7446 u28 28) u99 99),Z3828,Z3828⟩⟩,⟨⟨(R Z887 u20 20),Z4985,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1974,(R (R Z5482 u91 91) u109 109),Z1974,Z1974⟩,⟨(R u121 Z2957 121),Z6384,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4122 u20 20) u84 84),(R Z7704 u55 55),(R (R Z4122 u20 20) u84 84),(R (R Z4122 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4152 u20 20) u84 84),(R Z7761 u28 28),(R u65 Z22 65)⟩,⟨Z1038,(R Z5013 u109 109),Z1038,Z1038⟩,⟨Z2044,(R Z5514 u93 93),Z2044,Z2044⟩,⟨(R u57 Z3033 57),(R (R Z6480 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z288,Z4528,Z288,Z288⟩,⟨Z1235,(R (R Z5115 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u62 Z2356 62),Z5673,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3390,Z6790,Z3390,Z3390⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4782 u76 76),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1654 u94 94),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2542 121),Z5809,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3675,(R (R Z7031 u44 44) u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5419 u91 91) u93 93),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R (R Z2741 u55 55) u61 61),Z6172,(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,⟨Z3875,(R (R Z7508 u44 44) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R Z7792 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z1082,Z5037,Z1082,Z1082⟩,⟨Z2083,(R (R Z5538 u93 93) u117 117),Z2083,Z2083⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R (R Z6556 u28 28) u44 44) u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4636 u109 109) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1449,(R (R Z5132 u20 20) u84 84),Z1449,Z1449⟩,⟨Z2401,(R Z5713 u117 117),Z2401,Z2401⟩,⟨Z3472,(R (R Z6859 u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4830 u76 76) u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1723,(R (R Z5231 u93 93) u117 117),Z1723,Z1723⟩,⟨Z2599,(R Z5840 u120 120),Z2599,Z2599⟩,⟨Z3737,(R (R (R Z7274 u44 44) u99 99) u108 108),Z3737,Z3737⟩⟩,⟨⟨Z787,(R Z4953 u91 91),Z787,Z787⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5438 u91 91),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z2818 126),Z6252,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z3963 u120 120),(R (R Z7601 u44 44) u108 108),(R Z3963 u120 120),(R Z3963 u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4319 u91 91),(R (R (R Z7827 u44 44) u99 99) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u94 94),(R (R (R Z5065 u20 20) u84 84) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2157 u44 44),(R (R Z5568 u93 93) u117 117),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R (R Z6637 u44 44) u99 99) u108 108),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4737 u76 76) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1553,(R (R Z5150 u20 20) u84 84),Z1553,Z1553⟩,⟨(R (R Z2450 u109 109) u127 127),Z5741,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3547,Z6920,Z3547,Z3547⟩⟩,⟨⟨(R Z646 u93 93),(R Z4862 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1754,Z5256,Z1754,Z1754⟩,⟨Z2644,Z5934,Z2644,Z2644⟩,⟨Z3782,(R (R Z7407 u44 44) u108 108),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z840 65),(R Z4972 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1956,(R Z5462 u91 91),Z1956,Z1956⟩,⟨(R u57 Z2935 57),(R Z6324 u99 99),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z4044 u76 76),(R Z7659 u55 55),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4416 u93 93),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5629 u109 109) u120 120),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3341,(R Z6705 u55 55),Z3341,Z3341⟩⟩,⟨⟨Z387,(R (R (R Z4758 u20 20) u76 76) u84 84),Z387,Z387⟩,⟨Z1614,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1614,Z1614⟩,⟨Z2489,(R Z5766 u109 109),Z2489,Z2489⟩,⟨Z3617,(R Z6981 u55 55),Z3617,Z3617⟩⟩,⟨⟨(R u74 Z696 74),(R (R Z4891 u76 76) u120 120),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1791,(R (R Z5289 u109 109) u120 120),Z1791,Z1791⟩,⟨Z2678,Z6020,Z2678,Z2678⟩,⟨Z3833,(R (R Z7457 u44 44) u108 108),Z3833,Z3833⟩⟩,⟨⟨(R u90 Z899 90),Z4989,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1981 7),(R Z5488 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),Z6408,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z4131 u20 20) u84 84) u91 91),(R (R Z7723 u44 44) u108 108),(R (R (R Z4131 u20 20) u84 84) u91 91),(R (R (R Z4131 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4157 u20 20) u84 84) u109 109),(R Z7766 u28 28),(R u65 Z26 65)⟩,⟨Z1047,(R Z5018 u120 120),Z1047,Z1047⟩,⟨Z2055,(R (R Z5518 u93 93) u120 120),Z2055,Z2055⟩,⟨(R u121 Z3058 121),(R Z6493 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z293,(R Z4542 u120 120),Z293,Z293⟩,⟨(R u90 Z1316 90),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u62 Z2364 62),(R (R Z5684 u109 109) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3434,(R (R Z6814 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R (R Z4805 u76 76) u91 91) u109 109),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1659,(R Z5215 u91 91),Z1659,Z1659⟩,⟨Z2560,(R Z5817 u109 109),Z2560,Z2560⟩,⟨Z3706,Z7191,Z3706,Z3706⟩⟩,⟨⟨(R u71 Z748 71),Z4924,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R (R Z5423 u91 91) u93 93) u109 109),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u62 Z2774 62),Z6200,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3879,Z7520,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4182 u20 20) u84 84),(R Z7798 u99 99),(R u65 Z62 65)⟩,⟨Z1100,Z5045,Z1100,Z1100⟩,⟨(R u57 Z2097 57),(R Z5544 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 Z3191 62),Z6584,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4660 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1464,(R (R Z5136 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2405,(R Z5722 u120 120),Z2405,Z2405⟩,⟨Z3498,(R Z6867 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z4838 u76 76),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1734,Z5238,Z1734,Z1734⟩,⟨(R Z2608 u122 122),(R Z5854 u120 120),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3754,(R (R Z7288 u44 44) u108 108),Z3754,Z3754⟩⟩,⟨⟨Z799,(R (R Z4958 u91 91) u109 109),Z799,Z799⟩,⟨Z1927,(R Z5443 u91 91),Z1927,Z1927⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6268 u99 99),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z7622 u55 55),(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4359 u91 91) u120 120),(R (R Z7843 u44 44) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u74 Z2169 74),(R Z5575 u93 93),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u126 Z3303 126),(R (R Z6652 u55 55) u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4744 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1565,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1565,Z1565⟩,⟨Z2454,(R (R Z5747 u117 117) u120 120),Z2454,Z2454⟩,⟨Z3579,(R Z6931 u55 55),Z3579,Z3579⟩⟩,⟨⟨Z652,(R (R Z4868 u76 76) u109 109),Z652,Z652⟩,⟨Z1759,(R Z5264 u117 117),Z1759,Z1759⟩,⟨(R Z2662 u99 99),Z5968,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3801,(R Z7437 u99 99),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4976 u93 93) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,(R (R Z5470 u91 91) u120 120),Z1963,Z1963⟩,⟨(R u57 Z2940 57),(R (R Z6336 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4054,(R (R Z7678 u44 44) u108 108),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4443,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1186,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1186,Z1186⟩,⟨(R Z2241 u99 99),(R Z5639 u117 117),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3355,Z6716,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5173 u20 20) u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2501 u108 108),Z5777,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3632,(R Z6993 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4904 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,(R Z5295 u120 120),Z1822,Z1822⟩,⟨Z2695,Z6044,Z2695,Z2695⟩,⟨Z3854,(R Z7468 u99 99),Z3854,Z3854⟩⟩,⟨⟨(R u90 Z910 90),Z4996,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1992 7),(R (R Z5495 u91 91) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6428,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R (R Z7737 u28 28) u44 44) u108 108),(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4142 u20 20) u84 84),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z943,Z5003,Z943,Z943⟩,⟨(R u71 Z2018 71),(R (R Z5504 u91 91) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z6452,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4462,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),Z1222,Z1222⟩,⟨(R Z2316 u61 61),(R Z5660 u120 120),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3376,(R (R Z6727 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4770 u76 76) u93 93),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1641,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1641,Z1641⟩,⟨(R Z2506 u108 108),(R (R Z5793 u109 109) u120 120),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3649,(R (R Z7005 u44 44) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4910 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1831,(R Z5303 u117 117),Z1831,Z1831⟩,⟨(R (R Z2715 u84 84) u120 120),Z6068,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3862,(R (R Z7483 u44 44) u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4164 u20 20) u84 84),(R Z7777 u99 99),(R u65 Z31 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5026 u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2074,(R (R Z5524 u93 93) u109 109),Z2074,Z2074⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6512,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z298,Z4594,Z298,Z298⟩,⟨Z1358,(R (R (R Z5124 u20 20) u84 84) u120 120),Z1358,Z1358⟩,⟨(R u126 Z2386 126),Z5696,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3451,(R (R Z6841 u28 28) u99 99),Z3451,Z3451⟩⟩,⟨⟨Z500,(R (R Z4819 u76 76) u93 93),Z500,Z500⟩,⟨(R u65 Z1692 65),(R Z5224 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,(R Z5823 u109 109),Z2582,Z2582⟩,⟨Z3713,Z7239,Z3713,Z3713⟩⟩,⟨⟨Z771,Z4930,Z771,Z771⟩,⟨Z1888,(R Z5431 u91 91),Z1888,Z1888⟩,⟨(R u62 Z2786 62),(R (R Z6220 u44 44) u108 108),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3884,(R (R Z7542 u44 44) u108 108),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4199 u93 93),Z7810,(R u65 Z67 65)⟩,⟨Z1114,(R (R (R Z5058 u20 20) u84 84) u91 91),Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R Z5553 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),(R Z6604 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4710 u117 117) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1473 u61 61),(R (R Z5142 u20 20) u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u63 Z2418 63),(R (R Z5729 u109 109) u120 120),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3519,(R (R Z6879 u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z609,(R (R Z4846 u76 76) u120 120),Z609,Z609⟩,⟨Z1743,(R Z5243 u117 117),Z1743,Z1743⟩,⟨Z2623,(R (R Z5863 u117 117) u120 120),Z2623,Z2623⟩,⟨Z3762,Z7309,Z3762,Z3762⟩⟩,⟨⟨(R Z807 u76 76),(R Z4964 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1937,(R (R Z5451 u91 91) u120 120),Z1937,Z1937⟩,⟨Z2891,Z6288,Z2891,Z2891⟩,⟨(R Z4014 u76 76),Z7634,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨Z163,(R Z4380 u93 93),(R (R (R Z7851 u44 44) u55 55) u108 108),Z163⟩,⟨(R u71 Z1161 71),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2200,(R Z5600 u109 109),Z2200,Z2200⟩,⟨Z3322,(R (R Z6673 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z364 71),(R Z4749 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1600 u91 91) u93 93),(R (R Z5160 u20 20) u84 84),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5755,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3595,Z6959,Z3595,Z3595⟩⟩,⟨⟨Z676,(R (R Z4878 u76 76) u109 109),Z676,Z676⟩,⟨Z1764,(R Z5274 u120 120),Z1764,Z1764⟩,⟨Z2667,Z5988,Z2667,Z2667⟩,⟨Z3823,(R Z7443 u55 55),Z3823,Z3823⟩⟩,⟨⟨Z859,Z4982,Z859,Z859⟩,⟨Z1971,(R Z5476 u91 91),Z1971,Z1971⟩,⟨(R u121 Z2954 121),Z6360,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4108 u117 117),Z7699,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4148 u20 20) u84 84),(R (R Z7752 u28 28) u99 99),(R u65 Z19 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5009 u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2036,(R Z5511 u93 93),Z2036,Z2036⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6468 u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z269,Z4516,Z269,Z269⟩,⟨(R Z1232 u120 120),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2348,(R Z5669 u120 120),Z2348,Z2348⟩,⟨Z3385,(R (R Z6775 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),(R Z4777 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1651,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1651,Z1651⟩,⟨(R u57 Z2524 57),Z5800,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3670,(R (R Z7023 u44 44) u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4915 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1857,(R Z5308 u117 117),Z1857,Z1857⟩,⟨Z2729,(R (R Z6088 u44 44) u108 108),Z2729,Z2729⟩,⟨Z3868,(R Z7487 u55 55),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4172 u20 20) u84 84),Z7785,Z35⟩,⟨Z1078,(R (R Z5033 u109 109) u120 120),Z1078,Z1078⟩,⟨(R Z2080 u120 120),(R (R Z5529 u93 93) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3115,(R Z6532 u55 55),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z319 71),Z4614,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 Z1433 90),(R (R Z5129 u20 20) u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2393 126),(R Z5705 u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3458,(R (R Z6852 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z518,(R (R Z4824 u76 76) u93 93),Z518,Z518⟩,⟨(R u65 Z1704 65),(R Z5228 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2590,(R (R (R Z5832 u109 109) u117 117) u120 120),Z2590,Z2590⟩,⟨Z3722,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3722,Z3722⟩⟩,⟨⟨Z782,(R Z4934 u120 120),Z782,Z782⟩,⟨(R Z1920 u117 117),(R (R Z5435 u91 91) u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2792 62),Z6240,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3923,(R (R Z7562 u44 44) u108 108),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4227,(R (R Z7822 u55 55) u99 99),(R u65 Z71 65)⟩,⟨(R Z1124 u94 94),(R (R Z5062 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2131 u109 109),(R (R Z5561 u93 93) u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 Z3207 126),(R Z6628 u55 55),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4724 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 Z1515 62),(R (R Z5146 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2434,Z5736,Z2434,Z2434⟩,⟨Z3531,(R (R Z6913 u44 44) u108 108),Z3531,Z3531⟩⟩,⟨⟨Z621,(R (R Z4856 u76 76) u120 120),Z621,Z621⟩,⟨Z1750,(R Z5250 u109 109),Z1750,Z1750⟩,⟨(R Z2635 u55 55),Z5890,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3776,Z7364,Z3776,Z3776⟩⟩,⟨⟨(R u1 Z814 1),(R Z4969 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1951,(R Z5457 u91 91),Z1951,Z1951⟩,⟨(R (R Z2902 u55 55) u64 64),Z6308,(R (R Z2902 u55 55) u64 64),(R (R Z2902 u55 55) u64 64)⟩,⟨(R Z4030 u76 76),Z7654,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4407 u93 93) u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2213 u44 44),(R Z5617 u109 109),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3335,(R (R Z6696 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5165 u20 20) u84 84) u109 109),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2482,(R Z5761 u109 109),Z2482,Z2482⟩,⟨Z3614,(R (R Z6978 u44 44) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u74 Z683 74),(R Z4884 u76 76),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1782,Z5283,Z1782,Z1782⟩,⟨Z2672,Z6008,Z2672,Z2672⟩,⟨Z3829,(R Z7448 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z4986,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1975,(R (R (R Z5484 u91 91) u109 109) u117 117),Z1975,Z1975⟩,⟨(R u121 Z2958 121),Z6392,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4123 u20 20) u84 84),(R (R Z7708 u44 44) u108 108),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4153 u20 20) u84 84),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z1041,Z5014,Z1041,Z1041⟩,⟨Z2047,(R Z5515 u93 93),Z2047,Z2047⟩,⟨(R u57 Z3034 57),Z6484,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z289,Z4530,Z289,Z289⟩,⟨(R u57 Z1248 57),(R (R Z5116 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2358 62),Z5678,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3422,Z6794,Z3422,Z3422⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R (R Z4799 u76 76) u91 91) u93 93),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R Z1655 u94 94),(R (R (R Z5190 u20 20) u84 84) u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2547 121),(R (R Z5811 u117 117) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,(R (R Z7032 u44 44) u108 108),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4919 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5420 u91 91) u93 93),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R (R Z2743 u55 55) u61 61),Z6184,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,⟨Z3876,Z7510,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4178 u20 20) u84 84) u120 120),(R (R (R Z7793 u44 44) u55 55) u108 108),(R u1 Z41 1)⟩,⟨Z1087,(R Z5038 u117 117),Z1087,Z1087⟩,⟨(R u57 Z2086 57),(R (R Z5539 u93 93) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3121 u108 108) u122 122),Z6572,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4639 u109 109) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1455,(R (R Z5133 u20 20) u84 84),Z1455,Z1455⟩,⟨Z2402,(R Z5714 u120 120),Z2402,Z2402⟩,⟨Z3489,Z6861,Z3489,Z3489⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4832 u76 76),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1724,(R Z5233 u93 93),Z1724,Z1724⟩,⟨Z2602,Z5841,Z2602,Z2602⟩,⟨Z3738,(R (R Z7279 u44 44) u108 108),Z3738,Z3738⟩⟩,⟨⟨Z788,(R Z4954 u91 91),Z788,Z788⟩,⟨Z1924,(R (R Z5439 u91 91) u117 117),Z1924,Z1924⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6256 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3967,(R Z7604 u55 55),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4320 u91 91),(R (R (R Z7828 u44 44) u99 99) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R (R Z5066 u20 20) u84 84),Z1129,Z1129⟩,⟨(R (R Z2159 u10 10) u44 44),(R (R Z5569 u93 93) u120 120),(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R (R Z6640 u44 44) u99 99) u108 108),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4738 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1554,(R (R Z5151 u20 20) u84 84),Z1554,Z1554⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5743 u117 117),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3572,Z6921,Z3572,Z3572⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4864 u76 76) u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1755,Z5258,Z1755,Z1755⟩,⟨Z2646,(R Z5950 u55 55),Z2646,Z2646⟩,⟨Z3784,Z7408,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z843 65),(R Z4973 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,(R Z5466 u91 91),Z1957,Z1957⟩,⟨(R u57 Z2936 57),Z6328,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R (R Z4050 u20 20) u84 84),(R (R Z7663 u44 44) u108 108),(R (R Z4050 u20 20) u84 84),(R (R Z4050 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4434,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2238 u108 108),Z5632,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3351,(R Z6708 u55 55),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1620,(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),Z1620,Z1620⟩,⟨Z2490,Z5768,Z2490,Z2490⟩,⟨Z3618,Z6983,Z3618,Z3618⟩⟩,⟨⟨(R Z702 u94 94),(R Z4892 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1818,(R Z5290 u109 109),Z1818,Z1818⟩,⟨Z2680,Z6024,Z2680,Z2680⟩,⟨Z3835,Z7458,Z3835,Z3835⟩⟩,⟨⟨(R u90 Z907 90),Z4991,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1984 7),(R (R Z5491 u91 91) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z6416,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R (R Z4132 u20 20) u84 84) u91 91),(R (R Z7727 u44 44) u108 108),(R (R (R Z4132 u20 20) u84 84) u91 91),(R (R (R Z4132 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4158 u20 20) u84 84) u109 109),(R (R Z7767 u28 28) u55 55),(R u65 Z27 65)⟩,⟨Z1049,Z5019,Z1049,Z1049⟩,⟨Z2056,(R Z5519 u93 93),Z2056,Z2056⟩,⟨(R (R Z3069 u91 91) u127 127),Z6497,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z294,Z4548,Z294,Z294⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R Z5120 u20 20) u84 84),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u62 Z2365 62),(R Z5685 u109 109),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3437,(R (R Z6825 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4811 u76 76) u91 91),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u1 Z1663 1),(R Z5216 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2564,(R Z5818 u109 109),Z2564,Z2564⟩,⟨Z3707,(R Z7192 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z749 71),Z4925,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1870 u108 108),(R (R Z5424 u91 91) u93 93),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 Z2777 62),Z6209,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3880,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4183 u20 20) u84 84),(R (R (R Z7799 u44 44) u99 99) u108 108),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1103,Z5049,Z1103,Z1103⟩,⟨(R u57 Z2099 57),(R (R Z5547 u93 93) u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 Z3192 62),(R (R Z6588 u44 44) u108 108),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4663 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1469 u61 61),(R (R Z5138 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 Z2407 63),Z5723,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3500,(R (R Z6870 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R Z4839 u76 76),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z1735,(R Z5239 u109 109),Z1735,Z1735⟩,⟨(R Z2610 u122 122),Z5855,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3756,(R (R (R Z7289 u44 44) u55 55) u108 108),Z3756,Z3756⟩⟩,⟨⟨Z800,(R Z4959 u91 91),Z800,Z800⟩,⟨Z1928,(R Z5444 u91 91),Z1928,Z1928⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6272,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R Z3982 u76 76),(R (R Z7623 u44 44) u108 108),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4364 u91 91),(R (R Z7844 u44 44) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u74 Z2171 74),(R Z5579 u93 93),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u126 Z3306 126),Z6656,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4745 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u63 Z1566 63),(R (R Z5155 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2456,(R Z5748 u117 117),Z2456,Z2456⟩,⟨Z3589,(R Z6936 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z654,(R Z4869 u76 76),Z654,Z654⟩,⟨Z1760,(R Z5265 u120 120),Z1760,Z1760⟩,⟨(R Z2663 u99 99),Z5972,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3803,Z7439,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z851 65),(R Z4977 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1965,(R Z5471 u91 91),Z1965,Z1965⟩,⟨(R u57 Z2941 57),Z6340,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4056,(R (R Z7683 u44 44) u108 108),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4455 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1197,(R (R (R Z5103 u20 20) u84 84) u93 93),Z1197,Z1197⟩,⟨Z2297,Z5653,Z2297,Z2297⟩,⟨Z3357,Z6717,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1637,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1637,Z1637⟩,⟨(R Z2502 u108 108),(R (R Z5783 u117 117) u120 120),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3633,(R Z6995 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1824,Z5296,Z1824,Z1824⟩,⟨Z2700,Z6048,Z2700,Z2700⟩,⟨Z3858,(R (R (R Z7470 u44 44) u99 99) u108 108),Z3858,Z3858⟩⟩,⟨⟨(R Z913 u84 84),(R Z4998 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1995 7),(R (R Z5496 u91 91) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6432,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4137 u20 20) u84 84),(R Z7738 u28 28),(R (R Z4137 u20 20) u84 84),(R (R Z4137 u20 20) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30633 ok30633)
