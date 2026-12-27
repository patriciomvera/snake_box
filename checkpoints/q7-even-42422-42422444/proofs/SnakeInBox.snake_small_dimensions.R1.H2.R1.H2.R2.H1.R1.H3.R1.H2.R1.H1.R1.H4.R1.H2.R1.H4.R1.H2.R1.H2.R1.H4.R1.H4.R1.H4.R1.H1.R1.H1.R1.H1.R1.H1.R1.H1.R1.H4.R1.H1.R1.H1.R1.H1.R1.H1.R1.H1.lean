import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34331 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441023) (lf 891813892027105312) (lf 90117)) (node (lf 10625756967207516225552) (lf 8265060173910305767468) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933703852041) (lf 1130500272620437512) (lf 48933703852041) (lf 48933703852041)) (node (lf 1007715) (lf 16846143568) (lf 1007715) (lf 1007715))) (node (node (lf 900799099506311300) (lf 9060728890) (lf 7010555475006696325162) (lf 900799099506311300)) (node (lf 26940786663433) (lf 12885426234) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107619411) (lf 138003608666132) (lf 6107619411) (lf 6107619411)) (node (lf 2056381) (lf 972852292208951304) (lf 2056381) (lf 2056381))) (node (node (lf 792721505079361672) (lf 15435874315) (lf 108857020432452) (lf 792721505079361672)) (node (lf 12886352044) (lf 1008916274136924232) (lf 12886352044) (lf 12886352044)) (node (lf 53332287299617) (lf 1130494776941264932) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211553) (lf 891789696731480076) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 94566456066088) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 15301640278) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870068535266394310) (lf 1130514568956166192) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424597) (lf 8560027923010472411158) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597573) (lf 94560953106439) (lf 8781541979780278698016) (lf 1597573)) (node (lf 1335331) (lf 1008900881645305900) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 1130531058946473992) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 630578719186059272) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017453136196747268) (lf 1035937874518523976) (lf 909828291610361904) (lf 81000834017453136196747268)) (node (lf 94569476931722) (lf 737338) (lf 94569476931722) (lf 94569476931722)) (node (lf 1098999269854716052) (lf 134700241289238) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 17249018081) (lf 7010429357724455305228) (lf 17249018081) (lf 17249018081))) (node (node (lf 1220629) (lf 1026906483658653724) (lf 1044943972181082182) (lf 1220629)) (node (lf 12819308711) (lf 116561923440716) (lf 12819308711) (lf 12819308711)) (node (lf 7181475939) (lf 1103500666968145956) (lf 7181475939) (lf 7181475939)) (node (lf 3391789) (lf 828747003763834900) (lf 3391789) (lf 3391789))) (node (node (lf 86871821664394) (lf 13422362664) (lf 86871821664394) (lf 86871821664394)) (node (lf 13624729795) (lf 868442) (lf 13624729795) (lf 13624729795)) (node (lf 66527500509225) (lf 134704671424600) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375457) (lf 1044936278686892054) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409392645) (lf 1116987274916986924) (lf 8781442902787499622436) (lf 1409392645)) (node (lf 12013887651) (lf 105561572507700) (lf 12013887651) (lf 12013887651)) (node (lf 59928820162573) (lf 1130500272888872972) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523817079) (lf 999887087333539848) (lf 8523817079) (lf 8523817079))) (node (node (lf 253959) (lf 1035944471588290644) (lf 891817192172601406) (lf 253959)) (node (lf 95119232770189) (lf 109964048269376) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426865737) (lf 1130500273828397082) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 6272586616372495335436) (lf 3211529) (lf 3211529))) (node (node (lf 1252017190627065862) (lf 864776896402423836) (lf 1044957173837004888) (lf 1252017190627065862)) (node (lf 1107989974287171734) (lf 136353133035596) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 107598678058756990325784612) (lf 134701315031078) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440955) (lf 101165002522644) (lf 3440955) (lf 3440955))) (node (node (lf 8117414157133615939732) (lf 7114276904) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 56630687883331) (lf 15435907174) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076801099) (lf 1103509464806129726) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359083) (lf 972859988790345750) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 109955995090955) (lf 855785095410728998) (lf 319495)) (node (lf 1026915284114751620) (lf 8456421428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 1130491477332590612) (lf 16040714443) (lf 16040714443)) (node (lf 136904835801273) (lf 972878683709308936) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1140957193) (lf 126452897726554) (lf 1044946176573243466) (lf 1140957193)) (node (lf 7449485359) (lf 12885770304) (lf 7449485359) (lf 7449485359)) (node (lf 1558312547387064346) (lf 1130500274231050272) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3178773) (lf 828755799320117260) (lf 3178773) (lf 3178773))) (node (node (lf 14564139159) (lf 125354795368476) (lf 14564139159) (lf 14564139159)) (node (lf 12684992669) (lf 1026937270387376212) (lf 12684992669) (lf 12684992669)) (node (lf 108203214782563847118798918) (lf 1130512369530224682) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162439) (lf 8560262109091584475156) (lf 3162439) (lf 3162439))) (node (node (lf 12819095707) (lf 94565113954348) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 138004682154094) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 138001997496390) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 891797393983979546) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155655) (lf 105562176487435) (lf 1044936279357980704) (lf 155655)) (node (lf 123705863954589) (lf 9150503889449974857772) (lf 123705863954589) (lf 123705863954589)) (node (lf 119310502125705) (lf 1130507969201946632) (lf 119310502125705) (lf 119310502125705)) (node (lf 811059) (lf 138004682096720) (lf 811059) (lf 811059))) (node (node (lf 352267) (lf 12885426187) (lf 101166478917674) (lf 352267)) (node (lf 57727649128485) (lf 13422362682) (lf 57727649128485) (lf 57727649128485)) (node (lf 116562394103954) (lf 1130488178931875862) (lf 116562394103954) (lf 116562394103954)) (node (lf 2105533) (lf 999917873659576328) (lf 2105533) (lf 2105533))) (node (node (lf 1812127763) (lf 1106026) (lf 1071965570347876420) (lf 1812127763)) (node (lf 1466419) (lf 13422510152) (lf 1466419) (lf 1466419)) (node (lf 1585320401054597152) (lf 1130500274499485732) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162407) (lf 7969885229540465754124) (lf 3162407) (lf 3162407))) (node (node (lf 50029859659795) (lf 8456142888) (lf 50029859659795) (lf 50029859659795)) (node (lf 106115288670369) (lf 126452293746774) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266164902) (lf 138003608895536) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408215) (lf 8781415873493153955862) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1204363) (lf 116557292929064) (lf 999917875270189088) (lf 1204363)) (node (lf 2886000675) (lf 126455380754476) (lf 2886000675) (lf 2886000675)) (node (lf 927853687049044106) (lf 1103463281961631756) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 666607517010395144) (lf 1859763) (lf 1859763))) (node (node (lf 95118293049477) (lf 13422878792) (lf 1044936280431722544) (lf 95118293049477)) (node (lf 1417261) (lf 15301640250) (lf 1417261) (lf 1417261)) (node (lf 12618104419557713788950) (lf 1130514567211335702) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3162371) (lf 666609716033650700) (lf 3162371) (lf 3162371))) (node (node (lf 46732801122309) (lf 7822194192156302082076) (lf 1044957172629045318) (lf 46732801122309)) (node (lf 16577405095) (lf 112157300277324) (lf 16577405095) (lf 16577405095)) (node (lf 6913024035) (lf 1071946879120293924) (lf 6913024035) (lf 6913024035)) (node (lf 3244337) (lf 6493992585651732906004) (lf 3244337) (lf 3244337))) (node (node (lf 15944730714125) (lf 13690830888) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 1032282) (lf 15235375299) (lf 15235375299)) (node (lf 136904835916005) (lf 138004280049768) (lf 136904835916005) (lf 136904835916005)) (node (lf 3514795) (lf 999903580947726358) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 116553870114827) (lf 101166076264484) (lf 4630683653)) (node (lf 29139809902627) (lf 13690830900) (lf 29139809902627) (lf 29139809902627)) (node (lf 1062970472097464460) (lf 1103490769752735756) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8523800663) (lf 747672309497905160) (lf 8523800663) (lf 8523800663))) (node (node (lf 81605370723245044590002182) (lf 1117009264881107028) (lf 12348686404) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 954868681233039424) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709622493385) (lf 137999044608026) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326217) (lf 828750301761896460) (lf 3326217) (lf 3326217))) (node (node (lf 10256777031044682629126) (lf 864776898818342940) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2039993) (lf 1026937269984608340) (lf 2039993) (lf 2039993)) (node (lf 9003074085041039229092) (lf 134701315129382) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309887) (lf 81369229721620) (lf 3309887) (lf 3309887))) (node (node (lf 1302559) (lf 15033172008) (lf 1302559) (lf 1302559)) (node (lf 98531217821732469624815622) (lf 16643981418) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133265261609002) (lf 134703730999364) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539307) (lf 1044957169407819798) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1368199) (lf 9060401210) (lf 101166210482214) (lf 1368199)) (node (lf 1368103) (lf 1117015860944044084) (lf 1368103) (lf 1368103)) (node (lf 1071978770998051014) (lf 1130496974890811412) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9187586568371679461560) (lf 999903580008202248) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2214731785) (lf 136348502523994) (lf 127555697705040) (lf 2214731785)) (node (lf 4228243495) (lf 12885934144) (lf 4228243495) (lf 4228243495)) (node (lf 15101305037) (lf 1130507970812559392) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 828759097855049740) (lf 3162391) (lf 3162391))) (node (node (lf 14563844233) (lf 85770363551772) (lf 14563844233) (lf 14563844233)) (node (lf 69823350956079) (lf 126458065109076) (lf 69823350956079) (lf 69823350956079)) (node (lf 128108608643271) (lf 134705073963050) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293511) (lf 5903651740395191353366) (lf 3293511) (lf 3293511))) (node (node (lf 14966841503) (lf 94564040261676) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874311) (lf 1103464381204840456) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438291535) (lf 1103509465343000646) (lf 69826438291535) (lf 69826438291535)) (node (lf 3187075) (lf 8560027928508030550048) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 85770967089180) (lf 87966299488288) (lf 286739)) (node (lf 15100813469) (lf 1008900880974135340) (lf 15100813469) (lf 15100813469)) (node (lf 118760746303624) (lf 1130512367248523272) (lf 118760746303624) (lf 118760746303624)) (node (lf 2056437) (lf 1103512765085892696) (lf 2056437) (lf 2056437))) (node (node (lf 1400971) (lf 918844280247222279) (lf 8781541985277836836906) (lf 1400971)) (node (lf 1400875) (lf 112158642372666) (lf 1400875) (lf 1400875)) (node (lf 12544308436063486623812) (lf 1130494776001740822) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1941725) (lf 5534689831825006821388) (lf 1941725) (lf 1941725))) (node (node (lf 12013707411) (lf 16643981323) (lf 130849266335812) (lf 12013707411)) (node (lf 1466531) (lf 8486529204579442917448) (lf 1466531) (lf 1466531)) (node (lf 1153045214564942040) (lf 1130507971080994852) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309863) (lf 1071933684510752780) (lf 3309863) (lf 3309863))) (node (node (lf 85232590831888008332066826) (lf 136347495383080) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602264933595480224) (lf 1032278) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731273498697) (lf 138001461477438) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277145) (lf 792716003158392854) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597587) (lf 1105960) (lf 6494019616045590200356) (lf 1597587)) (node (lf 6644129827) (lf 94566456573996) (lf 6644129827) (lf 6644129827)) (node (lf 113263322349706) (lf 1130488178260787212) (lf 113263322349706) (lf 113263322349706)) (node (lf 991349) (lf 999881589775319048) (lf 991349) (lf 991349))) (node (node (lf 6346382602072256233604) (lf 109960223506504) (lf 972874282441408560) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 868410) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348821) (lf 134705073799190) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227907) (lf 8781316788803793485836) (lf 3227907) (lf 3227907))) (node (node (lf 14295408787) (lf 1026906483658752028) (lf 1071978770661752906) (lf 14295408787)) (node (lf 12013854871) (lf 1008918473831350348) (lf 12013854871) (lf 12013854871)) (node (lf 15504007363) (lf 1130496976098770982) (lf 15504007363) (lf 15504007363)) (node (lf 3375413) (lf 999890386673778708) (lf 3375413) (lf 3375413))) (node (node (lf 88521223397525) (lf 1026937269984591912) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042054213) (lf 15033253984) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355080093924) (lf 138001460527166) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506533) (lf 972859988790247446) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074084997) (lf 6040223755) (lf 1044925280483311652) (lf 11074084997)) (node (lf 55528357437477) (lf 14227767348) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465227) (lf 1103500665357533196) (lf 5436465227) (lf 5436465227)) (node (lf 2023655) (lf 999892584891760648) (lf 2023655) (lf 2023655))) (node (node (lf 1695889) (lf 123154362794070) (lf 130854232637508) (lf 1695889)) (node (lf 8707709976289488486564) (lf 12885606464) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16711885013) (lf 1130522264061280282) (lf 16711885013) (lf 16711885013)) (node (lf 3260685) (lf 8781370831999322030092) (lf 3260685) (lf 3260685))) (node (node (lf 10134659209) (lf 112160655638556) (lf 10134659209) (lf 10134659209)) (node (lf 34638576050203) (lf 116556688965716) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 138003608813606) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 999907978860085268) (lf 3440961) (lf 3440961))) (node (node (lf 2080595991) (lf 125352782102568) (lf 2080595991) (lf 2080595991)) (node (lf 127007486189767) (lf 134699302215688) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742797) (lf 16443490372) (lf 7315742797) (lf 7315742797)) (node (lf 3482023) (lf 7305631313796454940698) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926016521) (lf 125351036928011) (lf 1071957877524906022) (lf 40134926016521)) (node (lf 10847144904496058220550) (lf 868404) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 101553310987325458780586000) (lf 138001058529300) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007723) (lf 972852292208853000) (lf 1007723) (lf 1007723))) (node (node (lf 5436088337) (lf 15033491552) (lf 1071975470918910040) (lf 5436088337)) (node (lf 35737416622121) (lf 8412634141893413404744) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832738461) (lf 134700912476192) (lf 14832738461) (lf 14832738461)) (node (lf 3293463) (lf 855785093665898508) (lf 3293463) (lf 3293463))) (node (node (lf 14564139169) (lf 954857684640038952) (lf 14564139169) (lf 14564139169)) (node (lf 11732417495893935505438) (lf 7114276950) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 131407277777063) (lf 134702523875376) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293515) (lf 6493974572352735019030) (lf 3293515) (lf 3293515))) (node (node (lf 53328528793629) (lf 864785693569187884) (lf 53328528793629) (lf 53328528793629)) (node (lf 57729259986953) (lf 1130491476527284232) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958118) (lf 138002265931850) (lf 1958118) (lf 1958118)) (node (lf 3416479) (lf 6494019613846566944800) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 10470121500) (lf 1071944679626932256) (lf 1106053)) (node (lf 15100813457) (lf 94566456410156) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 1103500665089097736) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 138004683014254) (lf 2056439) (lf 2056439))) (node (node (lf 42334217805837) (lf 109957203165195) (lf 1071978768514269226) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 136347495612474) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098999269854716114) (lf 134702523662358) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69826975227967) (lf 6124985642184786214924) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14161207443) (lf 136348502573176) (lf 130856782774340) (lf 14161207443)) (node (lf 11363716796102272647188) (lf 13422641224) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1153045214564909216) (lf 1103492970386636836) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3195179) (lf 1071978766501003276) (lf 3195179) (lf 3195179))) (node (node (lf 711654513434574986) (lf 918844280247222312) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4765294659) (lf 125351439925338) (lf 4765294659) (lf 4765294659)) (node (lf 57731273269289) (lf 138001998348358) (lf 57731273269289) (lf 57731273269289)) (node (lf 3473755) (lf 891813891356016662) (lf 3473755) (lf 3473755)))) (node (node (node (lf 872488965) (lf 9060728872) (lf 7010555471708161441828) (lf 872488965)) (node (lf 15235063971) (lf 7114014772) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 1103473177566429196) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040053) (lf 720650711733633032) (lf 2040053) (lf 2040053))) (node (node (lf 7527046286980775231620) (lf 116554004594699) (lf 999917876343930928) (lf 7527046286980775231620)) (node (lf 11068532859376786243596) (lf 1032250) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526963769431) (lf 1130491477735243802) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 7305586270103599759372) (lf 3318163) (lf 3318163))) (node (node (lf 14295408773) (lf 918820090991296540) (lf 1071975465952673872) (lf 14295408773)) (node (lf 855785096216887446) (lf 126457528238156) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 59930430971973) (lf 134702523793446) (lf 59930430971973) (lf 59930430971973)) (node (lf 3506485) (lf 792714902841458708) (lf 3506485) (lf 3506485))) (node (node (lf 88521223348365) (lf 7114244136) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681115943860034904068) (lf 15301689444) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 136355080077512) (lf 138001460625470) (lf 136355080077512) (lf 136355080077512)) (node (lf 3424615) (lf 7969885235038023893014) (lf 3424615) (lf 3424615)))) (node (node (node (lf 738671712145571973) (lf 1138740) (lf 1071978768111616036) (lf 738671712145571973)) (node (lf 125905692565667) (lf 125351037157428) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 1103512759985618956) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264583256) (lf 792708306576998408) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695879) (lf 704523) (lf 1044943977549987910) (lf 1695879)) (node (lf 8707709976289488437388) (lf 9150593972437638709312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16711885001) (lf 1103472079396962336) (lf 16711885001) (lf 16711885001)) (node (lf 3244303) (lf 8560027917512914272268) (lf 3244303) (lf 3244303))) (node (node (lf 12416458903) (lf 10469687324) (lf 12416458903) (lf 12416458903)) (node (lf 11585104751532957843482) (lf 8486511196778003169364) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 57731273252903) (lf 1103478677137915946) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 972858889278717972) (lf 3195205) (lf 3195205))) (node (node (lf 10805829783) (lf 16643981352) (lf 10805829783) (lf 10805829783)) (node (lf 1035941177416278150) (lf 138000118751274) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315497005) (lf 134706147213380) (lf 7315497005) (lf 7315497005)) (node (lf 3252619) (lf 8781415875692177211418) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205152083120300038) (lf 475147) (lf 891803991053746214) (lf 9740205152083120300038)) (node (lf 126455045701766) (lf 1032244) (lf 126455045701766) (lf 126455045701766)) (node (lf 12396644407632368042000) (lf 1130512368053829652) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 208915397509228) (lf 7969885227341442498568) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 11879456909) (lf 15301927012) (lf 891817184522174526) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 954873077937373256) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123160269275294) (lf 138003608764448) (lf 123160269275294) (lf 123160269275294)) (node (lf 3293467) (lf 101164465651724) (lf 3293467) (lf 3293467))) (node (node (lf 972878685320429716) (lf 1035922479140667432) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1581121) (lf 15033172054) (lf 1581121) (lf 1581121)) (node (lf 127008828350631) (lf 134701986119728) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260753) (lf 7969714098252183502870) (lf 3260753) (lf 3260753))) (node (node (lf 53330676293649) (lf 7822320301741961707564) (lf 53330676293649) (lf 53330676293649)) (node (lf 57730333745221) (lf 1130494775062216712) (lf 57730333745221) (lf 57730333745221)) (node (lf 1007735) (lf 1130534361910591562) (lf 1007735) (lf 1007735)) (node (lf 3539325) (lf 7305703374689027883040) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 909828290536620064) (lf 155653)) (node (lf 10625756967207516209168) (lf 8412634126500250615852) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 57729796874249) (lf 134702523547656) (lf 57729796874249) (lf 57729796874249)) (node (lf 1007699) (lf 134705744511056) (lf 1007699) (lf 1007699))) (node (node (lf 1138699) (lf 105562176667712) (lf 7305703380186586021930) (lf 1138699)) (node (lf 57727649128487) (lf 1116998268757737530) (lf 57727649128487) (lf 57727649128487)) (node (lf 5839151171) (lf 1103509461987557396) (lf 5839151171) (lf 5839151171)) (node (lf 2105589) (lf 122054918144008) (lf 2105589) (lf 2105589))) (node (node (lf 1204243) (lf 15436177510) (lf 972886377069330500) (lf 1204243)) (node (lf 11879678096) (lf 13422477384) (lf 11879678096) (lf 11879678096)) (node (lf 193520556769360) (lf 1130496975964553252) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244321) (lf 972854491232108556) (lf 3244321) (lf 3244321))) (node (node (lf 32437539397651) (lf 123151745187880) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691389105) (lf 1117018059967332438) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870068535266394278) (lf 134701986218032) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490133) (lf 828753600967917590) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204359) (lf 94560953106443) (lf 972865486348484640) (lf 1204359)) (node (lf 2617548835) (lf 123156845821996) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 1103512759717183496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056403) (lf 630578719991365640) (lf 2056403) (lf 2056403))) (node (node (lf 112709673787525) (lf 109960223342664) (lf 101166881570864) (lf 112709673787525)) (node (lf 11544125578) (lf 8456454202) (lf 11544125578) (lf 11544125578)) (node (lf 48934106488855) (lf 137998776172566) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018049) (lf 666609715228344332) (lf 17249018049) (lf 17249018049))) (node (node (lf 29139004465171) (lf 10469310492) (lf 1071965570347958342) (lf 29139004465171)) (node (lf 12819308695) (lf 9150539935839179931724) (lf 12819308695) (lf 12819308695)) (node (lf 6778806307) (lf 134705073913892) (lf 6778806307) (lf 6778806307)) (node (lf 3522861) (lf 6272613642368306118676) (lf 3522861) (lf 3522861))) (node (node (lf 1286173) (lf 954875276826345512) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 136347495776346) (lf 14161600707) (lf 14161600707)) (node (lf 13282196222757368004680) (lf 16443490488) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408225) (lf 1071957876451164182) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483134469) (lf 9060171828) (lf 855785095276511268) (lf 2483134469)) (node (lf 15235113123) (lf 954873077803057204) (lf 15235113123) (lf 15235113123)) (node (lf 129757137707210) (lf 134702523580428) (lf 129757137707210) (lf 129757137707210)) (node (lf 8121147495) (lf 828752500516749320) (lf 8121147495) (lf 8121147495))) (node (node (lf 385055) (lf 116557293109332) (lf 972881985465417790) (lf 385055)) (node (lf 130303739125925) (lf 9150485886046581620800) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526963769417) (lf 134702523695130) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 828747003226963980) (lf 3227913) (lf 3227913))) (node (node (lf 10256777031044682629126) (lf 864776897476165660) (lf 8781695132953935151192) (lf 10256777031044682629126)) (node (lf 1107989973884518550) (lf 13691240524) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 107598678076771388835266596) (lf 1103490771497566246) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506491) (lf 122058139926548) (lf 3506491) (lf 3506491))) (node (node (lf 8117414157133615939724) (lf 737320) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 56630687948871) (lf 136354877866086) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076801067) (lf 1130534361105285182) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391851) (lf 122055857668118) (lf 3391851) (lf 3391851)))) (node (node (node (lf 581639) (lf 109960491499578) (lf 101166210383910) (lf 581639)) (node (lf 125355399856260) (lf 737332) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972615) (lf 1103472078591655956) (lf 14966972615) (lf 14966972615)) (node (lf 9445854497302812360920) (lf 122058139828232) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2214731789) (lf 9060565082) (lf 1071967774337515594) (lf 2214731789)) (node (lf 3154468903) (lf 1116998268758081600) (lf 3154468903) (lf 3154468903)) (node (lf 1558312547386998810) (lf 134702523744288) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3195157) (lf 7453250294686092181516) (lf 3195157) (lf 3195157))) (node (node (lf 10805747849) (lf 1035913683316555804) (lf 10805747849) (lf 10805747849)) (node (lf 1564735) (lf 125358553464916) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 1130514568553513002) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211591) (lf 1044957169273602068) (lf 3211591) (lf 3211591))) (node (node (lf 14966579355) (lf 11543150636) (lf 14966579355) (lf 14966579355)) (node (lf 57729259987013) (lf 1103458883646619656) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324327) (lf 1103500669249847366) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473785) (lf 999917874867535898) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 155659) (lf 1105931) (lf 7305766425083811184672) (lf 155659)) (node (lf 12953329823) (lf 8412670155297269645356) (lf 12953329823) (lf 12953329823)) (node (lf 128106595147913) (lf 134699301765128) (lf 128106595147913) (lf 128106595147913)) (node (lf 679987) (lf 134705074339928) (lf 679987) (lf 679987))) (node (node (lf 614411) (lf 1116998269764829248) (lf 122058140106794) (lf 614411)) (node (lf 57727112224777) (lf 1035940071326974010) (lf 57727112224777) (lf 57727112224777)) (node (lf 1744981) (lf 1130491477466808342) (lf 1744981) (lf 1744981)) (node (lf 2007277) (lf 8560262102494514708488) (lf 2007277) (lf 2007277))) (node (node (lf 5570224147) (lf 1138794) (lf 118753162035268) (lf 5570224147)) (node (lf 3959857203) (lf 123158724870216) (lf 3959857203) (lf 3959857203)) (node (lf 123710025212065) (lf 134702523777060) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211559) (lf 8781541968785162420236) (lf 3211559) (lf 3211559))) (node (node (lf 50031738740763) (lf 6040272936) (lf 50031738740763) (lf 50031738740763)) (node (lf 7121298999747529801888) (lf 868438) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870067985174806694) (lf 1103509463866605616) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424599) (lf 828759098526138390) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335435) (lf 9060401192) (lf 1044957170078908448) (lf 1335435)) (node (lf 3422871587) (lf 1035922480751755308) (lf 3422871587) (lf 3422871587)) (node (lf 927853687049044106) (lf 666609718919331852) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 675614715459846152) (lf 1728691) (lf 1728691))) (node (node (lf 112710479093893) (lf 13422362635) (lf 1071957878195994672) (lf 112710479093893)) (node (lf 26941055131685) (lf 1117018059967332410) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104419557713690646) (lf 137998776270870) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3187075) (lf 7969660049559096819724) (lf 3187075) (lf 3187075))) (node (node (lf 10182836931262867980292) (lf 8412490002516081475612) (lf 8781695123058330501190) (lf 10182836931262867980292)) (node (lf 16577405079) (lf 13690912844) (lf 16577405079) (lf 16577405079)) (node (lf 15504023779) (lf 1103512761596231716) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 828752501322055700) (lf 3260721) (lf 3260721))) (node (node (lf 18143888187405) (lf 1117004865827602472) (lf 18143888187405) (lf 18143888187405)) (node (lf 1017928978064261315) (lf 125359358771296) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 128108608659657) (lf 134706147819630) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391845) (lf 891795194289618966) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630814725) (lf 9060401204) (lf 122058140057636) (lf 4630814725)) (node (lf 29140078338083) (lf 1117004865827602484) (lf 29140078338083) (lf 29140078338083)) (node (lf 1062970472097464460) (lf 1130512367516958732) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7986798679) (lf 747672310303211528) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187979) (lf 1117009265149542484) (lf 118759604551748) (lf 1187979)) (node (lf 103915460010125) (lf 116561118134336) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101272277) (lf 1130512368456482842) (lf 15101272277) (lf 15101272277)) (node (lf 3178765) (lf 7305631306099873546252) (lf 3178765) (lf 3178765))) (node (node (lf 1237139) (lf 7527172387765978988572) (lf 1237139) (lf 1237139)) (node (lf 16711688377) (lf 1035944469373567060) (lf 16711688377) (lf 16711688377)) (node (lf 1099005867797004452) (lf 137999850012710) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3350935) (lf 972858889278619668) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 1117015860944044072) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768226848774) (lf 1032298) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288167125515646877738) (lf 16442327108) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3285391) (lf 6272613645666841002010) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1630343) (lf 5771837451) (lf 972878685722574886) (lf 1630343)) (node (lf 56628003282983) (lf 15301640244) (lf 56628003282983) (lf 56628003282983)) (node (lf 53331750412361) (lf 1103478675661520916) (lf 53331750412361) (lf 53331750412361)) (node (lf 9445854496202495295672) (lf 891787497708224520) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3288473609) (lf 136348770959450) (lf 130854232637520) (lf 3288473609)) (node (lf 7449468967) (lf 1116998269160849472) (lf 7449468967) (lf 7449468967)) (node (lf 15101304989) (lf 137999447261216) (lf 15101304989) (lf 15101304989)) (node (lf 3211543) (lf 792710504794947596) (lf 3211543) (lf 3211543))) (node (node (lf 14564139157) (lf 136349911810076) (lf 14564139157) (lf 14564139157)) (node (lf 69823350956063) (lf 14227947604) (lf 69823350956063) (lf 69823350956063)) (node (lf 128108608643239) (lf 138003608846378) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342663) (lf 7010456384819777716246) (lf 3342663) (lf 3342663))) (node (node (lf 8191210140627843104918) (lf 94565114003500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453641) (lf 1130485978969063432) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503516619794991923246) (lf 1130531063107223622) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3219847) (lf 828753601639006240) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548883) (lf 900805696441352220) (lf 972865486348386336) (lf 548883)) (node (lf 106113677893777) (lf 1035922479141011500) (lf 106113677893777) (lf 106113677893777)) (node (lf 127556839325832) (lf 1130514566271811592) (lf 127556839325832) (lf 127556839325832)) (node (lf 2007267) (lf 1130534362850115672) (lf 2007267) (lf 2007267))) (node (node (lf 1663115) (lf 918844284475113544) (lf 909820588586516522) (lf 1663115)) (node (lf 58827831877675) (lf 14227767354) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544308436063486623764) (lf 1130496975025029142) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1941693) (lf 5682263784414951669772) (lf 1941693) (lf 1941693))) (node (node (lf 14161191059) (lf 16644137080) (lf 122060286918724) (lf 14161191059)) (node (lf 1466515) (lf 125357748158536) (lf 1466515) (lf 1466515)) (node (lf 1013431976714764448) (lf 134701180813348) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326247) (lf 999917873928011788) (lf 3326247) (lf 3326247))) (node (node (lf 85232590957989897477251082) (lf 8456192040) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9445602264933327044768) (lf 136347898544214) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731273498665) (lf 16443179076) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359067) (lf 7969786155846221561878) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 327691) (lf 828755800930730020) (lf 1597603)) (node (lf 11208532131) (lf 136350985551916) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 1130491476795719692) (lf 1679437) (lf 1679437)) (node (lf 958565) (lf 693629113969360904) (lf 958565) (lf 958565))) (node (node (lf 7526974222789667537028) (lf 13691347020) (lf 1044931877553078320) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 136347495776314) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106603593) (lf 138003608682518) (lf 48934106603593) (lf 48934106603593)) (node (lf 3252619) (lf 5903633720499123699724) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670547) (lf 85769020932124) (lf 8781695125257353756746) (lf 117108525670547)) (node (lf 12819161239) (lf 123158993305676) (lf 12819161239) (lf 12819161239)) (node (lf 15504007331) (lf 1103478676869480486) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 6494019607249497178132) (lf 3391797) (lf 3391797))) (node (node (lf 88521223397517) (lf 14227767336) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042086981) (lf 136354475212896) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108541542600) (lf 1103490773108179006) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539301) (lf 122055857569814) (lf 3539301) (lf 3539301)))) (node (node (node (lf 10000375941) (lf 125351036878859) (lf 8560199067492894195748) (lf 10000375941)) (node (lf 29139809902597) (lf 1117009263874179124) (lf 29139809902597) (lf 29139809902597)) (node (lf 5436465223) (lf 134705073717260) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 828759097586614280) (lf 2039929) (lf 2039929))) (node (node (lf 1302667) (lf 123154631229526) (lf 108863999836230) (lf 1302667)) (node (lf 8707655931444491223180) (lf 1116998268757917760) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 136904298930377) (lf 138003608715290) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326221) (lf 6493992581253686394892) (lf 3326221) (lf 3326221))) (node (node (lf 12416376981) (lf 116558702215196) (lf 12416376981) (lf 12416376981)) (node (lf 32439015923739) (lf 116555346821204) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731273482311) (lf 1103509463195516966) (lf 57731273482311) (lf 57731273482311)) (node (lf 3522881) (lf 8781541973183208931348) (lf 3522881) (lf 3522881))) (node (node (lf 4228112411) (lf 15435874344) (lf 4228112411) (lf 4228112411)) (node (lf 927851487757353094) (lf 137998105485324) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315742765) (lf 16846143556) (lf 7315742765) (lf 7315742765)) (node (lf 3359091) (lf 720660608143589402) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9740061023700435124228) (lf 126452897726522) (lf 999903582021468198) (lf 9740061023700435124228)) (node (lf 10847144907794660253702) (lf 136347495776308) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12396576851988690042896) (lf 1103486372243030036) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007707) (lf 122054918045704) (lf 1007707) (lf 1007707))) (node (node (lf 5436219409) (lf 15033171979) (lf 127558248497256) (lf 5436219409)) (node (lf 35737416605737) (lf 918844282260521032) (lf 35737416605737) (lf 35737416605737)) (node (lf 15034212558) (lf 137999447359520) (lf 15034212558) (lf 15034212558)) (node (lf 3326231) (lf 101164465553420) (lf 3326231) (lf 3326231))) (node (node (lf 14564139145) (lf 94563771711528) (lf 14564139145) (lf 14564139145)) (node (lf 11732696719070832476190) (lf 737366) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 135805324288199) (lf 138001058758704) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178833) (lf 7010483406417541988374) (lf 3178833) (lf 3178833))) (node (node (lf 53330676293663) (lf 105564659515436) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933703852101) (lf 1103472077786349576) (lf 48933703852101) (lf 48933703852101)) (node (lf 1958094) (lf 134705074225226) (lf 1958094) (lf 1958094)) (node (lf 3441021) (lf 8781415878990712094752) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138821) (lf 1116978478555529244) (lf 891800692518862880) (lf 1138821)) (node (lf 15101075617) (lf 94565114265644) (lf 15101075617) (lf 15101075617)) (node (lf 50032947060803) (lf 134705073684488) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023651) (lf 1103512766159634536) (lf 2023651) (lf 2023651))) (node (node (lf 80999653353768227677749252) (lf 109960491647048) (lf 855785096081817648) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 8456421434) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9003002018649834406036) (lf 138001058545686) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1720444884832141422) (lf 6272559594774731063308) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12013756563) (lf 774704900767809564) (lf 1071984262045827140) (lf 12013756563)) (node (lf 1387172460461588500) (lf 109959619362888) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1153045214430691488) (lf 1130514568150859812) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3244331) (lf 6493929535256949604372) (lf 3244331) (lf 3244331))) (node (node (lf 711654513434574986) (lf 954873077803057192) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033730115) (lf 15301640282) (lf 5033730115) (lf 5033730115)) (node (lf 66527500738633) (lf 138002266783818) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490139) (lf 101165136740374) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 900814492802809900) (lf 7305703376888051138596) (lf 1409359877)) (node (lf 11476983971) (lf 475188) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 1130494775330652172) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 7305631303900850290696) (lf 2007269) (lf 2007269))) (node (node (lf 253969) (lf 116554273030155) (lf 8781623053369664536624) (lf 253969)) (node (lf 97318390292645) (lf 136347898544186) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426882121) (lf 1130493676758532122) (lf 66526426882121) (lf 66526426882121)) (node (lf 3350935) (lf 7453160222693544607756) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670533) (lf 85767947239452) (lf 127558247841872) (lf 117108525670533)) (node (lf 1107989974287270054) (lf 13691076684) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 57731139018789) (lf 101166210834470) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 7305703368091958116372) (lf 3522869) (lf 3522869))) (node (node (lf 121506572181645) (lf 704552) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 125352782151780) (lf 1630279) (lf 1630279)) (node (lf 61030211084387) (lf 1103500668712976446) (lf 61030211084387) (lf 61030211084387)) (node (lf 3457383) (lf 999907978994302998) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1105927) (lf 136348502523956) (lf 8781695104366632828964) (lf 1105927)) (node (lf 125905692565637) (lf 126450683002932) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731143) (lf 1130534357749841932) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988130267224) (lf 101164197117960) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695903) (lf 136348502523990) (lf 1071965575314260038) (lf 1695903)) (node (lf 3288719403) (lf 1026926275271098432) (lf 3288719403) (lf 3288719403)) (node (lf 1117015867454554312) (lf 1130493677161185312) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260687) (lf 8781388846397831544844) (lf 3260687) (lf 3260687))) (node (node (lf 14563942551) (lf 1116978477548617756) (lf 14563942551) (lf 14563942551)) (node (lf 11585104749883086422042) (lf 123159530176596) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 56631493189671) (lf 1130500274902138922) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227973) (lf 122055723450388) (lf 3227973) (lf 3227973))) (node (node (lf 12819112095) (lf 1032232) (lf 12819112095) (lf 12819112095)) (node (lf 1035941177349128326) (lf 138001460928574) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676941) (lf 138004682096708) (lf 15906676941) (lf 15906676941)) (node (lf 3375481) (lf 1044936278955327514) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9731907717) (lf 1138746) (lf 999917875672842278) (lf 9731907717)) (node (lf 26940786663461) (lf 136347898544180) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 1130514567077117972) (lf 1728595) (lf 1728595)) (node (lf 2105595) (lf 999907978054778888) (lf 2105595) (lf 2105595))) (node (node (lf 10805715081) (lf 15301959780) (lf 7969885257028256448574) (lf 10805715081)) (node (lf 11215908654132681310224) (lf 8265096218100487585864) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123160269275294) (lf 1103509462792863776) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440925) (lf 972878683977744396) (lf 3440925) (lf 3440925))) (node (node (lf 972878684649324680) (lf 94565113888808) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 35738356162593) (lf 1117015860944044118) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726941383) (lf 138000521003056) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342673) (lf 999887088273063958) (lf 3342673) (lf 3342673))) (node (node (lf 10625612834976808796176) (lf 900814490588217388) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166948361) (lf 1103475376321282056) (lf 48933166948361) (lf 48933166948361)) (node (lf 974947) (lf 134704670638160) (lf 974947) (lf 974947)) (node (lf 3359103) (lf 7969786161343779700768) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 972878685319921696) (lf 286725)) (node (lf 10805829789) (lf 918828889097732140) (lf 10805829789) (lf 10805829789)) (node (lf 57730333745161) (lf 138001058430984) (lf 57730333745161) (lf 57730333745161)) (node (lf 1007667) (lf 138004279394384) (lf 1007667) (lf 1007667))) (node (node (lf 106507) (lf 105560230330375) (lf 7453277332776530870314) (lf 106507)) (node (lf 57727112241161) (lf 105561572507706) (lf 57727112241161) (lf 57727112241161)) (node (lf 14295916739) (lf 1130531059751780372) (lf 14295916739) (lf 14295916739)) (node (lf 2105581) (lf 1044909887320621064) (lf 2105581) (lf 2105581))) (node (node (lf 1543675923) (lf 1117019160485757030) (lf 122059078811716) (lf 1543675923)) (node (lf 105564995944592) (lf 1117002666804428872) (lf 105564995944592) (lf 105564995944592)) (node (lf 193520556769312) (lf 1103478676735262756) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277089) (lf 1044912086343778316) (lf 3277089) (lf 3277089))) (node (node (lf 50029725442067) (lf 426024) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691389089) (lf 125352782102614) (lf 106115691389089) (lf 106115691389089)) (node (lf 8781695141208057757862) (lf 138000521101360) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539285) (lf 999890386807996438) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335431) (lf 94567328481320) (lf 122056528756768) (lf 1335431)) (node (lf 2885984291) (lf 125355869110316) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385855918090) (lf 1130534357481406472) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056371) (lf 666607516205088776) (lf 2056371) (lf 2056371))) (node (node (lf 112710479126669) (lf 109960491778120) (lf 972878686393663536) (lf 112710479126669)) (node (lf 94569476931722) (lf 15033172026) (lf 94569476931722) (lf 94569476931722)) (node (lf 47834326425623) (lf 1103490770423824406) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248821441) (lf 7305577262904345001996) (lf 17248821441) (lf 17248821441))) (node (node (lf 46732801122323) (lf 774704901304713244) (lf 999917877820325958) (lf 46732801122323)) (node (lf 16577454265) (lf 1008918473160179788) (lf 16577454265) (lf 16577454265)) (node (lf 7181492323) (lf 138003608797220) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 828750302298767380) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236565) (lf 112155958018088) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 8456585306) (lf 15235342531) (lf 15235342531)) (node (lf 13282128667113555558440) (lf 16846143672) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440993) (lf 855766397941694486) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 109960223064116) (lf 101166076166180) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 13422362676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120960038027404) (lf 138001058463756) (lf 120960038027404) (lf 120960038027404)) (node (lf 8121147479) (lf 738665110243147784) (lf 8121147479) (lf 8121147479))) (node (node (lf 647199) (lf 14228185172) (lf 108863999754308) (lf 647199)) (node (lf 103915728511141) (lf 8412634137495366893632) (lf 103915728511141) (lf 103915728511141)) (node (lf 12691792317210438565960) (lf 138001058578458) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260681) (lf 6272613637970259607564) (lf 3260681) (lf 3260681))) (node (node (lf 1252047976952643590) (lf 105563585773596) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1581241) (lf 1117004866230616140) (lf 1581241) (lf 1581241)) (node (lf 130307766132901) (lf 1130512369261789222) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522875) (lf 1044936278552674324) (lf 3522875) (lf 3522875))) (node (node (lf 8117414155484147122316) (lf 8456454184) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98530627489893313900199942) (lf 15436071014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076604459) (lf 134703462531140) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 1071939182068891670) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122439) (lf 112159514787898) (lf 891813892429758502) (lf 1122439)) (node (lf 1026915284114751620) (lf 1026943867054456884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714439) (lf 1130493676355878932) (lf 16040714439) (lf 16040714439)) (node (lf 9445854497302812360888) (lf 1044936277747367944) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3288473613) (lf 737291) (lf 118759604551760) (lf 3288473613)) (node (lf 4228243499) (lf 105561572851776) (lf 4228243499) (lf 4228243499)) (node (lf 12765696388194831515674) (lf 138001058627616) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227925) (lf 7969759128750899150860) (lf 3227925) (lf 3227925))) (node (node (lf 12416458901) (lf 126454307012636) (lf 12416458901) (lf 12416458901)) (node (lf 35738356244527) (lf 9150611997831264501844) (lf 35738356244527) (lf 35738356244527)) (node (lf 108203214755541699262988326) (lf 138000118448170) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227975) (lf 1071978767037874196) (lf 3227975) (lf 3227975))) (node (node (lf 12819095703) (lf 1116987273641361452) (lf 12819095703) (lf 12819095703)) (node (lf 40136939708425) (lf 1130480481410842632) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833871) (lf 134705074192454) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506553) (lf 1071978767440527386) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286731) (lf 136348502523915) (lf 855771895499833376) (lf 286731)) (node (lf 10805813393) (lf 116559775957036) (lf 10805813393) (lf 10805813393)) (node (lf 128107668906121) (lf 137997836648456) (lf 128107668906121) (lf 128107668906121)) (node (lf 111830139851395718072385586) (lf 1103509466550960216) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1155211) (lf 1116998270033264704) (lf 1044936280029069354) (lf 1155211)) (node (lf 57727649128457) (lf 112157300195386) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734814781461) (lf 1103472078725873686) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007261) (lf 1044957168468295688) (lf 2007261) (lf 2007261))) (node (node (lf 10134659219) (lf 136348770959466) (lf 14898823236) (lf 10134659219)) (node (lf 3557187619) (lf 9150593976835685220424) (lf 3557187619) (lf 3557187619)) (node (lf 123710025179297) (lf 138001058660388) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227943) (lf 972854491232206860) (lf 3227943) (lf 3227943))) (node (node (lf 50031738707987) (lf 7114014760) (lf 50031738707987) (lf 50031738707987)) (node (lf 9445602264933595545776) (lf 8456585302) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1908841) (lf 1103512762401538096) (lf 1908841) (lf 1908841)) (node (lf 3490135) (lf 792716002353086486) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597579) (lf 126450682626059) (lf 6494001601647080685604) (lf 1597579)) (node (lf 6644097059) (lf 11543593004) (lf 6644097059) (lf 6644097059)) (node (lf 113263389532298) (lf 1130484879725854732) (lf 113263389532298) (lf 113263389532298)) (node (lf 9224480056518695862450) (lf 7305586267904576503816) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552835717) (lf 13422911560) (lf 891809487940780080) (lf 112711552835717)) (node (lf 26941055131661) (lf 126450951569466) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104419007622332438) (lf 1103500666028621846) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195139) (lf 999880490532110348) (lf 3195139) (lf 3195139))) (node (node (lf 10182981046450943836164) (lf 94568469331996) (lf 1071967769371213898) (lf 10182981046450943836164)) (node (lf 12819259559) (lf 1117004865827684428) (lf 12819259559) (lf 12819259559)) (node (lf 15369789635) (lf 1130534359360454692) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 8560027921910960783380) (lf 3309873) (lf 3309873))) (node (node (lf 1279039888305635348) (lf 116554004594728) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 46734412161093) (lf 9150612004428334268512) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835915977) (lf 138004682702958) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424613) (lf 909809593067536406) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9463472261) (lf 5771788299) (lf 1044936279626416164) (lf 9463472261)) (node (lf 55528894275619) (lf 1008922871206674484) (lf 55528894275619) (lf 55528894275619)) (node (lf 129757137707148) (lf 1130514566540247052) (lf 129757137707148) (lf 129757137707148)) (node (lf 16712130791) (lf 999890385868472328) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 116557293273172) (lf 14899675204) (lf 1187975)) (node (lf 130303739076749) (lf 954868682575216704) (lf 130303739076749) (lf 130303739076749)) (node (lf 136903762026697) (lf 1130514567479771162) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195149) (lf 720652911562194956) (lf 3195149) (lf 3195149))) (node (node (lf 1302679) (lf 900805693153017884) (lf 1302679) (lf 1302679)) (node (lf 34638576115755) (lf 14227783764) (lf 34638576115755) (lf 34638576115755)) (node (lf 1099008066820260004) (lf 1103500667102363686) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375425) (lf 891794095449096212) (lf 3375425) (lf 3375425))) (node (node (lf 2214846487) (lf 15301640232) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 136347898544234) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 134704670638148) (lf 1941613) (lf 1941613)) (node (lf 3309935) (lf 828750302701420570) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122313) (lf 9060433978) (lf 122058140074022) (lf 1122313)) (node (lf 10846892702916925472774) (lf 1117018059967332404) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 53331750395977) (lf 1130500273425743892) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056315) (lf 909801896486141960) (lf 2056315) (lf 2056315))) (node (node (lf 5435957257) (lf 9060728922) (lf 122060287705176) (lf 5435957257)) (node (lf 7449600047) (lf 7822338331533634011208) (lf 7449600047) (lf 7449600047)) (node (lf 14832804045) (lf 1130512368859136032) (lf 14832804045) (lf 14832804045)) (node (lf 3227927) (lf 7969786150348663422988) (lf 3227927) (lf 3227927))) (node (node (lf 12416458889) (lf 10470015004) (lf 12416458889) (lf 12416458889)) (node (lf 69823216705583) (lf 136353669906516) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805726957799) (lf 1103509463463952426) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162443) (lf 693636811356061718) (lf 3162443) (lf 3162443))) (node (node (lf 1318945) (lf 11543199788) (lf 1318945) (lf 1318945)) (node (lf 57730333745223) (lf 1130488177992351752) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503584176538181550126) (lf 1103512763877933126) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3375485) (lf 747685504442744864) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548899) (lf 900805696709787676) (lf 122056528658464) (lf 548899)) (node (lf 123705863938193) (lf 11543429164) (lf 123705863938193) (lf 123705863938193)) (node (lf 1044953874296258696) (lf 134699301863432) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2007251) (lf 134705745477736) (lf 2007251) (lf 2007251))) (node (node (lf 1155085) (lf 954873081225707592) (lf 999917875941277738) (lf 1155085)) (node (lf 58827831894059) (lf 116556688949306) (lf 58827831894059) (lf 58827831894059)) (node (lf 12544308434414017740820) (lf 1103478675795738646) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1810621) (lf 5903624713299868942348) (lf 1810621) (lf 1810621))) (node (node (lf 10403111059) (lf 1106046) (lf 1044953867785797700) (lf 10403111059)) (node (lf 1387172460461703204) (lf 9150611991234194735176) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9445746397716005191840) (lf 1103490771363348516) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3457321) (lf 8560262104693537964044) (lf 3457321) (lf 3457321))) (node (node (lf 85232590957989897410068490) (lf 12885426216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9445602263833815416992) (lf 123152416637018) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500755017) (lf 16845832260) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391835) (lf 8781442895090918227990) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 1138728) (lf 7969759141945038684196) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 11543756844) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 1103472078054785036) (lf 44535388921925) (lf 44535388921925)) (node (lf 958549) (lf 7305604282303086018568) (lf 958549) (lf 958549))) (node (node (lf 7527046280383705464964) (lf 1117004867103031372) (lf 891809488611885104) (lf 7527046280383705464964)) (node (lf 11068532859376786292772) (lf 8456585274) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 66526426882133) (lf 1103509462121775126) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260675) (lf 6493929530858903093260) (lf 3260675) (lf 3260675))) (node (node (lf 10537312389) (lf 10469408796) (lf 122060286918736) (lf 10537312389)) (node (lf 16577454231) (lf 125358016593996) (lf 16577454231) (lf 16577454231)) (node (lf 1876069) (lf 1130500274633703462) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 8781415872393642328084) (lf 3424565) (lf 3424565))) (node (node (lf 86322065875085) (lf 1117009263874179112) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 15033417824) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1117020816129425608) (lf 1130512370872401982) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359079) (lf 1071939182068793366) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074117765) (lf 126452897726516) (lf 1044925280483409956) (lf 11074117765)) (node (lf 55528894308389) (lf 116556688949300) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449747535) (lf 138003608600588) (lf 7449747535) (lf 7449747535)) (node (lf 13872496543863466164312) (lf 792708305771692040) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695883) (lf 126452897726550) (lf 972886383511928902) (lf 1695883)) (node (lf 8707709976289488486540) (lf 12885639232) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101272265) (lf 1130531060154433562) (lf 15101272265) (lf 15101272265)) (node (lf 3162383) (lf 828752500785184780) (lf 3162383) (lf 3162383))) (node (node (lf 14563860629) (lf 9150539909450900865052) (lf 14563860629) (lf 14563860629)) (node (lf 11585104751532957909034) (lf 14227816532) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 61029942616135) (lf 1103512761730449446) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 909808493958610964) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 126452293746728) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 137999716098084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693645) (lf 134705744511044) (lf 7315693645) (lf 7315693645)) (node (lf 3391859) (lf 6493992588950267789338) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740205138888510980100) (lf 7114014727) (lf 891803990382641190) (lf 9740205138888510980100)) (node (lf 10847144907794593103878) (lf 8456585268) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12396644407632502292496) (lf 1130507970007253012) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007675) (lf 1044909887320522760) (lf 1007675) (lf 1007675))) (node (node (lf 9731940489) (lf 15033524320) (lf 130856783380590) (lf 9731940489)) (node (lf 91880723694654925561987088) (lf 112163608428616) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123160269275294) (lf 1103500666699710496) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195163) (lf 891813890684928012) (lf 3195163) (lf 3195163))) (node (node (lf 828750302433935496) (lf 1008900880973791272) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953575583) (lf 1026943867054456918) (lf 12953575583) (lf 12953575583)) (node (lf 128108608413863) (lf 1103486374122078256) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211601) (lf 7305631311597431685142) (lf 3211601) (lf 3211601))) (node (node (lf 53328528777233) (lf 9150449846254446313516) (lf 53328528777233) (lf 53328528777233)) (node (lf 57729796874309) (lf 1130493675550572552) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040902862) (lf 138003609108554) (lf 16040902862) (lf 16040902862)) (node (lf 3473789) (lf 828759099197227040) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204357) (lf 1116978478823964700) (lf 7969885240535582031904) (lf 1204357)) (node (lf 123708011454609) (lf 11543461932) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829979623499) (lf 138003608567816) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 1130534363923857512) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 1008916276754251848) (lf 101166881472560) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 126450683035706) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1098997070630109332) (lf 1103486372377247766) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 14093884496544902529086) (lf 6493920523659648335884) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14161240211) (lf 85765396955164) (lf 972886377069412422) (lf 14161240211)) (node (lf 12416606375) (lf 136352864600136) (lf 12416606375) (lf 12416606375)) (node (lf 1859683) (lf 134701180911652) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 999881590580625428) (lf 3260715) (lf 3260715))) (node (node (lf 86871888846986) (lf 109956934729768) (lf 86871888846986) (lf 86871888846986)) (node (lf 5033746499) (lf 126450951569498) (lf 5033746499) (lf 5033746499)) (node (lf 66527500738601) (lf 16443179088) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539291) (lf 972878684648833046) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483101701) (lf 94567328989228) (lf 7453277329477995986980) (lf 2483101701)) (node (lf 12013854883) (lf 136347495383092) (lf 12013854883) (lf 12013854883)) (node (lf 59928820162629) (lf 1130496974353940492) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007253) (lf 720650712538939400) (lf 2007253) (lf 2007253))) (node (node (lf 647185) (lf 1008922873824018516) (lf 1044957171152650288) (lf 647185)) (node (lf 97318390292621) (lf 900825484362317888) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287332425) (lf 1130494776270176282) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 675616915288408076) (lf 3383707) (lf 3383707))) (node (node (lf 954848892909928580) (lf 85769020981276) (lf 130856782774352) (lf 954848892909928580)) (node (lf 1107989974287270038) (lf 1117004865827848268) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 107598678076773038304280644) (lf 138001058676774) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 8781442893991406600212) (lf 3359035) (lf 3359035))) (node (node (lf 6936696433977169445004) (lf 8456421416) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47834058006599) (lf 136354743648356) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030211084363) (lf 1130522266477199422) (lf 61030211084363) (lf 61030211084363)) (node (lf 3228009) (lf 8781541974282720559126) (lf 3228009) (lf 3228009)))) (node (node (node (lf 73735) (lf 136348770959412) (lf 828755801064947750) (lf 73735)) (node (lf 94569074278532) (lf 704564) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198023) (lf 1130485979774369812) (lf 13893198023) (lf 13893198023)) (node (lf 136905775456473) (lf 891813890416492552) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 927828394321723526) (lf 136348770959446) (lf 111063023091786) (lf 927828394321723526)) (node (lf 3288719399) (lf 125357211287616) (lf 3288719399) (lf 3288719399)) (node (lf 50033349713947) (lf 1130494776672829472) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 828753600296828940) (lf 3293455) (lf 3293455))) (node (node (lf 12416376969) (lf 10469720092) (lf 12416376969) (lf 12416376969)) (node (lf 12953559213) (lf 9150593983432754987092) (lf 12953559213) (lf 12953559213)) (node (lf 65428391780423) (lf 138001058709546) (lf 65428391780423) (lf 65428391780423)) (node (lf 3260741) (lf 1071938082557263892) (lf 3260741) (lf 3260741))) (node (node (lf 14966595743) (lf 918828887084269612) (lf 14966595743) (lf 14966595743)) (node (lf 1646665) (lf 138002266234954) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 1130514570432561222) (lf 15906676909) (lf 15906676909)) (node (lf 3408249) (lf 999903581216161818) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13490004101) (lf 136348502523962) (lf 1071978768245833766) (lf 13490004101)) (node (lf 22542605918217) (lf 105559156588602) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839167571) (lf 137998642053140) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 8560181037701221892104) (lf 2056429) (lf 2056429))) (node (node (lf 11879456905) (lf 125353386295396) (lf 8560262132181328658494) (lf 11879456905)) (node (lf 106114751766673) (lf 116561655005256) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966964382) (lf 1130534359092019232) (lf 14966964382) (lf 14966964382)) (node (lf 3490077) (lf 122058139861004) (lf 3490077) (lf 3490077))) (node (node (lf 972878685320429704) (lf 11543085096) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 175926223028272) (lf 123153758814294) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143297191) (lf 1103490772168654896) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375445) (lf 6493992586751244533782) (lf 3375445) (lf 3375445))) (node (node (lf 10625756950164884652048) (lf 109962706092076) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729259970569) (lf 1130496974085505032) (lf 57729259970569) (lf 57729259970569)) (node (lf 974931) (lf 138003205521488) (lf 974931) (lf 974931)) (node (lf 3383707) (lf 8781442900588476366880) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 9060024331) (lf 122058140024864) (lf 548869)) (node (lf 106113677910173) (lf 112161729380396) (lf 106113677910173) (lf 106113677910173)) (node (lf 128107668906183) (lf 1103486371437723656) (lf 128107668906183) (lf 128107668906183)) (node (lf 811091) (lf 134706147213392) (lf 811091) (lf 811091))) (node (node (lf 221195) (lf 12886007872) (lf 7969786166841337839658) (lf 221195)) (node (lf 26940786647049) (lf 1035937872303685690) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916691) (lf 1130534358286712852) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 1071931485487497224) (lf 2105565) (lf 2105565))) (node (node (lf 1812111379) (lf 126452897923174) (lf 1044943972181000260) (lf 1812111379)) (node (lf 12886352016) (lf 109959619199048) (lf 12886352016) (lf 12886352016)) (node (lf 193520556703776) (lf 792723702625468452) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326241) (lf 891789697402585100) (lf 3326241) (lf 3326241))) (node (node (lf 50031738724379) (lf 136347495333928) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691323553) (lf 15435874390) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076843046387410583718) (lf 1103500667773452336) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359063) (lf 6494019608349008805910) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597575) (lf 109960223064104) (lf 1071944679627030560) (lf 1597575)) (node (lf 3422855203) (lf 9150611975841031946284) (lf 3422855203) (lf 3422855203)) (node (lf 99740291233317385788735498) (lf 666609718516678668) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 7305577260705321746440) (lf 1859795) (lf 1859795))) (node (node (lf 112711552868493) (lf 13422362631) (lf 122058140155952) (lf 112711552868493)) (node (lf 11476942986) (lf 125351439925306) (lf 11476942986) (lf 11476942986)) (node (lf 12618104419557713788998) (lf 1130512368188047382) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141303889002688) (lf 7453151215494289850380) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 46732801187861) (lf 7084324429206577840156) (lf 8560262136579375169606) (lf 46732801187861)) (node (lf 12416508055) (lf 1026932871938097228) (lf 12416508055) (lf 12416508055)) (node (lf 6913024067) (lf 1103509463061299236) (lf 6913024067) (lf 6913024067)) (node (lf 3211569) (lf 999887088138846228) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236557) (lf 1026932871938015272) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 16643981402) (lf 14161633475) (lf 14161633475)) (node (lf 13282196222757367775272) (lf 134705745166440) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3490145) (lf 7969849206241004863510) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483200005) (lf 109955995041803) (lf 909828290805055524) (lf 2483200005)) (node (lf 1351717) (lf 112157300195380) (lf 1351717) (lf 1351717)) (node (lf 129756131049612) (lf 1130507969470382092) (lf 129756131049612) (lf 129756131049612)) (node (lf 8523800679) (lf 828753600028393480) (lf 8523800679) (lf 8523800679))) (node (node (lf 647215) (lf 14228217940) (lf 111063023042628) (lf 647215)) (node (lf 97318390243469) (lf 112163071557696) (lf 97318390243469) (lf 97318390243469)) (node (lf 12691900407449987481672) (lf 1130507970409906202) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3293449) (lf 6493974566855176880140) (lf 3293449) (lf 3293449))) (node (node (lf 1252047977422446598) (lf 9150449837458353291292) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 16711688377) (lf 1008922871206690900) (lf 16711688377) (lf 16711688377)) (node (lf 1099008067021611234) (lf 1130514568285077542) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3277119) (lf 891794094777991188) (lf 3277119) (lf 3277119))) (node (node (lf 8117414157133615890572) (lf 1026943867054456872) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217785703672605851654) (lf 1117019159881777254) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261609034) (lf 138001997414468) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457387) (lf 999917874599100438) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1237127) (lf 116553870163979) (lf 909828290939273254) (lf 1237127)) (node (lf 125355869642884) (lf 15033172020) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040845519) (lf 1130494775867523092) (lf 16040845519) (lf 16040845519)) (node (lf 9445854497302812229816) (lf 855758701360300040) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5435957261) (lf 1138778) (lf 14899675216) (lf 5435957261)) (node (lf 7449468971) (lf 136352327729216) (lf 7449468971) (lf 7449468971)) (node (lf 15101305045) (lf 1103486373048336416) (lf 15101305045) (lf 15101305045)) (node (lf 3277077) (lf 8781415867995595816972) (lf 3277077) (lf 3277077))) (node (node (lf 12416360585) (lf 10469851164) (lf 12416360585) (lf 12416360585)) (node (lf 69823350956091) (lf 1026937271729553492) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407277777123) (lf 1130522265135022122) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260743) (lf 8781695095570539806740) (lf 3260743) (lf 3260743))) (node (node (lf 14966579351) (lf 864785690750566444) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852103) (lf 1130484879457419272) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324303) (lf 138003609075782) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539321) (lf 828752502127362080) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548875) (lf 9060728843) (lf 891800691847757856) (lf 548875)) (node (lf 12953329821) (lf 9150539918246993887276) (lf 12953329821) (lf 12953329821)) (node (lf 127557845983430) (lf 1103490769484300296) (lf 127557845983430) (lf 127557845983430)) (node (lf 2023669) (lf 1044953869060997208) (lf 2023669) (lf 2023669))) (node (node (lf 1269899) (lf 105562176995392) (lf 8781505956480817807402) (lf 1269899)) (node (lf 10920940892388331929636) (lf 13690830906) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 48933972254741) (lf 1130493676490096662) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007229) (lf 1071978766232567816) (lf 2007229) (lf 2007229))) (node (node (lf 10403094675) (lf 16644104312) (lf 127550328799300) (lf 10403094675)) (node (lf 3557187603) (lf 1008916276150272072) (lf 3557187603) (lf 3557187603)) (node (lf 141302345490593) (lf 1103486373316771876) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260711) (lf 122055186579468) (lf 3260711) (lf 3260711))) (node (node (lf 85231410240267290920763402) (lf 475176) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9445602264933595545760) (lf 16643981398) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66527500755045) (lf 1130534360165761072) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178841) (lf 7305703369191469744150) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335443) (lf 327687) (lf 828753601907441700) (lf 1335443)) (node (lf 3422904355) (lf 1116987273641803820) (lf 3422904355) (lf 3422904355)) (node (lf 112163810721930) (lf 1130485979237498892) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007157) (lf 675614716265152520) (lf 2007157) (lf 2007157))) (node (node (lf 112711552966797) (lf 1117002667811340360) (lf 96762392510512) (lf 112711552966797)) (node (lf 59926672416811) (lf 15435874362) (lf 59926672416811) (lf 59926672416811)) (node (lf 1777753) (lf 1130522263792844822) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 8559955859918876213260) (lf 3219847) (lf 3219847))) (node (node (lf 10537312403) (lf 9150359765465805717532) (lf 8560262138778398425162) (lf 10537312403)) (node (lf 12819259543) (lf 13690945612) (lf 12819259543) (lf 12819259543)) (node (lf 15369789603) (lf 1103475378334548006) (lf 15369789603) (lf 15369789603)) (node (lf 3326257) (lf 828753600833699860) (lf 3326257) (lf 3326257))) (node (node (lf 1279039888305586188) (lf 1008922871206674472) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55530505183301) (lf 126458870415456) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835899593) (lf 134702925643838) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457381) (lf 82468741349398) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000343173) (lf 9060433972) (lf 1071957877390688292) (lf 10000343173)) (node (lf 29140078370853) (lf 1026937269984591924) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695823) (lf 137998105182220) (lf 1695823) (lf 1695823)) (node (lf 2040055) (lf 765686708007419912) (lf 2040055) (lf 2040055))) (node (node (lf 1302673) (lf 6040502283) (lf 127555697705028) (lf 1302673)) (node (lf 6936768500368374268044) (lf 1008911876090413120) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564368585) (lf 137999044706330) (lf 14564368585) (lf 14564368585)) (node (lf 3244301) (lf 999887087601975308) (lf 3244301) (lf 3244301))) (node (node (lf 10805764245) (lf 109961632350236) (lf 10805764245) (lf 10805764245)) (node (lf 34638576115739) (lf 1117009263874195540) (lf 34638576115739) (lf 34638576115739)) (node (lf 1099008067021611172) (lf 134705073930278) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3408193) (lf 7969885233938512265236) (lf 3408193) (lf 3408193))) (node (node (lf 4228128799) (lf 1117018059967332392) (lf 4228128799) (lf 4228128799)) (node (lf 127007083520195) (lf 16644030584) (lf 127007083520195) (lf 127007083520195)) (node (lf 7315742821) (lf 138003205521476) (lf 7315742821) (lf 7315742821)) (node (lf 3342703) (lf 7010483408616565243930) (lf 3342703) (lf 3342703)))) (node (node (node (lf 40134925950981) (lf 6040272907) (lf 1044936279760633894) (lf 40134925950981)) (node (lf 88859811084653856798556166) (lf 15435874356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750363153) (lf 134702523645972) (lf 53331750363153) (lf 53331750363153)) (node (lf 1040507) (lf 74772159954952) (lf 1040507) (lf 1040507))) (node (node (lf 3288604689) (lf 8456454155) (lf 1044953873154637912) (lf 3288604689)) (node (lf 1450033) (lf 8265060189303468556360) (lf 1450033) (lf 1450033)) (node (lf 14832803997) (lf 1130514567882424352) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 8781442889593360089100) (lf 3277079) (lf 3277079))) (node (node (lf 14563942537) (lf 94561892663336) (lf 14563942537) (lf 14563942537)) (node (lf 69823216705567) (lf 14228111444) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407277777095) (lf 1130534359763107882) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195211) (lf 999883789738131478) (lf 3195211) (lf 3195211))) (node (node (lf 35736342749213) (lf 1116987273641410604) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933166964745) (lf 1103469878763061256) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040902862) (lf 1130534361642156102) (lf 16040902862) (lf 16040902862)) (node (lf 3391869) (lf 999890387479085088) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918820095219302428) (lf 1044923081460056096) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 1116987273641639980) (lf 123708011454621) (lf 123708011454621)) (node (lf 127557845983368) (lf 137997836746760) (lf 127557845983368) (lf 127557845983368)) (node (lf 2007219) (lf 130856782831726) (lf 2007219) (lf 2007219))) (node (node (lf 42333143965709) (lf 109960223178824) (lf 8781623050071129653290) (lf 42333143965709)) (node (lf 90067113590792198824411146) (lf 704570) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12544308436063486509076) (lf 1130500273559961622) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 9445858999802391134396) (lf 6051198665889813790732) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 12013723795) (lf 1032203) (lf 127558247841860) (lf 12013723795)) (node (lf 1387172460461703188) (lf 126457259802696) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1153045214564941984) (lf 1130512369127571492) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162411) (lf 1044957168736731148) (lf 3162411) (lf 3162411))) (node (node (lf 87421711769747) (lf 1116998268757737512) (lf 87421711769747) (lf 87421711769747)) (node (lf 1597507) (lf 15033172058) (lf 1597507) (lf 1597507)) (node (lf 66527500754985) (lf 134703463465030) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440987) (lf 101165136642070) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 136348502523944) (lf 828759099465662500) (lf 1089541)) (node (lf 12013838499) (lf 1116987274044571692) (lf 12013838499) (lf 12013838499)) (node (lf 59928820162635) (lf 1130493675819008012) (lf 59928820162635) (lf 59928820162635)) (node (lf 958517) (lf 693629114774667272) (lf 958517) (lf 958517))) (node (node (lf 7527046286980976582794) (lf 116557292945492) (lf 8781541988576371720240) (lf 7527046286980976582794)) (node (lf 11068532859376786292748) (lf 16643981370) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 53332287348809) (lf 1130534358420930582) (lf 53332287348809) (lf 53332287348809)) (node (lf 3285391) (lf 675616914483101708) (lf 3285391) (lf 3285391))) (node (node (lf 14295474325) (lf 864776894657544220) (lf 1044953867785797712) (lf 14295474325)) (node (lf 16577257623) (lf 9150611993433217990732) (lf 16577257623) (lf 16577257623)) (node (lf 59930162520101) (lf 101166210785318) (lf 59930162520101) (lf 59930162520101)) (node (lf 3473717) (lf 828759098391920660) (lf 3473717) (lf 3473717))) (node (node (lf 121506572230797) (lf 123151745466408) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926681079912863791333380) (lf 126459138850916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355080093896) (lf 1130514569895690302) (lf 136355080093896) (lf 136355080093896)) (node (lf 3408231) (lf 891795194960723990) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074183301) (lf 1105972) (lf 999917875538624548) (lf 11074183301)) (node (lf 55528894341157) (lf 123151745466420) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 1103509461450686476) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264583272) (lf 7305703361494888349704) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302663) (lf 1106006) (lf 122059079745606) (lf 1302663)) (node (lf 8707709974640019669132) (lf 123158187999296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16711950553) (lf 1130534358689366042) (lf 16711950553) (lf 16711950553)) (node (lf 3211535) (lf 7969732107153134878732) (lf 3211535) (lf 3211535))) (node (node (lf 10805764233) (lf 1008892084881113116) (lf 10805764233) (lf 10805764233)) (node (lf 11585104751532957909018) (lf 8412724220483030745172) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 61029942616103) (lf 1130534359494672422) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178821) (lf 8781559987581718446100) (lf 3178821) (lf 3178821))) (node (node (lf 10805829787) (lf 868392) (lf 10805829787) (lf 10805829787)) (node (lf 1035937878814244998) (lf 137999850315814) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693613) (lf 138004279394372) (lf 7315693613) (lf 7315693613)) (node (lf 3506547) (lf 828753601236353050) (lf 3506547) (lf 3506547)))) (node (node (node (lf 79791760605864921497911300) (lf 9329000506) (lf 91264834371622) (lf 79791760605864921497911300)) (node (lf 15503515811) (lf 16643981364) (lf 15503515811) (lf 15503515811)) (node (lf 12396644407632502259728) (lf 1103490770289606676) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007725) (lf 891787498379329544) (lf 1007725) (lf 1007725))) (node (node (lf 10805715085) (lf 1117015861950873696) (lf 1071984267011932264) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 9150503904843137646664) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15034212510) (lf 134705073881120) (lf 15034212510) (lf 15034212510)) (node (lf 3244315) (lf 909828289194442764) (lf 3244315) (lf 3244315))) (node (node (lf 972865490509791368) (lf 1026915279751708712) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12886466718) (lf 1035951066443415638) (lf 12886466718) (lf 12886466718)) (node (lf 131407143526599) (lf 1130507971886301232) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244369) (lf 720658409120333846) (lf 3244369) (lf 3244369))) (node (node (lf 53330676293661) (lf 7527172396562072010796) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120437257) (lf 1103473177297993736) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040902862) (lf 1103509465611436106) (lf 16040902862) (lf 16040902862)) (node (lf 3506557) (lf 792721499911225376) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335429) (lf 85770967695388) (lf 999907979665391648) (lf 1335429)) (node (lf 8265006124671624773776) (lf 8412724198492798189612) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 58829979607107) (lf 1103509461182251016) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 5460866824533992112136) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 1026930675263766600) (lf 891813893100847152) (lf 81000834017446539126980612)) (node (lf 94569476931722) (lf 7114276922) (lf 94569476931722) (lf 94569476931722)) (node (lf 1098999269653364884) (lf 1130507970141470742) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1720444884832141374) (lf 828743704692031500) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 7748434236364146507923) (lf 918820090991149084) (lf 122059078893638) (lf 7748434236364146507923)) (node (lf 12416606359) (lf 13422805064) (lf 12416606359) (lf 12416606359)) (node (lf 6913040483) (lf 137999715794980) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 6272586620770541846548) (lf 3309867) (lf 3309867))) (node (node (lf 85772310036618) (lf 1026930672914726952) (lf 85772310036618) (lf 85772310036618)) (node (lf 5570617411) (lf 15435874394) (lf 5570617411) (lf 5570617411)) (node (lf 57731139051561) (lf 16845832272) (lf 57731139051561) (lf 57731139051561)) (node (lf 3318163) (lf 122058139942934) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 11543863340) (lf 7969786163542802956324) (lf 4630585349)) (node (lf 15235080355) (lf 105560230330420) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 1103478675124649996) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 7969714090555602108424) (lf 2023543) (lf 2023543))) (node (node (lf 253963) (lf 1026937272333533268) (lf 104465953226814) (lf 253963)) (node (lf 103915460059301) (lf 8265042170506912530496) (lf 103915460059301) (lf 103915460059301)) (node (lf 66526963769429) (lf 1130496975293464602) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 8781325796003048243212) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 10469457948) (lf 1071984262045827152) (lf 1237015)) (node (lf 1107986675349635222) (lf 112158642618444) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 107598678076773038304280612) (lf 1130507971215212582) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 101165002424340) (lf 3391803) (lf 3391803))) (node (node (lf 8117288054694580748428) (lf 126450683035688) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630687899719) (lf 15301853284) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030211084331) (lf 138003609010238) (lf 61030211084331) (lf 61030211084331)) (node (lf 3309929) (lf 909809593470238742) (lf 3309929) (lf 3309929)))) (node (node (node (lf 188423) (lf 9060728884) (lf 828759099599880230) (lf 188423)) (node (lf 125355869642914) (lf 136347495612468) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972619) (lf 1130488178797658132) (lf 14966972619) (lf 14966972619)) (node (lf 141303956185305) (lf 101164197216264) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1187857) (lf 9060728918) (lf 122059348181066) (lf 1187857)) (node (lf 4228259887) (lf 126456722931776) (lf 4228259887) (lf 4228259887)) (node (lf 1558312547387064394) (lf 1130496975696117792) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3326223) (lf 6494019602851450667020) (lf 3326223) (lf 3326223))) (node (node (lf 14563860617) (lf 123155772080156) (lf 14563860617) (lf 14563860617)) (node (lf 12953559197) (lf 1008922873220038740) (lf 12953559197) (lf 12953559197)) (node (lf 61029808136231) (lf 1130507971483648042) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342661) (lf 999917874464882708) (lf 3342661) (lf 3342661))) (node (node (lf 10671579287) (lf 1008900880973856812) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 16846143605) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906480301) (lf 134703462613062) (lf 15906480301) (lf 15906480301)) (node (lf 3424633) (lf 891797393312874522) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13490069641) (lf 136348770959418) (lf 828759099868315690) (lf 13490069641)) (node (lf 57727112241189) (lf 105560230330426) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107603027) (lf 1103500665894404116) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 999910177078067208) (lf 2056413) (lf 2056413))) (node (node (lf 11879587985) (lf 15436144742) (lf 1044957172092174398) (lf 11879587985)) (node (lf 105564995944592) (lf 9150539933640156676168) (lf 105564995944592) (lf 105564995944592)) (node (lf 1843297) (lf 1103473179177041956) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 1044936278015803404) (lf 3178785) (lf 3178785))) (node (node (lf 972878685320413320) (lf 1116987273641295912) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 175926223028256) (lf 125351439925334) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805189808295) (lf 1130512369932877872) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391829) (lf 828752501456273430) (lf 3391829) (lf 3391829))) (node (node (lf 10625756967207516225564) (lf 900814491930394668) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 57730333810761) (lf 1103478674856214536) (lf 57730333810761) (lf 57730333810761)) (node (lf 974899) (lf 16443490384) (lf 974899) (lf 974899)) (node (lf 3408255) (lf 101165807730720) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p34331 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c470446b78d6e1bbc0a0522192de34b46ab822323a6023413386810cfa0bbc16882a7005e47fc66b80872442486c0778cfd070a36b2910d1d3011a0a9c0129213089e1f0c06e521b85ba018406486d90d661c34136496f8f8625ba8fad1f50e1125be8e98267058e363c9108c2512de0a048e78d5692df474c90d8cfd2446335c9108c2500ba099c1638d8f058235bc16d92250d561ba438491ef1aae0ccc65b896f244f07440a05225a3a6099c1638d8f2442309407582c11ade0b6c154872505ea0de41bb5223836647f2910d21b19fa05b46d6521f8b56098a8c2c2f5230a09b290ec7e90e11486e0f691d304ce0b1c340867b06ee0d141ca51f38fd61bd28e9d1f304ce474c90cc6810cfa0b5416c921581224852909c2670d0219f406580cf06ee0bf490982d5242f0b6490ac235054d484e13380cf06ee0bf46c7837901a2032c15486810cf6029c07b80f5085a382467e8395184a37e48f8832100ba022c6ab82dd0502478a908c45f09f9483e3f48760a41b1bd4905c7eb0dad48260ed838706ed099e1338daca40f1aac37f81fca3b71a0433d91daa40b0ddc06e8379089e480e0fd80c923ca1bfa8fec08f033947868f081a7011a316a395c6250c32019c034833e84cf0e141338d8f07060ddc06782fe870b076c1c2837684cf45c46b78267055634b41568c5b00aa023416d8cfd23e24804612872b034602c4067819d06460c8466b8cb71aae042411491fc8e571f0c16d837706420de43958d56a403015404686810cfe03d412e80b1005e059c0e091ff83c225ca395c28101de47c40fd87050d6e1cac17d51fd80c20a040a0826d23f71bbc3e5870ea3f3050403991f78dd247d63f486be8f6b1c04371c7eb0dc5099e8f98dad0706363c13387b504be34b413d83211aad47ce3e18376a3a70e0c6d6517181220a8a4b7c1030212474a412c09322e1208635c871084cf099c3e1c1e91c31099e1338376852b1ffc3f887c284cf36b41bc897b12de20941518d6f052a208441182670706363c8f18e08a39b03e418147278e22032435c86dc84cf1c9c66b81d12399097e12f801f04cd1c9e8f88cfd039202fc05d87b5144a023c0ce81a10362068c0d9801d005e040c6438c5b0082026c36686cf0d5e1acc39386e523e609846968255025547ce8f88cfd0392030c05d837706f20e1c17a8d8ea3e307240e581cd19ae32dc8f5c08f23d5030606180c123df08a413651ed89fa38628e6d1cd196d47ae08a81a0a3d30bd48f3c0c90e4a47963f486d4a3c703cc17a87250d561b54064845108a647728f0c1a3034a069c6438c5b23bf014c05851dd9bde46246fc51d580ca47723dad1d50cf6186430887b5069219923dad1d50f6a19846d651d597c2475451951dd8d0219ec040817302de033c8edc0fd23af0e541bb51d586c619b43da84af0b1a28d4320869d23a3453432a47b58cfa1884308854723aa1ed48e885a913fa384c33e86210c22475c6f7806b07ae15348ecc021006609728ebc3e11bb547563da8a32a3a725cc66b51d197c216bc51946bd8ff61af43f6c7ed0cf12f8633e86210c22151a3dad1cd0f6928ae07e8302942719fc3118611093125ce04781a08f6b473c70986210c320d8c65b87b51c3a160c4b984a31c3237bc0f489ff88c613f24b9ca130b2e25ca3daccb71c262f84336858d229e28c48e889ff0b5628ac29286430cae1f6c35e87b50ac2128c50c51d19c2612ec50c514f8c82453a8e7c3211b5947361918daca397036c1bb51c98c7a13b424c51aba3561cf211ec23d047e18b28cec35f09e246728e3c0a5089906b60c381aca38b19048d751a5a34a1cf28e1c7dd23831fc439951bf8d561dcc23951bd8c960efc25351bb83d20dda8dcc64f0c721a8c1a38666a36f08dc01a474d8d7a1d328dac5050c6a11f43d28781092546ce281877f0fe21e8a8d8c1ed026e07028d7c66f0d3d46b63fd91ab8ffa1cc28d4c317047319e411c8734a34f18c432c47818fc21e023c9c7fd0f2546963fe87daa347129c8d0c77d0f0f1ff43c346fb8df6467e3f08734a33b084c05281c2a33713b48ccc5db0885465e32a91958a06464e3ef87e10f49464631d85470d2212628c7c635096611f4248518d812208d4150518b88c645b2214c3a108514626049845d074210c2335c6a10cd5461e17b91858e121fa43925183819e034427a518186ba1a5a8bfc06b07a545f63b3917b8f961bba8bcc3d50ad315a42b9862ca2ef035406c80348f5b19e43d682398fc21fca11bc237047218b28bac06b08ba0f4a8b9c093183a45c622f8430a2df119c06e4f1d9ebe3c742518f50a2db077427a516b8d4619aa8b4c64d0cd1459e274844ca2cb033406b821ea2c7019407e8080a2c303fc1c483068853024c22e842889ef19ec33f851a89e713dc06d84f2a2bf19e41be87ef0fe21d3a8aec4f106c21a5a8adc673083a17448acc4df0cf21e4c8abc7fd0fd90a7e11d829ea2ab18c432b853f0fba1eae3f887aa8c2b188c30a85df09d21a5a8a9c62b0c3a077c0f0833ca2a318c4320866f0b0e162c2c685e1229f195c34e914d8fb6452e3fe87fa833704740cd5147a28e45265ad84b516f1451e25c84bf16994516242848700692b4e2e989d6957f19cc24084de957b2af425c84bb157d2af655e84c3159d2b0e5698ad9096e2b0a32ac6310ca9) (ReplayFast.packedGroup 6 0x4aec3594823a53e32240e58c8a8d6f072466f81cb039a32fc8f58c928d6725e42a886af8b16462493f45e98f860b740309171064628d441182810d5e05b40b28beb17fa2f9c0448229020a050437787cb246a17a2357c82305021f0c8b891d70d6e2ff435986ae8d6f208c13d91d7146a1f0c19182dd00c245c40b389291a06323c63280890452041435b85e8925345c44948089010a480461e4929a3ae1f0c19182dd00c245c44948c932496050437787cb0db6494c064492980a205cc308867f0c46059c24d92b723ae28d43e1832305ba01843408229240209740e3802b005e067c2f487cb0dde4ae46578c5d1946123c61781ab12514ae60a08109020a317a2f4c0610db61c3c06485e904e94ade411827b23ae0a04177832300c245c4340867f1916337c5f892b719b602240b38c61020a0504374920104ba1fa461981c7005600bc3658041033e026c0d48cb8a54303bc6794823946a1f0c16e826900c2188430c897912f6208c2c585e723124a4495e92a101de05b42e28cee8e2f1fa438b529da5724a7461e46b388b2116c95446af80c21f0c170808901921b64359870d0dae1abc38c82290532171496292a8a4ab162c92a52cb9ac646246b052c980c20b84916521b81220a9c110921aa58f08a4962c55f04e94b0e3ec870ca583050464952bf81d603945f252bd81d64a842e28c12a57709ec1408bf4a5730acc1568d02a56f1a0433f801d009a014402791ff243230cc0e18cdb18c232e40d482b304f6246a95ac703255f1f6436152a998264624608529b80c20a0494d4c918646087495a92af19224aa40e6838519b94ad60418087011232f469881e124bd4abe07792af19b94aa610e8c9100be1f0c95882e101921b6435986ed25524ace02f8140a563116422d8d47231235120a4c05f0192484c0a452af81d605b45fc52a98206042495452ad81e603228d5c31523560d5a955c7fd0e794aa68ff8cbca54f46246f052a581de03ac5f852a38c6e0c548e18656a54345c407780eb19be05b45fe529f839a074465c529d855630da94dc03b00e54a663998314a52f189430c8385067d4a566a3855f1bb94a4e3f586cca523479c17b528f997a33342af91891995455e306867922ae1f4a35ec6bd0d3d4a366f089ff1c014a2e02a80b0a513032436c86b30e1a09ca943c7eb0e314a1610b8394a5070184930528183162aba93fcd47182649840759186a4fb1b543f486caa4f7023402680b0a4f31a0433f815724ef05440e047618d0219fc026804f03891aae01c86b900ee09bc35f80150d561d841e3523f88b2116c6ee46bb8ed6032435d86de8d731c2438886ab0d721afc3b4923ea4eb1b640645273a46a0b8491c8cbf1ac22ff422d8b9f155e062c938c0c90daa1b6435586b30d7e1d9491fd23f00ed49be06483c70db249b63ec8764a4d70b04151526980c2018c6a2526781120b84933845517822e7c557829305ee1c9435586d50e120324930818b1979499e6a58de124c2116c38886b90ed20f1c1ce92111be1499611082a6a4c70c8c6d25261845209ba92fc973005e0a9a92ec06104da47bc11082a71ab5496e9118ce0a4b3116422d92579b0246246bf5255945228b42f18a34930346246f3421d930248648b88321043a3572929c4551ac9492e081810923fe32fa10ec3210d0219ec10e839524960dda6b9c109248d08766b987c313020c8490c81db06ee0ccc10e8c44a4a3275c149898ea49f01cc0018140907b03cc22a9244843b326c034924f03a2017c07282ad06f20b9c044883d043a03742279244843b034410e84f91b4920f6049883d0b8a366a927ccc5249b083c8fe4d73864235ca4c0c3211302492e0f48da4a493484c06452479c260322921c7d90dd948f65748ae10bc62b7a909c6ed0fb21b62709c6b70db526064c08e1304660154046896f00d21f0c340867b06ee03741bc83950666488c90982a9247209e49218d73089e01a43108619247a16041e880811936017c923523d846601a491e8c9b00be113c923c2e1246a491606486dd05f21cb635c872ca487326c0e88cc4a4830744659523f800e0f1a91ed21f010148ee2e28ca8a473021c0448cbea46b03cc0758c16a42708cc02a825c9c2702344b780690f861a0433d921306ee0de4190833313020e5406e92231c2648d46ae8c9b1ae6331417381d1010e113c02f91e901e6367a91acd73246a343291bc08d0372477a91ac2ab1ab9473e3f486e89c270c848e7804d1c2548ce12a89e2a463017c01e80e9245f01cc912c0c923cb479435f521383d247c61908da4a3af03bc0798cf2a3a70c846ae51cf8d0219f4046896f05a219ec1bb832113020e5410780b09c2734346d6cd73050e30124c0c6810cf6033c07b91d692f325ec4c085e312f125be11d82a68f87473c133427fa41e1bfa133c96f1a5a474c909867f0c4618446ab826704fa09ec13f8c251b5a363c70e8065009a0204904840b081a05740b38cfd1bb637bc7098499196e321c70484f7094614042478b4684cf25bc6968d570446018413382a90f8602ec06181c923e233f49048d8f06ee48861bc91848f8725bc6968d57044601848e9808d2426099c9108d8f057a35bc04482e3244a1f0c1bb838304da1c343ec872b0db2037422780c8a45b0324915c6d924531acc38691eea44b48846c7920919fa)) (q (ReplayFast.packedGroup 6 0x1a7e0eb8973003a00bc911924b0c4a1864154929f04ba4a74684920901fe0cf41a282fe8c2307bc04789d7048e184439a81d712e6488c017873f14ea093c51846118d3e18c44eb828b050e07bc03692f10fbe1f843a889eb0c2224a41a28a39147e27c61b3837c93d7275c145869f0c624bc43ef87e10ea20a1c12381ef2496023c03681ed03ae2b6c4b99223005e1cfc94f89eb049e0e0451f92530712356a4f5c1ef011e091c0eb922312e600bc39f806d13ae492c56d866d13c227ac39e834513e11a7e4eb8287048e07bc925808f00da19b455381ed03ae25cc911802f15b61a7c127873f146227ac517873d068e27c239fc6810cfa0a9c16b469f8cda29d45398a39068e28fc1c083670e9e1d4c3f887550e7e20141ab85ff0d3d2b6e3128619067a48246d64aa783de01b45538929069229ca553c73503de01b44948349068a275c3368ae315661cf61b392ce8c23275c145863703de01b4494873525e21f7c3f0875104aa0a1c12383450c22188433e873d06fa0d9c2a68aa68e7b1844310867d0a9a2b6a39ac1ef00da24a41a483452496275c55a8ae514ea2f3431b830b17761cd418b831502420a1c1458177070212bc3a9865b0eaa1f9a39acbbb0cda275c0f7806d12522ad41a28ae514ea0d245e692cf061618dc92586810cfa1cec39887350eaa1ff43f087e70e7a1d441ad838105220bbc14682f30cb64b5c25782d523be05da5ddc66d13ae07bc0368929156a0d145728a7506922f34967924b0c4a18642f4834304d20c2c31b86110c4219f41bd930b062a1cdc3e88715051e16342ce854717754c2e33689d703de01b44948ab5068a2b9453a8349179a4b3c925830b0d0219f4123828b049e4b5c98587fd0e7a0d6c148930f85a20b5c986c0f9060d4c2e31b87310fb60c5c32d8121095e05da967c30b070a0d5c14392ce8bd307842f44929a496189430c817512520cf2984c5f319f94c1e3ff93018fe21cfa968c05d01d207340fd814118bf490c3814933819e0c1a0f7c1ef18be24cc0b28cc4926707bc62f8cc502d624ca95cc67f0cf61c72668c77b0e961b4a644ccbb159303e416382fe926719fc33d8cd30e3b146c27941ef93ae0484662834503de05640b6817119122fb4668805f00761c7466381d525721ba43f486bf126633044b4c0ff060d24ce075807507f6332238ec32124124c020f7ccc5197207bc0e788230646331a0f7c1ef19821a0433f8121038233141a2893312f64a2c65d80f9011a25a46638ac9064e32244b782ff00be4ae465f923905521bbc17282250f961c72564ccc513ae32f496a827d02ba2fb24b4c1ef19821a0433f8121038233141a2893312f64a2c65d80f906420c8c65e8c8905fe018411192b905520af43778cbf24721f2c171871d8e3a0a62499c66d1266250c4b4893d06160d9c96841ef8d0219fc09081c1197233141a289d70cda07bc4998943127a0dec1c28cc704f60c8465e41ef997203bc340867f0242070466283450c22188c4bd808d260e126c564837b03ee07bc6638321064632f4644817700c24ae4032804d01ea1ba404080b30fd20f742198ccf0ee611e2564cac9147d4c1e090897b197203bc66289d702c205cc644882317da017c95c828705021ba465d8cbd0fd2015419082330e4a331c12e82df06f60aa417c4ac9824e2b22945c08d01f20b1c9455305a4123302981c21b0a354c0665e828119814bfe1f28cc8a5fb13fc27952fb858e0c0a97cc65725ef19e43ee87f10fdd4bd63e88714a3cb03248f28074a327464c28252f384f63442978c6410cad4bbe0ed920923fe488c017801d24320972976c08f03420674340867f005e0074087825d058e071a648cc911a694bae3ff87958fe21e52974c7e10fbd4b9e36e80c8a5cb331c9258c9ea5c7482490c52e1a496331296fc78d0f52200a3bfc7f10efd4b7631b830b062d4b6e2188db6a5b30a9c6af52d793d628c41b389f0a5ab189430c8342a5a70e0c66252d186ae4b3e1be874d8e9a1cf22f7d2610aa217ba966c6490d3d4b161858314a57b4a9c6db52b79b6e11646e1529f811e0a8a92ac2210549494e148838924464a7462082b11a11492e0ef91eaa3bf023c8ef5237811e00e401d8c4718ea477e08781b5033d36a607b92368ff71ff43fd91c4817f02fc4be472b997e171466640bf85de477c10e87c3017e1cac69e827b05020a0c6868c051b52492c8edc0cf01f6476a925c0510c421864040840b24a948060c58cd2a3bf02fc6d291d788ce17ca8d5c109029145ce16d82dd1a6132be1438d00994703d493d4929821e47fa05fc2ef017e24a46484c618466097250dc0cf01a6477a4bdc97b143630b40d28c30943706ac0d38c5e92f7318465c81a918650e1631b8384817f02fc494c5e90d67036c2f945e9868a0dda05fc0bf02da17a405f8929039247ac35987c304d245c431086190d6e171451a85e312f246242c58a2892f333bc0e68ca88d6702fc2f481c9143625ec4f5827b03161acc494c16d02ba208a359c9eb06c619b44b9802f003a09745ea89e1070b0c2c8d540bf8bd202fc0e482dd00c245c41c28a1b12f627ac140818b17fa2fb41148973053200c4081810f0e3645cc5f387d918261ac4606839b0092005a1c2c5e903921f0c16e826900c245c43108619070a1adc2e28323104625cc017801d04ba) (ReplayFast.packedGroup 6 0x4b646b583512612116422d8981930237d2984d2d91ad608a48ef8cd3010e072406d80d300ba032436b86d90fd61f6438c8765053a17146fa91890862379c1cb855f25c74c446e952d9a3be334c04381c901b6035c069805d054e00cc1108235086234946fa827d007a116439380c90aa2157c36a8de70fd21afc984524f8dd2076496746e999121ba465947278e4e09ba644c6250c3207a4636c1e706851ba63128619027e322437446f788b2116c97146e98dee1ba46368ce9249e0a046c88d7707124c2a927d1df18da331c96c86f698db04fc37486f723be4a5c65c924f019e0a046728c6d19c14c9e0ee81e919d14c2e06783071aed4c261ea83dd00ed1f563f887d50c194b6696c81c900ba4c24993826ca613036c175930aa49f1bdc374813f01b64a5c92782eb2611493e02e81c9249e4c9e388879f0de21c52644c36306852b2615482968e1f334c0ee8cb88def1ba409f86250c32337494b83428dd31bdc99386e903d23542374d1df03924c8c3748cc1198a0e0c64446e983924c8c074805d010e042438a92d10dd21bbc0d181a70fd21f2c64486bf0db61c3c9958ac907064ca2995c05d04fa00f40395329988a4a2c6865327827e4b52992c35106e14c8608480871b5a063a96cc0d3044208a496c4db19b720fdc6d84dad8dea1fac3808749a5fa07f237bc37901d2477c0e480cf00ba1bdc6448cbd010e1c5437486ef0fd21f2c36586bf0db61d2406493251a0200f403982871a6a34f417f8dad05524c8461d532581d2033c069805d264a01cc01b803918764a2c0588d35058245ca992d1df197a021c1bc80e9019e0bc469a928b05fe30ec1548039264132268ef81c9019e4c8c6448307198132260e49323191203a402e80870e2a1ba437787e90f961afc36d870f12663104564803904fa01ca991c0e905020b748fc5321834e026a94ccd6f147234b2644c0e90392033c02e8c89010e1c5437486ef0fd21f2c35f86db0e1e4c8c140827d060e2b260e480db1a1208a417180c904ea49642a885f71b1d1bde1bc81ed23be1a0433f81c32642322404386810cfe07b48ef81c300ba072464487150dd21fa435f86ef0f961c3c991827d05021bb43ec86f70212068c0c78ac91a12362414881e9154d2b266328ac91a4a340c0f492991a214c8e07481c901b601748fc807305ba0b8c1758005007a34241388c650aa217dc6b74c8981d2477c0e48c8923f20b741718cc118ca32fa644d1df050209f46448cc0a64304fc31286191aa207a41a151df8c4a186492581e123be0d0a98fc2e505b635da985c5f31b854b3e07480ed19e5477e539930b03ae078c0f081c9019e034c02e8dbf19f235ac074808905ca4c7c06486d50db21fa43ec86cb0dfe1bb4967814106f20dec0818003020a36240cf8c8105fe068c8ef82a90136315298fc1e301b64c746fa91891bce116c2f98e18a63b036c22b84591bce386498dc57d0bed4c662e28df4a62f00e401d8c3b23be319a98ac05d007e0ff403a531385da35ba6f5c57d24ca345c1458deaa6230f941e3530ba496078c65952f18aa209e2977c379060d499606d85710bed493e06991ef04da499466f51f980ba493c3cf871104da004400291f8a49f017436386f1249d4b8e677918919d94b3e0e480d300ba05040fd8103259d4b5e1bc82a905fd4b3e0d1819ea53304240e8808906a2063c90ac71524861bda905c0170192482c356471f8f3e1c7a684cd09242a356a929d25319ad28e611a8a38a4a70d446b746f983a6021c37c475b8fb21d6a906c23505a91dae3a5876a9b5b03e46328d3105ca34fc636c383060d319604682bd05451d2622792b10be6355a37cc371031e1d243cf86f897c349f40644bcd80aa0b045ddc23504b92b963f58ae38dae032256dc351019248340c74aa79ab60d446bb4a73812225ba51fc1a3034e4a2c6224a3981220aec15249eb80ae31823efc351031d1cf602e80e10e791cfe01c803b18ca30b49458c6c8e7b026c03a8733a55e1b3a38ac109028119661a882968c23120427045e983c20dda1c2c5f31b1d0676044829682ef07bc0bb89eb033a1cd45f08262833b07bc3088385033a17a455386310b1a0d343ee87f10e6629c49628ab08bd3492c04786810c4a186433e81d724464b8c3ef833c869b18c49784177833a07bc047817703ae25cc911802f0e7d05de3088bd503de492c647819d070a023c4eb805d00da1a0431286190cfa2a9c4948cdb0c8203a40e685e9068609a44b782d705a2477c177817718ca12bc01d81050cb205043f186e90fa21fa438a86bf051e168403a419d870a18440f789d700da28e439e8a7312520d142f4929f1a062f5468892d7033a342414682f325e229fc51f87dd069a1fc494c419d811e1a0433f82ff019e03e40ce8ab392e6043c0e34a7383de184451c929f011e275c0eb819d24463434107820d14e6344496b929d05fe3422539d209064234241408d008e7b28e43088d0d03de2a9c04781d7033a0e144eb866d0692083c5718ab30e7a29ca51cc1ef0e6a09744f5d24b0c4a1864017823323fe0d0a39ac08f0d0219fc00e805700aa067c0d081d7038d1a7e1798ae0870b29d40f7873503ae25cc0179223156a1844925808f0c4a186434f8a310e7e0e14977833c870b1a0431286190cda19f41c283630fbf0d0c4b7916105a9))) (q (q (ReplayFast.packedGroup 6 0xf4a647d1dd18f311447044c5da59611646b740b786e2079c0f486e914e637ac05b8c2fa6264d1a05bc37103d2079c6f581870346060c0c691df0dd229cc91c81c9019e034c02e80c90dae1b643f587d90dea1c643b786ed24622b248c48c2f19fa4c9c677841f0b8a108c14d843301320aa405b8c32985f061c0d181e7031a477c3748a732472072402e81a5034e1c5462e8c2f2516323a564c1a319da06940d38c7918964a2c50d8ac91a2d48c68ef86e914e648e40e4805d01921b643ec86ed265137ae0d18183031a477c3748a732472072406d85f7263633b46538d611b6a069c1728c4b251637ac9188d1686e3060c8ef86e914e648e40e4805d1ad632041b881eb248a1f0c17380c90db21f6437692518e2a32ca922c6e923be07ac190818301b64c6c6cc43718dd2060c6408a731ad6477c91c81c900ba07946df835105ca03241b886d70fd61bd438c86b3031e004414e8de71c32462498c4c819bce4c7496d437183461ba453981831ad607946df82e506a2477c91c81c900ba032436b87eb0e321acc6f38e1919f246240d281a71bea320462a85c514360aa414d4183a3be1ba453992390392017435992710306335c65f92bd05ce03220c1d25103062a84928818326220dc40e49245268207a49939321193d4d06928931124e21acc8ef86e914e648e40e4805d26824d0c0645245a4a20614922525186e249420c1c18326220dc493886b323be1ba45399239039201749a280c9268607a49a3cd5f05ce370a9a1c6e914e6477c0f593430f854d161b881c90daa1fa437f93410e924c9a9a0c6d90fb21bb40e4805d0e2a32cc988c371027e0794988418386e2060c922925183da4942922d24503d24d029a1c2e71ad54d0692291f10dd149160d1837124e21acc0c691df0dd229cc91c81c900ba357c6e18ce905ce06940d380c918ea311c36b928b14361fac68882a90d5a1c649225337a4724cdc0ca933f821232ca99bc3511ad50dc60e486e923be29cc91c818d24e21acc989805d01924af41b881d906c6189430c9161a2c20cf295ed2710d661ba48ef80db01ae034c9998431257a33221b8d1df0dd229cc91c927103920174359931301921b643ec86ed266e0dc48ef86e914e648e493881c900ba1acc98980c90dae1fac38c86f5031a033c1a8818f00220a5c1548302a66f4cb46b54d03886610b21b8c37123be1ba4539923924e2072402e86b32626032436b87eb0e321bd46818351032a004414b82a9266d340e0d191df0dd229cc91c927103920174359931301921b543f486bf031a359466f83eb034e30f49458d03007a01d299ec3eb00e90dc63748a7323be48e4359931324e2072402e80c9030e063436d87cb0e8e0dc2647cc93185e323c50d8ac9844a2b2299dc05d02850dc63748a732626072406792ef06e14ce60678302a66f477c3748a73247249c40e4805d0d664c4c06486db0f961d1c0c680cf05fe0de41b852d7852e4b5c1b85335803e09e2999c6e914e6477c998c177265f1cac66b44278b8a109a996d1df0dd229cc65f81c900ba079c994c71519254c4e1729312a57b1b643ec8765072e00cc02e83e525e20f1a938c6b308b6114c7045251a64e36fc0ed8cf8950b4bf423b4385a55e1dda0c6c18d070a35dc0f48d88870b063406d8a8524b20e12675c231045e17648ab441f85ca0d440098015032a107c14e4a85a3be1ba45399239031a356c17281c900ba032436c87d90dda477c0c68cc1039201746c481e70e2a325a0c6c0db0be60632387c28d07e20abe02e9270831b0634374821d24a20abc3748a73043a4b640c691df2472072402e86810cf64af499280c90e1e1b6465c8cdf07221f641a88a8514fe1d942e28ceaa64b1164994470f83ba0634374821d14e64b6415791df2472072402e80c90db61f2c3a3870f264a35aa971c03d050e01ca157c18d055e4af667e81dd1c310dce1f28dda855f01748ef86e9031a087453992d924a248e40e482af257a171499480c90db21f643b28ceb06e61c3a675d32901b6034c02e85e325c607746779189086233b41cb83c707ca33aa971c0db01a601746fa91890862379c1cb92e286e70d448ef86e914e648e40e4805d01921b6c3e5874706e50abe91c81ef055e4af666f81dd1ad50abe0e480cf01a60d4455a8699055e4af438c87eb0dae0324994c6f708b607744c052dba31237d295ec29b05e62632157ca9f0cda116426e80c90dae1fac37a87190ede0a7414d8015002208c411782a9055a0abc211818f22ae10cc0d180b717a549469938dbea48b1ba45398d5f23be48e406d80d300ba00f4112801705320e5c2e292da831b19ec34081ed0dd2036c2f9821d072229cc8ef924524a22b545408ae1052632fc0c681871ad6079c9688c92a4a329cc1bd82f324a2357a922c6e914e6036c2f9821d25b219ec34081ed0722477c0e4805d257a48e49228ae915022b842f392531b854af61bd8dc32652115422c845b25794ca61bd91df198e1ba453992390392017406486d926121f6464f86ed0e2948fe91f8def08ae37e2988cdbf03ce327a985c6d50191279e1bd835113cd4c261938d90a5b34c7c16f8d5e8dd3036c2f986e8991348e465f82290e4d1ba637481e51912493e92782eb05da34fa927cd5705d2370a644cc891c32493c37481e51912477c6a88dbf19a6) (ReplayFast.packedGroup 6 0x21c0e9805d01921b643ec8765016e358c6989325264f27fc6b053258abe247c6b2526b83120a9405b926b262327fc91f526b9ade02444b78d5706c6493c0e98087016e017406486d50fd21afc94c8d8f05020dcc4ff8dee86e70dcc048805d00ee00e401e8c5b24d634b294cc6d50fd21afc6b7809112de355c9959298a3df47bc6ee92cf88a237828f7c45708a637c217ac2df05d234d2152c0b7031b119c27e418983120a948c48de705ea06346e98dbf23de349670c8d2505ce116c043805d04521b742af93110e4d374e0c6808703a60d4470c82e7259e46246f3845b1ba64c8655c85e31561374e02e80c90db21f643b283c70732374a978c42f086611ca922cdad078d0bd60c48e19054a46246f3845b010e35ac92282f51b7e074c978531185023622967d189259e379a978d1891bce024c1b892cf87d63802152c1891c3237d415280e901d6038467c8d8918aa48246df8c651ad64b262e28351156148066a88e190c4218646f391df8b161c6e2af8aac854b062470c8df508b20a946df82f51ad6171438d8d25a3e2354238dc1891c320bd46b5808703021b746c48281259248044c646dd816e477c1bb42f5810e02dc02e809112de45c46a882a706ee0aa41758221046a0de4692827d04da1c44384879f0fd21b7439280c905ea072c6c4920919f10a960c48e1908b2021c02e81d305da032436b87eb0dea1c643b782a514e61c6c6b542a58312386422c808703a6017417680c90dae1fac38c8d51054a35ac2e2835104520a72152cd510312386422c808703a6017417680c9259e362414082a4a5b717048ab42a581220bb406486d90fb21c3494882a9054a088413652cf81221b5c3f586ad0daa1fa4365808700ba319415182a718aa0aa41108039083748ec04d841b030b061400b52bd81d203ac0768db91b0a48246794c91992234f2953cdb506ee0e0c6cc5271816e494669f925106ed498e07c844c9437286c2185251870634f26e1c7c31b85491607580e101da35946c28c65189d48ee01c809ea463189430c834302b20cea916c0d1060d48561908d9a83131f7c0c4470f81d6115c3874189831217ca48fc45100ba0e7448f4deb80ba247e1f583c6831337d470080d508ca379c1ce83eb1bd636fc0c48d6b123e47be931924099d747bc64086b8923f0fac6fa839d08a2017448f8ceaa3bf0e0c6d2491f9bea1144076808700ba1d943b387d90f961b6437780c905c63544199925083133804076808700ba25bc1538d51044208d4692827d007a01dc35f87e90d52005c0c48185123d37ae2328de707d60e7406a845101da021c02e81d306e235ac1728db181921b643ec876519d70f1c640c5510be10dc602e896f054e354411a82e906e23492620c0eb01c231020c1c18301913176140872693cf0ab44f34c4d800601d2564c05d0442005411483c725e2351a50dc02701b9247e700808708a2247c6b582e32459247e70084510832021c0c086810cfe19f490d8d8918ca482462a8449038610e448f47df88c217ca374c091054e00cc23084308d8701746b18df1012225bc07682a707d6351c11a82e91a360dc6064827d007a060e36c92af00ed02de0c181dd016e06360768e0083074b3c05bc6e923be036c0c180b71996462498d9332816f060c8ef86e914e648e40e480db00ba02dc0c681d903b6077450d8c8101921b5c3f586f50e321dbc361931b0d8646246b5837119d604240ca83511b7d0dc665b83711b851b0e6538d611b6a0dc608483510329063605b818323be1ba453992390392036c02e837103d2079c50d86b3031a1b0c8c487df15921bd43f586d70192323c95b835115462a7c99085e719f92b260c8819302120d4464f47df81b61ba40c181e91436477c53992390392017462e87df01910636359837103ce07a405b818323be1ba4539923903920174626818d1592462464792b702120d4490a8194959337bc91f8455254d063662686b301b61ba40c1837103d2286c0f380b7031a477c53992390392033c02e80c90daa1b5c3f487eb0d7e1bd438c876f0e922b248c48ceb021206541a88db71b62109c6d6c00700e933ae64f8ca9083e109a564cdb506a22b22626c6b301b61ba40c1837103d2286c0f38a7318ba48c25efca731ab91d2667e8dc323c20d44154819500220a5a36fc6df019102de0c191df0dd229cc91c81c901b6017405b81db03ba36fc50d8d6b1902032436b87eb0dea1c643b786b31bce462470c8df50e370d4433685c509ba107c55a829b053a108c5ef869919d502de0c186e90392036c1b881e903ce02dc50d8749189a1b0c8c4931b256e0d4464793210e35323e65b845919511b0e0f381e90306477c3748a73247207246768dad0d8531365398d612636317250dca1b05ca0b9c6da931b1b85286e5398d5f1ac24c6c9894749816e0dc40f381e90306477c3748a732472072406d805d01921b5c3f586f50e321b0c8c4931b0fbe1d240c7801102120a7491d8cb68e930dc405b87df0daa1fa437f81e903920d443a48ce88fbf1b643ec86ed26591b0e6538d611b6a04243ef40b7816e1acc361871ba64a33f2361c6e914e6060c62e80c7030a061c0d1818d23be48e406d80d700ba06940d38c8f08aa11649538c7b189a37749458a1b1a360aa401e8225052e1c6c3ec86b10d86005c03a839707ba)) (q (ReplayFast.packedGroup 6 0x493c229808700ba074c63380c89bb7109c21c8d3118ca30ea6d6c421086a376a633c5f30db21f643b286d50fd21afc70c83eb08a61cfc6f5855f1aa11cfe02e8dac82a7054c6df46c3988e31946af415387d6114c177808700ba074c361924f01921b5436c87e90fb21afc3b2927102a6053c03a8007007637ac643855f18cd054e0c0805d0d0219fc31286190676054c03a81c1007a1cfa938c08703a6017406486d70fd61bd406a818503020dc499b526780ba499a361c1d308a6021c02e86c301920ba46a846c388c2114c36b86d90fd61f6437a8765053632046f5429b83a606140438013073a06541a886c2830b0a6c95e8184831317cc6e14185831202dc0c284fca4cf01d400383c4a4a306040e58823066633a290ac0f92665477e9048db89b9f024c218418585360624310861908c6119c6e181851b6a373c6bf821d1a8a162c14091d393a6275c2f189da9b9f02dc14d818908c64a9c0c2c29b0312119c6e184630c4218640c28db91b9e361410e8d4b0b16157c14089d29b9f02dc14d81851b720ddc1c18d9e830b0a6c0c484671b86117c227808700ba19b41f5818505ce373c8e9821d1b6e2f6c2e28ab11796062c06486d50db21fa43ec87730eca11cc48f84370aba1af28e9c18908ce373c14d8dc3030a0b9c1f5845f08c6113c043818100ba188430c858b23a6171454280c903162ac28e9c0b700ba36046a392950502499a6e7c29b0312117c8e98dcf242a36da6e7d1df053606242338dc31b9e06128efc44f010e0a6c0c484671b860614173805d03160324542c6d50fd21dcc54251d3853606240c2845f016e474c8ef8db706ee0e0c6cd51df8312119c30c84630c42162c14d8dc3016e1714556855f24a1474e14d818908ce370c0c282e7089e021c02e818b01921b643ec870d258e49c20c2c18908ce0a6c0c291d314e608746af51d38312119c0c283eb0536370c22f8463089e03540c086210c32162c54582a3055230dc0c59321155d30de548808700ba30dc6c08d4705024a42548c2e105d634d2545c05d00da356c69882810abe49ca0c2c29b030a29cc8e98d5e830b0a6c0c484671b86117c231844f010e017431086190b16477c9938a8b030a31946af8d3124120bac99286b70d75061614d8c47030a48240e58c32951719fc33e8095087211245468a910bc62a2a8efc29b0312113c04380b70316061c8ef8a87030a31946af8377070635720c2c29b0312119c6e1845f089e30f40c28c3aa3bf0a6c0c484671b86117c2278d631a8e06161758184950f00e421c809d0d9a1fac3ba926a853702dc14d80ed150e4a325eec4631bc12a1e0c4829b01d203840768c4f011a03ac6c2931106a2037c05b806d0c4218641dd91df09f24ccc2f98e090b1633cc6a5850d0abe2f742088a86a66701a406e51df8312117c8ef4c5d9be238242e28c5ca623313c6328d64a3bf0a6c07680e101d6062497e8df11b0a313c63292c91ac9373e2e28ab0845f1bd438c876f045d31761dd86210c32477c6a54bdd87de0f946e7429b831202dc908829a97af0fdc2384bd5812610c4013842d0cfa037407c91668537062405b829b089e13f25e9c37b14fd0a6e62e82e503a6062404380b700ba032436b87eb0dea1c643b7829b17a608bc9994bd38536062405b84fd1593118c2338dee956b0fac6f8429b98ba0b9404381d300ba032436b87eb0dea1c643b79311045e2f745eb80690db21f643b286d50fd21dcc1a88df107d62b2414e9321078e11cc1cf915a84630344181422f86a20b940e980870cda137420f85c508460a7443b829b156a10cc2ec8011044a08c411782a90d32063c0d1809922ae2f4c5ea805501712f5e98885e107763174172808703a6017406486d70fd61dbc38c86f506a2188430c858b17ae4c9e94a8aae97af178430c83bb0c42162c1a882e503a6021c33684dd083e1714211829d155a0a6c2ec8229046208bc2ae8bd722ad4c460c49327268601a462e82e5010e074c02e80c90db21f643b286d70fd61c6436a87e90ee60d440c480b72622247c93585510866107421c933510ee0a6c27e82a901a2119c05a8c5aa64f06249939343a3ae37e2993cc5d05ca021c0e9805d01921b5c3f587190daa1fa43b9835103124c4405b926b083a0a7427e822908ce355a988c0b709fa4bf62338e08a4d70fac97e847098bb062462e80b7242131760c480b7054a4c4493582ed03a6062404380b700ba032436a87e90ee6317453993271a0329cc6805341816e13f2680cd65150b0fac5424c5da4d60bb40e981892652061462e8d00a66727fc6ee4d018312074c0438d0125c702dc4ff8d449a030bb402e80c9012202dc15182a913fe1b543f4872505da35fc14082f698bb0bb404381d300ba032436c87d90e1a1b543f486bf077630dc6a392951b020a04137800500e530de043805d0192106c69a80910daa1fa435f805d054e08d49718d008837024402e80c90db21f643b2855f123e0a9c6c2822118b90616048808700ba03240c480b71472319415182a7055208840c289ff1bba1b5c3f586ad0daa1fa4365808700ba345c625803d08350616043805d01921b5c3f586ad0daa1fa43658c37007a4cb46a38c3b073a0612996c05d0abe09f43934c378dae1fac35686d50fd21b2c043805d1a3630dc1ce8039030b061404d532985da) (q (ReplayFast.packedGroup 6 0xddc1bc86dd05460aa4230805d01921b643ec87650e1a2f7c2f891e90aa20a0448f8d4697bf035469a8d0904fa497236ecd5b1a620b7436e471586a2262a0c1c46101aa0fac0a9808700ba2f7c38a82a7046a312c69f8d771a220b74140803d0305312e0a9808700ba0bd414d4bdf88c2054c043805d17bb4c7c14dc29b01911c560a980871ab6357c69882df0dbb0a046408dc682a702dc0a986dd0e2a2f7405b928c97bb1c54227845717ab38046f88bd509f11c56227845308aa11441e991dd09f24c6c5ea8ddc8dbb054c36e871503a6477c92847158dba054c539808700ba2f7c5ee8333189617cc3e187151ac9312e043805d1aca340438ac2e701921b643ec86ed00ba1c546554bdd97be1b740a98a73030a2f742f98d991b712f765ee8c4b189a36e2680ce09189711946f04bdf82a629cc05b8bdf189617cc27e8d1698972f7c0a986dd14e60614043805d19361f0c68b845f1aca37c417380c9084e1cfc36b4bdf8dba054c539808700ba2f7c2f98c2f019234046dc4bdf8dba054c539808700ba326c61780c91b721b5c3f5876f0dba326c0a98a73030a021c6258bdf08be4bf42138df09937119c70046dd82a602dc36e8c9b03a649449048d2589fa28fa64dcd2502a60ccc19083630dba29cc64d81889a4b1b740a980b71a4a17cc6cc8dbf13fe36d26ccca73030a02dc6aec4fd189b379c6b58e1923123132692c6dd02a629cc0c28087016e01742f98c2f01921b5c3f5876f1a02357c6e18dbf084e13e45ea8db69a031b5c3f5876f02a629cc05b84fd17bf06140438e191ad6374c2138df48dbb054c53986dd06c64824190925106662f7c68087c31937021c02e8d5d05ce032436c87d90dda1c5464d4d0188ca366262fcc5f04012f7e36e8153016e0ddc1bc8363241249445398185010e017468087c31a2e117c5ef82e701921b5436b87e90fd61bfc3b784f309fe109c1008cee884f0e742134bdf82a60c845ef4d179a4a35aa680c6dd02a60c842338da48dbb1b746808db508c636fa680c15314e61b740c2874718cf0d4455047479ad6118c6b046dd82a61b740e981d12612327a36ec15314e61b746178185010e017406486d70fd61dbc3a38dbf1b86117c6db839d1b591d1e0a98a730dba30bc043805d01921b6c3e587470dae1fac38c86f501a206146258351032a004496b4c4b94e635ac36a87e90ee6340236ec46708ca28fc36e8de6947f074c6df46dd88c2119c0a98a73010e017414d80c91b7e0b946b5429b99021b643ec87650dae1fac37a891f1bd60a6c6db4153816e054c36e844f147e17cc3e1845b251928fe227845309fa0f4a36eca3f02a602dc27e86dc947f28fc0a980b706ee0e0c36e89ff1b31311605b8377070648246724a3f82a602dc1bb8383241228fc0e58ce4947f31140a987c3016e0ddc1c18d3d016e054c1bb838306f24824043805d05d6157c06492890daa09f43f48ce51a1a1bfc51f81fa988b02dc0a983770706367c0a9920908ce312c23280b706ee0e0c6228d989897072c67c4c4582a602dc1bb83831a7a054c23080b706ee0e0c0438c4b05c632046cd839d123e02dc1bb8383030a021c3b187eb0ede108421c8d5d18ca3112625c05d01921b643ec87650e1a32046f5801504e90abe6e18d3f0c4218641dd8c4a82a70abc0a99341030a188430c846308ce4bf45ee8d4b1897162c6254c4d86a24c6454f4c4b8abe2e7a157ce0102a7054c157844f26810abe1578d3f02a602dc27e8185010e118c233845f1b6a370c6db855f073a247c6d687630e7f1fac3b742af855e113c229845508a217cc8ee42af82a602dc15784fc884b024406e4371812610b2157c1d302a60614043805d08c6119c22f924f01921b5436b87e90fd61dcc3b782af1a8a351c6ab839d1bb649aa157c08703a6017406486d70fd61dbc36a87e90d96117c23180d5030a0abc1f58ac91bba345c21284210b8a001c62542af810e074c02e80c90dae1fac3b787190dea1b543f486bf08ce118c22f8185055e377468b8c6708410abe04381d300ba032436b87eb0dea1b543f486bf030a313404381d300ba032436c87d90eca4a64994855f14720abc48f827d1a35054e0a983d306e236fa1e9c45113010dc61b881530be6493c6f39189010e074c02e80c90dae1fac3b781850e7e0f4c93892731c310f4e1ee806b072e0f4a39fc6d70fd61bd436a87e90d7e074c0c2808700ba1cfc94a8c4d86a231340ca5295a31249c636b87eb0ede061404392709b8f017406486d50fd21afc03b80050e4d0dc61b88dbe9b5b109c2108d5f087231946234371889e054c0c2808700ba074c6e3924f01921b5c3f5876f1bce46246d6837124e249ce2138df4a4e337d46b5842118ca10e462a437182a601740c28dc7089e021c0e9924f0192379c6a8837107ba1b643ec870d01b20e5c00a83d70aa209d26d6c6d70fd61c6437a81d3010e477494c841f1b590dc68c486d70fd61dbc39f8dad03a6113c06a8185010e0dc26d6c6d70fd61dbc2278185010e36b48ee437186e237d42138d6a8e7f1b543f486bf0e7d371e0e9844f01aa021c23084651bba351417480c90daa1b5c3f487eb0d961bd438c876f1a2e1084003841f1897358463282a318960aa404f4d17886a371a633c1d3010e0174003841f00ee358413e8a391a2d054e6df81530be6) (ReplayFast.packedGroup 6 0x6840178103054e2f545eec41923124b2c6538089248d2f56227815302ee01742e1808901921b643ec86ed17aa17140a08ca897ab01740a08cb68b87113c06a805d0b86022c064921325811cae076844f01aa054c0bb805d1996335c8c4872b199a28e463282a3011632ec61882a9019200f421c927d013d1aae06c80d50d5e054c0bb80b70d56492c0d0802f021e0a9c9898b9d04f215445ea845f153a2f6e1f580ed089e035402e81850b8631ec044803b23c92f5635786ab173a036406a80b7034200bc13c8551054e4c4c1f580ed089e054c02e839f1ad6022406486d50db21fa43ec86bf0eca49125ced24b25a92a760ea8cb719522a462e28c92938b03248df86d4938333f49118c5a937f35bc2af8d308d57054c0bb8cd70d5629cc4df46ab82a6335c17683eb01da113c0bb8cbd0abe1aac4dfc72b1317117c66946ab82a6017451c8c65197630c413e86aa90db0ba469846af82a602dc340867f0d5e331c04791fd0342008c087886d08ce36fa4b7c08f23fa0684011810f10db21b406e46af8ede1abc2f9476f82a602dc07480e101da33cc6279223199d1abe0a98467073e1194230844f01aa1abc172808900ba032436c87d90dda25bc3b78c9a92df054c05b805d1996492c0d08ca7020605023b7c3731be91abe0a980b70d0219fc3578a73197e023c8fe81a1021e1dbc999886d81f203fc0e3476f88ce35aa392d20f0d7d1c560a980b7198e357c047925e8d5f17cc392815301aa118423384650d5e1b742e1839f05d21c52392c0e101da4c4238ac44f06e6326a36ec153016e332c92f8d608d5f054c05b8cbd24be34c22e1c153016e333492f8d62873f0754659924b19a50dce640818580ba022c35d891e82a7054c07580ed1b0a06140a980e918890d4e69f8dc30c4218642c58db50abe2e720c2c0b7030a054c07580e101da0d4c6c28db91c124c441a88a9f1c0217146f8845f17a90d4e0a980ed01c203ac06f8185016e36146dc8c4f26220d44046886d193603720c1c4fd1b7d054e1cf81530306382422d84591bc246246f842a5a4b2363a14dc44f0be5054e0a98185054a0d4c1cf87c3043a2a2c1b9829b00ba01b43108619131627144e085e30526171435789be884f46242c5437386a60a940c1837287a7017414086dc873f060c64d85f286e702dc1bb837900ba3594048896f22e20a9c6a582a904420a0416e918486a7060c6dc85c306a629cc0c18d6486a70dcc1528183030a352c1a98db886e70a940c18d4b1aca36e41748091054e074c110876e854b060c0a98d848307060c229845508a20f4c15291dc86a70a0438a418382a606141a98183043a0e7c4e1829b850232420c1c3530306061405b829b084e29cc6ae8372884f0a6c05b8d2506a6493c1cf8183030a021c02e84271b8634fc1b98a85050202442a892910e4e0aa492a442786a6493c043805d01921b543f48725073e060c0c28ba915420d9c17d828125c6354214dc3530306061414d8a73084e0dce6e18db51abe46241b9442794e60d4c0c18185084e118c626442798ce358214dc3530306061414d8463147e06140c18353073e0a6c8c4924f01aa021c02e84271b8634fc6db828117424a442e282a90546357a213c18503060d4c14d846301aa109c15382211aa21dbe043805d01921b643ec870d050209b2213c35303060614626429b8c42186414d8dee873f054c0c18d7f073e4d046c4439f82a6118c6c44353830617cc23384651bcd099e23285f28307054c0c286210c320eec1a98183043a099c14dc58b1509060e0c180b71a4a0d4c14d8a73185e06140c183eb010e017406486d50dae1fa43f587730ede0e7c6e18d5f084e239c2398d031b6d0e7e1a9829b14e630bc043805d01921b543f4877303060fac05b839f0b870d4454e439f88ee13fc27c8d6a8537054c1a9818307760614043805d0c421864927858b05362a44064429b87761864310858b07d602dc36a87e90d7e13f46c48a8500ba0a6c6ab4353830617ca14dc28100f1060e0a98185030629cc14d821d06a6074c51f8dc31abe117c1b9cdb70b8a2e821a9c18502a6060c539829b043a30bc1f5808700ba19b406486d90fb21d941b98a9d06a20d4c6e18bdb17522e842e185bf0bc637ac1e58649073e455a54ec18515410dce6b78ba91742178c6b5891f08be358a14dc18308ce0a6c51f833324810a6e233818323e211840a9808700ba2f74230818314e6054c043805d1abe356c16f829a83070eec0c286210c32060c2c583731523074c6e18a8597522e842f18b9e86e7054c0c18a8b010e017406483730db21f643868a8504ce4b1c6484a8582a6060c54583730522021c02e80c907d6061454e8a91150a354254ec3bb0c3218842c58d35154e363c2af8a9c9523021c02e80c90dae1fac37a86d50fd21afc0c281810502371c03b855f0006370c92981949517493c548826686e7054c06a818107d6060c54582a3054e0aa4019808700ba032436a87e90d7e1dcc6258cab186e355c140837299570fac9784a8b87761864310858b151635ba625cd351a12363c111932c83070fac0a980b700ba119c0c180c3147e35446c4837705020de436e8ceb1ad51b7606a82a70546088415491848307119c0a9808700ba060c6a88d8905020b74064922b0db92f7e8b982e31a691b7606a83eb016e))))) (q (q (q (ReplayFast.packedGroup 6 0xccc1bb837914e601a402e920912de2f74068844f0112481406486af191517961908153198906260c186250c3206242f2924b0d5617a41c1833e8bcb03ac074818302a64c1465c4189830602dc312861903120ddc1bc85e5011e492c8fe81a1252e0cfc0d1802f02060e0c1538bdf17b917960c180b706ee054c65e82dd25a633020c4c0b70312023c0d0802f054e1b741b9818302a605dc02e806d0dda1f0c618845b08b24ac42f285e725960a044c9829324fd1bb614d86dd831217be04780b70342040c01791fd0346492c0c1805d06ee4a5c153837917ba022406486d50db21fa43ec86ff0dda07ec0a08c8a83130dcc0c1836302a633046668cbd0bde113c22c81888bdf0a040a98ccd01160174064921b0db248a465f43738306054c05b86250c320ddc1c192e1067d060e0a980b706e6331c04781a100621c540a9837302ee060c69f8a731abe17146e185c3a3ae36fa216c05d0d5e03220c1c08b02a60dcc9728cc7011e02dc0d0810f18ea47f40d1842d0d5648dc6bb929b0d821fac3668183039a33a46dc9223188e10e404e4183885a0dcc6bb8153198e023c05b81a1021e31d4355929b0d7e1fa436a82dd01160174064844f03050dce2168153016e0dcc2e18a730e1e17bc8c480930832054c05b86dd19960684018843108be260236ec093016e017436e81a10d5600c4218842f089e117c2198709019202246b547098daa1fa43b98e0107d611ca36ec153016e1b7427e8cd28dbb054c4c545c386e6054c05b85c30bdf48441cf45c3885a0bd41b991890832054c2e1925719963514075924b05021caa2e1c42d06e6189430c86dd05ea106c20c815300ba335c6608cbd251e116c075828119920f946e386b9001a09ba20dd18902a602dc02e84610dd2373c0188973199233046658cbd197e00fc1f280eb050201dc35f87e90e1217ba1b9c15302ee0dcc2e18a73185e492c54e83730b8629cc617808f016e0684081842d0d56492c989805d083632a46b180890d5e032422789c189fa37d2357c05d1c25106e1b985c314e630bc04780b70342043c0818031085a1aac925815302ee30c4989841b00ba022c35780c9089e11648f646af82a605dc539805d0db21f6437686af0b8a4b02357c6d50fd21afc034805d190e37bc01d807300ea0a341ee8e1d0aea0f5a2e1c41b06e610b40a980b7249e170c92586af03aa0e7c4ff8ca68d5f10b41b9841b249e170c355924b13821abc92b49c186e6493c216841b0b86023c92586ab016e0684017810317aa2704543845918f12a1e94f82a90116023c05b81a1020647f40d186ab2496017406486d50db21fa43ec86cb0d7e1bb45438ab5262e026c61d8073058232ba55ac08b17b52a1e02e8141192d270661b93411c31170e0a980b719ae33046668ccb197a022c22c85c313fe0e7a2e1c0eb00ba032436a87e90d7e0a04075815300ba01cc01f8cc888370dcc216815302ee106c5398c2f24961aac6188a9d185e023c05b81a1021e4c4c1dd923f00ba31142e18d6318f6022401d80c90daa1fa435f8ab500e9170e05b84fd2626017404580c90daa1fa437f86bf02a605dc04780b70342043c8fe81a31592170c54385c51382312e1bd81fa988b054c0bb8df51ad631062e28e1895232a4465b4c319b02356c2e28d8e88370dcc216924f173a106a5edc2a9050201749484bd5854e2f5220dc3bb0c3218842c5923f02a6335c6178ccd197a157c20d8aaf06de2f1220dc08b02a63304075841a8e5747e465346af9a8e32a414091f88d5702dc07480eb24b631021b9c5f3085a054c05b805d01aa113c23384650ede0e7c355924b034200bc08182a70e1e0dcc6ee8ca70116491a1b9c42d01aa02dc35581a1005e0a9c387810f02a6119c1cf80d906e609e42a885710d5d1c3e98f92d91ab51abe5ed8e051aca37c46c280890e1d170e3b7805d18d2359401d933c86e7035405b842d0d56068401782a7021e040c925815308ce0e7c3b7844f00ba0bd42e1808901921b543f486bf0d5e0dcc6c08d47253631ea357c76f1a9631f494d8d8486e7113c21682f502a6119c1cf876f06e51aae0a98467073e1dbc232844f198233346678ccb05be0dca216c15302ee02dc357842d198e370c04781a100621aac2e287159b6e10c422f8dbe8d571c54216c6af016e19fc33e86ab0e5629cc4b78c2f012610b493193328e571cac31286190dba30c261bc08f016e0684081924b02a605dc02e808b08b2171464981410dde1f2c36d80c901d2038466f9223187930c60a980b7199627fc669472b8d5602dc27e86ab02a602dc3958093086200c44b98cd28e5718643128c310dba1caa618c6af02a60e7c92786250c321b7407683bb247e054c66b8cbd199a157c0c2496f8d0219fc4b74c2f82a64cc25eecc9325a2337a395c153199d1aae355872b159303540a98177016e4bf422f8ccf1be206842e2802f054e3592395c6ab1c011b7692583428d57113c06c80d50d5e054c05b805d01da1aac36e839f159229cc989872b249606840178103021e09e45ee8a732626054c1cf80ed089e05dc02e84690aea35ac04480c90daa1fa435f8c2f0b8a2602617c0ed00ba321c70e803b080601d2564c1530d561b741cf86af249e30ba36ec0d502a605dc05b8ac913fe117c36e85c51bb930be076844f01aa02dc02e872b2496) (ReplayFast.packedGroup 6 0x1aac27e822900c20d4417a81d3010e113c23182970fd61b5c218869998ba378214bc351010e1c641178297055a316a1a7c6810cfa0b543368d6f17b2337c61e837b034e250449389371292250c26e85d3069e1a6496d4353816e30945fe8bf10b8a0d445e9429b85ea30c469a8d5b154e0a946c78875153e08bc6c487eb0e1627fc9638d7e83171acc33e86810182062c04882a3054e08d416c86e701ee009417a81d3010e0a6c06e846524d21b0c1a98091054e08d405b8bf9246a4aec64092888dcf062c04882a7046a0a8c15480c105ea074c04386e71a8e360468d8cef00c209ec1bd80ef053647a2373c0c103161acc33e868101220a8c153823505b2088401282a905ea074c04380b705361bb423380dd01ea1b9c60046ed85ea074c0438d890dce03d406e846524d2354431286190686021c0e982f50b821b643ec870d190209bc13d815d1a191b9e05b8bf917e24a9495d806106f647a20c5c6b30315063666e89e71875062e0c5818d1be91b0e05b835318011aae1cf83d28bdf05741a145e78d0219f416a8d6b1b1233e44f38c54855f29f44f4837b055a30ca0c5c18b031a35420c5c2af06a6062a2f2c45125590d4e312861902da0cea0c5c0c1055e0bd40c5818d01ea01840e980871ad60d4411485c10dae1fac37a8719052e0aa493d835303464cfc0c745c19c0210c622880c901e603c4670435381ea1a0433f927724f5062e340867f0cfa11240e1818d1ad60d440c542af831a0f4a0c9c4d50a35062e62a8cf91c02069c21c893882ef059c0e040c18c3218941a180c10c4a18640f3819307a5030631286190686030405b8bed02ba3312060c18b018227fc6df40c181820a440c586c3147234440218d3f00c205dc95b8db7010e493c04882a7044236d41ce82af193e04240e880170d5a1fac36b80c901ce36e2157c0b7055e30220c5c08702ee030404882a30552319451c86250c32074c1a9818a8837102c040418b816e304c05b8c2508b22fe4030818a87a702dc60e4177816e189430c817717da0d4e157834282ef17cc23284671b7e021c0bb80c101220a8c1548c65147249a48f78353073f0abc96a4353816e062c60942af8c4a18640c9c15d0675062e05b8bf9182e2fd45f282e9008610e4073818997c2027a060c6210c3203040bb837303a628fc6db8d3f1abe370c4ff85c50b1636d41a9855f03162ab20bbc177198e475c1cf4177a3ae28fa0a9c34f09ba1a642e085bd22ad03063128619068605dc06083730312055c0bb80c106e6064c15789ff02a636fc4ff83bb06e648e41e9898106a227fc1dd84590b8a21d454f822f19f21fac36b80c901e24a321e9c9ff1c310abe0c481570c3218842c581890d0219fc1e98db71a7e36d46e182af0abe1714556818724ee258a1e9c9c109fa0d4470c85c524010dce99781ee832703040bb818902ae05dc0608189032605746cd41938c320304310923902ee06241b989ff0b16054c0c98d3f1b6a370c2af85c506a62ab40c3927912c5064e934844f01a20d4420d83d3153e171467e80f101921b5c3f586f50e321d240c9441b98ba4a321e9c3510c3218842c59269089e0f4c2e2822f155a1fac36b80c901e233742af8cec87a7113c0688d5719fa08a407880c90dae1fac37a8719052e0aa48f0818f020e0544643437388d20eec6fa844f02a636fc6a88e1919f23804626806101e22b941174189816e188430c8bf91812304c61283510b8a30744ff858b0e363042060c5f308ce030405b81571839030606085f2830702dc5f880f1182d05de05b8bfd02ae05dc91c818309fa35aa0c1ccdf1ac635bc22c8d3100c2054c0c180c901e235920c1cd6f08b234c403080b717fa1b643ec87650e8e0e744df8d65078e0f9c0af8d6682ef06346b5415382a60b941718d3e82a721b46af40c1a45a19ec2338681071e02dc0ae8c1c816f02dc0c1818901820ddc1bc833302a605dc90488230836117c4b7417782a603042f3818282a7060c35580c1830602dc060809302a6492c0d080310862117c1bb929706f2106a0a9c0c101260dcc0c480bb0186060c0a980b7197a33040bb8cbf06ee0a9c1bc803307a610c20bbc37302a6330465e82810182462466584190312031405d80c3030601743ef87c3251e498497f86b8818302dc060808f034200bc15380c1011e02dc0d0801d005e492c1b9818302a605dc2f287c3186217bc9119219017e097494e46af8f961b9a2f7c18902a605dc35b85c512f117960c180b724960ddc94b8379031a106e04780b70342040c8fe81a3249632cc9688cf881830dcc0c480bb0186060c0a980b700ba32f46608281018202448b882a705520ddc110922081830a040a98ccd031230bc65f80c10e2217cc2f8879f08ca15443b48ccf123e332a0c4c18303121dbc20d85e50bcf1f7c10e45e5830606243b7841b016e0ccc1bb837914e6024c90485e523fa06842f3896f0346040c2308bdd05ce1f0a2f2c1830ede179420dc189012602dc1b9841b034200c4218844f08c22a2c2f7441b83120dcc8c4818302a601743108619197a332c660828105ba106c3e1858b08b6157c644882d243506260c181890d5702dc190837714e61a0433d86ab23fa1abc36ec20f07291abe355818300da482449446ab82a630bc2f9846719a5179e04780b70342040c8fe81a30306)) (q (ReplayFast.packedGroup 6 0x2ca058c08d0161151e31d85468a9f18ec2a7454b8c76152a2a6c63b0a99128631e84a0893b18f424e44998c7a126224fc63d093d020603280808ccb18e433246698c7219a2333c6390ccd066e047819a8333023c0cc419f811e067a1ebc06b07ad0f6603583d8816f02dc95446cd874245d2361c05122c51aae05b8c248d3f02dc60b4699816e304a2f2c0b71821170e05b8c0c8b8302dc6004431816e2ff220fc0b717f10f6e05b8bf0875702dc5f54393816e2f921c6c0b717d90e2e05b8c0886e7176c34b43538a5a0eaa0dfc0eb253506f60df869503790abe2ef844283df01ac1ed41958a1a45b20bbc6870d2a0e320a0c3930d120e2a064c1ef150a2ac40c389668183030406486250c32492c19e40c982ee030405b80c902da304c604808b03ae47f40d881a32446492c05b8c0117d64afc5f28be705be017c0ea80410282026c36687eb0dae179460b4141816e0aa4156929f17f9032606080b7032a032460481731b7a05040f18dbe828303040c092e519d205dc6bb8db7039a017c539870f23fa068c1b98db8819302dc0648c1302e64ae46fa40c982ee0654539870f018203240b38173055e107c0f1931d19f207546c480ef06f6017c045808f0282067c0d192028283017c08183530281107e06081770d0229cc38780c9011e19fc8fe81c701ea10c420f85c086a71bbc3e586db06a5170695c8cf8886301a422780dc883f03048fe81a302ee29cc38782af03aa017c045841f01de0dec901441f82ee4ae46c442af811605dc539870f0cf61a041c880c12496322c64b837b083e0abc22b8c8f069e329a20fca7300c62214653834f1521032692580b718024a945f58bf103aa0dec20f80b724962fac02f808b23fa068c0fd87050f961b6c064844f09fa307220fc1e318390dce077808b0bca140490386d486a7022c21880c925423612157d24b1916325c0e780ef06f6032436a87e90dfe07ec0d18cb303c647f214bc105028105de060924b0c4a18648b081771b2202dc0d08c0882ef030492586250c320cf40bb81a181fa08920bbc195018202dc609817703423092112c345060d068605b8a7317fa1164172924b17d6017c5f881cf0116060c06486d70fd61ab405b924b17d6017c045808f183a078c4ff81a125da3044081810f17ea0e745f38225008e005a0bbc0b717e2073c0458a7300d2023c1a781770d3e15442fb827901b600bc0d0422f816e30120cacb9d0181054e12a91548183054c66680c114e60dcc1a78ccb073a115c6638cbf05ca02dc5f6923902ee333c66a83e9032a32e40b68cc4832b018c0e780f11b61054e0ca8d91032a0abc0a9419582a6189430c8195018229cc11780b718260a5c612422f816e475c60e419582ae05b419e41778ae217c20a9c1531b6e03045398d5f0b86370c2e280b718121a0433f8ab11742061c6c8817712cd054e33d8681032a0e440608a7302a636046778d6306f608ba151c23304c509860a5811e831b08cc13041538182065433d868107220a8c539835302a60d4420f818d0b82179e06780d109f91706539867b0d020e440c680690cfe020438e84dd89aa13ca0a9c66d1ab635bc5ec8cdf06f62ba45708ad502a62a020c6cd6b06a2362467c837b0319107e33f867d009e01343b0897b089624ec49e841d12710d4e060834f032a19ec34083910546074c539870f247217cc06884670bce35ac26e804d0b821b5c36c87eb0fb21bd438c8765083e17c41a784dd00d215441a983dd01010d4e35583c71bcd0a8e53980b718020f4c8eb8352832b02dc0ca82a31811065605b81950546304a0cac69901820a8c05b8c25016e29cc0ca4699a3ae1a62355c457259d1a7e05b8bfd0306305c6088c2105ca1144031839d07d249ba34cc3d3054703f4151830689bb018c6f3434f88ca4c6a151c6810cf6062e1a2838e818303040c58cc5016e05b45f640c1831603046638cc10d0219ec1c88cb906f60a8c8eb8cd70c4a188430c923d0b160d0c17ac1e713fd0a8e669818b83160a8c6c882af816e05b460442a3831603046db808719d2072c2e192b71aee33a40778d3f00c20b746e1867b0d020e44157809105460a9c154823525e64a42157c0ef00c20b7406486d70fd61c646af82290b8a0a6434f89d6853b01940288080853713748ab4297816e06569648bfc831748c40c586250c3231b4355418d988229fa0c5c0c103160bd40e98087031a351c6c08df919de0dec07782971bea065427e844f05350a5e6c08cef06f619ec34083911ac608be1a88a80831b19ec34080c10722062c17a81d3010e063411786ab032a0a5c66e8cfd00c21bdc04882a319e60aa416080f319b609ec948429785ea0dec14b84fd1aae188430c84630b1648f214bc0ef06f6074c043829708b20a6e030809105460aa4160883d23d209ec68f429786f6074c04384fd00c2024497e82a305520b048f1827b1a5908be05b839f1801065604886810cfa485c151418d8cf61a04060839103160bd40e980870c42186414d86ab06a601940c6808d01ea0374227846324d2162c14b83510d32179436b87eb0dea1c6414e8011045206541178d56853b0a742e28cfd06f62a0214bcd6f19be0dec91e418d8182062c33d868107220a6c33f867d05aa070c1a7818d0182062c33d868107220a6c33f81c3069e0d4433e82d5055e) (ReplayFast.packedGroup 6 0x159e2b3862c999f2a4416b4cc98dde1cac29e4cc7811a02440478ec11f9606ac78f4cc585aa032c1834cbb803600ac1314be597ca172265cc6750de932de48585d3107d327e39d8c9e99671b0c1ca478b861646a2399c03900ea1ccc3c54caf841e0e3a655c08d011e13ac10881c29953032c1814bf197e21bb2653cc010921327e3f38656936308ec13c47bb8f764c524d1c9b113460ebc4cd42438bf6181c25342418482090c3164c9b81120b6c9734c93846609e2648d1130a024052647c0f9057a02d2645c1e1033132260ed80dc990f03fc63ec1dd01b931ee23283d898f33bfc0208f4498eb166c58b4c6d8b2a163c58947fb8ff61f6a634c439086a3a8a51fca3f0789319e97584e098bb03dc7544c5b83a204240c74c55870a11ca627c7650ded1f8602487e0989b04140848e92988f19443164c4581a217ca05cc54d0bb6177405c4c4188b615541e34c3d81a209e400f8080987707349248146986f03e405a4751a33e1d42619c4f1015e071a618ca77130a16745354bd586c62f52617c21b09ce146a612c51f0a7d308623e84b10925304623e8c10983b1b6460bc50518271d944014c1189621b6424987811001303635186969813139c24c4c05821e06625fccbf9093130063a586f68b97173c2e54beb8c822faa5fec6a50a212fe631385468e831d048cf92dc97eb12d4249874b0fca469a5f8c78109252fb632091a6842b14bc29680348413085410480dc97d712bc8d34be7896a2f625f2c7490ddd2f7e33c85f9234d2f7697b865497b70c2c1ad45cb811602242e54bd9a5ee469a5ebc61117a61e5a5eac1ed071d2f4e97491a68b9714842e544e588fe13925cec0610ed249b44109275001a09ba572c08b08b21db256dc08d01ee0372564c01d04b92b0e278919d06be037404681c2957b07ec493809a956b2af40e88ab4957b3f740ea81d31edd2ad60e98fa8955b4a4c3b14aa7878e1c9403b419b88c6075c0cd821509e92a7e8be8142953b010402f80e3153a0a5c8e786ca953b06ac04d4a918c76098a543c03f01d60a341fe807694ff13ac0e34a7d807e0f941e38a3f8e4a01d24f4c04d0165279e2aa85ea8a331354289c5190d0e144a4e0c09b124e07f24dfc1d52565264e0738045087e027a4c5c051081a02022bdc0310222044c0f785778aee15ec3164981874a0e8c316497b81120b9456d4979a3ea09ba4b7c47f09bd1f4e11187d32655258e03381e501b9250e01c83f7087e01d44a0c733013924f60f4916e92771404238493987320f1249bc03122fd24a60fe809d124f4a4c380491f84de00541e3488588ce17d243ac46303dd21b623183d8907b1b94367482da56a07f2411c46322fd1ff618583548ff307f43fbc70324860a5a3fac43f01391fce28081fc8fe315bc0f747ef82861fae8fd8274859b45ec00b42cb859a0b2c34b47e985ba155c8c3826e8fc3123c09647d98e5a0bea132c23704c91f5e95780768fa71afc90e826c85a70e641e342cf85a61a4c16747d18ee611c23e7c7ad0a851f3609e919b01711efe3df80748f971b3c92192b28f8f19e43a9837e8f8301cc3dfd1f70dcd1ef622a84728f771afc8e792b286831bdc3b2850286730ce430f8340831302140c4472780c21c9a3dcc06125111af633786bc8f5f01ac8bc418588ae061235cc0630d71196604486588f5303b45eb473d810a1cf23d3c66f229d1e7e55e8ac2852f073414b441b80d6106a3cdc1cd26751e460e693228f1b114c6f5478b810a48ea03bc05d00ed01ce02e807280eb017403a407980ba01e22e5c6710b95172633885c88b8f19c42e344e38ce6138a26fc67309bd150631985408a8718cc2a1418f810e063a136c06104d9027e042809e81430214050429981120a620c8c08703210f2603183c8878f018c1e3409b810a026a211c08b08450f1603183c4879b018c1e643cb80c60f2a138c06104e109d6030827484df0184137427380c209ca0a1c05f0285051602f8144828f017c0a344218116108204ec08501390c6631b8318862f18dc18b431b8c6e0c6a24bc635092d125631a8494892718d424943158c6e0c5232bc6310cad1a6e337869a86ab19d41aa44e58ce61392270c67309c10d6e33a835a86b319d41ac43578cea0d5a32dc6310cb5124631a84908d3b19bc34e453d8c6614f229fc6330a7d1e0e3f087b88ef71f843c546f58fe21bd2390c7f10e411ac63ec86b08edf1f643de46e58fb21b923b6c7e926151aa63f486a88eab1fa43b647538eaa1d4a3a2c7550e891cee3aa873a8e471d5439147658f521e9a3afc7a90f351d663d4878c8e971ea43c146fd8f521bf23a4c7d10f8d1d1e3e887ba8e571f443d746b58ffa1ad238ec7fd0f811c6e3a587ce8e331d2c3bd47158e961d7a388c79f0f991c363cf87be8e171f2c3c847058f961c12356c7eb0d591c263f587588cf31fe433c46f78fee19e237ac7ef0cf11bbe3fa86788ddb1fcc33c460d8fae183235ac7d30c19005e35a80168d631ac400b46ad8d5a005a354c6a9002d1b9e084805f244d1b6e31b92c48c2319cc30846d98cde4b32335c6390cd51b5e31c91688dab18e48b540b9811a02e205ac08d0169152631d85488857024c215442f812610ba13cc06904f10a9e04882a685430244150429f81220a7a331c6390cc5126e31e849a87ab01ac1ea40b3811a))) (q (q (ReplayFast.packedGroup 6 0x4140df82810d7e20b48e784ff0f3638f475b911c9fc31fe411680e900d601a41fb8ddd03fa1c0c9578fe1037e41d27f0c06b2159377627f8ddc9fbf08b43fc8e3b1fc20fdc7ef806b00ce3eaa7f0ce3b0ff208b403580671f6e3f7e0828df106f24b4275bc1cd020a03a401d86c10d8a1b8c382812d03fa122c27f8eb69c7708b406b806b0046068c0d28e3b03323f8271dc22d03461fe41fb8e3b01ae008c0cc4e3b834a01ac7ef4e358356038c04e47f980ca01ac73b87f9230239e23fcc06500d639740b8822d00ca01ac8f784ff1c7639dc078806500d6019c71681cd00b61fe406b806b00ca008c0d181a51c6924a60d58928907b0104071883ca3f7151c8f8c627093d47be032806b1bba39da71ec4b70976204c47b4e3980d6019471c8e3d07be38ea725c06b00ca392c7358e7707ea39f2725ce2f1cea0f7c7424e2387be392a710ce2307be38828f6ce5507be39628b9ce5b07be397a717c3e922e538ae03380651c560f7c717482d905a01ca889c06b222547a6159809ea3cb14ac2a351e38e760c6a8f0c645234d39b61f78e6ca3bf0fac88551ab8cae470c18b4f4981d60a0416e876d02921afc0018072845b08b47a491ab23bb0fac1f283ef221546fe1148726a35708b47a4806b235646f61fd8401220146ae03591a1a23a0fdc881519d85c64a0a3e9c27d0fa53d26116806b00ca3d2473c8e7723030fcc7354f4980ca3d248bcce8107be39c27a4c0651cdb0f9c1f08e6e9c8b1fec1a64e35833238d2116c22d1e9245e4032918107be05ac72d402788a6019402d919d1c9e0224171876d0d9616e406c80cd00ca009c00c85db0bba151405a842b1c8a388473682b10872027a8cec025054217742dc5185819a0c0a8c0c22d1e9201940b58e5ea2f33d24116806b00ca05ac72e4f49845a3d241fb806b02d6444a7a4c22d00d605ac79090c89a07340c96e4e29a01e0fac8084e258bfe0c5a116c06b045a38947a6422d9c520f941f58f48845708b411586b49c5301947128e28a2eb1d9c936917b24ea002c0a1517387c639ba8b5c5210b9e14fa8b4c81b03ee222a8b0c5b90b6e14ac2a6514f819a16e42ee83028b13470418d45858b12186c2c25129839a3a42889d0d3220b0f948644f6f801e0f32739c12d0916136a6eece731ede0fdc0358ddd220920f60d5883c9fbb13b424f4fcb8c821a6a7b7ce7300ca01ac6ee8e7a9e3f177c057844c9ce70f7c1f580d901ae019427a8e729d6f204c26d4e0186ce4712210c39d084137e60e891aa9bd71f746edd1c106293446688865a907b027441e812c902737ac75b88131bf2198470080cd00d601a478f906510620c1c6ed4f1f80ca0fac746c3df1cb5389e7908e5c9c033adc26c88a8954f00540028aa69bf30d246fc48c583da05d2409c34b1d6e13443518eb71bd6204c332864d1bba3a344628e0100d23c7c83648c589b22282409ceb709b2204c454489d807e01d41db87090d81204e71385a9102604844628eb7095e2272713cdeb1d6e136406c80d700d6019445488c511f20ec427a8e7307d6441244ac47d2379204e75b84d9102637ac7128894913b23c447f88d708fa46f48d08c20912b204c75b84af00ce019444e889502ea225c0f691b490273adc713806500ce05d410784d91bd601ac6ee90d707d6204c44a4f23839a1db2713c0d901ae019427d8e629c4b01ac71283eb07ee3d1a712c06b00ca389c1ef8e249e430fac1fb90c49e3f15648794d618c9e0d1c6b04e8d80d601947469129080639ea746c3eb07d23a32770c5dd0d2d3b1623e84909d6f46e406b806900ce0d2470cc377067129f61cc8a7c9c2733bc18a4e0980d6019c0328e891c62128c73d4e058946235a422d0d70abe43d2409c813024e2112700c06b21ad37e606b806900ce0ce43278d6106ed37d63a9880498670d846194df1819a0c1a6f7c28104fa40da6f5c3491bba439a6f3c06b00d2378629585869bbb036406b84f49bb701ac0328e5d0502427a667c68f199d374e362876707d6499a35cc6b904dd371e313862b0489370e1cc83e1078936fe27784988faf1f5c3bb4dbd8042009c0168033228a12726dcc46507a936de2ba8c929b6b03442fa4771884617ac38887709b63074408481429b5b0ea43164d9f85c609d26cdc0f50101366638d85ea841308246c747998e921e626c8c6a52301334e290853c8bfb17f42ff8cd29b1f13ac28b4d898be21f0a6c0c6410ca91236303848d0a85351e2958d469adf0d842ef80af05a935ae31b82389acf391c83183e520c9359682e90670b8a41c26b1c64d1ac31a8c3324d5f8d4613443334d5d811a023c10781bc92f325e403b4d5ba11a3bfc15690a89aaf1df46a8c7870951352e26b86669a8f16ac2a34d4590ba049c40e4d3f85663b82698cd311d7a10d475b4d31887210ec7d74c4f989e1412696c2cd052d349610d83949a3f1d2c2484d1b883a2afa15bc2ef056d345e7928f21034e3a7a688c7dd23824b72684c3171a071cec3f391a69a03023404882d5059e177465d4cfd8992126267cc53f19df1cac39b4cdd86be02340478cdc91f720d42ce88fa847308e436d4ceb8fba33a68e086da99bf148429f4cc78122331c66f81a703523c8a66fccc7011a024474d81a51d89337627582170385336e20e85c699ab11fc2494cd389260c5c3c2c73b0f09) (ReplayFast.packedGroup 6 0x49162408b4e852b491414a925ea4d7175c37a4cd399a6347e68f87b0a38f13c48e35237a46e1952933c7ad19a5498e10781c6a4bb1cec92e5261897a0ec4248525f8bc6191c34d525d8bfe0c5292dc5d11801496625a8b7ca4af12fc5f852558c1e184c2c04b4996922d5a929ccef063530063378641180145e63b287590e96192423e9178994f18d4653525183da0e026d6c3a71b59478e8f18678a49f12d425f8b74a493095c18d52458a4a178c2e349dd8ba617444ee5241897e48fe09391e4a47b12fc8f2c5fd23c9300631b8bd8892f300424b5207a40e2eb291dc6710a42173c91cc7ad0a7d48de3ee8795157d48c60688dce96e312e45b8522ba302469a914d1450931470e8e1865aa44f192435e52238062373a5e9c64117a5488601388b0a437009c4575217a2c2153a909c6310c6e216a71ac6451c692f6e0c08bdaa42318e43508696969312e45a4520789622e0a902c20501b9480e23e8b728f1719d431b878aa34b0d9c1a691a50ff9480696e91c3069941de83b8800a3fb12d42608b02a3df130458551ed83be04540cc51e9848e15328f2d1a71d0f1f748e0877f1d0d37ae6f5865a9fc319bc7f04e258dea1bb43ee919f1c4a195a8eec12712c947462d491e4a37b178c58b4baf8bc62eba8d0c5e316d146162f18a6e95f312e42618af8a30316243ee51798922129c1ef8502a2e71d441c0514f81e627120a9c59d02a5444e010826297eb11f45fa4c0d8c723032886c7fb234d422e3228a6097eb19145fa507984b6153283bd2e9069941d64b5812716d93f8637a87dd069930ee02f8c3a9fbf156448d4fb7868a0ce27adc66f0dea1f746c04f2383ee2b9a582c4bd097e12c45824f1f8b9e2eaa67bce0b0a0233da75bc5cf16c53a1e249860b062d3a0e337864117b139ce97b865a9ccf24242e788f89c7312bc71c85011922123c7934e399c724432727c4bf0962297a725c66f14eb19c453a4e39891e3d6a71ac4b917b138be53585cf14e11dc622c87709383038c4e0497b83a625ea3e6c0530f991b8607186e0999f1a2c6674dd381da374a17dc0f305f5279e22d89e68af711942bd47e985061fa20c2c0ed0309357e02191e899fb0fc47174c758b1e31d23fac0e70fe9250e07389428cb30b9432c473d80721cf23d3c6310f4d335e2738cfc8753078c1d44ccd83c60662665c0411c6932fe2788f1e997b0d2c6af429780be0a5a20dc0fd08351ba6043808b199a46246658089197e29cc65e86e919ae188430c8e38833f067c01891fd01b6373c0f080c0917b078c45e48b78ad622da6cdc04d1b3539262af86b89c7b021c0448bda9c73157c2c589009c6f048418d4e33899214426c7c2171b1d38ae2d486650642160a711c02f003a098a710c0eb0d713816315833e9be347dc03a4c6180a231821e4c39907912a9e23085f68d732a9c35c4ddd88ce36e60f484fa9b3f08a46cf4c9b80ae04f2645d0e121ee17148464c6d98da2ee42ea8b3a98db17442e78b34978f139c24d4b118c9619143248bc693d30fac71d49998ca214ac2c0493181fa0c1a495c3b307622662494cb1518da2c42492c22305d209b2490c0f513d124762998034923719048e8869a91a315bc6dc48bd823a25ca27cc04b07ea14ec1db43a988be13e219bc3370752249412a892a8753093c1288930866f246c4908257123908f60498067066e0cc411e862d075200d245bc61b0c261884313880b847a09e2404c5d50a79201e40388bd097222da403c4bf096a23420dfc4f1038d009e0df802700ce38ac1f283eb1f5d1fde23f84908e3f1a6c8a691a68dc30104494447588721f2a116c71908e9009e0df88071c4601946f891ed05ba381471e81711c7203bc7258661039a08b408283dd00b63adc71086e10e3e0f7c6ee82011c9202240008e4f004e2f348b0471f9c460b740b88e3901de05c471c8345039a041402d88091c92080427f8e828dc3019440381bf01b21b8422d84530be63a1a370c065100e37c40df91ed1c0a38f40b88e3901de073411680d700461b841ef8ddd0fee07f40d181a5033238ca0cec19d0e3e326a3fbc05b0fed1b860b88e3906f6388c16e80ef1c9619840e6810507ba019402d8e6f1cce01244058e49191607f427f86e09917019401181a3034a322c71b46e1820a1db43708e729d6f06fc4038e2300ca37c48f682dd1c0a38f40b88e3901de0734116810500b602140d58e4903fa13fc6ee8e8380ca036406b84fb1d05392638186ff24861db41de81429be3201c7028e3d02e206fc11683dd00ca38e472581cd0cc2453c8c28df122c20aa41bc82c71c4201040d58abd81c62af2711c06900ca388c724482b87ca443a403c22d037e38f470283e507d6201c1a28df1215d201e1f583e5100e01a41409076900f03ac01d80730d7e0fac1f2817100d2016c403882b20ee40441de82dd1e4538160df91dd1d6e38140df4eb7837e01948bc4e3d837e019471e91728f97010408281cd0f9638d271ec1bf07d6444a3fcd0f521be171484541bf80d61fe40df8f2121a538a61b18338837f06fc3fc806b02e238a271dce3b07ee0ff48904e3ba202100c8834e29a37a4682416c3fd1b8906fe3fc81bf00d6406c03583f71c5106fe3fc806b00ce38ec7ef81bf039a3edc1fb8faa837f1fe411680e900760f74035806900ce3f8483c8fb7216a)) (q (ReplayFast.packedGroup 6 0x35c27d8809097221541a2934ca6a7154453e48559fbe194442a53518bc21c7a7efc55f1fbd22be035806900ca41ec892934f100645e420888aea69f18fc34d855f0ca22412404c64f121d1eb63d68808a32712fc8c9534d80d241b29a5c06900ce18a430d833e8d6b19d418586b4a48f01ac03480670ca24cd4314834291ef17748f8854c900f201c46484b111ed0bee17082fa9b1f1a946c751758bbe41e26afc0e51abd38ae32786a10692352a6e9c05f248d30be3528c2e947f017c8ba44478c9a38aa222c4470d2211123cdc3f7007e01d2001cdd307d645ec3cd8013000628fa6fcc0871bf145ce8b992dca4d718cc9354c138a06304c8d744978c6a125a9a4c2fd01b914c6298917e98b7049c96e46fba3e6316a0d6c1ad0df64b729a3c11b03314d162658bc6a68707dc2824d81979217445a047fb8ff636029a0c2a705ad4cfe0a5833ea67b03d405a533b8a5a151a904d20901814cde02081cf157929fe1af821714fd4cd632885869713121c4b94b1181b60dc40604261825e09821c9cb11171102fe2e080bf072542be185904286b30a440c0835884a7094c36d507f849e42ba551c6730cea2a8a81fc485093d40d62ff91aea0671a240e34ee586ce2c1269fd07f1a7e40ca76bced7210e3bb4158903e9daf3b5c15582b31dc93b5e76b82ad2069410e1b3835695672acc0e14ef1a1363bc41599042817f45c405f82ad08611fd602287f4959300bc5644f5b8c623d6a998c42f265f14b42a641438286002c3b6532d8b8a0a62995c033005e25cc8ff80db1b9e0302994c3a708554c9e26584a0a64b0cec0cbc1610685047e0cb81c103b2047a991c36706fd42d68d686daa15f2c143a886da9cb3396485783e52169394e0a681ea9c87194498a862c9bdf394c7218def205d4c7e12786daa63b033c1bb531b86764c56188931a9ca74c54729531b862600d234ec6410d391c7e320871e9e9301847a45319a0da398c8538f9f0f22401a98bc367235e4c1c1ac5315850e09ec72350ff9cca42a4140906ea17b42f487f837b205508160e381c5040a25ca861c16903792a5654a86db14a94296315833aa00b430c852837b20090d561b383549ca7417c6f78e52a627079c19c5311963e11b45a1521189d64842902c111022618b2106c20d24094c16982905f050a394a985c9191072165c483530999d60d3270cc06701ae386293dc657069a49ea5c4c64317114c16141828d1c8d2f9e3188be6a0ef41dc7e552ff94ba12ec5224cf984ae33e258dcb1b09762e3297ec6410c8a2e4297bc58f14dd4bce27591c9094212149798685089a110c0dc88250a254bce275851b0a2206e441284449437118450d52f18b222f0a976c59b0b3a2682901c47f24054bae3288582a5cf16744ca4af787662bda8d9d1b30fd94b9632492d90d35134e32684d2a5c7085c35084eb09ae146a269c6a109a616b43314af787622bda970c2110325491623f92449c6b18c471a46f985da041c37c52db89de127a947d28f0a7d2476298891ca5b34b7c25452d78c16138296ac0f113894436320910c97a71b645e988009aa335443ed4bd789722f5a969c0f308e54b46114819d85b60672967d1b30e61319e324848118ce46ba50dc09314352ebe5d78bb4997b13bc65e52678302070260bcc17235d32f665e861d24cd4a5e94b85d30b9e2892933c13709a2126a709c3490ccd36b6338926699bf384c66f4b998ce619c45cc479988c236b46e745c78f32171a4fcc59f13f14b364c081eea47718cc91d514d8766334a34ed1a7229a1a725ebc64517ad38ae2958e2aa597119c27a4e838c623a0a964c45f06e146ce3c984e0a31f12f48d9918e8dab13641a586d4a58f0d2433252c58bb6151a960c3490cd14afe37a87ff0d3547be22f842a988f0eb48c74bdf8d521d5c1db4a478a56152a4f0d195234d27764ee8a4713c12e56339867117292f6631d852b188d2e963388ba496632f7c39d83150c0a17fc5ec4a2188fe1382500ca210ba2174c5004a21966217645104b5d8c0a0c525a9cb6b0ba62832586c6730ce22d4a055c4f10bb602aa582c2f306f92bee046809308912be657d8b0515f24afa57dcafb23de2c3257dcb4716ba12ec57d4b0d961a12cc5bd52bf969e12dc57f52bd930a16845224e738c6239ca523c5d9148d22a601388a8a577023c04681c4a35318dc8d44ba38ce619c45d14bdf8fce2f7a95ccbcb0ba628d28d8c7ed0f2613bc3088c4f030246c2583c4b909862c1a59dcb3b0ba2174c5034d7380be35ca59ecbc90ba628ca517ca2f0ba2174c5044a2f945e176459e52b789de04dc95ac4cf0941498e09b9262a5630c2418a52ad849e0c52954c5870b0611948bf52a78bb6351a952c23704b94a7631b929c974b19bc3398ba4a543136436b529d8dea1d3c1c051b5896246d294dc52b0b1a152a94cc5db0a992cee59d85d9145945663399158a52f2ee42eb8a2ca52b45543ee86091bb54a3e2ff8e12a51b014c058497584ae09544ba52898ca214cc316528384ae09544bf52798c4e187493c40ab8156113293fc63117b149f62368502a4f7190c3228b88a4f309dc2c54bdd8c622f721f6c3ff07f20fb48805193a326469a18cd2790631271e12789c6a4f3048424f4cf999f20c6a93bc4cf09352c9e2e88b26a4e718dc37a5271a32a3602928c2ef24a1) (q (ReplayFast.packedGroup 6 0x7e621a84f8832f0c7419492cc831f114c2518dc28253115c1ce83c4824b0e641f0848f0769035e13f874e80d74b7402dc7851841009e0758076804b215c1928025031e235c0fc84af11e247843ee91c100b601ac41c8907068a009c45880d706ee220492386db0b56095447e406b895e47843ed914b004e01ac03486d90e3e0d8c2f081fb06ce065c314858b10e503662ee8d4680b700940c788d703f212bc06c80d709f605ac0b8805b26a208aa02dc1f90aa212bc47880270ca6016c40788b110724c2c1a284cf111e23348f087dd0efe3084094812508fa1f943b287db0f0e1f8c97a86450702464c28184a9094e07cc22982970782374c375826b05e21ab4124828e8457009c034806700ca1c7c1158f851fde393401d8f30845701ac033855f1cf6407c7dd8f51007703a414b803b1be107ee32284af00d601a40fd822b104e22842c5852b0a3a228c44f85cf02a508ae0358069099e20a4460858b0a56147446188bf1d6e054a0fcc4af03f247843ee877f004e08ac42f88b0845747843ed914b00d2019c11541f980d238620c7c6fb004a23c40348067031e04840b588131232216c19c83630db2304443e87ff11924c0409b934d1036061c474418f804a036406b84fb11e20b344098171095e01ac034806700ca016c9098919101a216c90d84cf1192063c1b28345039a222c0fc888b2436133c464847d0c922034257883707861b6460987ff100220143bf877b0ea60df41789355094e10562298dd28787222c1b3887c86cb11f4324806b00d2019c03284a925ca38c47c28fbb0f12116c2af80e90efe29f4762418f9c823c9c7f7901f1ef600ec092818e859b009425788f100ce01940ba81ed1026246403480670a0a1e848a5822b9c521b62012c02501b2035c27d806b00d2019c48a866f059a18c4320836517da1f6c8a583c30db2449483d8fc71e3a0ba42528fdf020a0754959822b0fd50f0e166891506ca009406c80d709f6009c035806900ce449483d8fc71ebe1c7c8868fdf08b60f2c08281d5153d0d9616688f1004e01ac03284b90822225a166c813243601ac0328410831f1294324866f0a0a1e8c3d0877f229608ac76286d907320b344df4025922a048406c80d709f623c4034806700460064012818f027a068c46b8e091026201c83d8fc721da0594013902901d20d9417487910fa642e482b825d05520b1c39e8f1286cb443460888c8831f036406b84fb064a204c0c788db06ca0f0c4348367068a220a1e1c027112e01ac0328e450b1a10521b2c06b00d2019c86b906d06724d2c1b18e4522a2156446a418f81b2035c27d818f01b2035c27d8365026e0f0a1b2c06b00ce0d947cf43c39026036406b84fb11e205941a291690a1240a21b2d0ed0946435a0c7c3651c121924478812101ae01a40338023097241ec7e3818f034606647f186e70de22084886922b04fa24920c7c64911e212e40338fc706ca048406b8023026e06647f181d102121b9c37591f31a06063a1b2c81311e2216c25c8365026e20421b2c84f01ae008c0d181991fc6061c42143258c9e23c41929359064a154c30e88f107860d948b4455ba35a4b721e1c553064a0f0c8b2850991b6036406b806b00ce13ec7bd84a3203d0f0e192861d06cb0d9446d43699bea4c8a1b2c4af1b7e201a192c77d0aa60d942848813101a484c478863f00b6246433787bf064a202446484db08fa0f7425387890eb21dec3bf86f510061e9476291af0d361414281843d06d20dac22a81f913890c962a983650efa1efc409921b099e1df440983650aa6142406c80d709f6156c3288905078601a40338f850f7e246442d880d11e20194464832506c60da41b5833902e205ac7f78f3103f204946e94325983a304483981ed02420c940ba455b8efa204c1b2891910b6484c4788809119211f4337880d0c7e016c32889050782157c2ad869b25ca1ffc401877f0faa1d946109355061a14140948d2c9013154c1b288130efa486c26787bf81b2035c27d8813123223c4284861d00d601a4457912520f623249a788030eca4d0c6df881a8efb0d9437dc81311b51426409888a86cb23c42a980d901ae235c27d88870c7e469c3f3875300d2019c032877d06ca0dfc1be81ed05de4c6419290731cd21e447d443658c7e469c3f2876526860e043ed878711da12045eb84a903a21b9c28486eb06ca1bea3bec63f234e0e0432887db229644341b583690a12238492f88e28a13469c3f287650fb61e1c3ee879509022f5c55f85030952021c2288d7287031f9c3a987e50eca07e428480f30701154e9ad884b10121efc31f8651068a3edc1b18ba5221a18c446f88cd120e220423e881f06161df43a5860d0f0e1f9412185530ca91efe06c80d709f61874066806700ca008c00c922107ba133c8e48fc71d1236fc05981991e263f8c01c80e10f7d4886910910d06c63eda9adc80911e24d6625c88d684ff4c049a641fb88fa1f743ed87e50efe452c3c3876522f2308476291c51f96129c2818505024e0e640e7845b01e207ec13f83c69f6f01a40338fb6a6af061c3084e7b80d6019473d855f1d1d49de277813724ed4d56085810509254d36185835690bf133c40fc8f100ce01944668c210242049c0ba820f103d215623e84a69097036406b84fb109601ac1a290d6909723c4425885f01b2) (ReplayFast.packedGroup 6 0x317e079904897cf207c68b4bd389e2110a5d6cbad1eaa10ec7544bad887e10d47534a05903e34fc5028e9e973b0dec81b47d781da1f5c1b24a9f9a42323468a8a9f18c50a8e31d82a296eb0734251814696af114c28083e708ed2d3e01083d4968f04146e94b258372299254fc4a311911cce070873294cb014c09e4a11886a0d942e289cb8eea1cfc2114365886a0d9247dc8c911e318e431e89cb11e212c425c8a5291e3272c31c88fb11e1272e31d8639142223c425a8bad04aa272a508c63b0c7218f425884b91275240e2518cb0918732946f18c771186232247dc4b514d123d66688472907f26c464982d69033052451f80130789171e98290fe860b193c963423986920ce204cc3eb07be39d2041c3f5223900b604188fb11ce19cc04186310196024c0468091005a240c65b85c70866231c485883f08fe107404c8a1110323b8c42c8239056642141828d5d19ba048492b88f48473240c473887b196e19cc04186310471171e4598a65254e171a481ca6501b2171a41ac5f31331171e04188350b2e240a016c02d0b8e1b5447388ad256e026440c402d8b1a177453284cf0059299645685c78b8e020a50fc64517cd244e33a867110ed026641f8a11013222ca36ac5db0da90a4e149809981260234048808f01323b8c760841d030e21da016c0d5005a351c0f7840e8dab13b457d45c78b4220d2269c4e7099212820b2c5830b1d034e20e85d10b8e137a041c9130106035401681ef01aa00b4041917f0b1a1b54069858d099a193496040d38c9a134c06980cb011a00a400d80910056163426c86630cd21a143438689060e0b5412e8a1f02ca081410f8cc71031059604680290036023c09e81650385281615882ad1e51134e04180d5005a244c8bf84d303dd1aee2ef915c85ff16341f88e3a810728140658913153e2c9404183071a01020e41a8a9f01960bfc145828d00ba024c046808300360244015808f04ba299481b903d1faa40ec769903104f20c9c1908457073a0fc407085511efa40e41e381d105ca1aea592c64f0b1a1a249634a658196006c01582ff04ba299254fc58d1ac12996142828d051640b252bce970a763a8a502ca050b1a244c32780cb0036020426c92c0940b28140498a57121639fc53285c51d1d29960488e5094af03542f94a4d834e07f2525c0d309f5287e0468091059e284641f890b052621ea502c0d501a613f24efc307059d271e2ce825523020d324dfc4ed23e24a624dcc6710ba21bd2458c59d116126962ee9078930f0b5c07c80b2930714bc12c9298924f18ec493497f983e256e4ad8e0291ab2354529497587ee37524adc3eb1bd1255e97b8a6a9233056c19e48d58766292a304cddb0c121502464c919119218e45c748c9919212fc46a494d81da03ac6c14145820a0512138c22304fa09c249dcb6504aa26d246bc98314ca09444ef48c991922972466c975138e287a464c919024e1a3434188cd11ae130425f894d03262322466c9190c72233425f8b8e919b048448c848f119a18ec49d89571702246424788cd0c5e09544d285d51b5a26e24abc63b1866255c4ba8b7492af1a3431d86830c72256a49dc9571275256e0c985b91ba9255e257868d0d06146a49dc63b0c722dd45bd83810bae17545088c331649249e163825e924b182418a49198c7a2d32483c63b0c7216e2482c1ab066d23f631d805104c608d412f868f0d16366c36182d491e318ec31e8b57135e095452648b78bae22da476c2dd04dd23a69498cca91c312bc67b88e119e1238e907875691c314046ff48df81da1e6a46bc63911ad236e2e78dac91af297c31c863d169e049c4ad48cb82421a3434786390c7a4aec6a288ca91ab2de452e8211024e2562466c9bb0c722e3c31d859d1701086634686830432146a092c0490249232631e895714ae049c5a348c3894637923c8c0f30f210e9e1d38dce9183481401a48bf82424b7425791c2916f095c1c0432d8c5a0cb42c548b184aa0e02457c5dd0a91228e2338c869143017402f80631c59227e34886930385225e3229196911f192496c91ae911711f432486d909624b62443c4ef2451220e026933c910310ec1588a0490bf3b1423e91a290731e1c253481f90be207c41c487d856603948c348738bb6153a434c68f0d1a070242fc1ab1071216e1748272909f1874852484b88b6392236fc1cf01e21b7a421c4ed094120e676481a51d85207e0d48fcc8b1f163c40f89d8906f273c4c3825712fd20a6127825114d9163e41489cd0b1e274a414c5970b3a2eda413c0512549207e5de85931785206e2cf8bbc9027038c0d58ccb124e080a403c03d100d204601e8074901f0d7c0e1480d847615c413c4809839e3daa403c28700e520060cf838c898b128c26247f3873a115c1e347eb807201d23dfc4e70f7d1f8e199832702811efe265851a8f43115422d8f068f230b848f382fa8f0b073462f92b28e2b1c54369477d80a2098c12e86fb8bba151a31fc6a10a35154e07887f28a1311741d081ee802b2e741e3800f002a1c9a27cd22d0be9129645b8c930a990f0e1f3893a8783174c2f54381870217ec9474381a52a195a1b2c45108e50ca634291d0864b12e45e9431d84160dd40a042cd868a083c0a0428f8c623f8213fc55f0aae4362124c2dd1c4108ae4eb81fb8ba226a20ebc1d70331)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c016841b1d5d279e0748074912322f4196480785ce4cb21e2ca3f07891e1641187851d5e1e6e010841b1d3a20344258e9501de0e84753808b1d4600c47548445175a11443978eab0a020fcc23888910ee61db466381cb1d4247fc749478590460e847518445175a3aa41fa8af48dcf065c1708d451d39065e3738e1f032e3aa474f81731d560fcc75146e7832e3aa41fb8ea2832f3aa40ef8ead03ce078c7488e93032e387c37381a1a2f61b140fc41979d52065c2288ea71c523a940d08eab08121b320d0cea91d5a07a475081e71d22077474a81e3189a077c280879b0f09065e7248ea903be06840cb8e308f37033c1bc837b060e3a720cbc1971d32018475481df0f3607241749275258609d40088dd28f37021c70c426ba4ea4abc0fcc79b1d45077e07680f1100d06862a88e291d4a3aa40d08e1f10963a540ef840b08123abc7518eab0a02279c7148ea50a123aa40cb8e9900c207247538bad073611c43bb87730eb61db40fc82e305ba3a5c74d8a391d39077e7148ea501b60f620d0c1df032e3a64174826b1d4239040d041df9d463aa40cb8e9900c207243cd86bf239e1db4043800b1d264acc0ef8e9093cf022c4f3400780ea001c1e3493987be24e2714ce311d52114c0cb8e99039238ec74a80f11d5a07a40f18ea11d2631341748e289c8347dc03c424184820a9a4f3c5091d4d03ae07780eb100f3a544258e1e83cb03ac40341a183ca07844f38e90832f31040d081971d21068639781a09c77077475641a190963a540d0817906420d147508dc31d3a0dec4ca41a183423a443a08e3a8343068471d4e2d8de61dac1e541a1834239042b885751d623a944258e951d5203c47168e499d4207a47564e4184ee3abc6e18e9d05123a5c1eac05104c614ac3be41a1819e324c13c8e97003e00cc04083d51d5e0a2474f81a11d390f564258e95081a0f547558ea31d4a3aa45ba917d031d38ee0cb8e319d22079c75641979d5a07a40ee81971d291eee1768df0832f1eec7578e1f01d23a8406d8c2d18523a7c9328eb11c5a3a942ba81969c5b0724176845b1d5a078c7498c4d1c53021c6e94e2194fa3a8a3ddce1f01d21eec70cce9303c63ab23ddc1090392387c3dd8ea29c1306540804df1984e3a826edc4a325663aac0e681711d29370e07e8225844a3a7a6dfc39b08451fbe1cd81f8801b075402f800d24ea0524961801104e90036005800d0fdd35ce0e68e91039e0ccc7504077a3ea01da408cea91b7e037c07e8e1f1ae63a644088ea51b8609e2408c0ff1d2a03f470f81cd0112017475480df07d6204475686bf0eda0b9c4428eb09b8700cc06881ee9b7f11442298dad9d4e14247524d7385c61f4a0a1c7770ee6490c0a143d5881615d461e83d49abb006c04980cb005a3a9c75780811d52102c1008ea49a8b019407e80dc9a5b3a5442d805d00da037c0bf8327068a0c8c74c8ea105d2073c3b687d301123a5c68bce9b19ef0aec1804c699d52037c06880cf1d4631a43cd83f70d921c642388cf189fe13d47564cc7839e0b7c3b6497781120b9493a485b92ee295c42d815982b23a7a52bc1611d3d25de754815d00ce114c22884551d4a3a9c75880930742142436689770ca215f403e931a90b7113c6168c291c3e05fc193832b063e3a6442d82851d523abc22984551d4a3ac42b792cc90b7387c05e844f1d5630b4614817f06560c7c1918ea11d52114c2008ea500f24b3435f8551243a216a4bbc44f0126114c22a8ea51d5a3ac41d0917f00fe24f2100c9770402295c74e420181e20e74228806501fa31a47568201039e07340e58ea11d223a4c0af808f1d5624f41e18eb10eee49b41e3855f06663a62100cc6901fa1fa407884510a020f0c3bc870525de080252bca57039a1d047484a57901a018c045845101e21db43b9872f01e22d5c755480d85b60b741708e9b1d322034758497787ce1fa211fc15f1d5508ee11f823b1d36091c06880fd1d3a0b3c1558cc708163abc2a58a57051225da663c03322fd32de079847699630fac1f38e1f02de3aaa620c3271d3d30ae22f83a6984f0c8474f49e78dce3a4a4bcc089237d212e0b68e9e87833aa42af845b01e61ca470f8e9f02e605b47558e9516ae0f9c1e087768fd33aac397c1731d3d1ca607982eb05020fac425471b8e5e3a6c8ce87130e361ca42f5472f88c607a4032842501f63a540e691eb1d211ca62e291891d4d1c9e22a8ea88e3b155c141871d0112003474d87e9055245c238ec2dd00c21c9c948822104520aa41508e9a8b97451c4ec45a5800200344bc43c1a4da1cbc1e342fb93623a6a17bc2e101e6114c03183e90e520bdc17d828d0506387c74f8e9902da0c8474a8ea1039e0f046208397001e0e7465889c487831ca417b82fb051a387c74f816d1d2a0a0c74c83211d42073c07982e105f20aa4229806324da49d4044829f1d350bde17b828d0506387c74f8e9902da0c8474a837b1d410bde394855507d20b84079845300c6309c61582f70e5e0f1c3b4926d0e1a1c442d285a713ce17b41e0926b0fda1ffc38e85cb24ea0dac8e2472f87323a8a394c3e908a61ca4397926d0e3231049698397073a32c62198ea723de3ab263bc15d02c2387c1f78eaa8e83057474f456d8e824d322b3c56d0acd126e24d8dbf18090f961f291df1ce10f961ef83e51d01) (ReplayFast.packedGroup 6 0x3abc016884b1d2a01940cb89b1192635cc74d8e9703be037408e8e2883bf022408b8ea500c602f475780df01fa3a7475482db05560a242299290832b0fd41b24117822e04747588465017a3abc0168065032e037208ec0bd1d5e04742a885571d3206546498e96832b02f4757811d0aaa3a942ab8e990aa2065411d8278832b02f4757811d0aa215547528ea90aae3a644d88e9b005a212c74a8197032a0f742048ea31d5614044e5845d266506560408c3d169d047608e8ea882870b8493a411d823a3a9405e82f6823b386405e8eaf005a01940018143023a3a7414182891d323a5c0288233006a0e943be4143817a3abc016819702863a640ca8e9d01fa4cca0cac1431d32212c74a8c271d42073c1bd8ea908aa3aa4419882f0f21050e75680bd1d5e00b4373884b1d2a050c06281cf03963a8438d8e92828702f4757811d1d3a03ac393871c823b02f4757802d032e351208ac2dd08a60fa42ac8cb70eee49b4961891e817b045475880bd1d4a102c3cd88d0817b047474e880d0e823a44754884b1d2a077c3f4800f88a607341f384a3017a003c40c4115823a3a744068ea903be212c74a87411d22073402f8455022a3a943978eab16ae128c0a140bd87ce02f208ac40b022905262058575187a0f6208ec84b1d2a357408e8eb102923a7a08ecea910963a540cb8a39023a3a941008ea68293212c74a8d5d02923aa44258e9508163a941008ead047a3a9a0a4cea30e823a440b98eab0292128c08a8ea482933aa475583f310963a54280845503be1d0474881cd1602144c3c28ea504020e641e28ea708be1b9a08ec4611a89040e4258e950a0208fa05ec1cd09460f12014c45307be0b4a006cea91d3e001e19383211d220bec7504003806202f47528003089e3902001cea90006001c74a4003817a3a9408e8e99196200a401180031d623ab44518e9d001a212c70f82490aa22212006c0031d62047474c8ead004600a40038e951096228c70f82811d39001e0018eb10cb231dc0ca80071d221eec08181cd0291000e7568c77032a02f475280071d221eec0818029032e0f0474e8ea9001a3a540e680031c3e351422f8ea701160522006c3c11d3a06540038e91023a3a6463b87bb017a3a942af800c878302f4752811d07823a620cacc77017a3a940038e9109463aac08e8e991d5a040c20a81cd1d2a212c28681951c3e1bc47588ea70abe0e74754878d0ece45ec6ed8e9e882b001c74887bb0206374c756803101162094753411d9d5231dc0038e910f76040c2158e1f10963a540e6811d1d6219646e9411d882a3a4c08e80bd1d4a00c400e8023005200bc6168c2904f2390c2b582f79d5e370c17b8e9c8857001c7488ea918ee1eec081842b085a07546f8419588ce0652378c45f22d910ae05e8ea507d63ab4018819701160004753807508be10ac36484f508661c6427f8470801b00347508e9f070625a232cc03101163a9c2308dce882b001c74881d1010e02f475287bb020631dc20a8ea88b4b221475643a788a63aa208bc07f022b1e1475640bd9c3200c48bf811722f61b1432c8e1f017a3a6408a8e9d1d52046607581f8822b00bc08a8118817b196470f811722f61b14378882107ba1eec1d385a51d3a02f408c4659822e1bcc38c83dd1096102474a8ea91d463aac2808c4d147d16960fc8ea8874f0a041d3800504d9045e1ee80071d22169405d80c5039a04647568e951d3a212c70f81171d320a0475487bb0062065c0f7855104e61c4c38c847709fe13ea2d2c0071d22040c959419b850a16943dc4119800e3a443dd81030062008c0148197185a30a406e8d4501be03fc7548e1f1d2a07349598dd322f6021c00086c51d2601d408d811d07ba100c3d78eae822f00a4011819701ba001c748802f185a30a40e681d11d5a3a54749819b023638c413c41158e4e3ac42be8278800f001c75083231d3d001e0038bad000e31dc08a8e9318823a6408c8117005200bc6168c291b5a15442bb85671d4a3abc71d865903a61eec01889791c83115c6e78ea69c77065c14182851d3a351470f4dad8bee001e0038c7783be3aa232cc2a71d35001e75886591d5a36b401888751d4a3a7c6208e990abe018408a8e93010e1eec0e99275255e49b40ae8c77000e387a6d6c45b08b236b232cceb10aa2045474981d318823a6403087bb005e0a9c74d82291c76196474f82a902ba387c393897904fa2b2474b4e3b810e1eec943872715c538c62bc857f0c591eee7188e3b0f763ac271dcbad032e13f47564e31804600a40cb8e9905d63ac47188c4501b938c674c82eb1c533ac45d6c4671d59272e22a8ea7175a28fc2e2839b139538662318eac88371784110801f0aa214cc32882770b063a6420d82eb04ea387c90e86bf1c323aa24bbc31124f24a2217dc1d500be077c70c86bf255e483c8e792b30016004c4088eb1069e3a94229878d12ee154417d4e1983be07e2408c45505da49d21e3c45b0abe0f1a1d3c281004d08f6049819708be3514049845f1c323ac47528ea3032e30b46148e1f1c5215442af8e9919264ccc74b8059136209e474d802f10220e9c11e8e909c53114c0ef8a7c9c333a94751819708be351470f845303be4d4c4424c4d83be31345ab8ea4989b0f7428081df08f210cc2144a3f83be3a9c5d6845108e128e623281971a8a)) (q (ReplayFast.packedGroup 6 0x55c19f4c6994c212d452a4c5d88aa453a626c45b14f9310692581bc987b47fc0de4c2fa2fa36c2616c08905b649d232cc659179d30a60f1845f244625ca613d1c90c4e4a6206bc18101ad3076267884291b718cc46d4bf18d2611325e9c6311c492eb61b382fa96af03ec14e4b4f8c86165c32b4b3196d617445904b01851227c2578c52b0199035e06b837e8a3b14740664acd811a0b3a553c5d11491293655885d1151d008e01880210279006600c802300ca293252bc187259e4b7217dc18705f5293609e817a947f38fc0ae8f78947310e422881889397380498390ae934f0d9c81a9042934707dc99144918c5212423f8c30b04aa1fc24cfca9312f324fc0938a3a85cb0ba4172905c92932ecc791896a8ab7156c7004939834a4c8a494c61f0c2e24a2495c61f125318943158240923f10e4399491b8902129a468c131027200d23dac1cb0f6921f62599178822b0a0c08a400f81e2003a34dc6490d3502661f4809890b71154969484b89924bca210c45708411e46309879083430d240d0482588a624e205fd219017d208604692148fd703843f5421989aa086218ec34506390e4e3298392847706e411d42678c3218842f882670b0d20662739326901b0d749a047f18b9e337a3f4c5cf22991f6631b8b308faf173c66947c1899630ba1c9c64107251eee27481928147028c22647b980ae46da3dac0e31499005627480150a351ebe0f0842487cb18747024101820239b41f2410182021ebc1fd83f31ced1ebe88084011cd5040608091028f37389c86947918c3618a431082248f1b13a48cc44df89be10645e9478589a2384a294c51f0a522f7a3b8c5350b611d062d68d628e5f1dac01446e786921b9a135c35f04d5091613b82448e5319241b389f11bea46ba393c6a509d6146a38ecd510ca91c6e0c391b28e2b11fc66a84e10e27048493346f18c763b82080c10122391b9e2d692a08d7316a46b046599786178c5e4411b8236075a2d2c27b10f91596566812712911506127825114d514fe9298c248923202c19f44758c6a2fc2216c63125f110ae12a83c08837114c2394415896230721e2c045076a1c5404e43c18c6e1bbc33c872b0e76249429f43a799d62fb21d2c4b923c10d5e1b386d886573cb47f48ed91f02414c23a905484e70fd41394323839a07f218fc4c308d649c2121c64b0486159217dd1c50ffe4c043ca92d706ad09c66988fac84df09bc13889a685ef02541568d3e85a726048bf4273887e14ec5784271934609bc1d6899e84df24ac4d1426d9b9e1112135c345195d09262a987b50fc108fe0e18053038108f637686010a7908ee07b80b380a602ca112c98107ad08062c585870bc2163448d4003800608042cd8595176d08069788bbc828709540a1831a83f319d493f41df842a152a0d0c4d90c9e19a20cdc60122a9065e343844c82b30d840e0414399de150208ec09308be31f208ccb2f0baa2e6a08bc61d0c560cf2080c3e507ee39e207fd1d70f8503ae2318db8819b17742a640bd8c3618748c84079873a1dc2039c47d0766124200ac685088500360778142800f0d7c1c840058d0e40ca001c92918ea2c72000c001001a3a62000ce9f000e3a4400a8e1f017a037c0008e97007a001400181970f8225cc749400180020ba475082dd1d3a0e0c1718d16800b000400a8e1f001a3a6416e82e905c609f474e8ea11d363a5c74f838319ed000600083a71d4a03140038e91017a037c06880cb002a387c0068e991d5211542288eb11d4e0e848fc8e3b0fe23aba000c0eb0002309c74c4001819a02f406f80ff1d3a04041bc80010fb21b1a000c0cd017a037c00a8e1f00e601e40008004820303ac0cb837680f302f40038e91039a3a540808c5c800b03fc74e80cd000e3a4405e80df01a2005470f805d0eda49d49178f490d7e4b0c002807904de0f741df855107b23a9207fc0cd000e3a4405e80df002a387c07f8e95039a47e2066c0071d2202f406f80151c3e01741408e9d01fe3aa474a81cd019a1db435f8116819b001c74880bd01fe3a540e680cc822f02f4080c0df002a07e470f40eb800e3a4475081d5017a037c00a8e1f00ba3aa413580cd817a3aa40038e9101be005470f800b03424aca003c0bd000e3a9442d80151c3e310474c80cd0aa2157c7588c69154e3a9a066c0bd01be00547108e1e800f295c7548eab10b602f406f80d1002a387c6168c290802033475880eb1d3a03fc74a817f000e0c8c195831f1d323a8496682e9039e15442b7819b1d5d033606680eb1d39033600a8e1f1d56100400180bd01be034406680cb185a30a407f817f06560c7c69692cd13021afc20d8035006e01d2075c015017a0bbc0ac8100817b3aa40758ea5022e003474c82dd002a387c14081190d7e48741368273000a15442848ea7017a3a8a08ccea9002a387c08c811681d73aa408b800d1d320b7400a8e1f050203ac39483eb08a63ac435c85510b49045e1128e9c820700fc05ec3f70fad003600a800d1c3d01de138803d00ed005608e80bd1d5e03f474e8ea9022e3a941f48453002a15440818cb70eee49b40148ea2820703440cb8cf0802b045c75280bd1d5e00b44258e9503be3a642ac811d01a2037c07e8e3b1d3a3aa408a82dd08a60fa408191290029047608e8eb1017a3abc0168065032e2eb406e41df817a) (ReplayFast.packedGroup 6 0x3f1475e8faf010a0f8469881cf03963e944488f6c82133f0c89e8f0f0946116c0428c3a8017014467880810016034406784fd223d002e0288cf10102324c4cc80c7028e366c06180df16ae042475c8ecb1e163c0402f81cd0a021e841f98cd30eee1dcc921876d001633da084c05119e2324c4cc80c7028e1b0c0618b5702123eac1f9843f1eea3ef40c480850a0207444538c5c828f12bc0288cf10466020464980d1019e032c5ab806502a2052c13180350b5213f46de814683a33e3c8568151087e1b8479d4189821201441198c931332098c2d485450312031c0288cf10102324c03280cb046626642b5865101a2033c5ab82a31eea33b41988e20831304240638cf11b3614040e781891f560ccc87c418987e610fc57a91671615042604280c7095e014467886c30102324c32889990ad6030c06f8b570546017c09f8189204233b4807845507e610fc0228473138a04243ba81d51fa24a4c805809d06420cb40d181d102f106260288cf11b36020406180df0e5e06247a9816721b506266788d9b00a2020406f80c30e5e031c28081cd00be021422a876d0d961dcc0c48f4707e6334a0c4c16718c20aa44c990c4818f0afc063816702d24352063c2bf19e2366c0638f0902e63bd2063c2bf00a233c40408b57018e179c80f40c78bda0afc063805f00a233c46cd80810186037c0e6872f1ea63d1c22a843f008a32dc0c4472f839a021408287cb1ba6115470945ed857e031c6788b571b363c1c88e901b02d23d3465b8a9c857f031c0288cf11b3608cc5ab82bf0bda1cbc0b990231e1a3d6412e82a915391cbe6788d9b057e3be40288cf101022d5c06180c7057e17b439785e720491cbe0428cf116ae014404080df1b361cbc22d8cb71aa11cbe0e68dd3020a3d022f6c16702d2439215fc0c7018601446788081192608cc4cc855101be1b0c5ab8d9b057e1cbc3f183df00521d9c3b4917b0e2217b40b381691df517b62c6855104c600042d48105052e4acc76881d50bda1fec58e47e38e5e33c46cd8f0302e63bca397ccf100a22d5c04080df1926154406180c7010a0634397816902e61f8c2f390148fc7114c0e68dd3020a3cfa397c453202607346e981051e96059c865418d80521f8c3b18535252606341548992857f014415f816921763fec77690b1039a0214161c3df1a610afe1318535057e00047638eeb0e5e0a5a15fc453010a1f8c7fb8f39039a2d1a063ccf1192615443618b571b36031c15f82c31ee23ad47c88f9302d23c6c0d58f8d0fea2ab401447e3887e01141ef83990052238c1db42c3818e0b0c0b982bf1f36031c0288cf1192608cc4cc82c304c616a40b982bf0b1a194412387e3067a0c2451f83df1f2d28fe58e8deb14891f8e032805119e2020464980cb0466266413185450b5205cc06382bf0ad619440688d9b0546476c196847b228a136c8b3932904e22d0457a8b21165e2cac32283df1aae1fda161c2bf19e22d5c0368fc10586059c7ce42c382f20c841a28a3f1f620f7c56042bf80a233c404080d1019e1b0c5ab833302ba057c3f1900509fa144c8728ac115ae0f7c64840c7996e031c7dc81731f31031e67886c316ae366c199815102ba057c8028f4f1e1243ec80e81ab266d030e67886c30186387c63082c3057e031a710c4af1c4218b2712c5e70a25030e0618c608e5f1cbc3794d51a272409c7888169153a3d72063cd9b1aa1030e0288c93133229cc1548cf10d862d5c6cd80c31c4e031c712815d02be43c2713ce2705ce0b847f88edf210e2a740b48f329c4f389c16d90971dce3fcc0b48a9d1e69389e85d8eef1ffa05a454e8f3c9c4b33c436180c71c4d030e0288cf10102324c2a880d10d86030c0638e251c4f3e2416d8f949c4b12bc0288cf10102324c2b582330ca2034406780cb0d862d5c151806506660cc438782630c5a16a4710c4fd228a051e2898af8818f33c436182ed05ce0b847c383332101030e06380c30946051c379876b079a0f2c1cb839d07ce373c89682e72125387e70f90b705ce420a70fc2db05c24242675c4a319d538660e681d52019384e884843f1e15381680c843f1da1380604480871fb107468a98c048213115402f808703a2042462e8dd301e23fe255ecfdb219e402477f81d1157937d60c38c669be312d45b74ae9946a0bcc5744abd808a069c55e45ed88aa0b842f643c9a2460f248884cd185e628ca04fc451087211c4668809e9bb70224042808b1dc528e678a914321fa3d8489780e705da28e26e1c4e7094136b68a2849e9a630e646b94cf19a62324a51fccf1147d34c66988d449ae7018c22d926e9a6308cc69882789abb234424e4d3180a234c26a8ca7305a9351611983d49a6308cc90f42719a6209c475d843f1f7d34b62ef91669a2f0dec66f4cf7839a4aca51cc041147133c61bd8fa699df12d425f89b692a3259c2e88950933308cc4cc826299d7116c716814699bf2b749738ae699a7115423b4cb78552318207fc0ff018132c602a8262995f451c5d98b8f09622db2645cbb5179e29e49208b6e901320240e881cd03aa3f3a404c8090396074c7b9480990123da263ecbaf17610656079819498ef02448b74881a1c23bfc84690cf209a322c44048c180ca013c460499190522642409cf632282445c8158f172276140421f881284ff43dc13f906e98eb))) (q (q (ReplayFast.packedGroup 6 0x16744dd82671246270c4ed8bad131d099e2ce88f9096a47843ee877f11ad0806329858f0ca6062447182fb0b3a26ec17d859d139223fc4d984b90c62276c33782011212263a100c63d0ca200b42c6813902621e14487831104ee0cdc40f820104ce11ec2bb490f805a04e409884cf0b1a00d41e7840e921330744d489c30baa021247fc653248230c2471c2fb0b3a272449189bb05f6194c61884b90c8a469c3ee877f0b3a238c47cd2b71365238e25c88d79d8a14e429d87d8903f190432893350b060eec2f084a725be3f2a2adc48114ad0bee46b881f068a2aa45c0855b12c2194c5df818904361a943dd8b351736120433786310e360bec2ec8363144a0d741c748d78ab625845df8add17362eb4554431386264cfa3a8c6db0ea227c2468c48510e9156e40f8653031223044e68bbf15ba207c275821114d62aa41b3855b139641fc090818102b22892466cb01074d230626a8726903f2eac53589cd103e2e0432284b9074a2aa43ee830b1a06470418a8121255a091c51288cd15ba2aa433a820f18662302466c3a50fce1d4c5548675101223066368e34915319442c1933511470f442f9489186ea0372443c4b90e3d207e5d5896115522e0440f8b9a8a431a4424c4153963214840a989a0910313a428d485786c220c605784f10385001e3528217000d20ae3528d248e4f085c393423785aa08dc658481f830e2f5a40dc81b103e10e421a8ef2903f431c21f8ef690373be486e843b2191204e4b9880e8bdb17b419f480998664944033447586c211d23fdc137099606323f1c6450859006600c8dac8f97006463b47b9803235723d7c0190f711eb600c88d08f4300643d741df8032077a08ec01902391e1600c891c8ee70064644472f8032390a10ac01904291bce00c88868cc700649a4463f8032228a106c019041917b600c93148bcf00646434425803210922bfc01915b515e600c8ac28ad7006449e40dd8032037201ac0190069152600c91448a53173c58c4527824e01aa104c01901b608221bec37d05220bbc6b744cd89ae084431f44758bbe02bc16b4473897e39ca22dcaff15ee2c521e5c67316110f2600c808d14ca45148e4433784ee4baa198c39907690cb623e847486571a941af92848407174466d41ff84f62fda05dc203017607fa00cc32b003220c447f89150b2e41dc2f18908803300641a4890e865722a4328832b0b56379a195c019069220c442b8e6711f222c448740698ce61bb2033c361015e177c16c406586c2177490840258baa147c3d64019804a019403388a909aa05f4108801900d2019c1f28c08860b139c71942cd89ce144215fc5270a51026604c8e851056448204cc9e9013239f214fca8908da2a3a139c5db09da47ea138c5af099a198c342868717f106663278784831b13bc25041778c3618742669190828f14bc1198548823706fc2788bf08213233446b40eb9242328c27482ae812f04240058149148e366c13b809701fa24c4181808106f23584154801d009e0624075815f02de45fc06d8463023630f40cc8abd1f91046e1ae838f0d0a2032075c2a9021245fc0a483790afe15f422e8463102635840ab83870436083c19e81170236127455a8fc915f2017c15f40978212002c0a48a4700ca025c07580fb02de076c04086d70036062406e846321e503ae2be8097043a09dc08485790afe002c0a48a4701d605a416686d7028306246d340eb812e366c084814900160ccc075814121523bfc7a28fa120120acc54e41418d9a0caa075c33302f2291c0c48e2b060a134436686850d120014075844505b20a7c77e8141206e3cac7f38f7f05ee2a720a0c337028209bc1398289214505067ff81ab1e7d03960728ef901e63ba2072c0e501ce428a04bcd9b021215fc2be800b0292291c0a081770d9a45fc22280d101b6113c040804f065a0c1436b86850d120014257815f09a20b6419e829f174a4a5c9a38ddb101206341988147140e18d413886f71c4e1d2c9aa8dd307920cdc40f809700010f2662f903686633bc45028337128a2e747f3432d8016366c3668445029215f40848a4703120cb414f8880865b09dc6cd800b054e0b3a166c04f1182032c040417780160524523810902de1b5c0c481570afe0cf430b857d1b361b344958445059e22020a0cd9b148e019418e8d61059a05040bb818902ae03ec0b1816f0436128419e80810236006c06e845d08c63f2455a8af91252017c76b82bf947244da0e8c6830d1e0e520c6c44511010426190817302da059c1a283490016052452389310312366c8bf8463021106260c492ed162616844e64189963a206c4ec414792e227e45054109a17a204a063c2ab1da9002e1198c93001605241ea408387c6020a061d115224e0f7c89b408589021c6a005c00b192615c46a2400b80a233c40408c930aa2037c06880cf16ae366c15189990ad6030c0638147001602140848189031a13f47d9418d87ce00a40c6926d1d661ddc2808cd283133afc0c68fb48213114c1f3800f09460f2c9368777021211c46698e04821312bc27f84f51d9e063464840858ca2154406f81091eee4044766902719e6128c1cc83e1010a116c6b98df9204a38644488fd2821312bc328855101be0344067810909ea13dc0c484a316ea1bcc3b581d108b63dbc61d41d1a2220f841e441898aa2) (ReplayFast.packedGroup 6 0x1e168748e5f07fa4322303c6350dde1cac1d8853d0c0e329a2cac6d50b2900664df86d509da176c81f844d00aa00644c180b101a2373c8cd472f8f0a1cba49cd0af12724b7251cc6d5137e4a640988139042923de51c88f6847b195c3ee92e90f5608f252bc091011a331252acd9b05b128fe267854d0c4e127224ac607092928e612d801880fb024404682d680b301f402c4a1196ce12d45c24a0b8efa12ec57a4a05969a12ec57e49fb8bb61354953878d22ce1424651841093f3174473949f78ba6278a4f9c6d51306238a4f8c509082121ce2ed916110e504ee619896900cd04ce09d8133042927ae2e989f28d6b18dc35a49e981e6334a48dc6491235066e2fc819a912f12e444b43c381e20f0a266c4eb099905de2d781768ec314b4962401d803a1d82102c1cb198207349258c96803b00740cf86810cfe013402782048b4b0b742d249d58ce22f9211ec633047927462288a1093970b8462e419b8cee066a17bc2ef05ed27160778cc680ef09f403b449b9712126a4bac40312e90f0e22983c2936f19d46b549afa19e43641ef90e8935b1b34221499d9b9e110a0dfce0f1ce5029605281be933719c458684b51719266610b84eb14fe043c40749898d0a1a241684971858e30da2cecb630b3a26ca49ec4d50d4a4c0a466c9c9097226ea454c4b914b9228e5b184b517011fde53384bf14a11df659585d117151a764cd84bf24b1168633a86711319165e9278b488b2b189c4d782148b0b16144fb85d113f516162e985d915e50bfe17f8cfd1cd60fd473b449f8fee298a1f2c3610de10e9e322864314b50cde4cf831a85f72a9c538426780aa015c0e3420d841a071a0efc1330276077a100c02d0b1a152c2a786270a5a14bc34887ad093d07ee1f4885e828f17746c840bd8402163413381fb028e165426984c919ae148405e862b082e002c0a88167067d051e10081fb04ce132c29584e7005a16340a382fb256a335c09c83e50a910bee2ee852b09ce163494d858513d612820a3c4e7005a16346a3933b05f60cdc0a3854912e102fe0609209017d07ee13381fb0b2e0e9c5b48bc50b2e29bc2ca8b87096a478491f87e712ca1d4c4608adf119a2aba1d3c9c50b9a07ec13385a1074e13542c688a304010e9e57e8b030796287a0fdc77d0d3a1654133858d09aa07ec1d3861b0e36105c00589d506750e9e45485cd074d22a64db820083f708042c6887313ae07ec1d3c71b074d1df634e859504ce08042c686290622152c3be84d5082d1a76100869d04ce163426a88a39146105a34ec69d1389209e91f89228e3726cc25a89ba874f0e9c4c2469d8b9a4af41d3871b098226ca1f2c27711510e9e60089da84cf0e9c4c482670b2a08041f284cf02ce266434892b487cb262434e83a704ce1654100800b00a218ec2c684cf127a267405e8a130d22209c95a815107c91a7613382010b1a16544f483a79396091c13389ad074e099c4c289cb048e26b43ec85cd0726469c3ee91c1062a0c244c489cb0016099c4d682010b1a151c34e861b06c60cea4e5c2010b1a153c2e68267135a2744100858d0a9e173413389ad13ae19c44e5498984ce16544c484af0b1a105a290c54b0a9e189c29049e98a96153c3138691099e126249ec58d127926264f4824704ce0e9c133898913ab0d8c34e499d8b1a177412d893d927a151a4c4c2010b1a099c2ca899d13aa151c4f482470b9a26224f4c2010b1a099c43989e906c61a742cb8bc116722f1492d8a6e8d3b276c8e9869c93d308042c682670b2a26742a589d58c52186c9928416933b099c649899c93a3165c7418bc493973a0c93f864313a92676100858d04ce00b413c801f005e077a1d3c597155e29bc1d38bc4906b2b4c4be45958b2a26842cb8b168b2b16842ca89d284cf080441a82670b1a228c267841691ff33bc47f4267906a08042c688a3082e12bc13348a38b1a14ac2a5865100163784451858293131f64741898884cf1634100852b0a8e152c12385cd133a1f647418266906b0804295858d0df620d42c68201138a091c34885cd0a5619448ec92a913d6272c25084af174a4af431886ed25d235ac74191e11535272e41a89c50ca62be495e82470b9a1f6241ad29b04010cde8bf8834828f14ac3288147066e11946f049c5840214ac4dbc58d0a8d25c63d6934485f700744b8858d267618ec01685470c4e188430d82fa935f04cc96d49ad936e26b425c89ae936f12fc25a8b770b2e26da4d7cb590b2e26ba4d6cb4b0b2e26b24cece830fb229520a6c34506ea053419c493d805a163449e814b0429266e5af84b916a1099e72582669333163499d802d0a8e189c29787b8927b18a449e49718b1a153a49ec61b067e051c13c492b81a2036c10f48c586ce489a447c47d111e304460b8121027e231248ec9b119260b4248ac01d0169243e1af92629017045c405423f847e02d44074909840e0e3a2f7ccf108250cee2f7833a91ff26b425c89ae91f302b422648e389da126427688d7890a1eb425045858ca24aa42428c088a6316142c184630a61207e1688cb105a91c6e4ce84b5133511ee2d0847a8b3700740548c3c88f7166c4e842fb8f5e127a133ca1f14c1080617d82010b3a194c0c489bb04ce1a942ce821b0f7626a44e185d50902263c33a88c1124618c438d42678ca60bec66f81891862)) (q (ReplayFast.packedGroup 6 0x235e046808f06be13c40e24611834a1842469d18514e122c66cd844c911f1d2c930481595fe0aba3dcc08f0122023444f82d68e2748ec53846a781222b32314c4eb25c117ee2c584070b05153e01991128a674b74389934c8413078c104423f847e24544b9430589d20c142648cd709a6146c6158da9088914b60df81588a431f743f391c126021d4c49c44058a5a4d0211ec631047a17ec2fc8cc8837f06fc53543c997a617e430291aa848b14cc1224271890a47220bbc17704e103260cf80c8863b1924447420da5760832029c05307910c461cd89d0859b192460942618c8a26ea0dfc5d5149106de24080d2833702f40df81b70336077c45889da83bf17545a141bf836e01645df41b78c8219bc216805918d9066e53c80590ca630c41a687dd0f2a29245388a5d1a36298a0bfc5b91b4d05660cd84050859047e261927c813302640b989ae80b301645788059148e02f459d83110f7218c4376842d051e467c2ff8645137a28649568a6080b30b340df817f023e056432986a7019a277c31083e5019a14bc314862706c2177402c821504c206dc9a041bf82fe0b3495b8311023e451a0bfc81502fe194c2db81bf095e14820dfc6530b6e05fc16680bd1696077a0bfc11f1676194c05e85b715f2194c26d81be823f0b343fd82cd063a0d842ee817f09d60564655811e863b153c05e83930cae1f7459d831c8a9f05fc16684eb02b20c442ee836113be047e5ab80cd0c3618a4313836100b20854097814b023e153a02cc0a9026a016204fc0e7013d20562ee8653242d1ee6337867116351616339867116e22e52296c053130d0b3616680bd0b0a0e4c40a81590b9a2cec29687b8902b2e9421647b9941617443be84bb1631161616680bd0cb61f745ce8585167e05642e68b3b0a5b15344ef86270a5e14b43dc45858b0a056405e865b0fca1d941c98b890ba22b844a893431761161605e82cd173a335c3138393174a03342c246ef89f636e498945fd8cde19c45c6456588fa1ad22a7c377068512962b28a40863b18c437a828f133505660ac8a4702b2129495b831c8267189c09992da894b0c742fe85dd068a153c2a684a50c3614bc189880d011a2dd22fec31d02b223041c98ba5167624322c2cb3b17b90c760ac8a4702b20b3405e8345063a17742c2431d899e284c31d8a3f0a9a04e409886290c3614bc24886ef02a21042166c393017a0c7416644918c4e188424845858b0a1f7493d4585974a18c459d86f4893702f418ec31d051e27c218ecb31096a1df2166cba517ba2cc417d85fd024e25420acc65313322eb40ac8585017a0a3c469415982fe056427386a5175a12bc6548231059a179c28d417f940a2eb20accbad095e2f0440a817f09de0c7409b820f093605620bfcbad095e0d1409b820f121e220c0bf48158ca6266440a48d3960e2df45874815975a12bc5e087c10ca645c4469852b048a205490b8af30d22235a469c653095e16dc290481591a620522c2ca01098616125e0c653175a2be45d684af0d4a20ac10d86950a35243e277890e922b245440940c181820e0c11745fd966217f417d423f842e13ac1af823e96972cec5a54bad973a14ac06683109697244c7394311817a2e9459d8e72848b0c4412246dd86be0d1436e41df9696189c0ef92da973b194c4cc839316762e2605e8ba517b92e1699880c09333177490b4813842e13ac4cc881290570d144154b7d89762df25bbc9dd00d2298a5bac5dd0a5e0854054880c96cf17445e5449f893e29425afc1270bfb17f47438654948f16ac52347b9899e1ee259fc6310dea3d6c3388b3e96b32da45a683bf15f92d5e4d8930e930f0a9c4c34b4b8b6e152a5a4cb4913d925c64b889d88e3b191438e4af795ee275a4efc091011a032c4ef497199a22b9a02ac05512e12d262ec8a8e96032c044e64b37967217545db4b21824200623f4c47d09621fa258ad20716c900961d98024960317544d44aff8a12103a486d14724fd23ae4be85d913510bfe72c8b0105fd21065e485cf1779207600f80b088b70ebc22d47cf8c661f3a149c90d103a21fc42088b5052623aa469c4bb0986234a502d1fd140927c66f88b90880b17ec202495593e2110a1d5c3ab14651cae25989548ddf26048bb92cc892f2dbc8d08b6a891b2bfc5de43ed8dde125c653872b0919030e33792be8107020c1f68b15221e0f9c88340838186020c88583e922052c561f983e122412bfe2ea8b40930f261c16843af875e2d941d683b1166d0ebe1d783b11645218e3508666880b18cc91c43ab8bae2ef21c6c1cb039a0e3492583aa87ff2bfc431840507f20ffc7374b0187ee0fac8564aff90c62bfc1fd83f31d092bfe73a8401221d2bde2e789cc95eb272423689a895e71264348854c90c7218c57983f507ee3a2a579ce8107fa44da56dd1c90daa152255acab5163122962738d90913713cc87648939126155c2ac90da912741942aa907090c7445488584031ce120ee2be8c7a902b2294449886310762054149889a95a70b8c17582e9211d15ce2b982d2954f10fc39942ff9caa0f7c72b409985fe02622f2c69f0b860f7c2f247858f0a2a9c20183f51cb52a9e73283f7219d1e6e3cd8aa7220a397a561d0eb21ba17148444abd8b52358a55ad1bd163d2ab62368b40954f3c847464a9b8126111252dc1631965) (q (ReplayFast.packedGroup 6 0x1ccc6af82a9038b0ab4817918d20b906766428c830d2d060e31d8372819307141488bda80cf4b7439892ab06160d8423a806705220bbc1ad9173030207b441840b98966225205bd07514ed029e31085dd0a8e19fc2ee80a7016e0b0422640b78c4a188430c86231051029e31091750d0232fc2ee80a701720b5a053c67f0bba113406480a7197e4a2c2ee867f15f60aa42218183040a02dc6cd92a71b120e7a05bd18924d2106440084310b821a7c05b9235083e1aac229822908c21dcc1c5835103a606720c1c67f0bba110c8c48419019232fc94585e10306087400585c3100210c42e0838b0bca02dc91a835103a60a920c1c67f0bba110c8c48419197e4a2c31286190866060c0b68c748307178430c86210b1649a40cf86e91002170405b841f03b62a142af92808193029c65f81d90c4a18642ee80c903060df4005833a830732fc94585dd03b2029c15480c90cfe110c8c4841903d60814934839f0b822004218838b0d3e060c05b841f06a2114c96842058fbe002c35541eba5161c3c33f8443231210640cf86e9040a07ac00585c3100210c41c585e5030602dc1a882a5a6420b9a102c5e10b8235fc6c28ce11af60a946bb800b00c60e641ef86df1a6a1dac1e340c98cfe110c8c4928b033e1ba450d87c3043a2a2c0648d7f1b0a33841028d7b1a6a157c07882c281931f0c33f84432312163431086190cda188c2c581eb01921adc2df837d1b36242c2d787bb092e19642398bae86fb0e341ed41eb8cfe110c8c49269033e1ba431086190c4610cc2f0858b0192076c6cd898b12160f742d787bb092e272c32c8baf097e37f20edc5e513961a7a0ecc5dd0cfe036c0ec8031133907662ee867f15f6096465f86810ee20df494581d903b60dd41c841dba51607641cb80db019e19fc57d819f0dd2110c20c83a103b613cc0f589631ca507ae0cf84f3019e163433f866d0c4610cc29a81eb07a6366c4c5800b12160f7450992a700a6222c6c48393092e03242168baf0b7e38e484a41db819e19fc21984ff1102145c4c581e7237602dc2e0838b1142179434f83db0306114c4e287d083b3076c0ee81d90c32189419e816d07a50df633f85dd089909ae352826a81af035c09092dd0e624704955874f06fa1ff206bc4f1015e0d8461981c503da035a299c1ed0a6512563a58494905318ec2a6867d0c59027e8748c7921c2027c77f41418b720502406c63313a120160d38efe8a4f24bc4f242138426037221ec25f1a4e0c7618e883684cf099c12e431d863a20a494189e4863b273c4148a2684a71a846a54153863a2c7c1298b1d02a629141298b1d069a1f748e0843d048e1b6c544443d84a62c741a687db229610f42958ab51f9510f61298b1d082b4a6402c43cb84b2096c4ea437f8cf24974216431d84a602f458e42cd895e210a15fc24710e5094e52282bf04a62c4c58f89a104aa2c0c54490b50db10afe5448363163e0d9c5608a450d4638ac585826b130e149c58142539c562c2c129836316060afc56086a304d6261c522894f15fa049c0358a88857f2c7c12983671511094e58f8e2b161622ac45383cb1606192436c87ff23821dfc18e8ac123721ae44c38a4514162a242578b1713422bf4185825308fa203476293550dea1f54166843d057d0c7658f8e2b16162c0c36c88050ea6193c1a4837f0cce06644d084af15fa2c1420a880d18220c7454e8d9b09e63bf21bfcb1f1c562c2c58186d910061d943ff87950efe1a1c344837f15fa12c420a934303da253c38a8b0886ff2c7c7158b0b16061b644028753115a26841bf8b0503ee27f447b894e8a531934534452795fa149c4a7436986d20d5a0a9cb1f0c822c4c522852902a52d2e1238ce8949f293c56e4b3f943a0bcc4e148ed8ea61cec3a289388ee3096c12c803485cf02241738d308b4b0f7c367875b24da0e6401483b70aa21dc20cbc685032d088e11185a504f623b22abc5570506274a58dc71908352c6656e896103ee2eaa213c799084d2c3e05e8158960f02f4320842c95ff12e491b4af98c6e478a15dc2bb04bd2bce2b78c7a95e3114421a87a888370f7c20d4acd807e01d446f80e91fd9218e3278862955b327c18d490b881a12623d3c0bd0f4d22ce45985d1121529a62d48664949f27341798a24948714bc2a48cd691ef14bc277813711ed269629785dd2681222e27985f10cb2380488c8f651fca426483e8049020e01841148bde901b2c0c585888b163d02b62ee801f04b602b4406452f8bba14bc12c854c8a93189c4d285489483366c22249d589ce132c2a4849885ff26b417f427384e614bc96247618a4a2752139c7610f5a09ca51fca3900b128663228a58942716bc0d04a0b8c6a18dc5214a018f22151a4f5c9eb15c117b6028815f0bd90dce278837293e346e4351838f02b608e24efc6350c6e29424e8c6350c6e293a34ac695127926f66518954925f283c093892e9213095491d488f8c9219bc6278bd50d790fb631983ec84a30944919897c84a3094412b89849017175c4be47b18c9e18e440583388d271a1434983948c070d7c1ba8908804b18cc01245438c92030a1a0c66f068114f63d8853c88971b3422543ed87da18043018d1f0a851ec6301888f0f6126be236918e933729a47278a52930f13448dc49159b8e1262487cbb3155a2c72486c4ed0885) (ReplayFast.packedGroup 6 0x2ce831810d20d60fcc834404f827e040c832810d002a0d4469c8d3d01663fac0708e47009e04f427384990c3a18ac24282530f7e144c3e0868508c621d44ff82d31a8e07a4205893120c241bc68b905e81c30434036817c8167418c086801506a2003469c8d3d20da143c0ee850b20d20dcc0b18e4701c2031476e8455251a02cc83882cb0f962c9448a8052822700fc4f34103a0c60434835801506a213fc1f081030916139c24c8113031e3e0c25184c50f1e473c6d881d920d9063e1a88103021a122c831906b07c2005427f800d029e47b47f58fd702a2391c01f80e900ea1b0436287090e0a0cc43da843306b5040e00a81031dba063c1c88f82831f00541a8810d20d6418c1f083bb09462c0c834841106fa3f5c0b1810f199a1462081d069021a41ac83183e1002a0d4427f845306e6039c06284711c8e1ddc0a8926d031e3e0a070c10d20d610043f586c90e321b1438286c12526038400a835109fe11c4228906d20ce333404981d31fae417c3da81031fd504368319069021a07aa0dac4d50d99043626a8350818b00541a884ff06e6237c1c287a8802b0d4427f81a3018a3b740dc81b51fd63f5c0e5906320d203c40fe8703255e237c723801502d241aa00ac351018a3b7400a906320d206e47f581b51fae072c27f81a301e207f438192af11be391c383871924da0fcc0869065043a2092086c10d085211c421a9066821b11441cf4015a0d2031476e81b91fd606d47eb81cb06a213fc0d180f103fa1c1c38c8433021a41ac00a83c303634624832410da0c641a40628edd03723fac0da8fd703960d4427f81a301e207f438192af11be076a062d063018a038407181c51c8d0316062906b02d2068c723894320d103161e38f83018a0cec7eb835109fe0fec3f586c50e0a1ed40a78fea818b0f1c7c181a3018a41941f083c5008a0e6419d40c583623fac04783c71f06043402281a306a213fc69c8d3d018a10cc04e86d10e0a07f40e7906d20c2118c1978335026a4b344c088bd0e5d03160d88feb011e01140d1835109fe00341d4809d0d961b443aa870503fa03140e7906d20c2118c21487a10ad6419c6b28dbe878f0d4402281a309fe0f1404e86d10e0a0c8c1088fea878b10fc83443a988760e7e214906687331fac070894087271fdc4cd4391821a29921c6c46701b90e2e23181e309e90df6617882486e70034219843f06b702cc76e41eb83d6054a1a8c4f320d9081646f86c90e322bc4102433b82a2391a173caf120ce1424214856f086641c422a87a8858311141578ca284cb14047f5918b20d90816366906683d70fdc0edc1691c8d07160b18fea834f100c0a9411181ce23d404e410388aa41c431f906c81ef10fc1e2400da0da003410280df01ee3fac081906303d6391c56686c50e0a0714831820501ee07ac7238acd0d921c6483481111dba03e482f918309fe27a40ed411181ee04447f5800d019e069a0f5c11101ee3fac00680cf01ea3b740f581a7834e4d1c7eb41eba0c641a407a8edd087e03f482f82050fea1b4c38c885b03b731148384111a0c6081483481a30222068c831800d01ee3fac081820501be391c56686c50e0a07161a881fc822303f407a905f1dba10fc3fa86d30e32216c8eb90708207073c0e69061065e3e0a07bd063019603442f3905f019e15fc76e80fb1c8e003430f862b040a41a406f8d391a7a10fc07b8fd712861ccc0d482a905663cbc817811100ae1ebc13283970a6a227207bc0cf01a215fc76e9069087e032c2f3905f01f6391c102873305520ab494f905c801b418c081906b03b6391c0e28edd01ee3fac834850101f2417c8368205001a2b34364871913d22bc4838906707421b3443a856f082d071616080cb01a241b40f58feb0bce417c0ed8e47040a071439941eba0c6076c7238039040a279c360929320d2033c21f87f5199607aa0edc0cf01ea03ec76e8feb05ce068c0d581a703b63cba173c0f51dba41a4831843f020641ac07d8feb0a02081406f87f50da61c6423c421d894605447c14103a0d2037c0819065043a3b7419d80fb1fd6418c21f804508361dd494982e68677087476e810320ca391c19d906908a6081406f8c550fd50cee10e82c11db90b9e06f80cf199607ac04e421d820641b4831800d81ea391c832820501be00fc17380750d924abc38c906901ee3fac07c905f08a6018c10280df1a7234f41b2847720ce13fc1d48fd7010e072c0068c2d20e2087482e42e781ea0814161c41302a5040e836820520d2034469c8d3d20c60b9c83782c31dba03d407c8e470b8e417c54386c702061c3483385090aa202f42d342c381a2418c102906901be10fc19d905f01fa391c16187bd20e217d48319069087e41b410280df1a7234f42bb8c2b20ce1144238835189fe460a161c2c30eed0cee836809501a20814177815308123822173c4070ae621b2160c2c120d10b0e10292af0fd5071615482b303890b0621f9062840b41a410282a5a0d60fcc83141eb83d63cba102d069040a41bc1fa9062840b0a941ee8af320e241a422a82a507ba037c366906320ce0fdc04584351c8e05bc07e80f502be3fac82f8edd1f060814170805f039a2f82152d06920ca0f7c831429182be3e0a10ec9291856159c6da4205999605a479741eb8346069c0edcc051fad07666668fd683a7))))) (q (q (q (ReplayFast.packedGroup 6 0x29da059c5bf01430d9c3d3404f817a1f8a026cc250f661cec18a86050781005600a801304be0c040268a4f144a2734535824f1a0e4a5c3f18b80809b00540098251009a278c94b8380809b004c00a82510bae056200ac0bd00270c740098c31075626dc55b4013977a0c0412f8971063a341c1d583c114ed00461e08712801b0c0c3494009a0d2038483390630012391c06284ff06a10026004906b20d200340709067002a3cbc831804907360fcc21a848f076a1d743858011081641bc05e84c709fe0992008c0151e5e418c070906720d210d4004906b091e0fcc0088a4115d9004683180e120ce41a4004906b07e6005421a800d1086370c1328aee801300240b78fea801b41a4832801320d600340048feb02ae391c1f78010802700247f5815b001900460099062801b41940048feb1f06013400684a302de41aa006d06d20ca0384833839d08ae3e0c02783cd190241940709067073a115c7c18011009e0f3405986eb0e7e108c292842102520f7402680151e5e0414031808b001a34dc69d90710aba16f414e902f008e1ab411380a105363f5a050c06301c2419c04580151e5e04141ce80470d5a00247f581dd001a4934050821f0a1a41a41f3906a8143005479780470dc64a4c0048feb034606cc0958edd04960282059cf83002a0514797404f802a3cbc3b3917b0289013672390631ace41a4009c0e120ce237c07680e6802341a40709067086a418a004c0e120ce002422890688013418c0089071002641ac00483dd07c20fe48328af320dd0026008907101664184009906d03da0054006804d001203a417280eb0f950026009906b01c2419c00a8f2f00be00247c1906920c6123c21a804e81d7079c0bc40e9a0da0044838846701664184009906b002a3cbc00680f71dba023407481a51fae078c06e40e9839e0384833808b0eda1bfc2a990688023418c059906105da073c009906b01c2419c04580151e5e123c0748e470022017c0048f8301de3b74075804f086a41a2027c0e120ce0e6c00a8f2f00920ed43ae86af025a068c0d2804e81df10ec41e401181c2419c045801320d602cc83081cf05da03a472380151e5e00440758edd01c610ec4748ae281d70f746cd4011802641ac059906100220136078906880230384833808b039e0bb40748e4707360054797848f009249d45718ae50dca1d6c94386ff076a10cc21d8edd009a248444181a3055203bc3f0905f0022323c403905c81d301741fd80e9244a044a059c0f71dba004c835906901e241b40709067002a3cbc15280b320ca418c21a810d086a0492059c00d011a15ac83881e901c2419c231842520ba0c448314013a0da02cc00980eb01ee359c6cd8edc81d741b4279906301c2419c059906508ae005479784ff20d203c421a80c508e2391c3ba877925261c146658edd01d6068c0af83231f05004e26a906301c2419c059906520d203c421a8013081a391c46f8b1b0d91004e83180e120ce41a421a80f107ba419483780131fae078c20d877724da00a49658892802700b4070906720d210d407880151e5e01241ce845700c6022c0068d371a76041c0d280131dba043c0ca87bd0206417c838902f0ad61fbc830875712f61aa482e8221057a0a82087c1a50396041c21a8049073a018c04587770eea49b4372875b0d6247cc094802902560edc186852303221204325853922ad040e0709067001a065497d905e81670384833906320d203c405983dd0812391c46f80e78d921c641b240b3802a118c8bf83a309e64d1405940e1802a3cbc0878feb01c2039c76e40e18362043c7f5810320d210cc83180e11fae021c0e5814f02f641b40888093001a03740f4906105ca0b7c82f82bd103a0a820bdc10f1fd603847eb81cb010e41b4088810320d210cc8318093001a32fc0a780dd03d241848b882e4829f0f7c229806325a9038608880e120d9044622f906c821f003408e906c821b1d6c3bb83c282074b2483640f7802a3cbc073c1ab002501062368152802741a400a8f2f20c6250c3fa8e470d9e490c00983f320d605bc0af8feb052e3e0a009d06920c6250c723843f002a3cbc0208095021a41ac009848b0206419420480b30d9a11140b7894b037a0e2c83640138fea1b3c37280e7008203dc009812c821b1fd436786e501ce123c3f0801301ed040e229843f07be0442077c0ef189502ce05981030a1a41b2081c0b320c613fc8348feb0206391c06281b520cd040e20486cd0522418c8349067086a114407884ff002a3cbc0e686e11dba03ac0d18323045a1c1a062c8df070a2bc2059c0151e5e418c834906b01663e0c08280c51fd6144c0e68463049206947eb80e183c613f2062c015016605ec10880c520c641a483583f3002a3cbc24786cd20ce10d48368aed0a160b02062d06320d60054797848f081641bc33580bd16d902ce059815720c641a427f8e4711be081436484170e320b9a00ac351021a040c83280151f06053c059c2f50a25013e8f68fd6802b41a400a8e47009e040c83290631a7234f406284550af641c200ac04f0166043c7eb8351021a00c4017810320ca418c83580151a7234f40b18feb20d2144c1b980f101c2102c837857b10ea41c42a883d50f7a40bc3bb804b0a76490c3ad876f077236c425a85a281c3040c8328351021a058c2898463126d) (ReplayFast.packedGroup 6 0x161405e8a67154a0b340cd824703621b6c39d87e70cae19143be420396fe175459441fd8636067a0fccdc302420f2453041f5916e03620bdcc09090e188c30e8dc30c7a05ec1578d2d23121e64029840f12ee16c20f8d2dd154907ae13d904483d319e43e7873b1249076e36d8aa4834b4d340d292dc838b12dc1a041b58c2214120d7c347045d06b6093814384aa0c6c0a184950e71063612a802482ef173c583415b984e016209fc5d5085504ee3d582550c11048e27583e4804b04ec02b898f004a04844c2813f1392261c0914057808e25f44c2813f1392009409089d9247a26cc05e83c9116e23ac4e68a39048e056a023c9bb13b604fc4e480471246015c0fa81f1130a00940908833105e19240bb89d9074a0c9444384b913c21f6c4088d090f0e490c305830f256612a20bbc0471246015c0f6813b06ba1a8c1a5838f13860d8c6338187131d015e4c280250242015c96e898e80af0094090813f13921ce43a5805703d226ca02bc0250e761f9c02b8177027206320bbc73b0e72261431b819b13b205dc58085a10cf105de09f89c90eca05dc0a98af50a0d015e0128121008e248c09f89c90e721bf40d7873b0fce1d9402b818d135206b42208506835b467c4c2863700d2270a0c6c985004a04844ed866f036a2bdc09d84ed13b6177c1ae80a71306303456d8beb13b104ee0238985132a04fc4e4892303ee0094090898f035a270a023c13f139226140128121026e26cc023898e824726cc023c06b1375009609f89c9004a048c4ec813b008e26a4268818d02a611b42799134827712bc09d8153031b00944e181c5031a248a0e2c0470246276401281771602263c33a89850c6e1fb43c99357137504ee09f89c9096e26ea091c047131e076c4c280bd0cea39cc32d8b010fba2d2c02c4047931e19d40128985027e2724419882f0276276405e81db0cb634443ee87db0fca470498087650db6091c02389bf139a093412880c913b6248c3208e73024614dc60e86b51376054c0e28483110e1414192846f063e0bb40f8920a83b704fc466413b804a26144c7830b137604ec12383150e62452c4c3899506ae276a09dc025130e00944df89cd1376263c09f89c9132a076c09d892303ee0da44ed41db930a263c4058251136d009609f8985004a27644d989c92482248c47f8637017a196c3ee92e90f2a270c339847f0dda173426f822a804b076c01281b389b246e2012c13f136626144e48995004a248c0fb8127036500960ed80250dce274a012c1db004a284c4e64025930a276c33781db1366009465f880b04a207ac1e04025935200940f5c58d034107a661089ba83b726cc4dd847d02a604fc4c286371392276c337864910fa200c34d89d7131e1bdc18585bb0c1907661d689ae82f3186c0bc41d38c7a2292094c6430251073e36a827283970d843dc419f81b229da095c19f0d0219fc33d932b04ce0b1c55981e10e6a098c0958b10838b12dc8ca40998132020a0dec16714b50216339808482f3184c248413f93b604fc49189c3037a26544c7818706ce319c4dd413f93b638ac4ec813f130a048405e9201131d04fe0e282111c56276405e81cb09aa1fec4d9817913761c6c09f847d0e39072e4dd8e2b13b2054c3fd89b313b606543ee877f188e26a471589d913b632fc0e741c5839607143fd89b3174a26ec41a8a1e839f02f441a828e83970d244ec41c58692276405e8cbf13b608ac14741bf868a43ba0dec985037a1f044d941bd837a38ac4ec41bd89161c6c413848b0e364bf405e86550fba1dfc3ca84eb042e0d7c38a89c283730eb40a941b5a3520c2c4c741b3a36a26ea0d8c63106fd029e33d80a6832b02f41a641918a4a080a0c7c94917462b9c94e8a7682f713241828197251a36a4712415b86361cec3f382610cad056657489da829f3d043308f58828f2f3c1b38ae6828b1e6c0a941338056006c680825c825b3f6c402900882570b1405386f08253191c3258b92824b1764376411f93de28dc1b389f48227224c13f4111863a342a087c31d2099043696286d50265040e324847d096219bc31a8c4f065a0d0437b80c30d7a073c078875908aa0bb45a384a881b3298c3398a7901b229c44fb8b0681b3036453c80ef817a41da06cca79017a0d343ee877f14e2040c2ee86411476036452888d31a8e2914260849f075a292465f80ef0b7a07e2077ca790c8228ec53180d914a224d40c384e50f2e4ba405e865681c318ec0a340d981de066c12380bd01b214b453540d994c603bc086898501c2043c0a980d914de2d3c3ee8643017a292453386310ce6297444b8aff086e1bd2087c0e114ce03bc52480bd0986196c3f28765023d043672580ef13ba02f408680e181de038453581bf0336091c58740e181c2043c97e92ff1a8e173405e8e4b08590386537864314c619cc070810f01de216497f8a43017a277421640e181de19cc3298a6f0c8606fc070842c821f298c077867314f2190408781bf24fd043e53c8bed25d203bc02c863110b20f2c5bb410d94ce22a473940ef81de040e71780eb14f103be07787fb01de03de00c85db09da132c09c827113e602c622680b124622432077ca5d14ce298c32280bd15fe10648cd40e99306152407440eb817a0a3a074c4cb2391039e5388cbf13ed03262788361015e032423a40e192ae)) (q (ReplayFast.packedGroup 6 0xdfc6188b6d070218e431d80130c7a011c5de8caf04aa0ecc1f643818c722d021bfcc1f1c0637dc48f8c5686fb48b449980dc86a7163c1a94373809e02f470643658c7632ec331825e822318ec31c825f02210d6e31d863908790d4e31c85f10cb2386a15dc63b0575055612a8046826b2ee42f18bbe806b04d4097893103461a3c34582a914ae4c3441f8277006a05540b5835302a60f3c208435387ba241c1ff41558c1e185c19e8c031b3a310c0aa873d080236821a8c3670f8d0d0626880b88193048406442a188fe137a086c5b70219048e05386a50246001c02a82a08633149418c433b84aa2d74215423d84ca1f7405e863118da0cec37a823d0cea19c458683b315190cee5cc86f4866f02f40278b5e866b25bc55f8b4c866305cc022432d85f61b6c526432589d22bea063c6732365027e69f809f018e3ba2087c25f021d06563298059032a22ba191c2c703350c7e00c85b68633192c2b2431182e617b2187cd9b134909ce05e827285cf02f4173429784ae0a5a17bc48506a509d6090881884cf47d413a40198032176c29580d904ca1f748e0826723d21b6a133c01905ee32fc4f6830f01b2194c133430f81b20bdc00c8cbf017a0b9c182c9ed0ba62ac200cc0d904ca1f748e0801900b2091c36d8a8e8033036413287dd2382016412386db00320c143bf8a93152e311c0a942f78032036413287dd23820bdc02c82470361029e27480a701c10bde2ed852b23d2006406c82650fba47040d8c6db066d006606c852b04ca1f748e08415048e0c440d8831b0242006417b41b181b209943ee91c10a56105412386db061e18ec32882590a9206c433f92b10c590c3e05e86d5122621dc432804f13f106c6295841504b2091c06c82650fba47042a4830f0cda029c13287dd23821b6c52680bd03610c46188852b082a036413287dd2382091c36d887b11ed0c3e295863b0ca20c3c316431186221b5406c84ef04ca1f748e0852b082a091c18891d915920c3c05580351c6e09dc328852b0c763f74311842723350c4602780d904ca1f748e0852b082a091c36d8b490fb10c3e315830906310c162d5852b0df603642958415254e0bde12380bd16760b9a17ac2650fba02f431886f5051e2a8a148c4bd0522181a173c1b10bf218149514087810e2d1a081c08702050b960438d3085bf021c6b942d3810e2042166c08713950b1604386de8583021c6e94017810e005a15ec0870ed901ee03d8da0855f0a7c55242a58b6206cc2d942a18bba029c5c242978bae0f02148c3b10c0219dc29e427f967e2b52139c04f1ce50326064874d101104b602c80ab0b2a105204fcd3f05ee0ac481b407b919231ba022cd9b1dfe09cc06780fd01f643a4854807b013e05a40a8827f20123e8487785011dfe01140d18c05025901160e689c1008a433a04fc27300f60a5c07d900901fa366c77f8f450522027c54e8fa0813f43a40af90ef0a021b3486783f3013d0a5e86c90e9052e43bc14dc3e702a50a5e139807b01f6402407e8d9b1dfe057c0b48fa11e8a2a74148d0a91dfe09fe15482b31ab62eec8264273a1e60204010827f04e645fc86c427f88c64364139d0e904ba433a104c4110b6d065694c85b082030404208815280b7016c18d40b98c9e4b02045c21709d61a9440782091025022609080c8810f0224043808b122e06543ee87950171099e127805684cb02f4027865a84c3093c01240b989c62392044c0b9010e022448b888910f24c5c32488d884bb0f7c0a9423b8476146a05cc0b91222094e26b91b8817323cc48880b910a246e426888bb09b2226446788ef10fa1d0c71e886e817346e426884d906961a8c129879d0e8a02e471e82608173094c3cb877b0f02213442388490902498405c825d10a5098612987970ef61e04433886b10c211fc93080b910e20976294890084a7021c04584e5157e22e20fac0bd03e90936005800883e307c45334237846e0b42125d20d05b1092611791db010108b61288a24845700ec65a422793ee29c20edc1db14cd087e84f90c106f6400210ecd81197e2cf2108cc6f18e21a5a0eec1dd071908161198cb08407093c12a8a2483f309542c9853e827309541278a0281ef16440a9404f840604e425780bd009e17f407b815b048e05ec3be821c82f727cc3fd80b081ef03dc5c585cf170103de1018139095e02f414781f8809f03dc5d2804e81ef12ec09c8203095e194c0a980f718da22cc5218b3a81ef139c42591c90c5603dc0bd4203840a12d45b58203040a12d458685cf009d080e10284b5161a080c5b08211009d081610180bd17160814108828e840b081463442118b9e228a102ca1116a2173c46d848f0791080e05e8a0525fa126c95386570fb6452c1018b8b1722497c5c34203896a2dbc5b5925f16d104e61019146816313b413880190bb604e40584203817a080c090820514e22e2c25c864523560c2c55242058406048405e8671040a173c147842d0792422a102c2050ce2080c09080bd04222e0425c8f1e842310b41e48a18840b19c41018121095e02f40ad82470422081410ec28f03622982102c5d30409084625c8645155a299a102c77d13e62852101c585017a081426184b9160630740cd8247042208740d8820324762c9a10eca7124762962108cc1d017a4ad43be8691085a06c46a383a6840b) (q (ReplayFast.packedGroup 6 0x2f3400d80370502352461c8d41012310fc1fb8732806f01dc5e680cf046a2a4401b863b04be0aa4013801b0c7230545fb8be3181601b44c9843f183e1b4c2d285b90e32303c1ee885b0ade308a03bc01b0c72015c01ec03d00ee2fcc1408cfe80ef0a1c0ff403d80062ffc682827d1a65009e00d80030c7618e42d8858f183e362c6a9828100ad006e001863b0d1e18e434580270b62163c4d88c1f1b1600f400d8d2705a20a1c4be401b800618ec347868b0466006a01ec63b0552097c0018d8b1a4e0aac6b640278c7618e407880c504be009c5f9819f04060092013c63b01e2031412f809100ee154406f8571004e025c6ef4027807a000c4a685510c76184c30786390b0216e41ee80fd1bda376469580290e4a009a07ec455004a0a1c68a8a7d1a2503c604880770c7615d42be8c1f1c06386c02e8025050e369c6938975040a0c841938dd518ae37040788cb4818b0aa404880770aa218ec31c80c5183e15c42dc8c23182a0b841ee8c0f08a603cc5e8862f1816104401482e5095e1da4936872d0e221ddc17c85eb10b627a42e881f3189d031604880770c7618e402e80c51bbe37a42b885b91bda0f7401282871b2e34541028321064e37146248db3194a03c621f81d50599031603b80c50ae2037e4bf82c2818b0aa404885510c76184c30786390b0216e41ee8097018a376401f80290ec61dac94986c91326009c62c82051a5503162298003129a02442a880c514fa364a062c45306420c9c0628a7d19410316229816b05c201740ea82cd05be0b940c28dd108660e5c8f78dc8812f000c4a68e07189a372a048c0770aa2000c6c58d8317fe15d42b880ed1afa36341f58d7106420c9c6ba8c9505da07541728d7880ef000c346863b0d1601dc6c18097040a35e42268091187d025e001807717fe18e4682828b00ad01de03b8c150d1a18ec345802505122fcc102844d17c6302c048c43f017a0e0203bc28d019d009e143802680971a3c00186a70c721a2c1928cab03360a4a01ec03d1816012c5f9406d80060a141418bfe805715645e1401b903e097a009c56b068500464da83b31355000e00d80110c7618e42dc8011000600ac41d8012805701b400886130c1e01dc01592a9183e00848b140778006004431d863918f616d4009c0131bd1000e036801102a618ec31c80770b6a000c60f80fd0102375401083d71bd20f8470681731b4d01de015806d002218ec309860f0c72160c92a80770312307a03bc0fd0102008404b406d8056004403b86cd00da054c31d86390c7a0ffc26d84ff031237dc70180c51ba901de0088153120e01b403b895a807b00fc01e8d1280ef01dc4168c0e80ef0f8c1f88c0a80570044483401b802218ec31c81888027054c70183df1ba90046008801b012200ac0468ccf195100460888011068a338c03b868f0d060e3c1998c99039a004c1ee863b054a15442b885751b56365c6758da109ba368a067c63900ad01de03b8011002618ec152407780220444009868d0c26183c347868303160e3c03b840b0b1624f40c940778316154400883dd01e2033c06880df06ca002460180771a1503c6088818b006a1a3c0088683071e15440be8963089e0f446718c031b2636746cb80f114f905f63478683071e184c307817d0bf6064e6ee8da283170d14008416b980e29f46d74087995a33d46fd8d4d1b76378c63f80f105d2114c04340a38c7218f4657403b8b2e2c5201ac68d0d06064a008c1110d1a1a0c0c98013031618e4088858d07ba1a3431d863d0d1624c42d88307261a15c406f803503520a8c0518c6d047a004201ac6390c76005498682a9245a24c40238035031e00ec62181d71b3900ee190832702d631cc6738c07007632720ebcc03154e364a0c7cdbb0642368201ac20b048e18e4177863b06c600d40eb848d031d082e346868b0899075e346868b089a066a01ac68d0d1e00d410641a999b2342c5f98d1d186a34ac193832100ba1fac6468d0f255e073416940118c7618e43178ba30cf2004439d8a6d0db62aaa0c5c01307ba18ec31c89310b620c1c98685510432460c0c582bb1836353c6b48c5304520b8c13387ea83170c1c10c91831a460c1c10c80df0c72004c31d85b10aa248b449883dd0c26183c023818b0be617ea0c5cc1900ee3532088c9690712004c03d8111180501ee0ab840b081a058c64c8d971b42128c03d4111841e0e241ee868d0c761a3c341863d0d160444685892704be388c64d8c430552075c108873d0352330a088c21b070e0e243078617008e24646d040478c7618e431e83930b9623c412a85971705004e009820b06fa062c00983dd0c76184c30786390b1e15442c39255008e11842338df31bca37fc3f987630e1204442f78d2282231fbc6e8404786fa04441ee868d0d1e1a0c34580bd1b4e0dcc0b98171008d082e07e841282231a3c341834502220bf4331889104160e3a0c5c3451b4d004e1ee868d0d1e1a0c3458013009e02f46d38e0d02e21024023c16b02c233ec60f822b0339004e009863b0c720f441a940138026011c06e837504161a3c341818a808f18ec31c80cf01a203e417e8365063a0d6c68e8c350b1e0f3c1368429070210e468c401387ba48b41be80fd01f208640098429074209b2009c68d0c7618e43458449091a1a3434584490c7a18e431d80130552) (ReplayFast.packedGroup 6 0xac5aa833714c500ae550802b04ca1f7453191c1031a1b6a015ca6300062e6c015802d0daa03a2016c02b0006066c12d825911ce2752015c02b0336091c13287dd25d2470418a86050c6228740928b2e8057000c32981cf13f60c7a001c003172d009e05e815b117e26fa001caa100062b544ae81f717520da45b940039742000c00dcba7175209943ed914b0cde497c5cf801902ee2e6a001ca631c562e5c0018b73154201ac093895c802718549a24003930e2d52000c01b000605b43468001095e1a0c28d80a30001000e341868b00060004257801b0d1a18ec34786390c7a01846c980350c5201ec0b1819f1b4e084483a848f0b39000e31d8639120e062401b801b02ce054c000868d0c761a3c34186390c7a1a2c6ea819d07c201b46f483af1b36112a000c63b0c7200042dc80010026006c206815d1b41000600980030056361c7068027002600ac7068001003618ec309860f0c72002c0b2402b82be006a009c63b0c72004c015802d03123832016c90700570f7400080131c22000c6c382e1195a006c31d86130c1e18e4015840b1bc637346fd80f30b6215442c582e503aa063a015c0130c72383431d858f0002000c6c38e0d0036184c30785830016009e69082890049004e01380130002495400d863b0c7205cc2c78da6804f006c20689068027004c00d860f0c2e1024436817302d2009c0a4833e804f004c000801b0c1e14c40058d9b0d16000c34782d900361a3431d86831b42342c1088c4302de338c0e389048027382c00d81731b45000600d802d02e6004c705802d003605cc0b3815d00260004015840b118605b4341868d0a2a009c31c88e112062dea015c02b00263852015c58d003600ac31d800b0c26183c31c858f0b0e119401d4013803600b4345868f005618ec12f80511522000c125815d01ea32ec005860f0c2e004a01dc02b00360144548868b0d1e18ec12f8003049603d465d86b301b900ae016801b02e600ec0008027003618ec31c863d005600f401f840b1a4e3754247893b14a500fe01d803d11920484016801b0d1a1a0c0b6815d153e146c478403d8056009c01d88cb02420004016801b000618ec34786390d163484706840b063a0b6407a816d02ba33d465681cd1c1615ac0438571123900ae013802d0036000c31c858d007a00fc6c38d2100560a24190816d068a01dc4cb403f807a00ec013802d003605744648121153e00fc6e284a3194100f601d8027007a012c1a78046809718e431e848f16d9011e00186830002009c31c863d1a8235e414185cb0c5202da01fc63b0c7218f4247853b16c900f631d8639007e348201dc02d007600f201fcdcd0a762ef2015cd4d1c1a184c30786391bc6161c015403d803605cc01e403b800200b400d816d02ce00d40238c628003006c001868f0d1600ec52a8000807723f400d40018036366c00d802d02ce05cc01d8153004e1a3434786390c7a071c01f80010096336461a8d2103561cac464404b804e18ec31c831c8003000c6318c6b0566000201fc1530c7218f4507852718fe12cc50b403b805a05b400d4027805a006c0b6803b08ce000c34780270266012c5254027807600fc090807504ca1f748e0802d068a006c03f815d02e6178405e907708ce18f430786170d0615ac1a1800b01ba078c434819b094a220403b802711f62a5203bc0031b76361c1bd8cf480eb00fc2f0863b02a601b403a871f08f501d601f815300da00b400d80030c7618e40b98d871c1a16d46cd88fd0aa215c46288d2104463532036c4bb119100fe05e803f005a01d463f863d0bc21a3434190770a361a7201fc03f005900f60b38c7e807700b400d8173005a00f4036803b1c1618f424788e116b500ee03a863d0c7618e463f88e114ce23fc01d89c70d3901b66e688e100d901d60b3801a80db18f48a4403f82e6006a01ec02d00361a3434181730a2900b600d802d007a00fc03084091b4e000c6b8801b0c76184c30786390b1e00942c382890016342a030c03f1b4e000c6b8801b0c7218f46d085cb008e0a0c1268d0a807f006c6c9840d1b42102c6cb8d9d000635c4346868f0d0618e431e868b00f6338c0e8850116b6123c10881511932172c00784a305e22b3a01ec03d1b4e00fc5798d96807f36740a983df1b2500f6016863902a618f46c983f909b63682016cd9d005a054c01e83f51b2500f6016863b0c7205fa016c01b0d1a1a0c0168da7081a01ec28d402d800635c46ce84ff003618ec31c802d0812365c6c981150012002c685853b017a2ef2016c02d00361a34341851b0a2203ec0ee40378c7618e40a0402987e6054a013c4b51191006e31c8057006e009c2a8801b0c7618e431e803d048e00fc03a8bd117ee300c5fd806100da307c2dc8c0b0052303c2038c19009e067c5b68841091e2be2014cc1501e60eec2298029082249b40b08171185a2fa40e68bee80eb1a2c001868f0c76097c40f82210c720a341408d491aa634bc2dc83dd05b6354c15485510c7618e431e8d4111be1afc3648717241e1c6414c80291a8615bc2038d551a9a216c4f4804f16da2ef43f48b8e807f00dc001863b0036009c31c8bff1ab234cc4a6806d1b1616e46bc803f07ba154403a86bf243a367a01bc0030c7601dc12f8bcd055200dc6c18bff187e02446bc4037819e01dc31d825f0552)))) (q (q (ReplayFast.packedGroup 6 0xe42ed893f0db64c7c123892d06ba02b403e80190087065410a8345029605e201cc63112a21bd2003c04f174a001c13287dd2382004c318804700062e9413287dd0f2a004c3188035159201642ed82a0800f068c00382650fba009c1bc8013017a000c02980390242010c1238059082a02ac46b821480a72e9413287dd2382014a021c0d904ca1f748e081db0db62ae40218a9280a718c4023ccbf00b2091c19686f480732e9405e8631006a47941138038808712fc13287db22961f743ca877f19aa39147e586f91441009e17a804304ca1f748e086530026067c0298ae10ba22a045638027197e011c5654053808609943ee91c10026014c65f807b80b2091c19640538026194c0cf82650fce1d4c3ee93012382011c03d809b1272009c5b74047800e194c0cf848b008e022c4bc923d1549011e645896c8087194c0128043008e067c4f5830504ca1f9c3a980bd1dca02848d285bf1459011e05e828f008709943ee91c1004a18c495c80990de9001e00980530bb6459c04a84e915f6025c8e39199008e010c012865304ca1f74390819f01460bbc0ac80071b1e117c44840a3a57228d412782b8812f011c029809700250266302867114624ab4725404780a6010c0098cbf008e013c3298b6f12da48fc0cf40538026016412380430ca62d0c0cf8b6705cd010e05e866f0c82014c0218b3b0859010e02980130086025e32985db09d2025c95391672332328c8c4841309aa082204bc4e90026176c05e865302a600644d685b7013101ee03d80d880a7004c04b80a700a5025e02180d901d6025c045897917ea2a5a045c0bd069a1f7498091c118b60c2c4b3808b1289025e00980d9008602f41a687e70ea61f7498091c100f6025c04dc013149a011c5494097804e24e4565407b927e009c4a940438086004c029c059048e02f41a687dd23821904337832d0859010e009800300a601ec3c692a70832010a03dccbf01b201ec05e80130ca60afc984407b860a0bd2021c0bd069a1f743ca80ef12de125a009c0a90146010c5dc80431552026c03d8097008602f41a687dd2382194c3188961033e02c44dc8c5b25ba1a9459a8b630242004a04bc0bd069a0d7404b80b18086194c4b0819f0a422b7203dc09b00f6010c3298961016249040cf40b180f6026c0218961017a0d343f387530fba194c3188b631552268c65c8add18da00f40a985b9068a01143c2409b813602a601280a3017a0d343ee91c10086025c535931f1449028e0218bbe8137026c13287dd260247040218a6b00ee025a04dcc6d05e9025e0218aa8811702cc1aa407b80862eaa013c6db048e009a029c653007a01ea023c03d0ca600642db81ce804f009c02c4043808e036413287dd2382010c0aa86da808f03640238255174a26342e78272808f02f413287dd0f5645ac558404383ea09943ee87ab017a09448b58a2c807318c437a828f14e9004633d86dd06be010c1078047015e188433e86230072366c0d992770a9a0d1468680111b2900e601c83d2808f19fc33e93412656070a021c67f06be083c021867b0db9010e163812b038500e696480c0803b085c35284eb06be4b8c3fd88c10116007401c845b068a20ac3018323156500e604588c10d4a4b8c10b84eb09fe0aa41af81a306f206242dc90171bae02ec02987030e024abc949804714fe3c14071809b008600e482881bd1ce9011e6eb8d9b008e0b2473a905103ca42ca045c8c119ba13ac070808b024602a41a282488023091c0cd8bbd11aa095400840918c6e1fb2044c1b50005021e2ef84e900a501fe4f18127141901ee00c810c80ef1b6c96e8247011101d601e810c8003000411b406d80020892033c0010ad10196000824080c3000435d405380023642025c0011301011e00082ca807f000434b403d899e4adc01e803f04be3074023804b22e20912025c27102621eb40298a9a808f00fc26792b7007a011c3428199002a163c2d88345021e013c0df4047899e4adc27689bd089900fe26792b7007a13b424c8271183a177c01f844312aa373c0b3815101b6045c26784ed102a0a941bb403f8002133c27685df15f6238c24c862b0c4e188c30e8277084e110a01ec9f3016100d65a986f4803b000427582170d4a0d742ef86bb015e215c47c932b04c64d0200dc64f0cc9000e00d8003006a32f4001801b007a00d400e835f0d46011c0c183470c0600fc0258b2e807f0d7c35181830656204c032803e80972e5c01e815316aa07645b94047808e154400d803d006a16cc6b04047803600d46b0858d008e2e845cd8a6315421fc40124047803616a45cf401d868e1a8c8dc835f035e00740b791d5071d00fe07c823e806b00d456a403d806a006c0d98ad48077070c1ac82d4806b298c00d8035007606842c6802512122e8201dc01b1c560d2401a81530076000400d803d172e2ea43378535000613cc5b98da5096e43b4268865f16aa0a5c1488a1d0d76046201ec4f321e500ee00d8e2b172e2ea42c6834101722d545b984af0762463c32481fa806f41fc0124035803638ac5cd801b006a284c0a94035800600d450e8cbf165e00dc2e88ba0806f000c01a8a1d197e2e5c597846d175218dc0e28b72806b2ea4154837904fe009412787511541006e00d8ba080570324033400380562e9c7158002805b0ec40a9402b92ba) (ReplayFast.packedGroup 6 0x158402b87b6807f00c401b8053005e00ec07885f1007a0454094803f0005015e939819e808717c40298031005e00ec01b803d022a03c40018047015200dc094803f05ee1064053403f808e026201dc5dd022a16dc0b28a0100ea021a018c0370f8200c4029803701e217c40658200806303c42f8803b015e00dc08a812900a600fc0188043007a1a9427384c90476134a021c037007a043405c8037007a008417b80b501a20dc2018c08d006e02bc01e810d00a614242038043017e00cc01880211b7a1bcc3e6403f807600fc02b40bf817e0452021c4e719ae23445fe403f806e02bc02991d90a8a032c35284e700861a5401f40cb822a476401b80af007a043405fc1290173000c04cc0a9085e13cc8988e170186107404c4057806e02bc01e81150152149402b8059017206dc0014057822a00dc0548525015e00f40868129017e17243e287c90f061c8c2b180570196067c13082b4819700dc0548115015e00f408682b31a521d8202bc0a9006e00f408685c90f921c8c76d82b71dde09ec02b40bf817e3b6c1558eef267208c427e8f18817f0ac41569041267208c427e9058807702bc05f8037099e00ea05fc03701e217c488d803d085244cc89f8435016102be02981150b6e059405785f101e2416c05f87910a9502fe08a81650b6e0094895812d0192093c02c40af8b6e014c8ec83d700ea02bc3e08036815f04540b285b7010f043c890812d01b101d60e7803680a7163c0cf8007004a24240544043899200f431184f7178e10bc0b180be806f009403a803700a618d4021809b0cde19e439d8087003a028c08180d8810f067c02980ad18b6022a03ac19f00a618d4021809b0cde00e633c873b00724c7c0454037833e00dc02181110f16022a039c3670cde19e41a8873b0e8a14ca01bc09b033e02f433780530c6a010c0458119006e02c43f686f7136e1d2c12380d300e500de04580d7006e00e2027c08b017a021c07983688087022c021804f0146036402980af033d013e05485d301b200e4021804f015a022c00180bd00a611f40c38075013502be088806a80e7014c06c8caf00e63b1400381b9148e02a418c8114814b0344065835f015e0292099d0e7024b43340aa8e6281f7207c119898881df0d240778e65069243a40aa90ce81df0d240778e5f0282396a077c3490266069c86440d584ba055472e40d3800610cc3fd80a90086014c31a8ba50fda02c420e879312dd02ee05680bd013618dc338808b11da049405bc0470cf102ce2eb863304ae489c06440af840e084a053c2950135021e0458119017a035c0cf407d936e022a017c0fb010e17741ae80b300fa290c00180af003a029c05b85f501620d74054837101e210747ab8405003e00bc09e40b3810e067c12380a7016e000c18d80f10152045439b874902d902be08a80a90a4a013c06a808701f6290c053800301de03c40698099017602bc059416d832202c207dc1150b6e059404380a70bba007405b80f10be238740e980031ece02a4011842f22661074058408782e216c42c780fb010e03c42f88e1c81f7163c08a8007016e03ec0b64171800e03f40128115016e07e40cf416d8a3e00e467c819e81ff02dc07cc0ad0116156c06c40b784ea03e412980b681f31a9427582170a2e048410b84eb06be07043938a7f04d6133426a801d06be085c27586a51b3603e400683830db903e694f8c2901fe10c434c85c5015100361ca803f01f20b24006416b8c6607a20b3c00704aa067a0b2c1490049054e1de815282c30fa40a9415d88de054a0adc46b02a505561fb815280df01bc0a9407180e2054a0a4c59902a5051e2cf815282830fd40a9413387fa054a098c40102a504b61df8152825712dc0a94125899605ea073c0e705f5048e17f8152815f18d42a14083868a27c203ac4e10f3a1d7c3a28803134d005e8bd80168077103c0418152805700f40a983610152173c338802b154a033c25b91b1000500ae05784ef06c200ac03a80c906ce1ca41b4835705de07b43ff9301007500ae2e7802b048e26da03bd1c1260201da003c0071779047e00389908233001c0a34117800e047a05bc007016d04560038bc28223001c83a410f800e243a086c007145d03f6003848c81f7001c1d540f5800e25c2079c007129103c6003865881df001c92240eb800e2e8a074c0071679038e003884081c3001c45a40df800e217206ec00711b9036e003888c81b3001c5c740cf800e2a62064c00714bd03160038a828183001c56c40bd800e2b9a05dc007164502e60038a088167001c59640b1800e2d02056c00712d502ae0038a3c8153001c5e440a3800e2eca050c00715d5026e0038bce8133001c5a24097800e2aea04ac0071725022e0038ab680f7001c43f4075800e29ea034c007128d01660038a1680a7001c5b6404f800e011c0538840808f001c6c04043800e087201cc007146500d62ed932e804f002c1884019826a2eda009ca2905e62b7a003c0130032000c0098007004e04b4123865300ea09943ee91c125d218c41968068804f2e9413287dd2382001c00980bd0ca628fc0278e73048e01ec59081fc800f009c0278006804f009c13287dd174a18c401a80130dea2cc405680d923822a4c46386db048e006401380430025001e0128013004e09943ee800701b202f45af8ba52382)) (q (ReplayFast.packedGroup 6 0x30845b48b5916de2a4c325869b0db2129c12184ab05d60dbc08582c08047001c00e8047237212bc01187390e962d349018492801b001c6b0801d237212bc006814e8047007402492dd152d003600381b30006003402391b9004605a401b402b800e011c12991b9095e2d6c01581f0803b000c006805912ca001c02c804f002a06cc00e800706ba011c0d9800d009218dc8dc84af0076012c4a9899f0c9211f4096866f0616015425381b10f12091c28e87d480b301240938007008e0054027835d03660074001800d009200ec0258b6916b2231c02a81b1048e0c3c02c852f04f10166123814d001237bc13e86631cba118c7314055800e46e425787370e621d1c8a5878704861b6413483630105013e02780070366011c001800d009246e42578055024e00ec02589650362192423e812d10721cc202ac047001a01244cf8b53136d013e0248047049e01fc006892c803b000c0068049008e05248ee8b68802b000c152801c8007001c0068049008e1d0455e8d630b1a0094001825316b6257c5d5802d0359000e003804f1ac6163455e8741000600940248015170200b40a14015809201ac00a805a8007001c023804f004a358c2c68abd0aa201248dc84af169a2dbc5b1866f04aa242409f831b0b121cc43c487ff00061e4c36c869b066a246c1768078809f001c6b1858d157a1d04023800d009200940278b6312122daa027c007007601248dc84af024e11f44b0802d0fae259a025c00d0092011c5b7812712d900ee023804912b2049c5a6402b8e721d2c249847d16f100463238649170d0036107800d04a6001a006c025000e012c1af86a3072a003436180111cbe01bc038805d009e015477c81a3028a1b3400e881b21ba36dc579809d001243ac36582eb08b20af40e490e708c613d2008c00706be1a8c1ca800d00961b0c1c78011003b35840034011800e05143518af3024a21b441184470a9d00360038059009600ec1af86a300220e3c00e800d037605d40a58007065e011c6b081450056015a00ec05900be0484097801d000e00ec02c804b0022011c8dc81451ac2015c32e802b0c56019200ec00700b2012c027803b003a072c1af86a3072a0e3c1b1804905ae227c0c081e10cc605142b6846508ba0abc40d8ac31519017e620817480b3001c1af86a3072a00ec17e804b071e46e40b4859b010100ee00386a306be0e5451580070096011c027803b06be1a8c1ca8231071e473402482531b72051486686cd04de206c09c904a8077001c55e800706be1a8c1ca8231009600ea02bc0570265013e00386a306be0e54027823106064ce42bc80a5025e25ca02bc86d0289014e6cd90c28093001c024835f237212bc02386a30696094c5338a7901ce29744ef888e809f001c351801100c10126024804b8366001a024c049009629ac35c80068097011c528800714ba094c5338a6f000e04b4325847d237212bc42a87890ef624d43bf87950f4a02242494049800e06cc003834b0092011c8dc84af14ba294423e802d0fae29c2024c0070b1a03dc6b18a6e808f261c003403f8082288a01dc3d9028900e686890eb04ba436a01bc3d7028900c600383290a5100be2518b868057001c326804b0912019a00bc0070d0e066200ac02504aa2aa2003c015033e00bc003802b006e02a400b8cbf0175005e0cf8637002e000a015c02f0136001c01b802b0daa036c06f80dd01c201ec31b80a90ba22312015c02b000e00dc47b80148057001c00a8037005614bc2a4819f099e1274001812101f100ae015810f006213cc89a80a302560362018c031000e266400a40318056043c00a819f000e00dc12382590a9200ec02181730d3e2f6418483150e76026c0cf86370cde02da015c02f002a00fc04d4015800603a400a401781b202c42408046802b067c00a80d90ce602443c980a91a3602c200ac037000e176c01e84ed005e03d445883010245001e04d800300721204324802f0056038c018866f002a001c31986790fda489c4629159018e1cec3c3836b022e02ac08f831b095a041c00b40398056038c018809b000e013c02c80cf019202cc4db401780be18cc33c873b04ae49240b5831500920e6c1868017256500ae0cf805301c6000c01c802a80a70d840cf803709de038c018809b000e18cc039808a809f02541b380ce807f013c06c402b81d6001c319802b015a015c04b9227019d00ae0038633005e2b44034808501890056003802f006e018c01f819f002a022c03a8053007a01dc3d187ff00562b4405080c10f3e054c09686d90d36140c282836d04ba058416288db1b3100ae01f801500ea014c2ef8037000e18cc0154075806e1fec01f40578cf21d14376919f034a1f1a01fc08b0072026c05680031bea036201cc08b005e0462018c02f0179005600a802f800600c40cf80ff005d00c601b87fb005f009401780310bba03ac2e6819f0c6e00e2018c02f0b9a00fc0cf402f806200bc029c19f01fa00fe01f807c808f456c054403f82ce0092017c02f1a8e00fc90b404389e6439a01fc031005e351c087803f053a0d148c190e6807f00c40178d470a56151c1a2810f005e0514366856f01522b0c0588bcd103500c601b84ed007a26b44588345028900be0218053006200bc01d85dd022a03c401f933b006e02a4292803d008e03ac1dd81290b1a) (q (ReplayFast.packedGroup 6 0xc4b0812714d5000e0008015001a000c016800102be001c0388025028e0cc42b8800900e601a403590a7053a07aa00fc00700020054006816f02d200c47928085005a3cfa001c007006200040b781690006023c046809317ce206c222881680070064038800280330174000854f004d000e6cd80e5004a0074000816f02d2057c00190371e6e3fd47748f8b0a822a72001c0251b3600040b7816902be007c0018019059d007e7958f7f209e3f9c08281cd08aa0b84160401980ba29cc494833e80173e5c79f8ef3153a3ffa003c00100c60064003822f0016017400f83d907ae01b43c885b300420344000801500c6033401a8083125202d4009401f8002018c0a280198002057c02e8019067a189403d4019801601ac00c800100c6366c0af81790102007c01581970b66006a00cc001002a002c0318d9b02be05e40358081003e00ac4068279001202441ec83630b6617d400c80450072044c3378557009e2cdc8af402b80020054031854d019a0c0c2ed82a70025002e0008063005600bc0af8081001601ac19c402f8002018c02b402b8002018c0108051006d00a610f825d013100665da93110039004e00e802b013e281a008c0630001003e03080008007150411640018002016c033804b00be00ea000c029003a000402e807d0076010c44d8687008e097c00185f10022118c00784a100ee01040848c7d209d003e000805d00861634007804c8023017402180470b1a00040268013001d000e000805d0086163402480030022021c853401180ba00ec33d807d0135003e94b80110031000e02e8043008e163403e8001009201340089297001e1064001803d0031003e03e85f1001d0066337880d01861bb48e9801911a6467c19d400f89e611a2000c029013a17c402e803b005e020c014809d0d0e1a14021807d00021424205846321be007487a8955001d000603e800109e643d2000c05d009a00a404e801100020d8c8d787ff0086011c2c6807d113600cc01e91d30032234c24b82550276123c2c44033805e020c03e8003003a13cc007400180ba00ec0178083008600a402386890cf61a1401f884f00ca0002017c03300aa016400e802900ba010c205809d00fa226c01f800900de211486b802f1f3d01be02e803b0d0e01f444d815702a212840208b5b1e86123c866405980fa00fc3774055805202742fb403380660404014809d007e01540f74033803a01740218029008e027401d86890d0a00fc004807d00fe01bc27d810103de00cc2a7934100ea31948258e6315a603b43e9402980fa00a202ac0250b8e37bc023854e80831404803403f807e010403f808310410106020805d00761a24342804300fa01e407d404180ba010c03e8040807f017403e803b0086226c3428689007e01064d8804b005100fe16b800b192636dc00e804b00a900ae020803f012a00ac01282f32139013602c8089013a2f14044807d008e163404b802514f22efc5da8b9104aa12c45b7803d03be0132044c089012f01f444d408980fa2ed40958b9080bf017c0144079808e00a2007c5e1083200a404e90a700f2003c0044079804a17842ab828121e6398c2058845219a10d459c400fa1ea429c4d880a119261fe4044904b11a6474c1278a2c8007226c014809d012e028c00e800300f2002416e80a523062214871811d08be029c27d800f03ce3e8a052c5f121e901e604e8279006617c487191ef21e9000e00e889b0052027404b80a3004a0294055807900120284054800280f3157c0278bc514de19bc31b87c700f22cda055c029013a02a40278bc506ce2aba054c029013a007405280a70aaa157c00480a9010e460c08e8c93208e01e41288134810f43cc023825f010e094482540a98052027405040a799ca401c801845f013736e404d84fa814b027444d850118f9028e85090a708be460c08e88851b7213ec00e8ff52156426c0f382ed001e3e2a050c9b1192601744c4803a813b012c033409789e6435a014c0971136027400e829b0052366c86286cd10362cac0958b32813b025c6cd889b0146028404e40a38d9a1112050c29b0039027644d90c50052007204bc0970039026e0f3807a813342fc84e837b1ffd025e04b80290262396a04bd0cb02aa398204ac1b900822d6a03bc13700ed016602e804280ab04c414d8e5c802f016401681b900a9004e00b81ef090a1262003c0ef000d000e00180128037006c00340918006472a045c0030bd102260018158810f000c527408580062c62041c003245901fe001893280fb218c003407b8f62001a03cca13000d01de001892a80eb000c1bb40738472001a038c003126101be00184f880d7000c98e4069800646ea033c6d7000d018e26c800680c3135c003405f8d42001a02ec64f000d016e326800680b3000c565405580062b12027c00315bd012e2d680068093000c18040478b5e001a021c669000d00ee33380068057000c56b40238692001a006c00d12a500760038e2b008500562688006801b001c0068e2b16b500365a68b6f00062b2c0fb83691525000e003834b004a001c00e80150366000c02491b9095e011c6b0858d005600340ae815b004600ec18d92dd062e091c1278a93155e0a7c2ff803513da04b41eb835d061e035442f403b800e06cc00191b9095e011c39b87310e721d1c8a587870e96) (ReplayFast.packedGroup 2 0x8c007800100c6000c00e84f30249000e003800100060044018801502be05a40b78d9b00e2014c00e811b000a023c00d8019001215d4006808b0052005c94f82a90015003616780128013000c008800102be05a40b78d9b00ba0c4c61e80728007000403180070062000400a800d003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34331 : (runProg 6 (evenMask 217) (s34331,get4 s34331 0) p34331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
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
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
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
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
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
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h47 h56 h64 h76 h84 h87 h90 h91 h93 h98 h104 h107 h109 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s34331 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R Z7446 u28 28),(R u1 Z4 1)⟩,⟨(R Z783 u12 12),Z5261,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1836,Z5988,Z1836,Z1836⟩,⟨(R u57 Z2942 57),(R (R Z6680 u47 47) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4418 u93 93) u127 127),Z7634,(R Z190 u84 84)⟩,⟨Z976,(R (R (R Z5518 u56 56) u93 93) u120 120),Z976,Z976⟩,⟨(R u57 Z2095 57),(R Z6160 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3199 126),(R Z6874 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4699 u56 56) u120 120),(R (R Z7798 u98 98) u104 104),(R Z386 u104 104)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5673 u107 107),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2472,Z6352,Z2472,Z2472⟩,⟨Z3470,(R Z7009 u98 98),Z3470,Z3470⟩⟩,⟨⟨Z599,(R (R Z5072 u84 84) u127 127),Z599,Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5804 u56 56) u107 107) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2660,Z6512,Z2660,Z2660⟩,⟨Z3710,Z7213,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4121 u84 84),Z7473,(R u65 Z23 65)⟩,⟨Z811,(R Z5294 u117 117),Z811,Z811⟩,⟨Z1893,Z6024,Z1893,Z1893⟩,⟨(R u121 Z2958 121),(R Z6723 u98 98),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z272,Z4494,(R Z7691 u28 28),Z272⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R (R Z5563 u56 56) u93 93) u109 109) u120 120),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2188 u98 98),(R Z6202 u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u126 Z3302 126),Z6892,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z440,(R Z4915 u84 84),(R Z7825 u104 104),Z440⟩,⟨(R u91 Z1372 91),(R (R Z5714 u56 56) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u57 Z2512 57),Z6386,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3528,(R Z7058 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z5135 u56 56) u84 84) u120 120),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2686,(R Z6554 u28 28),Z2686,Z2686⟩,⟨Z3758,(R Z7255 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4248,Z7521,(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R (R Z5351 u90 90) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1940,Z6060,Z1940,Z1940⟩,⟨(R u57 Z3019 57),(R Z6790 u47 47),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z311 7),Z4570,(R Z7734 u28 28),(R u7 Z311 7)⟩,⟨Z1108,(R (R Z5595 u56 56) u120 120),Z1108,Z1108⟩,⟨Z2256,Z6252,Z2256,Z2256⟩,⟨Z3352,Z6920,Z3352,Z3352⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4983 u109 109),(R Z7849 u47 47),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1392 91),(R (R Z5750 u56 56) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2584,(R Z6418 u98 98),Z2584,Z2584⟩,⟨Z3593,(R (R Z7132 u28 28) u104 104),Z3593,Z3593⟩⟩,⟨⟨Z701,(R (R (R Z5168 u84 84) u109 109) u117 117),Z701,Z701⟩,⟨Z1779,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1779,Z1779⟩,⟨Z2731,Z6594,Z2731,Z2731⟩,⟨Z3801,(R Z7283 u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4375 u93 93),(R Z7588 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z913 u84 84),(R (R (R Z5389 u90 90) u107 107) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2019 71),Z6112,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3117,(R Z6844 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z335 7),(R Z4630 u109 109),(R Z7757 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6308,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3412,(R Z6972 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5044 u56 56) u120 120),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1546 126),(R Z5775 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2634,Z6468,Z2634,Z2634⟩,⟨Z3642,Z7168,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5204 u90 90) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,Z5950,Z1820,Z1820⟩,⟨Z2825,(R Z6636 u104 104),Z2825,Z2825⟩,⟨Z3861,(R Z7378 u104 104),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3923,(R Z7451 u28 28),(R u1 Z9 1)⟩,⟨Z788,Z5266,Z788,Z788⟩,⟨Z1853,Z5996,Z1853,Z1853⟩,⟨(R u57 Z2946 57),(R Z6688 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4459 u56 56) u120 120),(R (R Z7647 u28 28) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z983,(R (R (R Z5529 u56 56) u93 93) u120 120),Z983,Z983⟩,⟨(R (R Z2131 u107 107) u109 109),Z6172,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u126 Z3203 126),(R Z6878 u47 47),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4710 u56 56) u117 117) u120 120),(R Z7802 u98 98),(R u1 Z398 1)⟩,⟨Z1235,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1235,Z1235⟩,⟨(R (R Z2479 u47 47) u64 64),Z6360,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3498,Z7018,Z3498,Z3498⟩⟩,⟨⟨Z612,(R (R (R Z5087 u84 84) u90 90) u127 127),Z612,Z612⟩,⟨Z1649,(R (R Z5810 u107 107) u127 127),Z1649,Z1649⟩,⟨Z2664,(R Z6524 u47 47),Z2664,Z2664⟩,⟨Z3718,Z7237,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4150 u84 84),(R Z7483 u47 47),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R (R Z5304 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1919 u109 109),Z6030,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2962 121),(R Z6743 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z290,(R (R Z4502 u56 56) u120 120),(R Z7695 u28 28),Z290⟩,⟨Z1076,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1076,Z1076⟩,⟨(R Z2212 u47 47),Z6212,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3317,(R Z6896 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z460,Z4927,(R Z7830 u47 47),Z460⟩,⟨(R u91 Z1376 91),(R (R Z5721 u107 107) u117 117),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u57 Z2522 57),Z6397,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3547,Z7084,Z3547,Z3547⟩⟩,⟨⟨Z657,(R (R (R Z5145 u56 56) u84 84) u120 120),Z657,Z657⟩,⟨(R u65 Z1704 65),(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2694,(R Z6564 u28 28),Z2694,Z2694⟩,⟨Z3763,(R Z7262 u47 47),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4275 u90 90),(R (R Z7526 u28 28) u104 104),(R u1 Z44 1)⟩,⟨Z866,(R (R (R Z5370 u56 56) u90 90) u120 120),Z866,Z866⟩,⟨(R Z1974 u104 104),Z6074,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z3030 57),(R Z6810 u98 98),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4582,(R (R (R Z7743 u28 28) u98 98) u104 104),(R u7 Z317 7)⟩,⟨Z1118,(R Z5613 u117 117),Z1118,Z1118⟩,⟨Z2279,(R Z6264 u98 98),Z2279,Z2279⟩,⟨Z3359,(R Z6936 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z519 u27 27),(R Z4990 u127 127),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5755 u107 107),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2608,(R Z6430 u104 104),Z2608,Z2608⟩,⟨Z3611,(R (R Z7147 u98 98) u104 104),Z3611,Z3611⟩⟩,⟨⟨Z705,(R (R (R Z5175 u56 56) u84 84) u120 120),Z705,Z705⟩,⟨Z1789,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1789,Z1789⟩,⟨Z2741,(R Z6606 u98 98),Z2741,Z2741⟩,⟨Z3809,(R Z7290 u47 47),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4386 u93 93) u107 107),(R (R Z7592 u28 28) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z5401 u90 90),Z917,Z917⟩,⟨(R Z2024 u104 104),Z6124,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3121,(R Z6853 u47 47),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z339 7),(R Z4642 u109 109),(R (R Z7761 u28 28) u104 104),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2388 126),Z6316,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3422,(R Z6982 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5053 u117 117) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1562,(R (R Z5780 u56 56) u120 120),Z1562,Z1562⟩,⟨Z2642,(R Z6482 u47 47),Z2642,Z2642⟩,⟨Z3649,Z7173,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5227 u93 93) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1824,Z5962,Z1824,Z1824⟩,⟨Z2842,Z6646,Z2842,Z2842⟩,⟨Z3866,Z7409,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4058 u90 90),(R (R Z7463 u98 98) u104 104),(R u1 Z15 1)⟩,⟨(R u76 Z797 76),(R Z5278 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1866 u98 98) u104 104),Z6004,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u121 Z2950 121),Z6698,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4469,Z7672,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R (R Z5541 u93 93) u127 127),Z1023,Z1023⟩,⟨(R Z2157 u46 46),Z6184,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3207 126),Z6884,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4723 u56 56) u120 120),(R (R Z7811 u98 98) u104 104),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5693,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2501 u104 104),Z6368,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3505,(R Z7030 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z621,(R (R Z5113 u84 84) u93 93),Z621,Z621⟩,⟨Z1656,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z1656,Z1656⟩,⟨Z2669,(R Z6536 u28 28),Z2669,Z2669⟩,⟨Z3729,(R Z7243 u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7501,(R u65 Z32 65)⟩,⟨(R u1 Z830 1),(R (R Z5309 u117 117) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6040,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6761 u47 47),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z294,(R Z4510 u127 127),(R Z7708 u98 98),Z294⟩,⟨Z1082,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1082,Z1082⟩,⟨Z2243,(R Z6222 u47 47),Z2243,Z2243⟩,⟨Z3321,Z6900,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z470 76),(R Z4946 u90 90),(R Z7841 u47 47),(R u76 Z470 76)⟩,⟨(R u91 Z1381 91),(R Z5734 u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2547 121),Z6404,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3563,(R Z7104 u47 47),Z3563,Z3563⟩⟩,⟨⟨Z679,(R Z5151 u84 84),Z679,Z679⟩,⟨Z1726,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1726,Z1726⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6572 u98 98),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3782,(R Z7268 u98 98),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4283 u90 90) u109 109),(R Z7544 u98 98),(R u65 Z64 65)⟩,⟨Z877,(R (R (R Z5379 u56 56) u90 90) u120 120),Z877,Z877⟩,⟨(R u7 Z1981 7),Z6086,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6826 u47 47),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4594 u107 107),(R (R Z7747 u28 28) u98 98),(R u71 Z322 71)⟩,⟨Z1124,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1124,Z1124⟩,⟨(R u76 Z2284 76),Z6280,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3376,Z6945,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5009 u56 56) u120 120),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1461,(R (R Z5760 u107 107) u127 127),Z1461,Z1461⟩,⟨Z2613,(R Z6440 u47 47),Z2613,Z2613⟩,⟨Z3616,(R Z7155 u47 47),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5182 u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1797,Z5875,Z1797,Z1797⟩,⟨(R u62 Z2780 62),(R (R Z6618 u47 47) u98 98),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3830,Z7300,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z160,(R Z4399 u93 93),(R Z7596 u28 28),Z160⟩,⟨(R Z941 u27 27),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2052,(R Z6132 u28 28),Z2052,Z2052⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6859 u98 98),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4662 u56 56) u120 120),(R Z7765 u28 28),(R u7 Z343 7)⟩,⟨Z1187,Z5657,Z1187,Z1187⟩,⟨(R u126 Z2394 126),(R Z6330 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3428,(R Z6992 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z591 76),(R Z5063 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1574 u27 27),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2646,(R Z6494 u28 28),Z2646,Z2646⟩,⟨Z3668,Z7191,Z3668,Z3668⟩⟩,⟨⟨Z762,(R Z5243 u117 117),Z762,Z762⟩,⟨Z1828,Z5972,Z1828,Z1828⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6656 u104 104),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3875,Z7423,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4112 u56 56) u120 120),(R Z7467 u98 98),(R u65 Z19 65)⟩,⟨(R u76 Z802 76),(R (R Z5284 u107 107) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1871,Z6014,Z1871,Z1871⟩,⟨(R u121 Z2954 121),(R Z6708 u47 47),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z267,(R Z4483 u109 109),(R Z7686 u47 47),Z267⟩,⟨Z1046,(R (R Z5557 u93 93) u107 107),Z1046,Z1046⟩,⟨(R Z2183 u98 98),(R Z6194 u28 28),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3229,Z6888,Z3229,Z3229⟩⟩,⟨⟨(R u65 Z428 65),(R Z4730 u127 127),(R (R Z7816 u47 47) u98 98),(R u65 Z428 65)⟩,⟨(R Z1312 u28 28),(R (R (R Z5702 u56 56) u117 117) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2505 u104 104),Z6378,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3519,(R Z7035 u47 47),Z3519,Z3519⟩⟩,⟨⟨(R Z646 u93 93),(R Z5127 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1663 1),(R (R Z5824 u109 109) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2676,(R Z6544 u28 28),Z2676,Z2676⟩,⟨Z3738,(R Z7250 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4186 u84 84) u127 127),Z7513,(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,Z6050,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6785 u98 98),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z298,(R Z4555 u107 107),(R Z7727 u47 47),Z298⟩,⟨(R Z1102 u30 30),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2248,Z6236,Z2248,Z2248⟩,⟨Z3326,Z6910,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z481 76),(R Z4968 u93 93),(R Z7845 u104 104),(R u76 Z481 76)⟩,⟨(R u91 Z1388 91),(R (R Z5744 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2572,(R Z6410 u28 28),Z2572,Z2572⟩,⟨Z3569,(R Z7120 u98 98),Z3569,Z3569⟩⟩,⟨⟨Z689,(R (R (R Z5161 u84 84) u107 107) u117 117),Z689,Z689⟩,⟨Z1738,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1738,Z1738⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6584 u104 104),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3787,Z7274,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7565 u47 47),(R Z87 u98 98)⟩,⟨Z897,(R (R Z5384 u90 90) u107 107),Z897,Z897⟩,⟨(R u7 Z1993 7),Z6098,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6834 u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z7752 u28 28),(R u71 Z329 71)⟩,⟨Z1128,Z5636,Z1128,Z1128⟩,⟨(R u76 Z2288 76),Z6294,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3385,Z6957,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1471 u30 30),Z5769,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2623,Z6450,Z2623,Z2623⟩,⟨Z3633,(R Z7163 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1816 u107 107),Z5906,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2792 62),(R Z6626 u98 98),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3854,Z7342,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4411 u56 56) u93 93) u120 120),(R Z7613 u104 104),(R Z166 u12 12)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z2056 u56 56),Z6144,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6865,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4682 u56 56) u120 120),(R Z7769 u98 98),(R u71 Z363 71)⟩,⟨(R Z1206 u56 56),(R Z5663 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6340 u47 47),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3447,(R (R Z6996 u28 28) u104 104),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z595 76),(R Z5068 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1606,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1606,Z1606⟩,⟨Z2655,(R Z6502 u98 98),Z2655,Z2655⟩,⟨Z3692,Z7198,Z3692,Z3692⟩⟩,⟨⟨Z778,Z5248,Z778,Z778⟩,⟨Z1832,Z5980,Z1832,Z1832⟩,⟨(R u57 Z2938 57),Z6672,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3879,Z7437,Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R Z7447 u28 28),(R u1 Z5 1)⟩,⟨(R Z784 u12 12),Z5262,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1837,(R Z5990 u28 28),Z1837,Z1837⟩,⟨(R u57 Z2943 57),(R Z6682 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z194,(R Z4434 u107 107),Z7636,Z194⟩,⟨Z977,(R Z5519 u93 93),Z977,Z977⟩,⟨(R u57 Z2097 57),Z6162,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3200 126),(R (R Z6875 u47 47) u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z387,(R (R Z4700 u56 56) u120 120),(R Z7799 u98 98),Z387⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z5677 u56 56) u107 107) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6356,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3471,(R Z7012 u98 98),Z3471,Z3471⟩⟩,⟨⟨Z605,(R (R Z5081 u84 84) u90 90),Z605,Z605⟩,⟨Z1637,(R Z5805 u107 107),Z1637,Z1637⟩,⟨Z2661,(R Z6514 u104 104),Z2661,Z2661⟩,⟨Z3713,(R Z7217 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4123 u84 84),(R Z7479 u104 104),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R (R Z5295 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,Z6026,Z1894,Z1894⟩,⟨(R u121 Z2959 121),(R Z6726 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z286,(R Z4498 u117 117),(R (R Z7692 u28 28) u104 104),Z286⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2198,(R Z6204 u98 98),Z2198,Z2198⟩,⟨(R u126 Z3303 126),(R Z6893 u98 98),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z446,(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z7826 u104 104),Z446⟩,⟨(R u91 Z1373 91),Z5715,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u57 Z2516 57),(R Z6390 u47 47),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3534,Z7070,Z3534,Z3534⟩⟩,⟨⟨Z652,(R Z5138 u84 84),Z652,Z652⟩,⟨(R u65 Z1700 65),(R (R Z5833 u109 109) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2687 u56 56),(R (R Z6558 u28 28) u47 47),(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3759,(R Z7256 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4258 u90 90) u93 93),(R Z7522 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R Z5353 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z6062 u28 28),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u57 Z3020 57),(R Z6796 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4574 u117 117),(R Z7737 u28 28),(R u7 Z314 7)⟩,⟨Z1109,Z5596,Z1109,Z1109⟩,⟨Z2259,(R Z6254 u28 28),Z2259,Z2259⟩,⟨Z3353,(R Z6922 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z515 u12 12),(R Z4987 u117 117),Z7851,(R Z515 u12 12)⟩,⟨(R u91 Z1393 91),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2585,Z6422,Z2585,Z2585⟩,⟨Z3595,(R (R Z7134 u28 28) u47 47),Z3595,Z3595⟩⟩,⟨⟨Z702,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z702,Z702⟩,⟨Z1782,(R (R Z5866 u56 56) u120 120),Z1782,Z1782⟩,⟨Z2732,Z6600,Z2732,Z2732⟩,⟨Z3803,(R (R Z7284 u47 47) u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4376 u93 93),(R (R Z7589 u28 28) u98 98),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),Z6114,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3118,(R (R Z6845 u28 28) u47 47),Z3118,Z3118⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4634 u109 109) u117 117),(R Z7758 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5648 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6310 u28 28),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3413,Z6976,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z583 76),(R Z5047 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1553,(R (R Z5776 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2635,Z6472,Z2635,Z2635⟩,⟨Z3644,(R Z7170 u47 47),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1821,Z5954,Z1821,Z1821⟩,⟨Z2836,Z6638,Z2836,Z2836⟩,⟨Z3862,(R Z7392 u47 47),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3963 u56 56) u120 120),Z7454,(R u1 Z12 1)⟩,⟨(R u76 Z790 76),Z5271,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1854,(R Z5998 u98 98),Z1854,Z1854⟩,⟨(R u57 Z2947 57),(R Z6690 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4462,(R (R Z7649 u28 28) u47 47),(R u7 (R u1 Z207 1) 7)⟩,⟨Z986,(R Z5537 u93 93),Z986,Z986⟩,⟨Z2136,Z6176,Z2136,Z2136⟩,⟨(R u126 Z3204 126),Z6879,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4712 u56 56) u117 117) u120 120),(R (R Z7808 u98 98) u104 104),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),(R (R Z5690 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2484,(R Z6362 u28 28),Z2484,Z2484⟩,⟨Z3500,Z7021,Z3500,Z3500⟩⟩,⟨⟨Z615,(R (R (R Z5107 u84 84) u93 93) u109 109),Z615,Z615⟩,⟨Z1653,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z1653,Z1653⟩,⟨Z2665,Z6526,Z2665,Z2665⟩,⟨Z3719,(R Z7238 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4154 u84 84) u107 107),(R Z7486 u47 47),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),(R Z5306 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1920 u117 117),Z6031,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2963 121),(R Z6756 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z291,(R (R Z4503 u56 56) u120 120),(R Z7696 u28 28),Z291⟩,⟨Z1077,(R Z5575 u93 93),Z1077,Z1077⟩,⟨(R Z2214 u47 47),(R Z6216 u104 104),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3318,Z6897,Z3318,Z3318⟩⟩,⟨⟨(R Z461 u12 12),Z4931,Z7832,(R Z461 u12 12)⟩,⟨(R u91 Z1377 91),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u121 Z2535 121),Z6398,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,(R Z7085 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z663,(R Z5146 u84 84),Z663,Z663⟩,⟨(R Z1706 u98 98),(R (R Z5840 u56 56) u120 120),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2695,(R Z6566 u28 28),Z2695,Z2695⟩,⟨Z3776,(R Z7265 u98 98),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4278 u90 90) u107 107),(R (R Z7528 u28 28) u47 47),(R u1 Z45 1)⟩,⟨Z869,(R Z5371 u90 90),Z869,Z869⟩,⟨(R Z1975 u98 98),Z6076,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u57 Z3032 57),(R Z6813 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4584,(R (R Z7744 u28 28) u98 98),(R u71 Z318 71)⟩,⟨Z1119,(R (R Z5614 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u76 Z2281 76),Z6268,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3372,Z6939,Z3372,Z3372⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4991,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u76 Z1439 76),(R Z5756 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2610 u98 98),(R Z6432 u104 104),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3613,(R Z7148 u98 98),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z707 7),(R Z5176 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1790,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1790,Z1790⟩,⟨Z2744,(R (R Z6610 u98 98) u104 104),Z2744,Z2744⟩,⟨Z3823,Z7295,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4387 u93 93) u107 107),(R Z7593 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,(R (R (R Z5405 u56 56) u90 90) u120 120),Z924,Z924⟩,⟨Z2035,Z6126,Z2035,Z2035⟩,⟨Z3123,(R Z6856 u98 98),Z3123,Z3123⟩⟩,⟨⟨(R u7 Z340 7),(R Z4644 u109 109),(R (R Z7762 u28 28) u104 104),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5652 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2390 126),(R Z6320 u98 98),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3424,(R Z6984 u98 98),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5054 u56 56) u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1563,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1563,Z1563⟩,⟨Z2643,(R Z6484 u47 47),Z2643,Z2643⟩,⟨Z3651,Z7179,Z3651,Z3651⟩⟩,⟨⟨Z754,(R (R Z5231 u93 93) u117 117),Z754,Z754⟩,⟨Z1825,Z5964,Z1825,Z1825⟩,⟨(R Z2848 u56 56),Z6648,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3868,(R Z7413 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4074,(R Z7464 u98 98),(R u1 Z16 1)⟩,⟨Z798,(R Z5280 u107 107),Z798,Z798⟩,⟨(R (R Z1867 u98 98) u104 104),Z6008,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u121 Z2951 121),Z6700,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4472,(R Z7673 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1032,Z1032⟩,⟨(R Z2159 u46 46),Z6188,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3208 126),Z6885,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4724 u56 56) u120 120),(R (R Z7812 u47 47) u98 98),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5695 u56 56) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2502 u104 104),(R Z6370 u98 98),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3506,(R Z7031 u47 47),Z3506,Z3506⟩⟩,⟨⟨Z623,(R (R (R Z5114 u84 84) u93 93) u127 127),Z623,Z623⟩,⟨Z1657,(R (R Z5816 u107 107) u127 127),Z1657,Z1657⟩,⟨Z2670,(R (R Z6538 u28 28) u98 98),Z2670,Z2670⟩,⟨Z3733,Z7244,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7502 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R (R Z5310 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z6044,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6771 u98 98),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z295,(R (R Z4544 u56 56) u120 120),(R Z7710 u98 98),Z295⟩,⟨Z1088,(R (R Z5582 u93 93) u117 117),Z1088,Z1088⟩,⟨Z2244,(R Z6224 u47 47),Z2244,Z2244⟩,⟨Z3322,Z6902,Z3322,Z3322⟩⟩,⟨⟨Z473,(R (R Z4948 u90 90) u117 117),Z7842,Z473⟩,⟨(R u91 Z1384 91),(R (R Z5735 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2548 121),Z6406,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,Z7107,Z3564,Z3564⟩⟩,⟨⟨Z680,(R (R (R Z5154 u56 56) u84 84) u120 120),Z680,Z680⟩,⟨Z1729,(R (R Z5850 u56 56) u120 120),Z1729,Z1729⟩,⟨(R (R Z2715 u84 84) u120 120),Z6574,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3783,(R (R Z7269 u47 47) u98 98),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4291 u90 90),Z7555,(R u65 Z66 65)⟩,⟨Z878,(R Z5380 u90 90),Z878,Z878⟩,⟨(R u7 Z1984 7),(R Z6090 u47 47),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,(R Z6829 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z324 71),(R Z4596 u107 107),(R (R Z7749 u28 28) u104 104),(R u71 Z324 71)⟩,⟨Z1125,(R Z5623 u107 107),Z1125,Z1125⟩,⟨Z2285,(R Z6284 u47 47),Z2285,Z2285⟩,⟨Z3380,Z6948,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5018 u56 56) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1464,(R (R Z5764 u109 109) u117 117),Z1464,Z1464⟩,⟨Z2616,Z6442,Z2616,Z2616⟩,⟨Z3619,Z7157,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1813 u107 107),Z5878,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2781 62),(R (R Z6620 u47 47) u98 98),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3833,(R Z7302 u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4402 u93 93),(R Z7602 u47 47),(R Z162 u12 12)⟩,⟨(R Z942 u27 27),(R (R Z5413 u90 90) u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z2053 u56 56),Z6134,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6860 u47 47) u98 98),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4663 u56 56) u120 120),(R (R Z7766 u28 28) u47 47),(R u7 Z344 7)⟩,⟨Z1193,(R Z5659 u117 117),Z1193,Z1193⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6332 u104 104),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3430,(R (R Z6993 u28 28) u98 98),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5064 u84 84) u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1579 u27 27),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2647,(R Z6496 u28 28),Z2647,Z2647⟩,⟨Z3689,Z7193,Z3689,Z3689⟩⟩,⟨⟨Z768,(R (R Z5244 u56 56) u120 120),Z768,Z768⟩,⟨Z1829,Z5974,Z1829,Z1829⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6662 u47 47),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3876,Z7433,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4114,(R Z7469 u104 104),(R u65 Z20 65)⟩,⟨(R u76 Z803 76),(R (R Z5288 u109 109) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1876,(R Z6018 u47 47),Z1876,Z1876⟩,⟨(R u121 Z2955 121),Z6710,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z268,(R Z4484 u109 109),(R Z7688 u28 28),Z268⟩,⟨Z1047,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1047,Z1047⟩,⟨Z2185,(R Z6196 u28 28),Z2185,Z2185⟩,⟨(R (R Z3232 u47 47) u64 64),Z6889,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4904 u84 84),(R Z7817 u98 98),(R u65 Z430 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5704 u117 117) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2506 u104 104),Z6380,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3521,Z7042,Z3521,Z3521⟩⟩,⟨⟨(R Z647 u109 109),(R Z5128 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1666 1),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2680,(R Z6548 u28 28),Z2680,Z2680⟩,⟨Z3739,(R (R Z7252 u28 28) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4208,Z7515,(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,Z6052,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6786,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4559 u109 109),Z7729,(R u7 Z304 7)⟩,⟨Z1103,(R (R Z5586 u93 93) u127 127),Z1103,Z1103⟩,⟨Z2250,Z6240,Z2250,Z2250⟩,⟨Z3328,Z6911,Z3328,Z3328⟩⟩,⟨⟨Z484,(R (R Z4971 u93 93) u109 109),(R (R Z7846 u47 47) u104 104),Z484⟩,⟨(R u91 Z1389 91),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2576,(R Z6411 u28 28),Z2576,Z2576⟩,⟨Z3570,Z7121,Z3570,Z3570⟩⟩,⟨⟨Z696,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z696,Z696⟩,⟨Z1765,(R (R Z5859 u117 117) u127 127),Z1765,Z1765⟩,⟨Z2720,Z6586,Z2720,Z2720⟩,⟨Z3789,(R Z7275 u47 47),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z88,(R Z4306 u90 90),Z7566,Z88⟩,⟨Z909,(R (R Z5385 u90 90) u107 107),Z909,Z909⟩,⟨(R u7 Z1996 7),Z6100,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6840 u28 28) u98 98),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4614 u107 107),(R Z7753 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z5639 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2289 u107 107),Z6296,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3386,Z6958,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z579 76),(R Z5027 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1472 u30 30),(R (R Z5771 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2629,Z6452,Z2629,Z2629⟩,⟨Z3635,(R (R Z7164 u47 47) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1817 u107 107),Z5918,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2815 126),(R Z6628 u98 98),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3858,(R Z7360 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z4412 u56 56) u93 93) u120 120),(R Z7627 u47 47),(R u76 Z178 76)⟩,⟨Z971,(R (R Z5417 u90 90) u127 127),Z971,Z971⟩,⟨Z2083,Z6148,Z2083,Z2083⟩,⟨(R u126 Z3195 126),(R Z6866 u47 47),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4684 u56 56) u120 120),Z7778,(R u71 Z365 71)⟩,⟨(R Z1207 u56 56),Z5665,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6342,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3454,(R Z6997 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5069 u84 84) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1614,(R Z5800 u107 107),Z1614,Z1614⟩,⟨Z2656,(R Z6504 u98 98),Z2656,Z2656⟩,⟨Z3696,(R Z7199 u47 47),Z3696,Z3696⟩⟩,⟨⟨(R Z779 u12 12),(R Z5254 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1833,Z5982,Z1833,Z1833⟩,⟨(R u57 Z2939 57),(R Z6674 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3880,Z7440,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R Z7449 u28 28),(R u1 Z6 1)⟩,⟨(R u76 Z785 76),(R Z5264 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1838,(R Z5992 u28 28),Z1838,Z1838⟩,⟨(R u57 Z2944 57),(R Z6684 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4453 u117 117),Z7637,(R u7 (R u1 Z195 1) 7)⟩,⟨Z980,(R (R Z5520 u93 93) u127 127),Z980,Z980⟩,⟨(R u121 Z2117 121),Z6164,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3201 126),(R Z6876 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4702,(R (R Z7800 u47 47) u98 98),(R u1 Z389 1)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5678 u107 107),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6358,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3472,(R Z7014 u98 98),Z3472,Z3472⟩⟩,⟨⟨Z606,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z606,Z606⟩,⟨Z1638,(R (R Z5806 u107 107) u127 127),Z1638,Z1638⟩,⟨Z2662,(R Z6516 u104 104),Z2662,Z2662⟩,⟨Z3715,(R Z7224 u47 47),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4124 u84 84),(R (R Z7480 u47 47) u104 104),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R (R Z5300 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1895,Z6028,Z1895,Z1895⟩,⟨(R u121 Z2960 121),(R Z6740 u98 98),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z288,(R Z4500 u117 117),(R Z7693 u28 28),Z288⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5569 u56 56) u93 93) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2204,Z6206,Z2204,Z2204⟩,⟨(R u126 Z3306 126),Z6894,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z450,(R Z4921 u90 90),(R Z7827 u47 47),Z450⟩,⟨(R u91 Z1374 91),(R Z5718 u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u57 Z2518 57),(R Z6392 u47 47),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,(R Z7072 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z653,(R (R Z5139 u84 84) u107 107),Z653,Z653⟩,⟨(R u65 Z1701 65),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2689 u56 56),(R (R Z6560 u28 28) u47 47),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3760,(R Z7260 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4266 u90 90),(R (R Z7523 u28 28) u98 98),(R u1 Z42 1)⟩,⟨Z859,(R (R (R Z5360 u56 56) u90 90) u120 120),Z859,Z859⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z6064 u28 28),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u57 Z3021 57),(R Z6798 u98 98),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4578 u56 56) u120 120),(R (R Z7741 u28 28) u98 98),(R u7 Z315 7)⟩,⟨Z1113,Z5602,Z1113,Z1113⟩,⟨(R Z2264 u12 12),(R Z6256 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3355,Z6934,Z3355,Z3355⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z4988 u56 56) u120 120),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5752 u127 127),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2599,Z6424,Z2599,Z2599⟩,⟨Z3596,(R Z7135 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z703,(R (R (R Z5171 u84 84) u109 109) u127 127),Z703,Z703⟩,⟨Z1787,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1787,Z1787⟩,⟨Z2735,(R Z6602 u98 98),Z2735,Z2735⟩,⟨Z3805,(R Z7286 u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4380 u93 93),(R Z7590 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z915 u90 90),(R Z5397 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2022 71),Z6116,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3119,(R Z6846 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4639 u56 56) u109 109) u120 120),(R (R Z7759 u28 28) u104 104),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2320 u46 46),(R Z6312 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3415,Z6978,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5048 u56 56) u120 120),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1555,Z5777,Z1555,Z1555⟩,⟨Z2637,(R Z6476 u104 104),Z2637,Z2637⟩,⟨Z3645,(R Z7171 u47 47),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z748 71),(R Z5206 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1822,Z5956,Z1822,Z1822⟩,⟨Z2837,(R Z6642 u47 47),Z2837,Z2837⟩,⟨Z3863,(R Z7396 u47 47),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3967,(R Z7456 u104 104),(R u1 Z13 1)⟩,⟨(R u76 Z795 76),(R (R Z5274 u56 56) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1864,(R Z6000 u98 98),Z1864,Z1864⟩,⟨(R u57 Z2948 57),Z6694,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4464,(R Z7650 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z989,(R (R Z5538 u93 93) u117 117),Z989,Z989⟩,⟨Z2145,Z6178,Z2145,Z2145⟩,⟨(R u126 Z3205 126),(R Z6881 u47 47),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4716 u117 117),(R (R (R Z7809 u47 47) u98 98) u104 104),(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),Z5691,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2487,(R Z6364 u28 28),Z2487,Z2487⟩,⟨Z3501,(R Z7027 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z618,(R (R (R Z5111 u84 84) u93 93) u117 117),Z618,Z618⟩,⟨Z1654,(R (R (R Z5813 u107 107) u117 117) u127 127),Z1654,Z1654⟩,⟨Z2666,Z6530,Z2666,Z2666⟩,⟨Z3722,(R Z7240 u98 98),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4171 u84 84),Z7490,(R u65 Z30 65)⟩,⟨(R u1 Z827 1),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6032,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2964 121),Z6757,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z292,(R (R Z4504 u56 56) u120 120),(R Z7705 u98 98),Z292⟩,⟨Z1079,(R (R Z5577 u93 93) u117 117),Z1079,Z1079⟩,⟨(R Z2215 u47 47),Z6218,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3319,(R Z6898 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4934 u56 56) u120 120),(R Z7836 u104 104),(R Z462 u12 12)⟩,⟨(R u91 Z1378 91),(R Z5723 u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2541 121),Z6400,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,Z7093,Z3550,Z3550⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5148 u84 84) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1723,Z5841,Z1723,Z1723⟩,⟨Z2700,(R Z6568 u28 28),Z2700,Z2700⟩,⟨Z3778,(R Z7266 u98 98),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4279 u90 90) u107 107),(R Z7529 u28 28),(R u65 Z62 65)⟩,⟨Z873,(R Z5375 u90 90),Z873,Z873⟩,⟨(R (R Z1976 u98 98) u104 104),Z6080,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u121 Z3046 121),(R Z6815 u47 47),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4586 u127 127),(R (R (R Z7745 u28 28) u47 47) u98 98),(R u71 Z319 71)⟩,⟨Z1121,(R Z5616 u127 127),Z1121,Z1121⟩,⟨Z2282,Z6272,Z2282,Z2282⟩,⟨Z3373,(R Z6941 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4993 u107 107),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1458,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1458,Z1458⟩,⟨(R Z2611 u98 98),Z6434,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3614,(R Z7153 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,(R (R Z5871 u117 117) u127 127),Z1791,Z1791⟩,⟨Z2772,(R Z6614 u98 98),Z2772,Z2772⟩,⟨Z3824,(R Z7297 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4390 u93 93) u109 109),(R (R Z7594 u28 28) u47 47),Z141⟩,⟨(R Z938 u27 27),(R Z5406 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2041,Z6128,Z2041,Z2041⟩,⟨Z3124,(R Z6857 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4646 u109 109) u127 127),(R (R Z7763 u28 28) u47 47),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),Z5653,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2391 126),Z6324,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3425,Z6988,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1568,(R (R Z5786 u56 56) u120 120),Z1568,Z1568⟩,⟨Z2644,Z6486,Z2644,Z2644⟩,⟨Z3661,(R Z7183 u104 104),Z3661,Z3661⟩⟩,⟨⟨Z758,(R (R (R Z5232 u56 56) u93 93) u120 120),Z758,Z758⟩,⟨Z1826,Z5968,Z1826,Z1826⟩,⟨(R Z2850 u56 56),Z6650,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3873,(R Z7418 u104 104),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4076,(R (R Z7465 u47 47) u98 98),(R u1 Z17 1)⟩,⟨Z799,(R (R (R Z5282 u56 56) u107 107) u120 120),Z799,Z799⟩,⟨(R Z1869 u104 104),(R Z6010 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2952 121),(R Z6702 u47 47),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z247,Z4474,(R Z7682 u47 47),Z247⟩,⟨Z1038,(R (R Z5550 u93 93) u127 127),Z1038,Z1038⟩,⟨(R Z2161 u46 46),Z6190,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3209 126),Z6886,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4726 u56 56) u120 120) u127 127),(R Z7813 u98 98),(R u65 Z424 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5696,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2503,Z6374,Z2503,Z2503⟩,⟨Z3512,Z7032,Z3512,Z3512⟩⟩,⟨⟨Z625,(R (R (R Z5124 u56 56) u84 84) u120 120),Z625,Z625⟩,⟨Z1658,(R (R Z5819 u109 109) u117 117),Z1658,Z1658⟩,⟨Z2674,(R (R Z6540 u28 28) u98 98),Z2674,Z2674⟩,⟨Z3735,Z7247,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7508,(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z6046,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6772,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z296,Z4548,(R Z7713 u104 104),Z296⟩,⟨(R Z1098 u30 30),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2245,Z6226,Z2245,Z2245⟩,⟨Z3323,Z6906,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4949 u56 56) u90 90) u120 120),(R (R Z7843 u47 47) u104 104),(R u76 Z477 76)⟩,⟨(R u91 Z1386 91),(R (R Z5740 u56 56) u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2560,Z6408,Z2560,Z2560⟩,⟨Z3566,Z7117,Z3566,Z3566⟩⟩,⟨⟨Z683,(R Z5155 u84 84),Z683,Z683⟩,⟨Z1734,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1734,Z1734⟩,⟨(R Z2716 u84 84),Z6576,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3784,(R Z7271 u98 98),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4294 u90 90),(R Z7559 u104 104),(R u65 Z67 65)⟩,⟨Z879,(R (R Z5381 u90 90) u127 127),Z879,Z879⟩,⟨(R u7 Z1987 7),(R Z6092 u47 47),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3092 u64 64),(R Z6831 u98 98),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4602 u107 107),(R Z7750 u28 28),(R u71 Z326 71)⟩,⟨Z1126,(R (R (R Z5629 u56 56) u109 109) u120 120),Z1126,Z1126⟩,⟨(R u76 Z2286 76),Z6288,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3382,(R Z6949 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z576 76),Z5019,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1469 u30 30),(R (R (R Z5765 u56 56) u109 109) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2619,Z6446,Z2619,Z2619⟩,⟨Z3620,(R Z7158 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5186 u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1814,Z5898,Z1814,Z1814⟩,⟨(R u62 Z2789 62),(R Z6622 u98 98),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3835,Z7309,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4405 u93 93) u117 117),(R Z7605 u98 98),(R Z163 u12 12)⟩,⟨(R Z943 u27 27),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z2054 u56 56),Z6136,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6861 u98 98),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4664 u56 56) u120 120),(R (R Z7767 u28 28) u47 47),(R u71 Z361 71)⟩,⟨Z1203,(R (R Z5660 u56 56) u120 120),Z1203,Z1203⟩,⟨(R (R Z2449 u107 107) u109 109),Z6334,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3443,(R Z6994 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z593 76),(R Z5066 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u91 Z1585 91),(R Z5796 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2649,Z6498,Z2649,Z2649⟩,⟨Z3690,Z7195,Z3690,Z3690⟩⟩,⟨⟨Z773,Z5245,Z773,Z773⟩,⟨Z1830,Z5976,Z1830,Z1830⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6664 u47 47),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3877,(R Z7434 u28 28),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4116,Z7470,(R u65 Z21 65)⟩,⟨Z804,(R (R (R Z5289 u56 56) u109 109) u120 120),Z804,Z804⟩,⟨Z1879,(R Z6020 u47 47),Z1879,Z1879⟩,⟨(R u121 Z2956 121),Z6712,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z269,Z4486,(R (R Z7689 u28 28) u98 98),Z269⟩,⟨Z1049,(R (R Z5561 u93 93) u109 109),Z1049,Z1049⟩,⟨(R Z2186 u98 98),Z6198,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z3233 u64 64),Z6890,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4905 u84 84) u90 90),(R Z7823 u104 104),(R u65 Z431 65)⟩,⟨(R u91 Z1369 91),(R (R Z5705 u56 56) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2507,(R Z6382 u104 104),Z2507,Z2507⟩,⟨Z3522,(R Z7050 u47 47),Z3522,Z3522⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5129 u84 84) u107 107),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u1 Z1672 1),(R (R Z5828 u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2681,(R (R Z6550 u28 28) u104 104),Z2681,Z2681⟩,⟨Z3741,(R Z7253 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4240 u117 117),Z7516,(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R (R Z5338 u90 90) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1936,Z6056,Z1936,Z1936⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6788 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4562,(R Z7730 u47 47),(R u7 Z306 7)⟩,⟨Z1105,(R Z5589 u107 107),Z1105,Z1105⟩,⟨Z2253,Z6244,Z2253,Z2253⟩,⟨Z3341,(R Z6912 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4975 u93 93) u117 117),(R (R Z7847 u47 47) u104 104),(R Z491 u90 90)⟩,⟨(R u91 Z1390 91),(R Z5748 u117 117),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2581,(R Z6412 u28 28),Z2581,Z2581⟩,⟨Z3589,Z7127,Z3589,Z3589⟩⟩,⟨⟨Z699,(R (R (R Z5164 u84 84) u107 107) u127 127),Z699,Z699⟩,⟨Z1770,(R (R Z5860 u56 56) u120 120),Z1770,Z1770⟩,⟨Z2722,Z6588,Z2722,Z2722⟩,⟨Z3795,Z7277,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4308 u90 90),(R Z7568 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),Z6104,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3105,(R Z6841 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4616 u107 107),(R (R Z7754 u28 28) u104 104),(R (R u71 Z333 71) u87 87)⟩,⟨(R u7 Z1135 7),(R (R Z5640 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2313,Z6300,Z2313,Z2313⟩,⟨Z3388,(R Z6961 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1541 126),Z5772,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2630,(R Z6456 u28 28),Z2630,Z2630⟩,⟨Z3637,(R Z7166 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u71 Z740 71),(R Z5197 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1818,Z5930,Z1818,Z1818⟩,⟨(R u126 Z2816 126),Z6632,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3859,(R Z7367 u47 47),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4414 u93 93),(R Z7631 u47 47),(R u76 Z182 76)⟩,⟨Z973,(R (R Z5513 u93 93) u109 109),Z973,Z973⟩,⟨(R u57 Z2086 57),(R Z6152 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),Z6867,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4690 u127 127),Z7792,(R u71 Z366 71)⟩,⟨Z1222,(R (R Z5669 u56 56) u120 120),Z1222,Z1222⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6348,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3456,(R (R Z6998 u28 28) u47 47),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5801 u107 107) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2658,Z6506,Z2658,Z2658⟩,⟨Z3707,Z7204,Z3707,Z3707⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5255 u56 56) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1834,Z5984,Z1834,Z1834⟩,⟨(R u57 Z2940 57),(R Z6676 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3881,Z7443,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3903 u84 84),(R (R Z7450 u28 28) u47 47),(R u1 Z7 1)⟩,⟨Z787,(R (R Z5265 u56 56) u120 120),Z787,Z787⟩,⟨Z1852,Z5994,Z1852,Z1852⟩,⟨(R u57 Z2945 57),(R Z6686 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4458 u56 56) u120 120),Z7639,(R u7 (R u1 Z205 1) 7)⟩,⟨Z982,(R Z5527 u93 93),Z982,Z982⟩,⟨(R u121 Z2119 121),Z6168,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),(R Z6877 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4706 u127 127),(R Z7801 u98 98),(R u1 Z392 1)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5679 u107 107) u127 127),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6359,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3475,(R Z7017 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z609,(R (R Z5086 u84 84) u90 90),Z609,Z609⟩,⟨Z1640,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1640,Z1640⟩,⟨Z2663,Z6518,Z2663,Z2663⟩,⟨Z3716,Z7227,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4142 u84 84),(R Z7482 u104 104),(R u65 Z27 65)⟩,⟨(R u1 Z819 1),Z5301,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1897,Z6029,Z1897,Z1897⟩,⟨(R u121 Z2961 121),Z6741,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z289,(R (R Z4501 u56 56) u120 120),(R (R Z7694 u28 28) u47 47),Z289⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5573 u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z2210 u47 47),Z6208,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6895,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z459,Z4924,Z7828,Z459⟩,⟨(R u91 Z1375 91),(R Z5719 u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u57 Z2521 57),Z6394,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3546,(R Z7079 u47 47),Z3546,Z3546⟩⟩,⟨⟨Z654,(R Z5142 u84 84),Z654,Z654⟩,⟨(R u65 Z1703 65),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2691 u56 56),(R Z6562 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3762,Z7261,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4267 u90 90),(R Z7525 u28 28),(R u1 Z43 1)⟩,⟨Z864,(R (R Z5369 u90 90) u117 117),Z864,Z864⟩,⟨(R (R Z1973 u98 98) u104 104),Z6068,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u57 Z3029 57),(R Z6808 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4580 u56 56) u120 120),(R (R Z7742 u28 28) u98 98),(R u7 Z316 7)⟩,⟨Z1114,(R (R Z5605 u56 56) u120 120),Z1114,Z1114⟩,⟨(R Z2268 u12 12),Z6260,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3357,Z6935,Z3357,Z3357⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4989,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1427 91),(R Z5754 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2607 u98 98),Z6428,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3610,(R Z7145 u98 98),Z3610,Z3610⟩⟩,⟨⟨Z704,(R Z5172 u84 84),Z704,Z704⟩,⟨Z1788,(R Z5868 u127 127),Z1788,Z1788⟩,⟨Z2740,(R Z6604 u98 98),Z2740,Z2740⟩,⟨Z3806,(R Z7287 u47 47),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4383 u93 93),(R Z7591 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z6120,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3120,(R Z6851 u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4640 u56 56) u109 109) u120 120),(R (R (R Z7760 u28 28) u47 47) u104 104),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R (R Z5650 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2386 126),Z6314,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3417,Z6981,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1557,(R Z5778 u127 127),Z1557,Z1557⟩,⟨Z2640,Z6480,Z2640,Z2640⟩,⟨Z3647,Z7172,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z749 71),(R Z5222 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1823,Z5960,Z1823,Z1823⟩,⟨Z2839,(R Z6644 u47 47),Z2839,Z2839⟩,⟨Z3864,(R Z7401 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3971 u127 127),(R Z7461 u98 98),(R u1 Z14 1)⟩,⟨(R u76 Z796 76),Z5275,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1865 u98 98) u104 104),Z6002,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u121 Z2949 121),Z6695,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4466 u127 127),Z7659,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z992 u28 28),(R (R (R Z5539 u56 56) u93 93) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2151,Z6180,Z2151,Z2151⟩,⟨(R u126 Z3206 126),(R Z6882 u47 47),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4722 u56 56) u120 120),(R (R Z7810 u98 98) u104 104),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),(R Z5692 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2490,Z6366,Z2490,Z2490⟩,⟨Z3503,(R (R Z7028 u47 47) u104 104),Z3503,Z3503⟩⟩,⟨⟨Z620,(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),Z620,Z620⟩,⟨Z1655,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1655,Z1655⟩,⟨Z2668,Z6532,Z2668,Z2668⟩,⟨Z3725,Z7241,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7491 u28 28),(R u65 Z31 65)⟩,⟨(R u1 Z828 1),(R Z5308 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6036,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2965,(R Z6759 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z293,Z4506,(R (R Z7707 u98 98) u104 104),Z293⟩,⟨Z1080,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1080,Z1080⟩,⟨Z2242,Z6220,Z2242,Z2242⟩,⟨Z3320,Z6899,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z467 76),Z4935,Z7838,(R u76 Z467 76)⟩,⟨(R u91 Z1379 91),(R (R (R Z5729 u56 56) u109 109) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2542 121),Z6402,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3551,(R Z7097 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5150 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1724,(R (R Z5844 u56 56) u120 120),Z1724,Z1724⟩,⟨Z2706,(R Z6570 u98 98),Z2706,Z2706⟩,⟨Z3780,(R (R Z7267 u98 98) u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4282 u90 90) u109 109),(R Z7530 u28 28),(R u65 Z63 65)⟩,⟨Z875,(R Z5376 u90 90),Z875,Z875⟩,⟨Z1977,(R Z6084 u104 104),Z1977,Z1977⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6821 u98 98),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4591 u107 107) u109 109),(R (R Z7746 u28 28) u98 98),(R u71 Z320 71)⟩,⟨Z1123,(R Z5618 u107 107),Z1123,Z1123⟩,⟨(R u76 Z2283 76),(R Z6276 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3375,(R Z6943 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4999 u56 56) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1459,(R Z5759 u107 107),Z1459,Z1459⟩,⟨(R Z2612 u98 98),(R Z6438 u47 47),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3615,Z7154,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z713 7),(R Z5181 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1794,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1794,Z1794⟩,⟨(R u62 Z2777 62),(R Z6616 u98 98),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3825,Z7298,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4391 u93 93) u109 109),(R Z7595 u28 28),Z157⟩,⟨Z940,(R (R (R Z5409 u56 56) u90 90) u120 120),Z940,Z940⟩,⟨Z2048,(R Z6130 u28 28),Z2048,Z2048⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6858 u98 98) u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4647 u109 109) u127 127),(R Z7764 u28 28),(R u7 Z342 7)⟩,⟨Z1182,Z5656,Z1182,Z1182⟩,⟨(R u126 Z2393 126),Z6328,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3427,Z6991,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5059 u84 84) u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1569,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1569,Z1569⟩,⟨Z2645,Z6492,Z2645,Z2645⟩,⟨Z3663,(R Z7185 u47 47),Z3663,Z3663⟩⟩,⟨⟨Z761,(R Z5233 u93 93),Z761,Z761⟩,⟨Z1827,Z5970,Z1827,Z1827⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6652,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3874,(R Z7420 u47 47),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4080,(R Z7466 u98 98),(R u1 Z18 1)⟩,⟨Z800,(R Z5283 u107 107),Z800,Z800⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z6012 u104 104),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u121 Z2953 121),(R Z6705 u47 47),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z262,(R Z4478 u107 107),Z7684,Z262⟩,⟨Z1044,(R (R (R (R Z5556 u56 56) u93 93) u107 107) u120 120),Z1044,Z1044⟩,⟨(R Z2162 u46 46),Z6192,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3210 126),Z6887,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4727 u56 56) u120 120) u127 127),(R (R Z7815 u47 47) u98 98),(R u65 Z427 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5699 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2504 u104 104),Z6376,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3517,(R Z7034 u47 47),Z3517,Z3517⟩⟩,⟨⟨Z626,(R Z5125 u84 84),Z626,Z626⟩,⟨Z1659,(R (R (R Z5820 u56 56) u109 109) u120 120),Z1659,Z1659⟩,⟨Z2675,(R Z6542 u28 28),Z2675,Z2675⟩,⟨Z3737,(R (R Z7249 u28 28) u98 98),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,(R Z4182 u84 84),(R Z7512 u28 28),Z35⟩,⟨(R u65 Z845 65),(R Z5312 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1927,Z6048,Z1927,Z1927⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6774 u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z297,(R Z4554 u107 107),Z7717,Z297⟩,⟨(R Z1100 u30 30),(R (R (R Z5584 u56 56) u93 93) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2247,Z6232,Z2247,Z2247⟩,⟨Z3324,(R Z6909 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z479 76),(R Z4966 u93 93),(R Z7844 u104 104),(R u76 Z479 76)⟩,⟨(R u91 Z1387 91),Z5741,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2567,(R Z6409 u28 28),Z2567,Z2567⟩,⟨Z3568,(R Z7118 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z687,(R (R Z5158 u84 84) u107 107),Z687,Z687⟩,⟨Z1735,(R (R Z5854 u56 56) u120 120),Z1735,Z1735⟩,⟨(R (R Z2717 u84 84) u120 120),Z6580,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3786,(R Z7273 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z7561 u47 47),(R u65 Z69 65)⟩,⟨Z882,(R (R Z5383 u90 90) u107 107),Z882,Z882⟩,⟨(R u7 Z1990 7),Z6094,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6832,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4610 u56 56) u107 107) u120 120),(R (R Z7751 u28 28) u47 47),(R u71 Z327 71)⟩,⟨Z1127,(R (R Z5635 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u76 Z2287 76),Z6292,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3384,Z6955,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z577 76),(R Z5022 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1470 u30 30),Z5768,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2620,Z6448,Z2620,Z2620⟩,⟨Z3632,Z7162,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1815 u107 107),Z5902,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2790 62),(R Z6624 u98 98),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3840,(R Z7322 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4408 u93 93) u117 117),(R (R Z7607 u98 98) u104 104),Z164⟩,⟨(R u91 Z958 91),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2055 u56 56),Z6142,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 Z3181 62),(R Z6864 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4666,(R Z7768 u28 28),(R u71 Z362 71)⟩,⟨(R Z1205 u56 56),Z5661,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6338 u47 47),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3445,(R Z6995 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z594 76),(R Z5067 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5797 u107 107),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2651,Z6500,Z2651,Z2651⟩,⟨Z3691,(R Z7197 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z774,Z5247,Z774,Z774⟩,⟨Z1831,Z5978,Z1831,Z1831⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6666,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3878,(R Z7436 u98 98),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4118 u127 127),(R Z7471 u47 47),(R u65 Z22 65)⟩,⟨Z808,Z5292,Z808,Z808⟩,⟨Z1888,Z6022,Z1888,Z1888⟩,⟨(R u121 Z2957 121),Z6713,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,Z4490,(R Z7690 u28 28),Z270⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R Z2187 u98 98),Z6200,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6891 u28 28),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z436,(R Z4910 u84 84),(R (R Z7824 u47 47) u104 104),Z436⟩,⟨(R u91 Z1370 91),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2509 57),(R Z6384 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z7056,Z3524,Z3524⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5132 u84 84),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u1 Z1674 1),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2682,(R (R Z6552 u28 28) u104 104),Z2682,Z2682⟩,⟨Z3756,(R (R Z7254 u28 28) u47 47),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4244 u56 56) u120 120),Z7518,(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R (R Z5348 u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,Z6058,Z1937,Z1937⟩,⟨Z3018,Z6789,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z308 7),Z4566,(R (R Z7733 u28 28) u98 98),(R u7 Z308 7)⟩,⟨Z1107,Z5591,Z1107,Z1107⟩,⟨Z2254,Z6248,Z2254,Z2254⟩,⟨Z3351,Z6916,Z3351,Z3351⟩⟩,⟨⟨Z493,(R (R (R Z4976 u56 56) u93 93) u120 120),(R Z7848 u104 104),Z493⟩,⟨(R u91 Z1391 91),(R (R Z5749 u117 117) u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2582,Z6416,Z2582,Z2582⟩,⟨Z3591,(R (R Z7129 u28 28) u98 98),Z3591,Z3591⟩⟩,⟨⟨Z700,(R (R Z5167 u84 84) u109 109),Z700,Z700⟩,⟨Z1773,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1773,Z1773⟩,⟨Z2723,(R Z6592 u47 47),Z2723,Z2723⟩,⟨Z3799,(R Z7278 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4310 u90 90) u127 127),(R Z7578 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5388 u90 90) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z6108,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3114,(R (R Z6843 u28 28) u104 104),Z3114,Z3114⟩⟩,⟨⟨Z334,(R (R Z4618 u107 107) u127 127),(R (R Z7756 u28 28) u47 47),Z334⟩,⟨(R u7 Z1137 7),(R (R Z5644 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6304,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3390,Z6971,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5039 u56 56) u120 120),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 Z1542 126),(R Z5773 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2632,Z6460,Z2632,Z2632⟩,⟨Z3641,(R Z7167 u47 47),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z742 71),(R Z5201 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,(R Z5942 u47 47),Z1819,Z1819⟩,⟨(R u126 Z2818 126),(R Z6634 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3860,(R Z7370 u98 98),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4416 u93 93),(R Z7633 u28 28),(R u76 Z185 76)⟩,⟨Z974,(R (R Z5517 u93 93) u117 117),Z974,Z974⟩,⟨(R u57 Z2089 57),Z6154,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),(R Z6871 u47 47),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4698 u56 56) u120 120),(R Z7794 u47 47),(R u71 Z368 71)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5670,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2454,Z6350,Z2454,Z2454⟩,⟨Z3469,(R Z6999 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z598 76),(R Z5071 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5803 u107 107) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2659,Z6508,Z2659,Z2659⟩,⟨Z3708,(R Z7205 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R Z781 u12 12),(R Z5257 u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1835,Z5986,Z1835,Z1835⟩,⟨(R u57 Z2941 57),(R (R Z6678 u47 47) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3882,(R (R Z7445 u28 28) u98 98),Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34331 ok34331)
