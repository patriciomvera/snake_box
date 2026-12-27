import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s35305 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13422911560) (lf 8781587019075087368230) (lf 90117)) (node (lf 90067113590792198824411146) (lf 16643981396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560262142083443753096) (lf 1026930672914825288) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234498250) (lf 1103490773510832196) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1138699) (lf 102260219002891) (lf 7305793463174249873470) (lf 1138699)) (node (lf 16040583343) (lf 9371954890327439704108) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 9371981937213971415130) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056518695862450) (lf 7674638242969750470664) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094675) (lf 1144040758518464614) (lf 10403094675) (lf 10403094675)) (node (lf 34638576148527) (lf 1053968763756265524) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853203) (lf 1103500665357533196) (lf 14832853203) (lf 14832853203)) (node (lf 17249067199) (lf 828759097855049740) (lf 17249067199) (lf 17249067199))) (node (node (lf 10537312397) (lf 12885426228) (lf 10537312397) (lf 10537312397)) (node (lf 125907840311429) (lf 8265006138411358617658) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041039229092) (lf 138001058676774) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244331) (lf 6272631660065350516762) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 16643981323) (lf 882806693846089776) (lf 1335431)) (node (lf 8633913991695749628042) (lf 139653278580836) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314800843) (lf 8486529204579442917448) (lf 129207314800843) (lf 129207314800843)) (node (lf 8523735143) (lf 1103496271471706186) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552868493) (lf 1026930675263766600) (lf 8560262135479863541828) (lf 112711552868493)) (node (lf 3691421747) (lf 900822184887795764) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322191048) (lf 1130480481410842632) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114783975) (lf 7674728314962298044424) (lf 17114783975) (lf 17114783975))) (node (node (lf 85771907383428) (lf 139648446742556) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575613) (lf 1008911876090232886) (lf 12953575613) (lf 12953575613)) (node (lf 17114603727) (lf 1130488178931875862) (lf 17114603727) (lf 17114603727)) (node (lf 3227907) (lf 7453376395475658784780) (lf 3227907) (lf 3227907))) (node (node (lf 1843393) (lf 14630469686) (lf 1843393) (lf 1843393)) (node (lf 1035941177416278150) (lf 1116994970223018042) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 128108608643239) (lf 138001058709546) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162443) (lf 8560172040397571784730) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 1053936877918584843) (lf 8781541988576371720240) (lf 4630618117)) (node (lf 103915728511141) (lf 981879282806997036) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082885) (lf 9150566957436944203852) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712428351662) (lf 6272523563778688778248) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1187979) (lf 123154362794068) (lf 1187979) (lf 1187979)) (node (lf 16644571321) (lf 1008916274136809524) (lf 16644571321) (lf 16644571321)) (node (lf 48933972254741) (lf 1103489669972656136) (lf 48933972254741) (lf 48933972254741)) (node (lf 9187586568371679461560) (lf 6272559594774731063308) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1777849) (lf 900805693018800156) (lf 1777849) (lf 1777849)) (node (lf 5033730115) (lf 1008918473160097846) (lf 5033730115) (lf 5033730115)) (node (lf 2105569) (lf 134702523695130) (lf 2105569) (lf 2105569)) (node (lf 3326221) (lf 1044936278552674324) (lf 3326221) (lf 3326221))) (node (node (lf 15235113123) (lf 136351925076026) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745221) (lf 8486421113790339317824) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755045) (lf 1103489672657010736) (lf 66527500755045) (lf 66527500755045)) (node (lf 3187075) (lf 7969786163542802956324) (lf 3187075) (lf 3187075)))) (node (node (node (lf 188423) (lf 136348770959412) (lf 972885284000301124) (lf 188423)) (node (lf 7449485359) (lf 8633977040986658373676) (lf 7449485359) (lf 7449485359)) (node (lf 8707854109071898132620) (lf 1026943867054456916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 679987) (lf 7969687068957837836296) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 1144034160575987723) (lf 5436219409) (lf 5436219409)) (node (lf 9224227824150620029082) (lf 128649974677556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287332425) (lf 1130485979237498892) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007229) (lf 828747003226963980) (lf 2007229) (lf 2007229))) (node (node (lf 981870491076804746) (lf 9150638988642703196188) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55530505150531) (lf 1144034160575987766) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772442819) (lf 1103489671851704356) (lf 15772442819) (lf 15772442819)) (node (lf 3293463) (lf 828759098526138390) (lf 3293463) (lf 3293463))) (node (node (lf 125355869642884) (lf 126457259802696) (lf 125355869642884) (lf 125355869642884)) (node (lf 128106595147913) (lf 8634103152771341254720) (lf 128106595147913) (lf 128106595147913)) (node (lf 136355080093896) (lf 134703731900490) (lf 136355080093896) (lf 136355080093896)) (node (lf 1116978478823964700) (lf 7969786164642314584102) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 286731) (lf 1138772) (lf 7453277332776530870314) (lf 286731)) (node (lf 102816082665643) (lf 126458467762266) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979607107) (lf 1144024264971288648) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224444022773874507946) (lf 1130522266879852612) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 614411) (lf 1053944574500093963) (lf 7674737351848366751806) (lf 614411)) (node (lf 4362477613) (lf 9150638997438796218412) (lf 4362477613) (lf 4362477613)) (node (lf 1712209) (lf 9371981940512506298464) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 882806691161735176) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 94568469331996) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117051) (lf 1144042956669141044) (lf 140200686117051) (lf 140200686117051)) (node (lf 14698569883) (lf 1103473178103300116) (lf 14698569883) (lf 14698569883)) (node (lf 17114718399) (lf 7969786150348663422988) (lf 17114718399) (lf 17114718399))) (node (node (lf 8117414155484147122316) (lf 14630469684) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026930679425286276) (lf 7527172404258653405242) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 1130512369261789222) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 6272640667264605274138) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 94567328546860) (lf 972878686393663536) (lf 1597579)) (node (lf 24741897609229) (lf 136355146301546) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478226456714) (lf 9150620998433449492552) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 110621361574202983892762670) (lf 1103512764146368586) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 112711552966797) (lf 1117002667811340360) (lf 8560226107782356140102) (lf 112711552966797)) (node (lf 3959873587) (lf 900825483422728244) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322158224) (lf 1130485978969063432) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121139304) (lf 7674737322161552801800) (lf 8121139304) (lf 8121139304))) (node (node (lf 10134659209) (lf 1026906483658752028) (lf 10134659209) (lf 10134659209)) (node (lf 141300197744817) (lf 1116998268757737526) (lf 141300197744817) (lf 141300197744817)) (node (lf 139653010899150) (lf 1103478675795738646) (lf 139653010899150) (lf 139653010899150)) (node (lf 3326211) (lf 8560199054298754662412) (lf 3326211) (lf 3326211))) (node (node (lf 2885984291) (lf 15704342582) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964805) (lf 9371927876426256826426) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608413863) (lf 1103490771766001706) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342667) (lf 8560226083593100328986) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9463472261) (lf 1144008872681259052) (lf 8781587024572645507120) (lf 9463472261)) (node (lf 103915460010125) (lf 7379562415175108132908) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 8634103159368411021388) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449747505) (lf 5534689829625983565832) (lf 7449747505) (lf 7449747505))) (node (node (lf 1433739) (lf 128649974677515) (lf 1433739) (lf 1433739)) (node (lf 32439015923739) (lf 1117002666804314164) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973368903) (lf 1103492968507588616) (lf 5973368903) (lf 5973368903)) (node (lf 2056411) (lf 7231790286609372577804) (lf 2056411) (lf 2056411))) (node (node (lf 50029725442067) (lf 8486403079600620503068) (lf 50029725442067) (lf 50029725442067)) (node (lf 13356277955) (lf 1144026463994478646) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 1130512368456482842) (lf 6913040483) (lf 6913040483)) (node (lf 3260687) (lf 7674737328758622568468) (lf 3260687) (lf 3260687))) (node (node (lf 55528894275619) (lf 119859653066816) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852041) (lf 1026926274868314176) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121032805) (lf 1130514568956166192) (lf 8121032805) (lf 8121032805)) (node (lf 10470088732) (lf 936849888569327652) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1237127) (lf 109960223064118) (lf 972886383511928902) (lf 1237127)) (node (lf 4228243495) (lf 9371864818334892130348) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 1035953265466703956) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 7674584199774221926408) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 1035951068658057312) (lf 14026940557) (lf 14026940557)) (node (lf 12953559227) (lf 1035947767908483124) (lf 12953559227) (lf 12953559227)) (node (lf 12691900407449987481672) (lf 1130494775330652172) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 9445858999802391134396) (lf 7969732107153134878732) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1286173) (lf 109962706092076) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 1144037459110920246) (lf 55531042054213) (lf 55531042054213)) (node (lf 55531981545509) (lf 1130514568150859812) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178789) (lf 855785094336987158) (lf 3178789) (lf 3178789))) (node (node (lf 10847144907794593103878) (lf 119860458373196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107668906181) (lf 9371999937318829768768) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030076604459) (lf 134704671424600) (lf 61030076604459) (lf 61030076604459)) (node (lf 1105972) (lf 909828290939273254) (lf 1105972) (lf 1105972))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033524320) (lf 1044936280029069354) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 125359358771296) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385788735498) (lf 8634058121173113978952) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676941) (lf 1103492972668338246) (lf 15906676941) (lf 15906676941))) (node (node (lf 1663115) (lf 918839882200645643) (lf 7674737355146901635140) (lf 1663115)) (node (lf 106114751766673) (lf 112155286749236) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223433) (lf 9371981942711529554020) (lf 6510223433) (lf 6510223433)) (node (lf 8523800679) (lf 1044936277747367944) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 105563585773596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139650863194298) (lf 1008908577555300406) (lf 139650863194298) (lf 139650863194298)) (node (lf 15101305051) (lf 1130507970007253012) (lf 15101305051) (lf 15101305051)) (node (lf 17249067201) (lf 891813890684928012) (lf 17249067201) (lf 17249067201))) (node (node (lf 1286289) (lf 15704342580) (lf 1286289) (lf 1286289)) (node (lf 6912811079) (lf 8412616119798322495546) (lf 6912811079) (lf 6912811079)) (node (lf 57731273252903) (lf 1130517866820010022) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227973) (lf 7305676349792728727578) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 918828891312324652) (lf 7674701315354766327856) (lf 7158066364012550996100)) (node (lf 24741830492172) (lf 900814488306352172) (lf 24741830492172) (lf 24741830492172)) (node (lf 44535388921925) (lf 981896874993287244) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485263) (lf 1130534362313244752) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7527046286980976582794) (lf 981896874993221643) (lf 8781623070961850581072) (lf 7527046286980976582794)) (node (lf 3557179428) (lf 1008911876090232884) (lf 3557179428) (lf 3557179428)) (node (lf 6107603027) (lf 1103473177297993736) (lf 6107603027) (lf 6107603027)) (node (lf 141303956299993) (lf 7969930263337716285448) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12416376969) (lf 1116978477548355612) (lf 12416376969) (lf 12416376969)) (node (lf 12953559217) (lf 1008916274136809526) (lf 12953559217) (lf 12953559217)) (node (lf 6510280784) (lf 1130512368188047382) (lf 6510280784) (lf 6510280784)) (node (lf 3227913) (lf 7674593213570546450452) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 109963645616186) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874311) (lf 9150639005135377612858) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394310) (lf 1130517867088445482) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342673) (lf 7969741127546529169444) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 109960491499572) (lf 891817192172601406) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 8633941012189639344172) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 9371999943915899535436) (lf 130306155323589) (lf 130306155323589)) (node (lf 7382630448) (lf 7969660047360073564168) (lf 7382630448) (lf 7382630448))) (node (node (lf 1695919) (lf 136347495596043) (lf 1695919) (lf 1695919)) (node (lf 32438948806682) (lf 1008918473160097844) (lf 32438948806682) (lf 32438948806682)) (node (lf 64877092290630) (lf 1103500665089097736) (lf 64877092290630) (lf 64877092290630)) (node (lf 2056413) (lf 7969660049559096819724) (lf 2056413) (lf 2056413))) (node (node (lf 85232590831888008332066826) (lf 1008892084881096732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 126450682986550) (lf 13624729795) (lf 13624729795)) (node (lf 6913024035) (lf 1130534358689366042) (lf 6913024035) (lf 6913024035)) (node (lf 3195157) (lf 8560226080294565445652) (lf 3195157) (lf 3195157))) (node (node (lf 10773348923200854310916) (lf 128655746220096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455614661) (lf 1144019866924777536) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835916005) (lf 1103509463866605616) (lf 136904835916005) (lf 136904835916005)) (node (lf 85771235524636) (lf 7674701308757696561188) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1188959098322862084) (lf 123154362794038) (lf 1044946176573243466) (lf 1188959098322862084)) (node (lf 11879702695) (lf 1053936877918912556) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 1144040757645852756) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 7305658325498614562824) (lf 2023635) (lf 2023635))) (node (node (lf 1450129) (lf 1117015861950873696) (lf 1450129) (lf 1450129)) (node (lf 12953559197) (lf 1035951066443415604) (lf 12953559197) (lf 12953559197)) (node (lf 16711885001) (lf 134702523580428) (lf 16711885001) (lf 16711885001)) (node (lf 69826908110910) (lf 828755799320117260) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1946320908) (lf 123156845821996) (lf 1946320908) (lf 1946320908)) (node (lf 97926681115941660810297348) (lf 1053968763756265526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57181383196708) (lf 1103509463061299236) (lf 57181383196708) (lf 57181383196708)) (node (lf 3162407) (lf 1071957876451164182) (lf 3162407) (lf 3162407))) (node (node (lf 127005338427555) (lf 128656551526476) (lf 127005338427555) (lf 127005338427555)) (node (lf 119311039013001) (lf 8265060189303468556360) (lf 119311039013001) (lf 119311039013001)) (node (lf 58830449360938) (lf 138004682702958) (lf 58830449360938) (lf 58830449360938)) (node (lf 442379) (lf 1071957877524906022) (lf 442379) (lf 442379))))) (node (node (node (node (lf 1335429) (lf 15435874315) (lf 7674728333653995716650) (lf 1335429)) (node (lf 6862972516324592599178) (lf 139653010145376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410282221763) (lf 8486511190180933402696) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 1103500669249847366) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 1026926274868150283) (lf 7969903274725300846660) (lf 81000833945388945089052676)) (node (lf 864788446912544912) (lf 128649974431796) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573321) (lf 9371999958209550696550) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986798647) (lf 7674701293364533772296) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046450943836164) (lf 125354795368476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581121) (lf 900825483422728246) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 1130517865612050452) (lf 15101304989) (lf 15101304989)) (node (lf 1157564758855778496) (lf 1044936278015803404) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 15100780689) (lf 12885426230) (lf 15100780689) (lf 15100780689)) (node (lf 127007486189767) (lf 8633995063081749282874) (lf 127007486189767) (lf 127007486189767)) (node (lf 65428391780391) (lf 1130534359494672422) (lf 65428391780391) (lf 65428391780391)) (node (lf 3211591) (lf 7305703371390492999706) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 1008900880973791243) (lf 7969876242132420296752) (lf 2483101701)) (node (lf 103915460059301) (lf 1026915279751774252) (lf 103915460059301) (lf 103915460059301)) (node (lf 43985633099844) (lf 1117004865827668044) (lf 43985633099844) (lf 43985633099844)) (node (lf 1144045712696983758) (lf 1103512766159634536) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 385055) (lf 1053954470104891403) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 1144019866924613684) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 1130500272620437512) (lf 14698569923) (lf 14698569923)) (node (lf 136904835801273) (lf 5534689831825006821388) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563844233) (lf 8486367050803601473564) (lf 14563844233) (lf 14563844233)) (node (lf 17248559281) (lf 1117002666804314166) (lf 17248559281) (lf 17248559281)) (node (lf 15101272273) (lf 1130534358420930582) (lf 15101272273) (lf 15101272273)) (node (lf 3178765) (lf 7453277320681902964756) (lf 3178765) (lf 3178765))) (node (node (lf 11476983971) (lf 123157785346106) (lf 11476983971) (lf 11476983971)) (node (lf 57729259986953) (lf 900825484228100160) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 1130534359763107882) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3285391) (lf 828759099465662500) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 123154362794036) (lf 1071961177267748926) (lf 13221666949)) (node (lf 1433647) (lf 8043681230626878980140) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1035947767908483156) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 7674521149379438624776) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 1026940568519524363) (lf 3288473613) (lf 3288473613)) (node (lf 105015911276699) (lf 1144026463994478644) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901717) (lf 1103512759717183496) (lf 8120901717) (lf 8120901717)) (node (lf 2105565) (lf 7305586270103599759372) (lf 2105565) (lf 2105565))) (node (node (lf 120407060603027) (lf 9150593952646429409308) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235375299) (lf 1008926169741606966) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 1130496975964553252) (lf 15369789603) (lf 15369789603)) (node (lf 3162391) (lf 7305649325995941199894) (lf 3162391) (lf 3162391))) (node (node (lf 125355869642914) (lf 13422461000) (lf 125355869642914) (lf 125355869642914)) (node (lf 119311039013063) (lf 8634058116775067467840) (lf 119311039013063) (lf 119311039013063)) (node (lf 1117020816129425608) (lf 138001461477438) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 85771235786780) (lf 7969930278730879074340) (lf 85771235786780) (lf 85771235786780)))) (node (node (node (lf 1188989885118226438) (lf 136348770959414) (lf 1071971072872398928) (lf 1188989885118226438)) (node (lf 12819226795) (lf 8634058105779951190060) (lf 12819226795) (lf 12819226795)) (node (lf 1712335) (lf 9150593986731289870426) (lf 1712335) (lf 1712335)) (node (lf 2056371) (lf 7231889363602151653384) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 1053967664244621323) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244535) (lf 1035953265466703924) (lf 35738356244535) (lf 35738356244535)) (node (lf 6107578442) (lf 1103492968776024076) (lf 6107578442) (lf 6107578442)) (node (lf 17249067255) (lf 7453250294686092181516) (lf 17249067255) (lf 17249067255))) (node (node (lf 14832345243) (lf 136350985551916) (lf 14832345243) (lf 14832345243)) (node (lf 125907840311491) (lf 1144050653250650166) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132933) (lf 1130496976098770982) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309863) (lf 8560181045397803286550) (lf 3309863) (lf 3309863))) (node (node (lf 126455515504774) (lf 15033172052) (lf 126455515504774) (lf 126455515504774)) (node (lf 7969930299079227113608) (lf 9150503904843137646664) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131407411962059) (lf 1130517868430622782) (lf 131407411962059) (lf 131407411962059)) (node (lf 12886007872) (lf 7969885243834116915238) (lf 12886007872) (lf 12886007872)))))) (node (node (node (node (node (lf 155653) (lf 13690830859) (lf 828759099868315690) (lf 155653)) (node (lf 90068884478223274941366282) (lf 17046683732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 1035937872303784008) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234498218) (lf 1130512371275055172) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 106507) (lf 981886979388424203) (lf 7674728344649111994430) (lf 106507)) (node (lf 8781505959783715651750) (lf 8634103141776224976940) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695943) (lf 9371999951612480929882) (lf 1695943) (lf 1695943)) (node (lf 2040053) (lf 7969786148149640167432) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 1117021359777448042) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705591) (lf 1117019159478976564) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853195) (lf 1103509461450686476) (lf 14832853195) (lf 14832853195)) (node (lf 17114783983) (lf 7010555458514021908492) (lf 17114783983) (lf 17114783983))) (node (node (lf 14832345237) (lf 13422362676) (lf 14832345237) (lf 14832345237)) (node (lf 1026932878649893058) (lf 8486367067296275890234) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9003056068993060733092) (lf 1130507971215212582) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309867) (lf 6493992588950267789338) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 16644137080) (lf 891813893100847152) (lf 1597575)) (node (lf 1417261) (lf 128658296356966) (lf 1417261) (lf 1417261)) (node (lf 129207314768067) (lf 8634103157169387765832) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449927727) (lf 1130517869235929162) (lf 7449927727) (lf 7449927727))) (node (node (lf 95118293049477) (lf 1026930675532202056) (lf 8781623064364780814404) (lf 95118293049477)) (node (lf 3959857203) (lf 1026922976333217844) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 1103463281693196296) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 139654621749478) (lf 7969876220142187741192) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 10256632915856606773254) (lf 7379472334386467536924) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691389105) (lf 1026926274868150326) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114554575) (lf 1103472078725873686) (lf 17114554575) (lf 17114554575)) (node (lf 3252619) (lf 7674737324360576057356) (lf 3252619) (lf 3252619))) (node (node (lf 123158188490896) (lf 15033172022) (lf 123158188490896) (lf 123158188490896)) (node (lf 1035941177349128326) (lf 1144016568389894202) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777095) (lf 1130507971483648042) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195211) (lf 7674737332057157451802) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 1053936880133685292) (lf 8781560002974881234992) (lf 2483200005)) (node (lf 97318390243469) (lf 1008900880973873196) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 9371927886321861476428) (lf 130306155323595) (lf 130306155323595)) (node (lf 9372022478413690945710) (lf 6493884492663606050824) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1187975) (lf 123154631229524) (lf 1187975) (lf 1187975)) (node (lf 1531963) (lf 1026930672914726964) (lf 1531963) (lf 1531963)) (node (lf 48384216547396) (lf 1130511267736879112) (lf 48384216547396) (lf 48384216547396)) (node (lf 9445854496202495295672) (lf 6493920523659648335884) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14564139145) (lf 8043681221830785957916) (lf 14564139145) (lf 14564139145)) (node (lf 5570601027) (lf 1035940071326974006) (lf 5570601027) (lf 5570601027)) (node (lf 15101272273) (lf 138001058578458) (lf 15101272273) (lf 15101272273)) (node (lf 3162383) (lf 1071957876316946452) (lf 3162383) (lf 3162383))) (node (node (lf 8338730055520019054755) (lf 139650460008506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 9150503900445091135552) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498697) (lf 1103490772168654896) (lf 57731273498697) (lf 57731273498697)) (node (lf 3219847) (lf 8560081973902582349860) (lf 3219847) (lf 3219847)))) (node (node (node (lf 319495) (lf 139646432870411) (lf 1044942878038360132) (lf 319495)) (node (lf 3154468903) (lf 918828887621337132) (lf 3154468903) (lf 3154468903)) (node (lf 8707854107422429315212) (lf 1035951066443415636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 64877763379250) (lf 6272631650169745866760) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 9731940489) (lf 1144034161448697946) (lf 9731940489) (lf 9731940489)) (node (lf 9224227824150619963546) (lf 136347495596084) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526963769429) (lf 1130488178260787212) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941725) (lf 7010456379322219577356) (lf 1941725) (lf 1941725))) (node (node (lf 981886983818403978) (lf 11543150636) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 46734412161093) (lf 1026943867054456886) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442787) (lf 1103490771363348516) (lf 15772442787) (lf 15772442787)) (node (lf 3162395) (lf 7305703369191469744150) (lf 3162395) (lf 3162395))) (node (node (lf 1368103) (lf 128656283091016) (lf 1368103) (lf 1368103)) (node (lf 119311039013061) (lf 8634112159970596012096) (lf 119311039013061) (lf 119311039013061)) (node (lf 136355080077512) (lf 138002266783818) (lf 136355080077512) (lf 136355080077512)) (node (lf 11543830572) (lf 855785095410728998) (lf 11543830572) (lf 11543830572))))) (node (node (node (node (lf 286739) (lf 14630469643) (lf 7969786166841337839658) (lf 286739)) (node (lf 129204361732267) (lf 128657491050586) (lf 129204361732267) (lf 129204361732267)) (node (lf 99739700883462732043010058) (lf 8265123239698251857992) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726117) (lf 1103509465208782916) (lf 15906726117) (lf 15906726117))) (node (node (lf 1155211) (lf 1053944576715079738) (lf 7969885257028256448574) (lf 1155211)) (node (lf 4362477585) (lf 9371999926323713490988) (lf 4362477585) (lf 4362477585)) (node (lf 53331750395977) (lf 9150639026026098540640) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 891813890416492552) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 10469408796) (lf 14161207443) (lf 14161207443)) (node (lf 140200686117039) (lf 900822184887795766) (lf 140200686117039) (lf 140200686117039)) (node (lf 14698504347) (lf 1130496974890811412) (lf 14698504347) (lf 14698504347)) (node (lf 9445881521099734106302) (lf 8781442889593360089100) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2080595991) (lf 15033172020) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878448541828) (lf 900822185693216826) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029942616163) (lf 1103492970520854566) (lf 61029942616163) (lf 61029942616163)) (node (lf 3309873) (lf 828753601236353050) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 94567328563244) (lf 1044936280431722544) (lf 1335443)) (node (lf 26941055082509) (lf 139653681234026) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058123378647646346) (lf 9371981927318366765128) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203773485287) (lf 1130534361910591562) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 6346382602072256233604) (lf 1117002668079775816) (lf 8781587036667273412678) (lf 6346382602072256233604)) (node (lf 12550824099) (lf 918839882200645684) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229187940496) (lf 1130488177992351752) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121139288) (lf 7969885227341442498568) (lf 8121139288) (lf 8121139288))) (node (node (lf 1237129) (lf 900805692213346332) (lf 1237129) (lf 1237129)) (node (lf 17248559295) (lf 918844280247222326) (lf 17248559295) (lf 17248559295)) (node (lf 17047486670) (lf 134702523662358) (lf 17047486670) (lf 17047486670)) (node (lf 3350935) (lf 8781559983183671934988) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 16643981366) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 9371954898024021098554) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526599) (lf 1130512369530224682) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178833) (lf 8781587012478017601562) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 105557411659787) (lf 8560262124484747264048) (lf 10000343173)) (node (lf 130303739076749) (lf 864785692092792876) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 9150611993433217990732) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047094321) (lf 828743704423596040) (lf 7047094321) (lf 7047094321))) (node (node (lf 1695883) (lf 128652189450324) (lf 1695883) (lf 1695883)) (node (lf 34088820293674) (lf 1144024264971190324) (lf 34088820293674) (lf 34088820293674)) (node (lf 7986683975) (lf 1130514566271811592) (lf 7986683975) (lf 7986683975)) (node (lf 2056379) (lf 7305577262904345001996) (lf 2056379) (lf 2056379))) (node (node (lf 50031738724379) (lf 8633977032190565351452) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 119852807913526) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1130514567479771162) (lf 7181475939) (lf 7181475939)) (node (lf 3293455) (lf 7969885233938512265236) (lf 3293455) (lf 3293455))) (node (node (lf 55528894341157) (lf 123158187999296) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874249) (lf 1035933474257272896) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258185) (lf 1103496269726875696) (lf 7047258185) (lf 7047258185)) (node (lf 10469212171) (lf 972878685588357156) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1368199) (lf 9328820278) (lf 1044943977549987910) (lf 1368199)) (node (lf 7449468967) (lf 981879282807242796) (lf 7449468967) (lf 7449468967)) (node (lf 5436465223) (lf 1053967664244621396) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 7969732104954111623176) (lf 2007219) (lf 2007219))) (node (node (lf 1187977) (lf 1035951068926492768) (lf 1187977) (lf 1187977)) (node (lf 12685107373) (lf 1053962166686400564) (lf 12685107373) (lf 12685107373)) (node (lf 136904298930377) (lf 1130496974353940492) (lf 136904298930377) (lf 136904298930377)) (node (lf 2089087) (lf 6272640659568023879692) (lf 2089087) (lf 2089087))) (node (node (lf 15944730714125) (lf 112161729380396) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 1035953265466703926) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 1103496268921569316) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 936849887629803542) (lf 3195173) (lf 3195173))) (node (node (lf 10847144912192639614982) (lf 123158993305676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502109321) (lf 9372062987713613070400) (lf 119310502109321) (lf 119310502109321)) (node (lf 60480320979018) (lf 138003206307928) (lf 60480320979018) (lf 60480320979018)) (node (lf 425995) (lf 936849888703545382) (lf 425995) (lf 425995))))) (node (node (node (node (lf 1106053) (lf 15301927012) (lf 1071957877793341482) (lf 1106053)) (node (lf 102816082649251) (lf 126458870415456) (lf 102816082649251) (lf 102816082649251)) (node (lf 113813212455107) (lf 9150566955237920948296) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676909) (lf 1130514570432561222) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 981890277923356683) (lf 7969885260326791331908) (lf 1155085)) (node (lf 864788446912544912) (lf 5637586996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436416017) (lf 9150639028225121796196) (lf 5436416017) (lf 5436416017)) (node (lf 1040503) (lf 1071957875511640072) (lf 1040503) (lf 1040503))) (node (node (lf 1220629) (lf 109961632350236) (lf 1220629) (lf 1220629)) (node (lf 1144019871287689390) (lf 1035930175722176566) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 14832853197) (lf 1103490770289606676) (lf 14832853197) (lf 14832853197)) (node (lf 17249018081) (lf 909828289194442764) (lf 17249018081) (lf 17249018081))) (node (node (lf 1581213) (lf 16643981364) (lf 1581213) (lf 1581213)) (node (lf 98531217785703672605851654) (lf 8486403096093294919738) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365639) (lf 1103500667102363686) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260741) (lf 7453250302382673575962) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1089541) (lf 94563637493771) (lf 8560145030894435418160) (lf 1089541)) (node (lf 26391299260428) (lf 94563637559340) (lf 26391299260428) (lf 26391299260428)) (node (lf 44535388921869) (lf 1008918473160163404) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485231) (lf 1103509466550960216) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7527046286980775231620) (lf 1008918473160097803) (lf 8781695128555888640080) (lf 7527046286980775231620)) (node (lf 3557179412) (lf 1026926274868150324) (lf 3557179412) (lf 3557179412)) (node (lf 745555) (lf 1130494775062216712) (lf 745555) (lf 745555)) (node (lf 136905775456441) (lf 8560226073697495678984) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1220745) (lf 7379535384781250838556) (lf 1220745) (lf 1220745)) (node (lf 12953526449) (lf 1026930672914726966) (lf 12953526449) (lf 12953526449)) (node (lf 794712) (lf 1130514567211335702) (lf 794712) (lf 794712)) (node (lf 3260681) (lf 7010528441314304147476) (lf 3260681) (lf 3260681))) (node (node (lf 11476967587) (lf 112162668904506) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453641) (lf 9371999934020294885434) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266394278) (lf 1103509463463952426) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277145) (lf 7010528450110397169700) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074117765) (lf 112159514787892) (lf 936853188446388286) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 9150449846254446313516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 9372062994310682837068) (lf 114912724033677) (lf 114912724033677)) (node (lf 60480119504944) (lf 828744803935240200) (lf 60480119504944) (lf 60480119504944))) (node (node (lf 927837190414745734) (lf 136348770959444) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 105016045559979) (lf 1035940071326974004) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777753) (lf 1130522262853320712) (lf 1777753) (lf 1777753)) (node (lf 2056381) (lf 8559955859918876213260) (lf 2056381) (lf 2056381))) (node (node (lf 85232590957989897477251082) (lf 1116978477548601372) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161600707) (lf 128649974677558) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 1103473179177041956) (lf 15504023779) (lf 15504023779)) (node (lf 3227925) (lf 8781587009179482718228) (lf 3227925) (lf 3227925))) (node (node (lf 125905692565667) (lf 136352327729216) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502125765) (lf 8265123235300205346880) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108608659657) (lf 1103512762401538096) (lf 128108608659657) (lf 128108608659657)) (node (lf 85771235541020) (lf 7674728330355460833316) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 9740205138888510980100) (lf 123151745204235) (lf 1071967774337515594) (lf 9740205138888510980100)) (node (lf 12819243183) (lf 1116987273641623596) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 1117021358502264916) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 7674593206973476683784) (lf 2023603) (lf 2023603))) (node (node (lf 1712273) (lf 1117015862219309152) (lf 1712273) (lf 1712273)) (node (lf 12684992669) (lf 1053965465221333044) (lf 12684992669) (lf 12684992669)) (node (lf 136354476007624) (lf 1130507969470382092) (lf 136354476007624) (lf 136354476007624)) (node (lf 8523792446) (lf 7010528436916257636364) (lf 8523792446) (lf 8523792446))) (node (node (lf 10537361557) (lf 125355869110316) (lf 10537361557) (lf 10537361557)) (node (lf 97926681115943860034904068) (lf 1144040757645852726) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108474425541) (lf 1103512761596231716) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211559) (lf 7969876227838769135638) (lf 3211559) (lf 3211559))) (node (node (lf 95668720124038) (lf 136353133035596) (lf 95668720124038) (lf 95668720124038)) (node (lf 128107132035209) (lf 8412634141893413404744) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407546245347) (lf 1130511271360757822) (lf 131407546245347) (lf 131407546245347)) (node (lf 1138742) (lf 7674728331454972461094) (lf 1138742) (lf 1138742))))) (node (node (node (node (lf 1597573) (lf 15436177510) (lf 7969876238833885413418) (lf 1597573)) (node (lf 8633859947400709554314) (lf 126459138850916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206375243971) (lf 8634085142770878251080) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449960551) (lf 1103509465343000646) (lf 7449960551) (lf 7449960551))) (node (node (lf 81000834017446539126980612) (lf 1053947873035026443) (lf 7969930296323065118788) (lf 81000834017446539126980612)) (node (lf 105564995960976) (lf 136347495350324) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085556937) (lf 9372063008604333998182) (lf 123709085556937) (lf 123709085556937)) (node (lf 974903) (lf 7969849198544423469064) (lf 974903) (lf 974903))) (node (node (lf 10182981059645083369476) (lf 126454307012636) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362584112) (lf 918839882200645686) (lf 4362584112) (lf 4362584112)) (node (lf 14832738461) (lf 1103509461987557396) (lf 14832738461) (lf 14832738461)) (node (lf 3162371) (lf 1071957875780075532) (lf 3162371) (lf 3162371))) (node (node (lf 15101075613) (lf 13422362678) (lf 15101075613) (lf 15101075613)) (node (lf 927851487757353094) (lf 9150503897146556252218) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61029808136231) (lf 1103478677137915946) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 7674638252865355120666) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 1008900883859898412) (lf 7674737344151785357360) (lf 4630585349)) (node (lf 95119232770189) (lf 1053936877918650412) (lf 95119232770189) (lf 95119232770189)) (node (lf 43985633099788) (lf 1144026463994544204) (lf 43985633099788) (lf 43985633099788)) (node (lf 1144045712696983726) (lf 1130534363923857512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 647199) (lf 1117004867103031372) (lf 647199) (lf 647199)) (node (lf 65424633159703) (lf 918844280247222324) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698569875) (lf 134702523547656) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812360920) (lf 5682263784414951669772) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14564139157) (lf 9150449837458353291292) (lf 14564139157) (lf 14564139157)) (node (lf 9445602264933595545776) (lf 1144024264971190326) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843417) (lf 1130494776270176282) (lf 1843417) (lf 1843417)) (node (lf 3195149) (lf 7674638249566820237332) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 125356808634426) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852101) (lf 8043681241621995257920) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870067985174806694) (lf 134702523875376) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309935) (lf 7010555471708161441828) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221798021) (lf 123154631229492) (lf 891820490707484740) (lf 13221798021)) (node (lf 3288719403) (lf 8265042159511796252716) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898132676) (lf 1053962166686400596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974899) (lf 7969669054559328321544) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 1053962166686400523) (lf 5435957261) (lf 5435957261)) (node (lf 105015911211163) (lf 119852807913524) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288969) (lf 1130534357481406472) (lf 6510288969) (lf 6510288969)) (node (lf 2105533) (lf 6051225687487578062860) (lf 2105533) (lf 2105533))) (node (node (lf 120409073885339) (lf 9150611967044938924060) (lf 120409073885339) (lf 120409073885339)) (node (lf 8338874188302428700867) (lf 1035947767908483126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 1103478676735262756) (lf 15772475619) (lf 15772475619)) (node (lf 3211543) (lf 7969732112650693017622) (lf 3211543) (lf 3211543))) (node (node (lf 1026915284114751620) (lf 119860189937736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035271) (lf 9371927879724791709760) (lf 128107132035271) (lf 128107132035271)) (node (lf 136355080093924) (lf 134703329247300) (lf 136355080093924) (lf 136355080093924)) (node (lf 1008892084880637963) (lf 828755801064947750) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 13490004101) (lf 139647305891894) (lf 1044953873154637912) (lf 13490004101)) (node (lf 16040452267) (lf 9371927868729675431980) (lf 16040452267) (lf 16040452267)) (node (lf 16040730831) (lf 9371954915616207143002) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 7305676339897124077576) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 1117018061242564708) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956091) (lf 1053967664244621364) (lf 69823350956091) (lf 69823350956091)) (node (lf 6107578394) (lf 1130514566540247052) (lf 6107578394) (lf 6107578394)) (node (lf 141304358953151) (lf 7674611223571009454092) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 86322065875085) (lf 139649520484396) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840344261) (lf 7527136375461634375738) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474179749) (lf 1103478676869480486) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326247) (lf 7969930271034297679894) (lf 3326247) (lf 3326247))) (node (node (lf 1035923583015338118) (lf 15301640276) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8560226109437932765320) (lf 9371864833728054919240) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407411962027) (lf 1103509464806129726) (lf 131407411962027) (lf 131407411962027)) (node (lf 12885426187) (lf 8560181054193896308774) (lf 12885426187) (lf 12885426187)))))) (node (node (node (node (node (lf 286725) (lf 13691347020) (lf 7010555475006696325162) (lf 286725)) (node (lf 90068884532267570048622602) (lf 123159932829786) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 50032947060803) (lf 1053952271081701448) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224444023324234301610) (lf 1103496271069052996) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 221195) (lf 981886982677020730) (lf 7969876249829001691198) (lf 221195)) (node (lf 1450033) (lf 8634112148975479734316) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 9372063002007264231514) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 8560081958509419560968) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 1144042956669141003) (lf 14161191059) (lf 14161191059)) (node (lf 69823216672799) (lf 1144040757645852724) (lf 69823216672799) (lf 69823216672799)) (node (lf 121510733373595) (lf 1103512759985618956) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204310388927) (lf 7305703363693911605260) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12684861581) (lf 13690830900) (lf 12684861581) (lf 12684861581)) (node (lf 918844288368394372) (lf 8633941019886220738618) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074083391570215076) (lf 1103489671985922086) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326251) (lf 7305649328194964455450) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1204363) (lf 17046757502) (lf 909828291610361904) (lf 1204363)) (node (lf 26941055131685) (lf 136354877866086) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 9150611991234194735176) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324327) (lf 1130522267282505802) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112710479093893) (lf 1035937874518523976) (lf 8781560015069509140550) (lf 112710479093893)) (node (lf 3557187619) (lf 1116994970222805044) (lf 3557187619) (lf 3557187619)) (node (lf 941365585509941392) (lf 1130484879457419272) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2039929) (lf 8560172030501967134728) (lf 2039929) (lf 2039929))) (node (node (lf 10134634630) (lf 9150359765465805717532) (lf 10134634630) (lf 10134634630)) (node (lf 12953575609) (lf 1035933474257109046) (lf 12953575609) (lf 12953575609)) (node (lf 15034171598) (lf 1130494776001740822) (lf 15034171598) (lf 15034171598)) (node (lf 3260675) (lf 7969885229540465754124) (lf 3260675) (lf 3260675))) (node (node (lf 1335331) (lf 15301640246) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 8486484160886587736122) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 1103489672254357546) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244363) (lf 7674755346455666966554) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 1116987274916986924) (lf 7969930285327948841008) (lf 4630683653)) (node (lf 103915728511117) (lf 1026915279751790636) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 9150593979034708475980) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944145) (lf 7305541231908302716936) (lf 7449944145) (lf 7449944145))) (node (node (lf 1433745) (lf 125353654517844) (lf 1433745) (lf 1433745)) (node (lf 34638576115739) (lf 1035937872303685684) (lf 34638576115739) (lf 34638576115739)) (node (lf 48384216547348) (lf 1103490769484300296) (lf 48384216547348) (lf 48384216547348)) (node (lf 2089211) (lf 828743704692031500) (lf 2089211) (lf 2089211))) (node (node (lf 972878684649324680) (lf 8265042150715703230492) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 5033746499) (lf 1053954470104891446) (lf 5033746499) (lf 5033746499)) (node (lf 17248821465) (lf 1130507970409906202) (lf 17248821465) (lf 17248821465)) (node (lf 3211535) (lf 7674701299961603538964) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 112163071557696) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 9371864829330008408128) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032807) (lf 1130512369932877872) (lf 8121032807) (lf 8121032807)) (node (lf 1105931) (lf 882806693040783396) (lf 1105931) (lf 1105931)))) (node (node (node (lf 581639) (lf 139647305891892) (lf 1071964475802632260) (lf 581639)) (node (lf 4228243499) (lf 8633995055385167888428) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898083468) (lf 1053965465221333076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023669) (lf 6493992579054663139336) (lf 2023669) (lf 2023669))) (node (node (lf 1187981) (lf 1026943867054456843) (lf 1187981) (lf 1187981)) (node (lf 9224218816401005428890) (lf 139646433132596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526426865737) (lf 1103472078054785036) (lf 66526426865737) (lf 66526426865737)) (node (lf 1941693) (lf 7453178237092054122508) (lf 1941693) (lf 1941693))) (node (node (lf 8043618171440365453450) (lf 11543167020) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55530505183301) (lf 1053965465221333046) (lf 55530505183301) (lf 55530505183301)) (node (lf 8634112179769926238370) (lf 1130512369127571492) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195163) (lf 7969786155846221561878) (lf 3195163) (lf 3195163))) (node (node (lf 56628540203047) (lf 136352864600136) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107132035269) (lf 9371981922920320254016) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 134704134553680) (lf 1925227) (lf 1925227)) (node (lf 11543085067) (lf 882806693175001126) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 548883) (lf 14630871130) (lf 855785095679164458) (lf 548883)) (node (lf 102815948431523) (lf 136354072559706) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291179273090748661770) (lf 8412697192288196706376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726093) (lf 1103512763743715396) (lf 15906726093) (lf 15906726093))) (node (node (lf 1269899) (lf 1116994971498381370) (lf 8560181067388035842110) (lf 1269899)) (node (lf 11215908654132681342992) (lf 105557411676212) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436448841) (lf 8634112179761805312100) (lf 5436448841) (lf 5436448841)) (node (lf 991351) (lf 936849886690279432) (lf 991351) (lf 991351))) (node (node (lf 12013756563) (lf 10469425180) (lf 12013756563) (lf 12013756563)) (node (lf 140200551866543) (lf 918836583665713206) (lf 140200551866543) (lf 140200551866543)) (node (lf 120410684874907) (lf 134702523645972) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249067257) (lf 855785093665898508) (lf 17249067257) (lf 17249067257))) (node (node (lf 4228112411) (lf 15301640244) (lf 4228112411) (lf 4228112411)) (node (lf 1026932878649892996) (lf 8043681238323460374586) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 61029942616135) (lf 1130514568285077542) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 6494019610548032061466) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 864785690750451723) (lf 1071957878195994672) (lf 1597587)) (node (lf 26391299309604) (lf 139654620758136) (lf 26391299309604) (lf 26391299309604)) (node (lf 8634058124478159274122) (lf 9150639012831959007304) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994831) (lf 1103509466014089296) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7526974222789667537028) (lf 1144024265575612488) (lf 8560262136579375169606) (lf 7526974222789667537028)) (node (lf 12550824083) (lf 105558753935412) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 1103472077786349576) (lf 1728595) (lf 1728595)) (node (lf 8121024600) (lf 8560181037701221892104) (lf 8121024600) (lf 8121024600))) (node (node (lf 1515671) (lf 1026906483658768412) (lf 1515671) (lf 1515671)) (node (lf 106115557171377) (lf 109956800512054) (lf 106115557171377) (lf 106115557171377)) (node (lf 17047437518) (lf 138001058545686) (lf 17047437518) (lf 17047437518)) (node (lf 3178761) (lf 7674584206371291693076) (lf 3178761) (lf 3178761))) (node (node (lf 3422904355) (lf 17046683702) (lf 3422904355) (lf 3422904355)) (node (lf 40136939708425) (lf 8634112156672061128762) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941383) (lf 1103492970789290026) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211601) (lf 6272640672762163413028) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074084997) (lf 105562444922932) (lf 8781623053369664536624) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 8043645201829859950636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871693) (lf 9150621000632472748108) (lf 130305886871693) (lf 130305886871693)) (node (lf 7382827088) (lf 7305577260705321746440) (lf 7382827088) (lf 7382827088))) (node (node (lf 1433735) (lf 136347495596039) (lf 1433735) (lf 1433735)) (node (lf 34088820293658) (lf 112155823800372) (lf 34088820293658) (lf 34088820293658)) (node (lf 5973270551) (lf 1103496267042521096) (lf 5973270551) (lf 5973270551)) (node (lf 2105595) (lf 7453151215494289850380) (lf 2105595) (lf 2105595))) (node (node (lf 50031738740763) (lf 8486421093999130017820) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 123151745450038) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 1130517866014703642) (lf 6778806339) (lf 6778806339)) (node (lf 3326223) (lf 7674755343157132083220) (lf 3326223) (lf 3326223))) (node (node (lf 55528894275589) (lf 125357211287616) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333745161) (lf 1053947873035190336) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121032777) (lf 1130517867491098672) (lf 8121032777) (lf 8121032777)) (node (lf 10470121500) (lf 1044936279626416164) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1630343) (lf 119855827861558) (lf 1071965575314260038) (lf 1630343)) (node (lf 7449600047) (lf 1008900880974118956) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 1117018059967332436) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 828753600028393480) (lf 2056439) (lf 2056439))) (node (node (lf 11879456905) (lf 1053965465221333003) (lf 11879456905) (lf 11879456905)) (node (lf 12685107357) (lf 1117012562409111604) (lf 12685107357) (lf 12685107357)) (node (lf 15101272265) (lf 1103478675124649996) (lf 15101272265) (lf 15101272265)) (node (lf 69826975227967) (lf 828753600296828940) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1946370060) (lf 11543412780) (lf 1946370060) (lf 1946370060)) (node (lf 97926090784102505085681668) (lf 1053967664244621366) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57181383442500) (lf 1130517866685792292) (lf 57181383442500) (lf 57181383442500)) (node (lf 3227941) (lf 972878684648833046) (lf 3227941) (lf 3227941))) (node (node (lf 10847144912193109417990) (lf 125358016593996) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128106595131529) (lf 918844280784126024) (lf 128106595131529) (lf 128106595131529)) (node (lf 60480320978986) (lf 134705745166440) (lf 60480320978986) (lf 60480320978986)) (node (lf 1138740) (lf 972878685722574886) (lf 1138740) (lf 1138740))))) (node (node (node (node (lf 1138821) (lf 15301959780) (lf 7674701312056231444522) (lf 1138821)) (node (lf 129205167055019) (lf 128657893703776) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416455883) (lf 9371927884122838220872) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 1103496271203270726) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 1008911878707740736) (lf 8560181070686570725444) (lf 42334217805837)) (node (lf 105564995961004) (lf 119852807667764) (lf 105564995961004) (lf 105564995961004)) (node (lf 101553310987325458780586000) (lf 9371999957110039068772) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800631) (lf 7231979435594699227144) (lf 8523800631) (lf 8523800631))) (node (node (lf 29139004465171) (lf 119857237147676) (lf 29139004465171) (lf 29139004465171)) (node (lf 139650863194286) (lf 1053944574500094006) (lf 139650863194286) (lf 139650863194286)) (node (lf 14832853149) (lf 1130514567077117972) (lf 14832853149) (lf 14832853149)) (node (lf 17249018049) (lf 936849886958714892) (lf 17249018049) (lf 17249018049))) (node (node (lf 1843357) (lf 17046683700) (lf 1843357) (lf 1843357)) (node (lf 113812943986883) (lf 9150485882748046737466) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029808365607) (lf 1103509463195516966) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342661) (lf 7674611231267590848538) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 94567328809004) (lf 8781505959779352690736) (lf 872488965)) (node (lf 97318390292645) (lf 981879282806980652) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 1035940071327039564) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452495) (lf 1103512765085892696) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 253969) (lf 1008918476045942860) (lf 253969) (lf 253969)) (node (lf 29140413874196) (lf 1053947873035026484) (lf 29140413874196) (lf 29140413874196)) (node (lf 680003) (lf 1130496974085505032) (lf 680003) (lf 680003)) (node (lf 141303956185305) (lf 8560262102494514708488) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1515669) (lf 9150422815860589019164) (lf 1515669) (lf 1515669)) (node (lf 141300197695665) (lf 1035937872303685686) (lf 141300197695665) (lf 141300197695665)) (node (lf 794704) (lf 1130517865746268182) (lf 794704) (lf 794704)) (node (lf 3293449) (lf 7674611227969055965204) (lf 3293449) (lf 3293449))) (node (node (lf 12013838499) (lf 12482936890) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745223) (lf 9372062984415078187066) (lf 57730333745223) (lf 57730333745223)) (node (lf 8781695141208057757862) (lf 1130531061228175402) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3318163) (lf 7305676355290286866468) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 5637570571) (lf 972881985465417790) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 7527172396562072010796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 1008926169741606996) (lf 130306155323533) (lf 130306155323533)) (node (lf 6979977264) (lf 7231799291609604079624) (lf 6979977264) (lf 6979977264))) (node (node (lf 1187857) (lf 139647305891924) (lf 1187857) (lf 1187857)) (node (lf 105016045559963) (lf 1053954470104891444) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288981) (lf 1103509461182251016) (lf 6510288981) (lf 6510288981)) (node (lf 2105589) (lf 8781316788803793485836) (lf 2105589) (lf 2105589))) (node (node (lf 85232590957989897410068490) (lf 8265123215508996046876) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 136347495596086) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 1130494776941264932) (lf 15772459235) (lf 15772459235)) (node (lf 3277077) (lf 6272586621870053474326) (lf 3277077) (lf 3277077))) (node (node (lf 125905692565637) (lf 139650862661696) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147973) (lf 8412697187890150195264) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 1130534360165761072) (lf 136904835915977) (lf 136904835915977)) (node (lf 900805696709787676) (lf 7674737337554715590692) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 9740205138888510980100) (lf 123154631229494) (lf 972891881070067792) (lf 9740205138888510980100)) (node (lf 16040468655) (lf 1144008871808499756) (lf 16040468655) (lf 16040468655)) (node (lf 14027448523) (lf 1144042956669141076) (lf 14027448523) (lf 14027448523)) (node (lf 2056419) (lf 7969741112153366380552) (lf 2056419) (lf 2056419))) (node (node (lf 14027202705) (lf 1144037459715145824) (lf 14027202705) (lf 14027202705)) (node (lf 864795044787617948) (lf 1117015860944044084) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1794139) (lf 1103490769752735756) (lf 1794139) (lf 1794139)) (node (lf 8523726910) (lf 7231889365801174908940) (lf 8523726910) (lf 8523726910))) (node (node (lf 10537361549) (lf 126455380754476) (lf 10537361549) (lf 10537361549)) (node (lf 112713432342723) (lf 1117021358502264886) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108474425509) (lf 1130534359360454692) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227943) (lf 7674737329858134196246) (lf 3227943) (lf 3227943))) (node (node (lf 1035923583015338118) (lf 139651667968076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906121) (lf 8486421118188385828936) (lf 128107668906121) (lf 128107668906121)) (node (lf 131407546245323) (lf 1130512370872401982) (lf 131407546245323) (lf 131407546245323)) (node (lf 12482723851) (lf 7969876236634862157862) (lf 12482723851) (lf 12482723851))))) (node (node (node (node (lf 1138823) (lf 15704612970) (lf 8560172049193664806954) (lf 1138823)) (node (lf 8633913991695816810634) (lf 128658162139236) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314784459) (lf 9150593976835685220424) (lf 129207314784459) (lf 129207314784459)) (node (lf 8523735147) (lf 1103512763877933126) (lf 8523735147) (lf 8523735147))) (node (node (lf 95118293082253) (lf 109960491597896) (lf 8560226106682844512324) (lf 95118293082253)) (node (lf 105564995944592) (lf 139646432886836) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912724066449) (lf 9372063010803357253738) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114800375) (lf 7305793433487435923464) (lf 17114800375) (lf 17114800375))) (node (node (lf 10537312403) (lf 128653330300956) (lf 10537312403) (lf 10537312403)) (node (lf 532542) (lf 105558753935414) (lf 532542) (lf 532542)) (node (lf 1008927827197264028) (lf 1130531059751780372) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3187075) (lf 7231979437793722482700) (lf 3187075) (lf 3187075))) (node (node (lf 1581201) (lf 13690830902) (lf 1581201) (lf 1581201)) (node (lf 8486430125394151096454) (lf 9371864826031473524794) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 4353927054535982596166) (lf 1130500274902138922) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 3293511) (lf 936849887898239002) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 1026915279751708683) (lf 7969885249331675054128) (lf 1409392645)) (node (lf 103915460059277) (lf 1116987273641361452) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336164282380) (lf 8412697194487219961932) (lf 42336164282380) (lf 42336164282380)) (node (lf 1076488969238724782) (lf 5460866824533992112136) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 647215) (lf 1144026463994478603) (lf 647215) (lf 647215)) (node (lf 531458844581576742) (lf 109956800512052) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 119860928987282) (lf 138001058430984) (lf 119860928987282) (lf 119860928987282)) (node (lf 9445854497302812360888) (lf 6051198665889813790732) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1515657) (lf 9371810766343270563868) (lf 1515657) (lf 1515657)) (node (lf 1597507) (lf 112155823800374) (lf 1597507) (lf 1597507)) (node (lf 17248821457) (lf 1130496975293464602) (lf 17248821457) (lf 17248821457)) (node (lf 3244301) (lf 936849887495585812) (lf 3244301) (lf 3244301))) (node (node (lf 15235080355) (lf 126456320278586) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874309) (lf 8412616123096857378880) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 138001058758704) (lf 1908841) (lf 1908841)) (node (lf 3342703) (lf 7305703376888051138596) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1105927) (lf 128652189450292) (lf 909834889216999492) (lf 1105927)) (node (lf 3288719399) (lf 8412616112101741101100) (lf 3288719399) (lf 3288719399)) (node (lf 8117504253868195217548) (lf 1117012562409111636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811091) (lf 7305604282303086018568) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 1053962168901124186) (lf 3288473609) (lf 3288473609)) (node (lf 102816351084699) (lf 123151745450036) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120967257) (lf 1103463281961631756) (lf 8120967257) (lf 8120967257)) (node (lf 2007277) (lf 6272586616372495335436) (lf 2007277) (lf 2007277))) (node (node (lf 120409073868947) (lf 8634112140179386712092) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 1053962166686400566) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 134702523777060) (lf 15504007363) (lf 15504007363)) (node (lf 3227927) (lf 828753600967917590) (lf 3227927) (lf 3227927))) (node (node (lf 125355399856260) (lf 123158724870216) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614601) (lf 9150593972437638709312) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108541542600) (lf 134703463465030) (lf 128108541542600) (lf 128108541542600)) (node (lf 1008892087766876188) (lf 828759099599880230) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 13490069641) (lf 864793387331960843) (lf 1071975470918910040) (lf 13490069641)) (node (lf 12819226791) (lf 8634085127377715462188) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 8634103167064992415834) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 7674611221371986198536) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 1144039658134208523) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956087) (lf 1117018059967332404) (lf 69823350956087) (lf 69823350956087)) (node (lf 6107512858) (lf 1103496267310956556) (lf 6107512858) (lf 6107512858)) (node (lf 17249067247) (lf 7969759128750899150860) (lf 17249067247) (lf 17249067247))) (node (node (lf 103914386186381) (lf 442420) (lf 103914386186381) (lf 103914386186381)) (node (lf 112713432342661) (lf 864793388674187322) (lf 112713432342661) (lf 112713432342661)) (node (lf 130307497435301) (lf 1130500274633703462) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162411) (lf 8560226081394077073430) (lf 3162411) (lf 3162411))) (node (node (lf 1400875) (lf 15435874388) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 981894675970031688) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131407411765419) (lf 1130531062570352702) (lf 131407411765419) (lf 131407411765419)) (node (lf 12886040640) (lf 7969930279830390702118) (lf 12886040640) (lf 12886040640)))))) (node (node (node (node (node (lf 548869) (lf 1106004) (lf 7305703380186586021930) (lf 548869)) (node (lf 90068884532267569981440010) (lf 125358956118106) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979623499) (lf 1117002666804412488) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224435015574619766954) (lf 1103500669115629636) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 352267) (lf 1026922976333217803) (lf 8560172060188781084734) (lf 352267)) (node (lf 4362477615) (lf 9371981911925203976236) (lf 4362477615) (lf 4362477615)) (node (lf 1958095) (lf 8634112177562782056544) (lf 1958095) (lf 1958095)) (node (lf 2023543) (lf 855785093397463048) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 1144050654123114616) (lf 10403111059) (lf 10403111059)) (node (lf 106115691405487) (lf 1117021358502264884) (lf 106115691405487) (lf 106115691405487)) (node (lf 14698569931) (lf 1130534357749841932) (lf 14698569931) (lf 14698569931)) (node (lf 17114783935) (lf 7453277316283856453644) (lf 17114783935) (lf 17114783935))) (node (node (lf 14832345229) (lf 688180) (lf 14832345229) (lf 14832345229)) (node (lf 8412634141899923931268) (lf 9150449853951027707962) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 1103490771497566246) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178801) (lf 8560027925209495666714) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 17046790270) (lf 936849889374634032) (lf 1335435)) (node (lf 26941055131661) (lf 139653412798566) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 8634112164368642523208) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438291535) (lf 1103509465611436106) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552835717) (lf 1035937874786959432) (lf 7969930297422576746566) (lf 112711552835717)) (node (lf 3557187603) (lf 1144016568389681204) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322190992) (lf 1103464381204840456) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 66528373178456) (lf 8781532959386884407304) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1237141) (lf 900805692213329948) (lf 1237141) (lf 1237141)) (node (lf 12953575601) (lf 1053947873035026486) (lf 12953575601) (lf 12953575601)) (node (lf 17047486682) (lf 1130496975025029142) (lf 17047486682) (lf 17047486682)) (node (lf 3318163) (lf 8560181039900245147660) (lf 3318163) (lf 3318163))) (node (node (lf 2617548835) (lf 15435874358) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 8634058113476532584506) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805324288199) (lf 1130511270018580522) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293515) (lf 7969930273233320935450) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630814725) (lf 1144008871808172043) (lf 8560226095687728234544) (lf 4630814725)) (node (lf 130304007577741) (lf 1116987273641377836) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849541) (lf 9371954907919625748556) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449944113) (lf 7969624018563054534664) (lf 7449944113) (lf 7449944113))) (node (node (lf 1695889) (lf 126453166162004) (lf 1695889) (lf 1695889)) (node (lf 34638576050203) (lf 1053952271081603124) (lf 34638576050203) (lf 34638576050203)) (node (lf 46734747664404) (lf 1130512367248523272) (lf 46734747664404) (lf 46734747664404)) (node (lf 2056427) (lf 7010429357724455305228) (lf 2056427) (lf 2056427))) (node (node (lf 1269787) (lf 8412616103305648078876) (lf 1269787) (lf 1269787)) (node (lf 6644359235) (lf 1117004865827602486) (lf 6644359235) (lf 6644359235)) (node (lf 1859683) (lf 1130511268944838682) (lf 1859683) (lf 1859683)) (node (lf 3244303) (lf 7674728321559367811092) (lf 3244303) (lf 3244303))) (node (node (lf 29140078338083) (lf 12885590080) (lf 29140078338083) (lf 29140078338083)) (node (lf 57730333810761) (lf 981890277923520576) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274569) (lf 1103492971191943216) (lf 7047274569) (lf 7047274569)) (node (lf 9060139019) (lf 891813892295540772) (lf 9060139019) (lf 9060139019)))) (node (node (node (lf 1122439) (lf 105557411676171) (lf 936857586492899398) (lf 1122439)) (node (lf 7449468971) (lf 9150503889449974857772) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 1117015860944044116) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 7305649318299359805448) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 1026943869671735392) (lf 11879456909) (lf 11879456909)) (node (lf 9224227823600260169882) (lf 1008926169741606964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526963769417) (lf 1130493675819008012) (lf 66526963769417) (lf 66526963769417)) (node (lf 1810621) (lf 7010501415318493364236) (lf 1810621) (lf 1810621))) (node (node (lf 981886983751221386) (lf 105564659515436) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 42336097181701) (lf 1117015860944044086) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876069) (lf 1103492970386636836) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 8781442895090918227990) (lf 3244315) (lf 3244315))) (node (node (lf 10846928735012479320070) (lf 13690896460) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455598217) (lf 9150639008433912496192) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076801099) (lf 138002669437008) (lf 61030076801099) (lf 61030076801099)) (node (lf 11543863340) (lf 891813892429758502) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 548899) (lf 15033491552) (lf 936849888971980842) (lf 548899)) (node (lf 129204227498147) (lf 139652607492186) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385855918090) (lf 8486484168583169130568) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906726061) (lf 1130534361507938372) (lf 15906726061) (lf 15906726061))) (node (node (lf 1400971) (lf 1144016568389681163) (lf 7969930293024530235454) (lf 1400971)) (node (lf 106114751783085) (lf 109955995058228) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223437) (lf 9150621013826612281444) (lf 6510223437) (lf 6510223437)) (node (lf 8121147447) (lf 972878683709308936) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 102265050841116) (lf 14161240211) (lf 14161240211)) (node (lf 105565935583406) (lf 981886979388424246) (lf 105565935583406) (lf 105565935583406)) (node (lf 9224362949183415074970) (lf 138001058529300) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17249067233) (lf 882806691430170636) (lf 17249067233) (lf 17249067233))) (node (node (lf 4228112407) (lf 15435874356) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 8265042167208377647162) (lf 1630279) (lf 1630279)) (node (lf 61029942616103) (lf 1103496269055787046) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195205) (lf 7010528444612839030810) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 918828887084204043) (lf 7305766433879904206896) (lf 1597603)) (node (lf 26391299309580) (lf 864785690750517292) (lf 26391299309580) (lf 26391299309580)) (node (lf 1679437) (lf 9371999941716876279880) (lf 1679437) (lf 1679437)) (node (lf 131407411994799) (lf 1103512764549021776) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7527046280383705464964) (lf 112159514853452) (lf 8560262142076933308496) (lf 7527046280383705464964)) (node (lf 102266595197074) (lf 981890277923356724) (lf 102266595197074) (lf 102266595197074)) (node (lf 696403) (lf 1130493675550572552) (lf 696403) (lf 696403)) (node (lf 141303956300009) (lf 7969903241739952013320) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1777815) (lf 1035913683047727132) (lf 1777815) (lf 1777815)) (node (lf 12953559225) (lf 981894675969933366) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 1130507970141470742) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 828753600833699860) (lf 3211529) (lf 3211529))) (node (node (lf 6644129827) (lf 105565599039546) (lf 6644129827) (lf 6644129827)) (node (lf 48933703852103) (lf 9371981919621785370682) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143297191) (lf 1130514568553513002) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244369) (lf 828753601907441700) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221568645) (lf 109960223064116) (lf 882809992917844030) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 8412580083304722071596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301381) (lf 9371981929517390020684) (lf 121510062301381) (lf 121510062301381)) (node (lf 7382827056) (lf 7674512142180183867400) (lf 7382827056) (lf 7382827056))) (node (node (lf 1695879) (lf 136348502523988) (lf 1695879) (lf 1695879)) (node (lf 34088820228122) (lf 981896874993221684) (lf 34088820228122) (lf 34088820228122)) (node (lf 7986536471) (lf 1130517864806744072) (lf 7986536471) (lf 7986536471)) (node (lf 2056429) (lf 7674512144379207122956) (lf 2056429) (lf 2056429))) (node (node (lf 85231410240267290920763402) (lf 9150503880653881835548) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 125351037141046) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 1103509462390210586) (lf 7181492323) (lf 7181492323)) (node (lf 3178773) (lf 7969930269934786052116) (lf 3178773) (lf 3178773))) (node (node (lf 10773132750418740527108) (lf 126456722931776) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 3837319128084159971396) (lf 1116998268757901376) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 13282196222757368004680) (lf 1103500667773452336) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 774704907143184412) (lf 7305766427282834440228) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1122313) (lf 119856096297014) (lf 936859785516154954) (lf 1122313)) (node (lf 11879702699) (lf 1035922479140995116) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 1053968763756265556) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 7231871349203642138632) (lf 2023651) (lf 2023651))) (node (node (lf 14026940553) (lf 1053965467436007520) (lf 14026940553) (lf 14026940553)) (node (lf 12953559213) (lf 1144034160575987764) (lf 12953559213) (lf 12953559213)) (node (lf 16711950553) (lf 1130500272888872972) (lf 16711950553) (lf 16711950553)) (node (lf 8523792494) (lf 7453232280287582666764) (lf 8523792494) (lf 8523792494))) (node (node (lf 15944663597068) (lf 119858310889516) (lf 15944663597068) (lf 15944663597068)) (node (lf 97926681079912863791333380) (lf 1117018059967332406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57181383442468) (lf 1103500666968145956) (lf 57181383442468) (lf 57181383442468)) (node (lf 3309861) (lf 1044936278686892054) (lf 3309861) (lf 3309861))) (node (node (lf 88859811120685952352403462) (lf 126457528238156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668971721) (lf 8043699260418551283784) (lf 128107668971721) (lf 128107668971721)) (node (lf 60480320782378) (lf 134706147819630) (lf 60480320782378) (lf 60480320782378)) (node (lf 1105974) (lf 1044936279760633894) (lf 1105974) (lf 1105974))))) (node (node (node (node (lf 1204357) (lf 15436144742) (lf 8781505956480817807402) (lf 1204357)) (node (lf 129205167022243) (lf 136354475212896) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206509478091) (lf 8412724213885960978504) (lf 129206509478091) (lf 129206509478091)) (node (lf 1067481769849749676) (lf 1130517868967493702) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 80999653353768227677749252) (lf 1008911876090232843) (lf 7674755369545411149892) (lf 80999653353768227677749252)) (node (lf 97318457409680) (lf 125351036895284) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858317001) (lf 9150639029324633423974) (lf 114912858317001) (lf 114912858317001)) (node (lf 974951) (lf 7305766411889671651336) (lf 974951) (lf 974951))) (node (node (lf 46732801187861) (lf 123155772080156) (lf 46732801187861) (lf 46732801187861)) (node (lf 139650796044462) (lf 1116994970222805046) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101305037) (lf 1103496267847827476) (lf 15101305037) (lf 15101305037)) (node (lf 17248821441) (lf 972878683977744396) (lf 17248821441) (lf 17248821441))) (node (node (lf 12953297041) (lf 12482723894) (lf 12953297041) (lf 12953297041)) (node (lf 127007083520195) (lf 8486421110491804434490) (lf 127007083520195) (lf 127007083520195)) (node (lf 65428391780423) (lf 1103512761730449446) (lf 65428391780423) (lf 65428391780423)) (node (lf 3162439) (lf 8781415875692177211418) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 981879282806915083) (lf 7674728336952530599984) (lf 1409359877)) (node (lf 97318390292621) (lf 1008900880973856812) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1053954470104957004) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 1130534362850115672) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 647185) (lf 1026932871938015243) (lf 647185) (lf 647185)) (node (lf 3557064724) (lf 1116998268757737524) (lf 3557064724) (lf 3557064724)) (node (lf 679955) (lf 1103478674856214536) (lf 679955) (lf 679955)) (node (lf 141303956185273) (lf 8781623031379431981064) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1777813) (lf 7379562406379015110684) (lf 1777813) (lf 1777813)) (node (lf 17248559289) (lf 1053952271081603126) (lf 17248559289) (lf 17248559289)) (node (lf 15101305041) (lf 1103509462121775126) (lf 15101305041) (lf 15101305041)) (node (lf 3326217) (lf 7969759133148945661972) (lf 3326217) (lf 3326217))) (node (node (lf 15235063971) (lf 119859250413626) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 7527172407557188288576) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076843046387410583718) (lf 1103512761998884906) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309929) (lf 7969759141945038684196) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074183301) (lf 119852807651339) (lf 1044939579503476798) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 900814489111822380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 1026940568519524436) (lf 121509793800333) (lf 121509793800333)) (node (lf 974947) (lf 7305586267904576503816) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 1008926169741606923) (lf 1140957193) (lf 1140957193)) (node (lf 105015911276715) (lf 1117004865827602484) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 1130531058946473992) (lf 5973385289) (lf 5973385289)) (node (lf 2105581) (lf 6272568601973985820684) (lf 2105581) (lf 2105581))) (node (node (lf 102814874558611) (lf 8486511165991677591580) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161633475) (lf 139646433132598) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 1103475378200330276) (lf 15369789635) (lf 15369789635)) (node (lf 3326229) (lf 6272631657866327261206) (lf 3326229) (lf 3326229))) (node (node (lf 94569074278532) (lf 112163608428616) (lf 94569074278532) (lf 94569074278532)) (node (lf 110514274869385) (lf 8486484164185122619456) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899593) (lf 134702926594110) (lf 136904835899593) (lf 136904835899593)) (node (lf 918820095219302428) (lf 7969885242734605287460) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1188989884648439812) (lf 126453166161974) (lf 1044949475108126800) (lf 1188989884648439812)) (node (lf 11745452199) (lf 8265123224305089069100) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 8634085152666482901082) (lf 14027448519) (lf 14027448519)) (node (lf 2056403) (lf 6494019600652427411464) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 1144037459110920203) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 1144037459110920244) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 1130512367516958732) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304358953199) (lf 7305676342096147333132) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12684861595) (lf 128654404042796) (lf 12684861595) (lf 12684861595)) (node (lf 125907571876035) (lf 1144042956669141046) (lf 125907571876035) (lf 125907571876035)) (node (lf 125909316706469) (lf 1103475378334548006) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260711) (lf 7969885235038023893014) (lf 3260711) (lf 3260711))) (node (node (lf 126455045701766) (lf 14630469716) (lf 126455045701766) (lf 126455045701766)) (node (lf 8560262142083443769540) (lf 8633995070778330677320) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131407546245291) (lf 1130514569895690302) (lf 131407546245291) (lf 131407546245291)) (node (lf 12483387450) (lf 7674737338654227218470) (lf 12483387450) (lf 12483387450))))) (node (node (node (node (lf 1204359) (lf 16644104312) (lf 855785096081817648) (lf 1204359)) (node (lf 8633913990596238000266) (lf 136354743648356) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410416439491) (lf 9371954905720602493000) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449960527) (lf 1130534361642156102) (lf 7449960527) (lf 7449960527))) (node (node (lf 112710479126669) (lf 1008916277022687304) (lf 8781587035567761784900) (lf 112710479126669)) (node (lf 1466419) (lf 864793387331960884) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 1103458883646619656) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130791) (lf 7453367386077380771848) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 136349911810076) (lf 10537312389) (lf 10537312389)) (node (lf 532528) (lf 981890277923356726) (lf 532528) (lf 532528)) (node (lf 17114603739) (lf 1130534358286712852) (lf 17114603739) (lf 17114603739)) (node (lf 3195139) (lf 7674728317161321299980) (lf 3195139) (lf 3195139))) (node (node (lf 1843345) (lf 688182) (lf 1843345) (lf 1843345)) (node (lf 1035937878814244998) (lf 1008908577555513402) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608643271) (lf 134702523826218) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342663) (lf 7674701303260138422298) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 1035922481624170540) (lf 8560181059691454447664) (lf 2483134469)) (node (lf 130303739125901) (lf 1144008871808237612) (lf 130303739125901) (lf 130303739125901)) (node (lf 43985633050636) (lf 8634058123372137234508) (lf 43985633050636) (lf 43985633050636)) (node (lf 1144045712696787118) (lf 6051162634893771505672) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 81605370723245044590002182) (lf 119856096297044) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16711688377) (lf 981894675969933364) (lf 16711688377) (lf 16711688377)) (node (lf 46734814781461) (lf 1130507969201946632) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302812229816) (lf 6124985642184786214924) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1777801) (lf 7527172387765978988572) (lf 1777801) (lf 1777801)) (node (lf 4765294659) (lf 981896874993221686) (lf 4765294659) (lf 4765294659)) (node (lf 1843409) (lf 1130500273828397082) (lf 1843409) (lf 1843409)) (node (lf 3293453) (lf 972878684514615316) (lf 3293453) (lf 3293453))) (node (node (lf 12013887651) (lf 128655343566906) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 918839882737614912) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274597) (lf 1130507971886301232) (lf 7047274597) (lf 7047274597)) (node (lf 3252619) (lf 7674638258362913259556) (lf 3252619) (lf 3252619)))) (node (node (node (lf 73735) (lf 136348502523956) (lf 936856486981271620) (lf 73735)) (node (lf 4228259887) (lf 8486403088396713525292) (lf 4228259887) (lf 4228259887)) (node (lf 8707800064226900869260) (lf 1144034160575987796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811059) (lf 7674539163777948139528) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 1117012563684425818) (lf 5435957257) (lf 5435957257)) (node (lf 9224227824150620029098) (lf 126450682986548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901705) (lf 1130484879725854732) (lf 8120901705) (lf 8120901705)) (node (lf 2007261) (lf 6493947545257412608012) (lf 2007261) (lf 2007261))) (node (node (lf 837755303000948874) (lf 9371981903129110954012) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 42336097181763) (lf 1117012562409111606) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504007331) (lf 1130507971080994852) (lf 15504007331) (lf 15504007331)) (node (lf 3277079) (lf 7969741119849947774998) (lf 3277079) (lf 3277079))) (node (node (lf 1026915284114751620) (lf 125357748158536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906183) (lf 9371954901322555981888) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117020816129425608) (lf 138001998348358) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 1035913685531148316) (lf 7305703377987562766374) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 900799099506311300) (lf 918836583665713163) (lf 1071984267011932264) (lf 900799099506311300)) (node (lf 16040452263) (lf 9150593961442522431532) (lf 16040452263) (lf 16040452263)) (node (lf 1695947) (lf 8634112174264247173210) (lf 1695947) (lf 1695947)) (node (lf 1728691) (lf 7231916385199915925512) (lf 1728691) (lf 1728691))) (node (node (lf 5570224147) (lf 1117019160754192486) (lf 5570224147) (lf 5570224147)) (node (lf 69823350956063) (lf 1144039658134208564) (lf 69823350956063) (lf 69823350956063)) (node (lf 50033282596890) (lf 1130517865075179532) (lf 50033282596890) (lf 50033282596890)) (node (lf 141304358887615) (lf 8781415867995595816972) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 121506572230797) (lf 12482723892) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907571875973) (lf 8043645209526441345082) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041039229124) (lf 134702523793446) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195179) (lf 8560262110191096102934) (lf 3195179) (lf 3195179))) (node (node (lf 58827831877675) (lf 15704342612) (lf 58827831877675) (lf 58827831877675)) (node (lf 8560262142083443769480) (lf 1008916274136907848) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 129207851638955) (lf 1130534361105285182) (lf 129207851638955) (lf 129207851638955)) (node (lf 13422878792) (lf 8560226090190170095654) (lf 13422878792) (lf 13422878792)))))))
set_option maxRecDepth 524288 in
private def p35305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x490e138829aa3eb022c073824323e949068c68d3ea47f06e413b8220a47b14bc293523b84e207ca91cc27122b91d2e3a580bea46f1b1c36589bf0d8a28ac91b8303135148de36386c5246228aa877c2a305652c9e18c86c70d962c9c91b90ee964f1b143638b2705f20c0c5f44b278d8a1b1c5bb82fb164d48de17e8b14a46b475c919c5890c7148c634986f2a45f37dc2388dfea45b023436386cb043e00ac8a94165811a1b243658035006e33cc688810102f60592915c2a906060b328b3c0e522cd48a623d863e8ea31d443e1872ea44f34f42f48d4aa44b121c31f522388f6034a910c4870a5146de07191b6a43f0a04908c6c50d8e18fa901d20323130a048c451bd8d960c5a3a4c2a30561189e8de80630e921ddc05f862703dd480e90181e10d8e484290ec203017e463c3bf477d8f821df2901c6c512f535666ac920319d546b60688316a3471b243638daf225636aa391c06304c202fc3a387230eea1b1c36291d7234616248d591aca437166c511861d144d486604782790d961b1c10e82232345485e3df8774a42b048c693521381ba036465052118c3a25da6acc22b044e3562398c7bf0e61483e36486c7199644ac663520d80c64802905c5e91b19482607080bea40f037406c91b322f63282902c6c90d8e0244895842919ee111470b5203844a339a900c03700e147fe6c6859b1c2547f63e1873aa3f71b243638d3b1a96166c8958d48a3f347ac70b51f781d247d602980aaa3e7021c03181ab23ae080c8f8c77323df1f0c3bf51ed80c6475a8f5c48323a947a63a187c10e7146de045804901551e5e36586c70d8a2ebc30e8bac8e3b00d4393807503d21cb4007871d0f2e0e4a8bdc47522f51d3623884731c251cae3cf80bf0e561d32393c7710ef21c74393872d0f3a46da8f3c747017d479605f87430e8e1c74391872d0f3646de8db8074a3c702fc1c9874723c31efc3cd51df847608728eec7790f6a1e728edc06300ca36228ecc2610c921b243628d911c2e475c23987790e4e1e741c983452326388a8ebc1ab03d145ee04586c90d8e45ea8eac6c90d8a14b28e9c02b0441474613c8220a2db02348b651cf80e2000c09151cd809a43ea6f3c6491bcd472e04891c988ea034a8e3d1c1017d46fe8df80bea38b1efc3ae51c38d8e1b144e8861d13a947063ae87bf0e8d46fe3a491bd8ebe048a8ddc649199d1e2e393878aa37319246a651b7800e0e4a8dac085010e34f28d9c0e101ba333a8b3c08b0302459a3acc7c10eb145a603880bf22d21cb28d8c27d235f01ac0f951ad8c4228aa8d5c6cb0d8a07fc4e18625137946a613e9188a34f1b2c36283230621469613c8316a347097403186cb0d8a45ac18c8310a34309f418b5183a3061dc28cfc18b024546760ba918aa337174c0ee51998f821dc28cac6d30d9e1b2c363825304ae023c13c9194a32f095c8cac1b30441464e23f852ca3231f043cb518f8f861d128c6c6cb0d8a09cc1938312a3171b2c3648163811a058a8c4c6cb230f1b1418b5185824601c43ac91838f821cb28c0c7c30ea145fe217840aa2fb1b2c3639173811e45ca8bdc445085145e60489112a2ef1c9c3bc51758ef202fc393874aa2db1b2c364916ca2e709e410e41e1a2e637c20ecc1d9003207828b9c6cb0d8a45c61928310a2df06ac0f3516d820e059a8b5c28d017e1e1c8b4c7c10e85459e02880aaa2cb387c8958e2aa2c71b2c36280cd062d45860628316a2bf01ac13e915d836207ca8adc06b04fa06c40fa515980da0d241cf5157803600bc0eb50e1809e43828aac6910de1454e36586c922a302340b341bd890614b20ddc1bb037a1a028a7c09f08c9453634486f2a2970a1418d51498d2e0e44268514781a214aa8a2d1190061450e34a86f2a2831b1434e870aa27f1b2c17082e30556086a89ec1c104f6086a89dc279043144e613b821a89571834289841d08b5128625080c7095544de38686bca26b135c899c4af098544c60da81b3224d44be1709127011e06cc13c821aa25b120c292453d86a214f2895c09108fa0d442165129a2523ac41d88eaa8d871c4c3615129a2423acc1da8ea885cb1b2c17582e4a24f1b2c17251258d8a1c44891c2ef0dd144861e383af1d59447e036839a8ebf1ee43af511d80da11f41ce85a78b3e169c340511b8196033c0185119836a06dc340511780da11f41cd511581221b1c889c47f0859444634e8526a21f01b435d869f0745443624380d2a217041425e51098a2e1182883c4790a49441638a86c2a2071a7c3605101805a048287fc51708c943f606181a2a1f7019c1f9807ea1f313ac36150f78d061b0a87ac6830d3a1afa879c53f21e311e425450ef8d8a1b1c3658bb2a1db019c076807ea1d7019c874c3ed00fd439e07883330535439613a86408a7b024423e84248a6f14f429b86e8a1b302441a590d8a1c711dc03683d106920e72870c06701de0f9c03f50df8a7e437623c8528a1b7019c23b83dd0739436622084750849435e23b83dd0735435628d82f30dd1434e28d86e8a1a3101c27c50cf8bee433613d821ca19706e410c50c9880e17ba863c40709fd43162d781fa8933126424f80d2a187043c0b050c184fe07ca85fc68f0d5542f61448654a1770aa417c82ca83f706e413b81faa17312cc27c50b7851208b285ac48d092231121e7c391079d) (ReplayFast.packedGroup 6 0x1dfc6b492d3035a3592969cd690d921b148c2852ca53b1b14363929ca573017c95c51858906121c70f4d698d921b146b4852c9c4b0edc1d98e250a72388a6b4c59504ca02140c6805f017e1d143e1877f1ad206b4970806b0e8e1efc3cd82c701a211e471183b3230a080411192d3035f031c0688296835b0b1c13280850d8a1b1c36584f70bd2081c5d981af035a1bb433152e19ad218641c7859504ca02140c6805f017e1d143e1877f058e19d433685bb25c24bae8ff8796a5c31864336838f0cea16ec1638265010a1b1c36584f70bd2081c5d681af035a165e2cb86629ad31b1436392e11ad238ac243929d84fe18fa6b4c6c90d8a35a494e52e18b2a0994042818d00be02fc3a387bf0eea1d143e1877f058e4b846c681ab040e475c96cc54f0bd54a76035859504ca02140c6805f017e1d1c3df879b0e8a1f0c3bf87430f821eac16386c90d8a1b1c36592d9259a48fc2c4842f080e10cc94e888b040a14b411180c7090e02bc68352e18b2a0994042818d00be02fc3a287c30efe1d0c3e087ab058e4b6436486c5247e101c103852d0356121c6cc52d98d921b14296929f88f2121c718523f8d921b141d9923d092916562ca86c923bf1b148c94595a5c648fc8ef826d031a021402f86c90d8a02fc3a387bf0f36165492e8daf25d6339e92e91d508f2339c93ed2d91b61339e138925d00d611e46d8929f259916568ef86c90d8a4ba467385951acb06f47094595831a02143b484f70b291da636486c5037a36222cac26d00be02fc36486c51ad2023c36486c50d8e1b2c10e8221044606940d981bd0e8e1efc3ba87430f821da4136805f1aca00e40e781e903ce0a842ca4ce784da0634202c08500be02fc36486c5080a339c6b4c0d10a59339e04787430f821cb402f86c70d9608840d9927d1aa91016047805f0d921b1436386cb0b3614b40688221034a45d20a4c08f010a017c05f86c70d9609bc92d85e7043a088411181a5029247ac70987450f861c7c3a187c10e72021402f8d6519ee00e42024149810a017c05f87450f861c7c3a187c10e72339c01c8d691b1a33a41a281489ad3017c9704ce78e8a1f0c38f87430f821ce4042805f1ad2339c1a280350293052404b52e984da02140c6805f017e1d1c3df879b0d921b146d78d7925d24bae0de8daaa5d31b24362859b259a437c6d851dfa5c6477c91fd1eb0e99477e6dc808f247e0bdc947818d010a017c36486c5017e1d0c3e0872d1c6e06f470f4e378d921b148ef83b7076638dc71884790a7214a28efc08f00be1b2436286c70d9601d401a80390a5a341c6ba80d123bd4b9e3a187c10e5a4a0493d52e585721de2957cdaf256a4aba971c6c90d8a121c29652e18b3645d296fd29f259d4b762dd92678b362eb22f3c26f24cd16662f386628b2b16642ca8662880b4b5c04b84050293052400852a3844e4a8a96dd18d1bf14a8e95192d69bbf37d418983231bbd4b1604886c90d8e11d407a92c5085937fe0f08dfea5b319246ce41f980d607e296bc035013547962cd91e4a58f037496352d5818e0a6a969c6491b914b463988780a597017c36286c725954b36234805f068a4b32967c05f259b0ecc1c94cef81ba035c67752ada55a02fa965d23322e94b2618b8df6a58f46346e452bd8d8e1b2c047822100421b4c36786c70d96023c10e822101a606cc95e518580be069400781ab072646146c6521188f64842962c02301a54b0e1408316a583120431f52bf850218fa95ec0e904ad4aee365808f0d8e09ec110802f0d92120421652b98b1245d2957c05f0d8e1b2c6d78e23011e48fc13d80df255d4ade12c863ea56b11ec959c6c50d8e4ac613d863ea55f08841d98d8d036609a46b480bf00724ab63a3873100e94aae2a184a8a553341c8bd8e30a54f1efc39052a5a39e4a928b2c6c90d8e4592952cda304ce37fa951c42f08514a861d98072a53f16240fc529d803207d294dd237244e3542208c5e908214a661628662a39f09948e752978e621eba93bc6c50d8e49da204c265058e003400781550812081a94ac3b923cb017c8f2474d8e9a387c2378e2aa5271d0c05f5291a4f2097c6d151b5a36a34f40d59174a51f4a3c135826d1b054a3e6cc82691bfd4a36362863ea2eb45d40f4528b8bd2368a944c6c50d9626b4943c2fb132d4a160d582c7044608025b0c6c90d8a1b2c5b082f905fa2ea25bfc6c90d8a1b2c58f8bdb06062dfa941c34907094a0602f927ca4ff1cc43c4407980be01e293ec03900e149ee6dc925b1ae949e6132825b1b7d49de2d78642a4eb017c01d83c500e5473e1368db8a30b16240fa477980be473c3da877903ce002c0029184a39f017c39a8761239d2d8636486c50d962d8417d8b0ea4e7088c1495271964e2e128c7c011017e463c38f47838f6a1e0a936d26d1aa1496e0d9925aa4df0344254526d858e36e23c8c7bf0f2149ae0d982528f3f1e343cf526986460a6a933c08b0d8e1b2c11b821ca4cb09d431f51e9a3d202fa931c053047649860d981d6a4bf36741638dbea4bb023c91f525b8d8e1b2c0478235043d496602f80d7012e01cc92bc7310e79495607e8122a4a70b1c1005251896613ea91cc06b2471493e1398312a49b021c100524b84e6093a924c26f044148fe36386cb247d491e078829aa48b01b423b834907351cfe3c187b50e7d)) (q (ReplayFast.packedGroup 6 0x19246dc44058812121c202818d1bfe19245d68dbe880b034436286cb062e10242438b99080a07f4042805f017e0e3c33686750b760ecc6c48d831b3211fc163859325d53626042805f017e1d143e187650e861f043968149028e4b4c03a859b000637fc936815497334a3c5cc81e0880b102424484871b12021402f80bf0e861f0439684051c6d362693e8db8975b1b1406891bc936f0b1c4db44099b1210245d692df175a119c138838f08de339c96285950e99339e36486c51c4649942944bad88ce1b24362846b08da11a48b285291aca499470944098812339c0c68bac99cf339c20492df9c124752964cdf908ee37d2707c47b090a385a673cd8904e21b14365831723aa362492e808500be121c95280bf0e8a1f0c3d18409090e36240a4808519ce11e423f929f0f36388a204d1d51b1209c436286cb062e10223cdc345082110263cd8409031a383a204c79b0812383e2418df48813362492e8487254a021402f80bf0f36052436486c50d8e1b2c2048e0f058e4ade5d3861d1751383e2418daa8f3736243cd818d03164adc697479b9b12497424392a50292021402f80bf0e8a1f0c3d1879b1bfe11fc6fb83451c1d1e6e6c4925d090e4a94042805f017e1d1c3df879b0e8a1f0c3b2827100d6052467382c702aa003496f4ce788fe1d1c3df879b24ba4b9c6738daea56f01ac91d802b024945be131916e9b1346346c4528b8d921b1486f52858d921b1c047928b11b947e636486750cda1b14363838f23f148fe36486c521be385a6c4cd8923aa052436486750cda1b1436384790906121c94f8e0923f236426c4cd8908ce47526c4cd891b061b24362852d02920214241848708fe37d46ff8df70b360d149668e0f0f3247963e187a29b133624233846b08da11a42ca91649b131b243628d890a59380e047826f01a510a604884289b1306340a4808500be120c243847f251e02fc3a187450f821f0c3d587a31c0636246c68d99068a4adc91f4e03810a063402f80bf0e8a1f0c3d1877f0e861f0439c847f0906034406581490d8e1b2c8f283b3230a384c701840f081617a40039284a3cb02140c6805f017e1d143e187a30efe1d0c3e0872d090e120c23f814923ca384c70192c908154796042818d00be02fc3a287c30eca1d0c3e0872d0292479416392db82aa000c03951e5810a063402f80bf23ca4b9a969c05f017e1d0c3e0872d00ea00148ba4e0f8822102c6d184330bce33ca204c7450f861dfc3b2818d010a459497384090e8a1f0c3d18765031a119c06380cb029202148b292e708160b1c21784310866054c7078d0702d2015405652859b56179c10e8cf70446026a701c269018e032c042842f086210cc7018cf70bce01546d59285015d4b2602f800700e94ade2088433243735e42f38ce8a3f316ec8ecc59b1902187463f51a799e6179c6d141ad831a0524042800d068a055416392ae829306b40a480dd01be33ac8c692eea2c7487c6ff41498d921b140a4852c99d71b243628cea9bbf1b1436392b699d7437c6fc4bb381ce4bca5d6c6c90d8a437c96d45978d921b1c164c091085905368b180d2829306b424184871bfe0524704814d0c9237120a6c6c501a21b2c0d684831bbe05260d684871bfe120c23c86750cda1b1436381491bf246a46c885bb243505260d684871bfe0b240a491a90c9236fa0a4c48708f20b240d68dff0292099c1d9847f0906119c042805f0cea19b436286c70d9616ec2cb85e90b2602fc0a687970c422eca2cbc05f1b9247fc8ec45938e8e1efc3cd8ceb25990b260d6847f059237dc8d38de285930b240d684871bfe052413380c701a2021436286c70d9617a45d985930c422eb22c9c589259a1e6414b87c304461dfc10242c988fe03440d686c50d964b242338085035a121c6ff814904ce017c0a680bf0e8e1efc3cd82c909ee4b342c98596829306b40a4925d2352368a0a4c48708f205240d68dff0906119c33a866d0b7649f4202814d0f2e33ae2cd86491af910162028b9984c209ac6be4149835a052492e8cea829306b42438dff08fe120c23c86750cda16ec0a492eb172e2e642f38ceba31a368a5ccc1ad231a33ca5cbc6d10d9e024c21984610d8a1b1c3658b99173a18945cb4149835a119c06880850d8a1b2c0a6814b23f226fc0a485e71b460c4c1918da0829306b42438dff08fe119c675814919d147e60d684871bfe11fc2338daf1b1a05261358148937f00d421980990e761f0c3d6923e835b1b2436281ad01be26fc86f91f8a5530ae42f48b149c1311e42418e16937f06b406b80df25e2022c06e92ef25da0b1c06a806f0d9219d433686c50d8e1b2c1c789bf0a524bcc2ca92d3255216ec8bd84291b22112c29d859b1c120fe45c952f380d609c406949bf88fe26fa978c6c90d8a437c67f52d38d921b142ca90df1c4638c42f492d2a5df1b2436290df1b994bb636486c521be4b8667f85e71b614b766dc85e71a0d26fe0d680df01ae037423c929f1c46373467f85e71b620b1c2f486c70d9626fa969c38f0cea19b436386cb25ba3642704c3b7075a38220d6c6c90d8a464c0d65277877e1252932c0910d921b1c216834b004610a43678271258a034c07390fe835b1b2436281ad1ad3119c2964d6584fe49da2cac6c50d8e49920d6c59504ca0634042805f0d921b1405f87450f86) (q (ReplayFast.packedGroup 6 0x1c762ca871d0c4e033c36486cb01961022313c6cb01a21b1c06586c902ce00ac11080f722da48dc23f86270f0f063c69c8d330eff17a46934627a39e037c233923700be189c3958087017e1d1c3df875d0f0e017c2cd8d390eeb0ae40914627871e19b433a85bb01be119c06880cb00be1b140a68e2b1b1a055469981ab010e189a3b2d19d1a0d189e15c862716e51cae6dc859b1af11c760a492371aa21c7492e872a8e3b05246a8826d0766037c23392371a76166c38e872b88fe489a38ec14900be179c38e8ce28b2b1b1c36282752449164e1348d78882303c4069440f8292035c06f8cff233a3532204c167005648ea202d1910e59087e23d859482a7052436486c70d9635146d1808d02a508060a486c90d8e1b2c6a481531b5505560a486c90d8e1b2c6a58daf02a7474c0b3414d80be022439592cc82931b24363814902a6035406e80df02aa08046778dcd011645ec963814d03c235f48fc8dc4829b0a0423d814c840346340aac21f0292054c06e80d701be055410086c90d8e10146798dff22f638dc6fb44058d961b240a489b7043f054c06e80df25de054c06b80df25d9080636486750cda1b1436386cb1b9a37e471892e1058e2e9c5d485e90c4a388c5d2912b08fe339c2dd4155840211ec2ca815301ba1b2c364814901be05544db8dbe8403054c06f80d701ba052436486cb1b9a37e44db92e0835b2d845bf4153a5c64a2c0a984050d921b1c718847308e248fc8958e2282ab37346ce827b2579054e0a4815302aa078436486c50d8e283c30e8a0a82ab1b140a982812379054e919840508120524042805f0d921b1c6aa81ad24ba4a4405f87450f861d943bf87a3043e164c67481531bf237fc6fa912b1bee4a142f48411081e0034007842f02a2080c0b48223044e33cc07480b082a738249488d55010a1b2436386cb058e2e9c442815502a61dd400580fb02d208041118227044a48145cc85e923d6384a674c593043e10146aa808500be48cc20481ad24ba4a4405f87450f861e8c3a187c10e72052436486c719d237e46ff879b1bee02448bd8475254633ca674c593043e10140a486c90d8a0b1c86f87749733347c6838d7500ae2e623bac6c50d961b245d486c7174e1874718476980d60f6c2d483a08b2706b492e8405251636c210fc4051aaa021402f9233081206b492e9291017e1d143e1877f0eca1b14363827f043e164c6fc847b0c8635942c485a51bea4a546fe459384fe10140a480850d921b2c163888502aa054c00580fb02d208041118227044a484468c8cff1ada4a7402b80c70155087e13f925d0d8a1b1c6d8847b0c8635942c485a51b564a546da41ad880a35540a4808500be1b2436381ad251e02fc3a187450e8e1f043e187bf0e5a1d943d187750b26087c3b48df91bea360c6ff912b1bee475c20885890682438c6f94787a41636623b4c4051aaa02140a482c702aa000c038c05f00e1087e2c984051aaa021402f81ad251e02fc3a187c10e5a10240a486c90d8e087c6fc8df52592360c6d1806d22564af46fb80c50ed2438c6f9803b1bbd1da605f87450f861e8c33a866d0b1216cc8ba83db1b4d087e2c987690b2610146aa808500be06b4947923302921b243628787011e33a410f80cd01a216246c48621141d3626919808500be02fc3a187c10e5a459470f8d891bbf01d41d283a08f0f164c0d68db92346100c974421f811e02fc3a187c10f0e1b1c3659175034a2d8410f8223051933a604792330d8e1b2c9324b9981d202aa2c9d1d5029210140d684790cda19d41c785bb0d921b143638d9123b238c20d6c4051aaa102404286c50d8e06b4707859324f2377c6748b991b0533a6042805f017e1d143e1877f0eca1014707923302921b2436582c7110a05540a9800b02d208041118227044a4b2c6744ddf880a355404284090b2649e40d68e0f0d8a1b1c5cc8d908b2710146aa81ad1c1e164c9598da28b27497c2028d55035a383c919825f2566468c6bc8593074a021402f80bf0e8a1f0c3d184051c1e052436286c70c7e18e406292b91b4f1294007917e9aab063467541ad835a369c204927924660524042805f0d921b2c05f87450f861d943bf8ddf1b060b1c442815502a6002c0b482010446089c1128ce999d247dc6aa4ddf8e8e1efc3ba847b00be1b1436392349b4f10140a486c90d9626dc6fc41ad8292021402f86c90d8a1b1c92f847b256a377c6d1818d017e164c3a283a5075a1f0c6d387650f4643640d6863f255e0314205842f0949497e91984050d8e1b2c6c88db11bf209a4047827b043a063492f51f988ee47e471b8d9ca3f309e495e4d7da35235f48fc8dd4a46710249778405880a11ac236846925c6459271bc5e91415101620291d49b13021402f80bf0e8a1f0c3d18765029200cc0038003006a102c0a892331a0e10bc0b48223016510166c492e3080a120c71b5265843a497e1119233810a017c0a48b6122d538de3248e1e9b13102420291eb1b892eb6243929c973306ac95c8638880b10148ea4593810a1b143638d7924664b4a202c4090292101492e848723522e642c9818d1b11164e0a48409080a497424391a917324a941d9808500be02fc3a187450f821f0c39687650b262eb41638d898c9237fa5d6c149010a017c96d4b998d921b1436386cb24be4adc6ea45939b3a) (ReplayFast.packedGroup 6 0x32fc6ff80ed01a602fc1c7871d259219146fe40bf82a607f40de91a724b6357c01f8d8300c610b49178df7010a4a3c36586c7011e09bc11081a51bea0d141628d2f01fa062c008871f0f861d1405f80db19d506f68f581bc8e3b03b401080190ddb0f8403f462781ea11dc06941bd885a1b2c0a986c7011e09bc11080210bce1b4436486750cda1b3c2dd82c50b2611840de8d8d1a6638ac8ff82b916b62dc45a1839b896643420dec6cf0da2179c230808f24b609bc36386cb043a088c1108021010a06340de866d0cea16ec8ed81a503fa0e6c31386ed027a3602376c6cf0da2118436282b91a6a33846988433172e166c1818c4e8c4f179c0fe86c50d8e1664376921b0c4e36422ccc6c90d8e16645ad46ed8d8a1b1c2cd8e1719ee189e2198b450c4a2d222cccb71080e2d0a1cdc0851a7238c496e927b1c3e03f41cd4595895e198a0dec74d23b601d466581bd0b2703d427bc47901a50b1636581530d8e023c13782c5044110b60a984870d8e09bc946439b868a00fc21980db01360044953873c858b00ac0108124837b01d46598ccf195e3284134803f0866036c0b2d1e90135054e8f5807502a6055665f813d1bb1054e33685950cea16ec0aa929b02a61b2c16381651b1a34cc71591ff05722c4a0b2c1550b2a4a6c0a991d508f20b1c0b286c90d960b140de8b0e858b19b433a85bb0d8e1b2c1628d990bd22c9c6c0833317090b1636386cb057234c469c877f24cd06f606380cf0cda19d42dd86d10d9e1b1c3658b15162617a42038d991c3e2c342c8846108b638ec02490e882cb01d436386cb196632a49548cda82ab165494d81530d921b146d18daf1af2349c15c81bd1b721b2433a866d0d8a1b1c3658dab0b761cac5898b5b16e62dc416284f70dda16620a9c1530b2a4a6c09580750cea19b436386cb196632fc6658cdb058e17a48f585bb24ce331a0a9c075025632d20a4c14904ca098c6c141498b26368a05cc275053501d636286cb02a646840a986c90d8a1b1c3658165012201d40b3802d235a10b203ac15302921b143658075234a34f203ac155029234ec36386c902ca44ac6a4840300ea02ec05a80b902a648dc02f86750cda0e6c0f085bb23f646ac4ba91d7232a1c9c8bd83b31a990e6e0a986c50d8e0a04960416582a61b2436386cb02ca02340b3802b23a21b243658165011a059c00b802b02aa054c91b839b16c246748ca920303ae356230fc7b90ea90e6e8c4815282cb054c36286cb234a054c36286cb02c901d60a9839b235201d21cdc61f02a501d61cd80910d921b1c365807502ce00b421680d10c4d01d61cd81550d8e1b2489581530292017c33a866d1a76352469f825d00ea07842dd84730b3646d440c92188737054c36286cb2342054c1cd861f8c3e46344db461f81ba054c0a492408737054c36286cb0736096418b439b8736054c91b871d0c3e078238ec39b08ce487c0a9439b82a6189c13c839b010e02246d7439ba46e05540a9839b0c4e09e41408b6103c2017c05f87430f821cb444285e90e463632313c6cb230e054a1cdc15502a60bdc0a48d3f1a9634ec1cd846708e2458a1cdc1491a9602240a986c50d9648640b2d2c30e8d05568c6815382921b2436386cb02aa35140468167005a1e8c0a481551a8a1b24365808d02ce007c015923702a6360c92e8da30bd243046ff4153811205240aa8d450d921b2c0468167020234448c5816902a626dc0b2920d0e5e1f0c39d8ceb233a33cc21980988403120494e41558d92477c0aa40758d8e1b24895814900be1b1424092bb0b2e00b41a591531a8e34fc6a48d3b1a7a00ec1d680dd00ea1cb43e087712469055691b92e302aa49743a3916d0f0e4b8c0aa925d0e8e1b24365808d02ce0404016802b02a626dc8e7820100be1b143138e131a2a36bc01b80870e3a01ac02f87430f821cb41cd4627a5c6055492e87470d921b2c0468167020200b40158153136e473c100805f0d8a0224313871d9ad202fa313d23724ba01ac02f87430f821cb431385e91b56342c01b839b80e60e940f980d10735189e3a187c10e5a017c9008d1e82ab080436486c50eea45b40aa818f037a34c2100d2e302a648dc313925d0e8e45b44db87870e8e1b24365808d02ce04048e7838f0e9a017c36282011b5e34540438037017e1d0c3e0872d00e60ecc712871d0a51080636486c50a5a473c02f8089017e1d0c3e0872d246e1b24365808d02ce04048c5816908f21c7410089bf0bd21d923bfc77f1a712d866e48d9d0bd23752313d2e302a62d848ea86270e3905560a992e3251e2d8436486cb011a059c07b802b22da26dc362852d0d8e1b2c068822102a92d860a486c90d8a354469f90df237126de8ce8cee910b1b24365808d02ce0404685920d1af1103e93c92911b390806207805f1a1636c401b92a082a7052491b86c90d8e1b2c2ca82011a8a37fc0468167005a054c2f487a3a22637da0a9c20102a609bc6d14775829247ac6a44201840247523a3c14925350806100871d81a2032c0a492370d921b1c3658479253e11fc6a68e2302ce17a401582211b61080638e80d1019648dc8c291eb08fe08042f48e1282ab119c91b805f02aa021c05f87470f7e1d743d185e91b1a1dd469947a380be34e43ba8d9882ab119c06880cb00be05546bc8d2701120ae405f91c12429)))) (q (q (ReplayFast.packedGroup 6 0xd241ce4d91867e0e4a6c6c0d1061d362623c83a284a31214069424d84a21b941264d8386920f541c44d7d80a603941248185015535e6384852a9aeb18343744d6d8e1235a614083149acb15ec1c44d5f805604826acc2c306320c3a6a8c73100f135361a483889a97183c129473f812e1cfc1014d49a5a201ca1a7c34f069a1a026a3c053049611640574d458d6e0b026a1c2810dfe0c5269fc70d21e934f62a086e89a771cc40384d3987c2166269ac0f3094534ce2588d3186c6130a697c6b90bc111562548455094934b68ee83929a4f006c880416581060592692c06322e90536237814c8e4f01943934d2186a2447268fc08724a5346606f92768f3702243cd4d1581064962688c683221d342e2de91289a0f1b2c8974cff81e2068a376c06d0dd9189e036862699ef11ac9674cf381064b5a3e1c26323e51f0602b81d68f7f0f2489047bd8d9244523ddc68321f101de02f807680e7017c039414f810a053a0f3c06303cd026e041809a8407021c1014151810a05421c9c0650725025e0418096881b022420641eb80c607aa0f7c06303dd07a603181e883db018c0f6412380c2048a205c0890815026604180988f73123c21c4207810e081a102c08704091c863df87208edb1efc3b647538f7e1d4a3dbc7c125251c6e3e0871a8f431f043d0478d8f1a1ef23d8c78d0f611e563c687948f6b1ed43dd47b38f6a1eda3b7c7b50edd1e3e3dc87b28e3f1f0c38f476b8f861e3a394c7c30ed5004639480108e4b1c9400847218e42004238fc71f00211c6e38d801099df018c8b74ceb81fa01848cf476988ee1da2674c06b2475339e047913c99c7023c89c4ce1811e44ea66dc683226d335e29d912c8d871a0c3614cd38d06440a667c6832209332e03690d6998f03cc879442581221092059c08b016502be04580ae8b031a142c04cc380d64312213c091084d10ae048842a8c071b1c30141f780d607da0fac06b03e9088604782208433023c10c421b811e086a10ec08f043932fe04790ca8e171b1438542e18d960b8235dc6830d75181e36386068a1f1b242874cbd811e433a1cec06d073904960348124815b022c05640ab811602aa058c08b016115fe342857e8b0f1a142c345838d0a160a2c2c6850b09181636386048c131b1c30446018d8e180203fc06700fd1af634186bc8d831a0c36046bf8d061afa173c6cb05cd0b8e36582e285bf1b2c16f4cb9811a430a0b0c08d02c1057e046815e873f01b41cf43a180da0e8265ac403035901d603a920e99670d4488b4caf809a43b2655c0ef239907ee03581fa995301d466d4ca580ea334a650c075199d2eb603a8cca975301d46634ba780ea330a5d2c07519712e6603a8cb4972f01d46594b8580ea32a25bfc07519412d8603a8caa964f01d465f4b0f80ea335a4dfc70f0dd126de30886e8910b158401847a98e321ba23c3c0dd2419115622a85368ef31854127475d810a0b1c13481ab040e1d563c087bf0eba1d523b1c61508b51d560c68063057249523a2c53f220d07ce06e81f2874701b41d1473b8a7614aa162c0f3094907ce0c78778835b463405f41678f1a1ea20a4c7c10ec502fe1628de3017e0b146ec40bf817e0b1491b814924ba1b24365808d02ce007c01581f304fe1e1a0a4c0bf22da0b1491b86cd02921b4c19d86c9233a1b4436286cf0eaa06b486f84608813020c06c822b007e025a162c149017e01d409e8ccb197e02248c5817302d246748b680750d921b1465c8ca924263284652825f00c2063c01e8409012e1cec3e18745058a437c667440980ea088c113922d196905260a4806b017e023436486cb08111dfe12a872b81ce0a6a0aac02d0715054e0468592829302fc04686c90d96059c01581490d8e1b2c9244149817e01d40a481550d921b2c046816701ee462c078919d246e45b4362815303261d5444290df0e561b4436784610efe36bc7158d331c4633ec043818f024611b406d91c6910b1b24365808d02ce007c3b8c275221906b63b881ac8eab1d5469647a380ea32f20a9c333027a06b403a86d10d9e32cc6658ca9196a0ae420385e902a6336c10f84608f0f36842f48df08eff06b43bf840702a60ae46bc85e91b311dc620381528eab0ae46c0415382a62c6a395c06100c634920dec06b22b902fe39580bf1bb202fc03a813d197d02fe3aa80bf0f0e1dc409e8bad037a37c23b8c7870ee21b4c366813d06751e1e3b880bf175a1e1a3bac1b10ee91e1e03a8cb90d921b143a18cda8eeb09fc8d741bd837a378a3b8c0bf01e209c414d86c90d8a06842934765805e0e2a3aac0bf00ea497465a813d1b411d360d881dc8e8f0ec48f1472b9a8601d409e8caa8bcf023c866459980ce013403f40bfa5c602fc36486c521be179c2cc8de7017e4b8c36486c521be1caa3a1d0df0e4516662cc8dbc82a71b140a982fb169106f636386cb058e06f22f3c5e71be11cae2f38599027a1c8e03a91ba8e3b120c2dd45e780ea04f466d459980ea04f465c442d811e1b4c36786c70d96465c10e42c588d248220dec5e924e1054e36486c70d962c545878407161902fe8f58153011e1b2c363826f0442008403a80bf195603b4069842d1aa234ec6a58d450bce1b4433a866d0d9e16ec6a4859b058a348415c859908f2118205fc42d0d96054c363808f04de08840108075037a) (ReplayFast.packedGroup 6 0x52c46a851f117d239e34791a290b720ac95d8091011e06844778df711ce232c42d4f8f8122023c6fb808b005200543068f8ea02f0c0c80b52c986d615b2963c091011e37dc47392c586d6130a465c1cb0e9123164658df711894b0628d8460a5773b5c43592a589ba42fa79bc6410c113b5e27188358d1a1aaa415c82b106a1a3c76b81a110753b5e27186aa8f9f3b5c3fb8f371056064c3e74f8f88c6118424d83888f9f0aa441a87cf10523d5608b82b29e6f0ccc1778f338116023c129824d0c264aa276dc2a105653b5e3fb82bf10464aec0c98ed71db61f341928f550296203428892a5101220440a08f3309c63cda7abc5c910293b6e064822301820a5c76d4edf8d1e1a2c43b4edb8446022c00a8027064a3b6c1638f0303ae3b9a76dc223002a009c9624ed7a576088c7d68333064a3b5c7aa81ff1dbe3d5c76d4f558192009c8d7808f011a3d547c48f8f05721fca76bc1931dad3cce045808f1e663bcc0b587cc9e0708a41128f029eaf024400a808f004e076c6fb881c9daf0cbc19b83250666032401391af044602440458015011e075c3e687f31dae0b1c9638df725823b9a76bc223002a009c0eb808b011e3d5c96086850dd2184440280951dd63b5c15c8ef2a58f07fc40e52c59dbe075c76d4edf8116023411482251dbd3b9e77382271f754b063f681cb10293eb606480910d8a0c5c05f4f838b7a16027c0c4070bd53d5e7d98f5705723eb276dc08b011e023476d8f81044e3e0a95ec015004e075a95dc02502494ad638a871125694ae68ae8254a56f07fc16852b590f20c0c48348e391c60c0c43752b384a64abe06480c10535458e2379162a553005401381dca3d3174c8f44f378116023c1638efd02d63cda953c4a908c14a96012801502414a8e01a807324ae33ca950c0c901820a5a94fc27125154a7602a80aea53727ec4f3836513b14a563129154859707fc1655293837e070434052918db61b5436682ab0d020704893528d810e096c3a5528b836207d2942d1d505e602b293ec063034e1c6a6afc3491abd49ee0d381cea4f30b6c0af5277a0c20efc83a5271890a0e82936c26f052d499e23b84a4a037406c1379038a4cb09cc193830ea4bf12c427d525ba46a034c0469126a4b30a2418d41678c121834212401182ce004292ac0f301ca3b3a929c03508660262924c5af03e949062f4840c829f062c07e814ea47f12c4868523ba4ae025a712c0d7006a387c29f84a302d238926d8c0451b6148d6047827901a548ce30686028ea30f0c26080730ea20462917c10d22a1489e02d857b03b9489602d8030a43f0a4417786150142094a90dc5850c22184c059521984b606a41128202a42b11cc2c68392a427041c092438d88fa0e32908c2db04f20c3a907c2db19c148362f6920b85ee07f416f5209848e0a7607380ae852b0a740628294a02f07fc30e9016a40b264c2e4898ca403188437751ff89de1b0a8fdc5490add47e625784d5098947de2a48662a3e71c5437451eb8c3a1bc28f4c37b0afd478e13c8314a3bf121c32051dd81d2129a8ecc71523af0afc35f438d86a20e721c1c38300360e328eac0e9015d474e02a844b23a30d2c1c251cf85420ac28e6c2fb059d469604180872349471e0ad8188a38319ec2c0857f00b60d341c251bd84220b928ddc61d0bdd46e62aa8600a36b156401851ad84f20c4a8d5c5590aae00c28d4c66f0b09469e17586e88333066406951a5851208ba0b7c11702dd468e26c86aaa3430844301519f84220b7a8cec2a305a1465e0d9821aa31302240419188a31b02240439184a313123c21d51878e0e0b820b6c085010605b28c2c54b0be145fe25884fea2f7022c07280d2a2eb005c0eb516f8a26143a8b6c34907a6447a8b2c0550159387e0798e1ea2c70d141dc913689ef03cc27b515d8d0a077289ec03b01ba0f14039513b8ab6180289cc03b075a44de1c9912f880a01ca894cf2b0b363c82890c0490159447630a8462a22f156c31f5115999e1b0c0d1511381da43ae02790eaa21f063c15c8122a21b036c0208437013537de3058df6a20f01341fa807ea20b1cb40394d2f87de34ba881c0f5052d440601c8072910b158c44250fb89ea14922d6c4790a5516ae0168103020a0e8c1aac5ab0b5a1a021a9c35506a61a0287cd18303d143d61a78384a1e70ce419886e8a1d311dc1ce50d784e603c41938292a19f12c427c50cd834e4a048c181e6a19703d414d4d5f87aa0e723e0c0571abe1f02196c32d0dd1431601a83bf086e430e03990c1a4ae026271dc60d0c0d38de2aa857e9c6309d414b4e2b80d2034a712c42f0131388e07884a49c3f14fc0d1400b858e09940a4877d1c3e002c1034e1f858e06340a7459384e6164a70bc6410c7e384e2ad86069c1f0d3c1c44df1890e37c2704c483074537f6140910c9bf3120c1d04df78aaa181a6fac55b0b6d37ce241911e9be31c246da4de78292054239fc03501ae1cfa6f1c2a30595377e2c485dc9bb310dc04c4dd5818a0c3a6e6c0ef21f5372601a80709b8b00bc0ee4dbf88ee447a6c1c3d5223d11562bd8d828497039422a4249849609243744dbd8692447a6dcc02f070d36d614086409b63130408c4dafa262075a392c61f0e4936ae1a483a29b4f06ac3be820705860c3a6d1c5890745368688c81de9b3b1cc40394d99890a)) (q (ReplayFast.packedGroup 6 0x4c0434192ed0bae175407f86c5019e030c3f7881710264c2c25391fb0fde4c2c066806d00d23cdc3f186150ad23ddc15c908b061e387c17590d28ad3166c32640ff802600840ee80c3019a0a6c1d2806d00d601a4033805d1cea3ff47af8ff91f623f841f2803901ba3fd403987c50fde1fa440b8813067e15a439686990542072438d80ff0cc54c2e03680691ef6429c15c859b211e35b485852ed90564c2438686bb019e030c036806b00d2019c011801309523ac47bd8ffd214e1fbc3ff82b9075a423c84d8d6d2162166c9768388a613033c2955307819e030c983482b819e20aa983c5d709514c0615f9300a60b1dac1b65303901e13544035301a5ea033c980870d0a554c06067882b0d7d4bfe34a86eea22f033c066806d00d61a7c2db91170b714bf606680c305350a4e11a8292a5f7145437452f589a64bd297cc6130b0d4bde036806b25e14bd6298880ea5e3154c2db52ef802600840ee5149895e4522976c5d1102d4bae06780c309514ae637092b8a5d317f42ff85b08e4f1c9c0f452e785d60b82971c1a725c309ac0f452df872602f40f44d9d892a36743d752dd88d210c4205836d25b71e443d252d9a2360e7296bc48507394b462ad8608a59f18b42ad85b0a597112c963c34b08494aee2849150837706ec8d752b7815602bc95ac2ed21a547a61ac8680a3a3142c29e41ef84c607ba891c0590715042e0858124a1f3038c03f501780ae16122fcc4810bf20d642134f8782964ada79bc81303961fa278fc06b03ea009c0694f1d8d960ba437447178e2e448a6c4c3fd1b12100277dc65f05693bd61b48ef18a9615b2770c65909893b7e27c865d0bd5384e36286c703c20a0431d4907887e15c4115865491ff107423148bf8aa622fa47dc5810afe016c8e848ef8aaa082c30148eb8db21b5c20b846091cf152c2f548e38c364b62455c2f30c2a02a4129486f86ee0dfc0184155802e055240ac2fd0639190e02a80b28b2b02440478e128aeb1fdc3e780cb019221bc3f9881b0aea1a7445583170c86209c181862120b115d63e7886f10921fcc40d86990fee0aa43e9868305de3eb4048808b004a023c0138595102a37dc309881d04aa0abc2a785750d0212b43314595903615242ca880891bb0cec142864e91ab39b47f283ad1fcd21be43788231dbe1aa2457c6190c9d21be3e785bd10de22bc42488c5104522be43788af118b171440d48af90de16f43e7882310361c5434e85c710021eec3eb486f8fee1f3c064886f0d3e1a8418b882301960324048808f0b921fcc40a88271bee0c0c40e863f0c3a4162437c7f70fa60bbc045808f10de172440a861304aa1fb444ec1c50e9121be3e785bd1092208a430c69f10931c5435e4843a1f201ca41fcf611fba0ae480f47d38fa61fda3ebc0cb0a551f4e3e787f30fae1c5c3e9886109de1afc45588430bca032c064869f0d3a20fc321831710921894181905890c31f3c38b80cb10c213d429d86bf0d3a14b2430c7cf0e2e218443781ff113a20ec455c0cb01920244047866f0d3e1a7479b489d8122023446e85111139218638b88610a220244046889d8a1e19c441d48618e2e2184471486f8192023c806831710c31a7441dc4ef0d7d1f4e3eb819b0fe61f4c3e780cb0192023c42287e11076145c43088df0a3e3e3c18b89070c7e405c4814861908a066c3f082a90296218495b890290c32114048808b002a023c013808d1bee183447d91090c0e126c2ad88ab11fe17642e1886103be072c7c3483b8122022c047808d1176025443781ff120637dc44e883b11bd227647d88bb0192022c01480150a3e234c1c58317120e0dac1818f1c90df022c0478ef09077052c77047d78fa61f5c42287f305521f3c469886f113a22bc48181ff10ea0b2c48382f7256a22d447f86a10e1618642f685470a9623ec30888f30196030441d91e9095122fe2e9857e90770244045808f08be20ec1bd8491115522d634c854f0cc522be048808f0c1a181c2a3855b0cc61a6447f489f8d0e0bdc385489d8122023425684b122de237a43ac2a906060b2a437c0cb0182129c3e787d30fae211447988bb11a602440148015011e123c41d89031bee23ec1c5836b20bd20ee0ff900e8307060c87947d78326032c3eb8524906303243eec027235d1f5e38a87cf0122023442886bd0d7e134c3ee850f095a227c3eb883b10621f6624785308faf1c5435e86bf113e032c0608091011600a400a808f10ea128c1c287d70fb2230c457889d012a122c77d8f1f03fe0d9446247d7913e1f5c437489f8122022c44f83ef07d2117244fc0cb018202440458029002a22d406580c10122022c30892a690df134c278889f10de22fc8a488ea917f032c0608091011600a400a85d1116b12a41c4845c90df227c69888b48fbb1f3c38a88510d7e134c0458029002a023c2898875070a21bc44f883b0fba230c45a8363012a12bc9638ef503fe23ba43ac71509e21afa437c8510f9e1c5435f886b89a614ca428c0cb10571a7429547d7895e13548fc84c309e220ac08b87d706c61f52415c85306c621423e9c091011a4aec0c9882b0fa621d443588bf10de144428f850f10f612b4338867b0d1a136426886ef0d4e0e3c2c686190b7a16c443b48bf90d6216e0a5925e905720ac95d81930f9a216c47388c303fe0aa416582d10606) (q (ReplayFast.packedGroup 6 0x43f47ce832b0ad135162dc8185076601a47b580f900d63fac3968037074a41bc044834524fa35947e447c7830a0ecc1d683b720c2417c2a18185075a0ecc975905e8ad33c740af41858ad214ec0c2475b8f8e46fa0c2c06d030a0e942b493431fc2419a2b4c75b00da06141d2935b267106163ad85b9074a033c061806d26a24d4c0a08185207a0f241e6903b207e15a429f84a28ad301b40338ba904963c1406b842f0ad21cbc94092ef1f7915a606b806d00d23d8c0358fdf006e007c8fe809901364bbc0b4816b1f7a3e641148e45200e433493c82b9205d06160a083a526a64ca42dc875b006e01b40338ba90186008c0098e251c96092c2b487870e5e1ca4977931d034e4c6c22b84590712159c0e88223015606143748337866e3512725c06d00ce2ea41d280cf0186004c9a78e4d26aa128c94285369c4b392c07c83a5019e030c036806b1db239347928f27079a3fec3c3872d0e5e1d648fe910f211a0c947124f27819e030c036806b1ff24cdc3c383250e5e47f47124f259e4e0f347924ed981ba00dc1d2806d198e15a43c3872d0e5e1d648fe872925de4c7476c8f2307923c9276cc1a70046004c76c822b085e07442b383869db301b40108099013605ac9a58223044e3f3c7c2920f1f69392e06e803700da019c5d483a500d2004c0108f7707920f347ba80711ef21cbc8fe824b1db2392c217809b044608ac9a48f5884974ca406780c30026092c22992849f9f01b40348f591f9e03e488753538eb601b4989814126a54d76144831ea66f0374036806b00d23ddc7fc908b04ba4cda9adc0cf018614fc2545359a6b20efc1e290a8a6b342441e59094a6ab0e940368e4d264e4cd29a9d35307920f0c8485353a1260efc853535186664bf29a7ce4d08a64cd29a6c1850dd14d161e28e00a56f063c98c4e4580da007c12e826904c640bc93c90068ecf021c0d5871e8eb716e4033806d00d2395c07c806b1ce23a2c6628ba9074a030c011801f00264d349a78ea926a63aac26b83bb1d3a15049a886e50ece3a5c887875b23024d547228e5d268a057c28582eb256e44241c24e4580ce01b40348e5701f201ac738910f0eb646049aa91ef04d2030c00993571c8a35f4055823d1cce088c73d81a71a3d4d5e01e816b02314d56033806d00d2395c07c8169030a046401e8e448ecf0cbc033806d019a0b5472e830f0dca019c03680691cae03e46628ba90186004c16182eb256e391401e816b029e04643a9876685ab007c0bb82d502bd4d46999806d00ce33145d49350a6a714ec9a65351a6421ba29a7c53f269b019c0368e8b269a0504755534d89b6137c07f88f0a62b0ec498a534b8456026a19ac5530afd0cb619a832ca69315ec0ed5347834e079a9a2c01f22a20bb40b05343819e030c9555341a6823a2c1e1905aa6830edc1d48e88a67f0ed41e08e9ca67b0ecc7a7533180da4cc499cd339076e0ecc83a5339a0d20f24833532380da019c7248d0b26460ebc7595335a66a424c1e69094a66b0f0c1e290aca65f0eb41dc83b7214139261db8e48a64701b40338d0b1d6939261d983b9215d16e699a932f1c9216e49919338a67706ac69253398a7e0edc1d9813520e94cbe7249323266a01b49979339079204d4833533980da04d483451ed84c647b2993c0cf01864c9a99bc18f25c94cd69918e49265e04d499853338046004c28b8384a66301b40338e8b1d1e0ebc746532f8a7e16e2996cead07523a92995c69d0d754ca601180130d0a0e22993c45109494c96020822702c92eb665a8baca64704dc72453218046004c1c48611070916e62dc880ea63f196c159456980da01ac7fc85691fed4c767eb83c91fa9393672683c9079642b2726d0a7079a42a2724c5b9101e392403680671c9a4c4c7a483c90a763d2a98dc02300260e12989c53f25d70e949754e498b72203c72483b7076614fc29d8f4e9c97033c06184a49c93019c0348e491c9605042668e508b730e9406780c300ce14bc24885b9262612a472753138a5e136c989531587563a82989c4910b720e9406780c300ce4c4c2548e8ca62704ec2dc8067019e030c1d2849109523ac2987c5530b0116e698985b902764c3a2dcc5b90b7a4c541db86ad262d4c6613492e4a62f03fc40f531589b612441d280cf018601b498b45b9a6264c3c24883a5019e030c03685b9262a0f3409d93178952429a98ac4db00da04ec85645b9876e0ee4989930f09220e9406780c3027612a485745b58b7219bc2da531389220e9406780c300da4c4c2548f48a62712441db8530a61f12441d280cf01864c3c2548f3ca61f04dc24883a5019e030c26d930ea6234c441e683b720d54c4683483b920f54c3e2549074a61b4c341e283ad20d54c3682d83b920c54c0e8339301875a417a6b2c02300263592977c57b25dd34ee69d873ca5eb107430052ed8c2a02a42325139868a102a89bc1cb0ae1434e4158e8a9027003c002913681ff03fc4098fe18922203a66dc69d19b5204e40984f10ffd3ec601d807306de3cde3b5872e90570ecc1df905a902f184c374481381fe122441593090e1a1aec40788130bae3cda409c813102e3cde24887fe902f20ac984870d0d7616f4036806707f217541ae88170fc715242b647c5867e44e22b4c06d00d6019c1d783c91ce103fe981882b25ea4c2438686bb0b7a) (ReplayFast.packedGroup 6 0x17442a9930ca62715242df856c866b174419a53118d224802986c69f0b612f8e3108be2a61718846374d0b8a9e17c2268c4c309a20e9c29847bf9a161efa93bd2771d1d4c0e00d81dca5df199437452ed8522095a8f9c68323e54bae15088b4a5c3186c63852dd8d2e198a95dc1b30b094ae62dd85b30baa447a617c491185d4a3608b91f8a50b0334018527b8d2e47da933c5d50b6547ee1bd8584a3730df4232518f870207542c2518d8c4245528a0c38108c94486137829aa1fb172c77a50f989b63002866c1b904ee0882862c3db0b76176a344c6890d55423627084e3159141c625788b4a07f13743554d9d81be36727bfc0451efd40be36e92b89e070d0496e4ee79e063b9a2d5c4850b55053606f814c9c9312247244d658c1e3592803c0fb26ad3fee01f934a8ecf018c3b34fe187724c527efd32f26693f3e30e8ede91ff144c47f4fad807249ea6ecc0db1bb13e3e07a92669a3f09cc2084d1581b64312679c2651a3d1e6e237879a99cf00d468a440b88d2102a65fc51b25d923be13a90e691cb183c47748b78a2e3e3a44dc5bf23f51bb607686ec9133035c67947bb8e261eea448c60b2371221e386932a908f012487c48418bf6339a41ec70d228120de13b8cbe90671b2c7d6482d8032006c10d80d1084d200e2cd87268fd7197427f45ef810a021c8ce42d1890e09ec0694231890645b2117c7eb05a208c41179189034217ba118c22f05a2022404182310c1e200c21e836b119108c6118822f05a2022404191a5106e10f41b58832846308bc44d860f0c16020c043882d0462226241bc803107a182c42048038c26183c47c45ef8106021c476860f0c1620e411888e4845f0b441178089010e46348dd85f10cba17bc40190d111b2462428f88e49007184c86888372312147c41c47e58ba21aec2d985b104fa120c8b681bd0b0517be423861311f908be04480870bde02240418087045e192421d42d18dae0224041808705a2182c3098611117220bc2f791bb11c617c430c88bd1032197c350870b045e0bdc144889105963f3a168c7e50dae020c04388b70c2a183441e88f9045e0a2444c80850112021c2f791bb11c617c430c88fd1032197c350870b05a20c2444347e59fbe1f9430a88029fbf021c0418231839608c27e7c87f061222f27dec6930ddd3e66184870a9f0b09c40fc4f7f8982046a7bcc02b002e07727bbc1b103ed3dce2aa860b0b01059e0b386029ecb03743934813890209ec2fe863c8e4f204c39341ef835607ba7b1c05702413d7e34b868d0d26326a793c5cb1e4d323e2e585c70b9a323a724c3b326b1309e6138c2b0c3630ba613c6210c3a309a685ce491a153d6e076829a8f7f392475987bf1d6939365618c01022e251a724ce491c993d664ef8f278b9a287a792c36b06d2275a78ec5bf0b9617246144f05984a17146104e25806a389276cc10f25753ade071912083b706cc0ed4e538d020d3c725c55f0061391e27186a688170d04218840a862f0c5c18a82e9224d39162d192d699c706e46714e2581ae48ec038490b8c1a158420d86008c77242448c81cb121518e631c80d10c753596108824e9a8b015405545b9810a03f40c5918e889f136426e88c0830b0a84331409b8b364b8202ec09b00ba06142dc806900d635941db8f5f07723dfc1d68f7325de3d6c0d383a500ce2e141d98f7b089e3d9412e87871a8a1cb26b2c06900ce396c1d793131cb11db639e876d03a135168cc839103d11f260ba80ac8f8f12c4261475b8ee607a202ec05d0137050404d44cfa2ee07a2198c50b02c10b560eb8584857749343c1928c8497201c3e481170fd101762dc818500d601741db83ad0766092c15d93231ffa426c0d092fd208a03743c3825d0e5a46649778fd9219a069c98581e8857714fc125d317030a01741db83b9099e1a9a02ec185099a026c0c285b9074a019c9898eb1074e11ac751875b05760b5402e818f04963a6a02ec0f900ce01748df80830112391c757844b26350b5603380cd01c20cc2125c3a500ce06149898eb1074e3a8c3e393330316398416a824a8577019c0c293131d62026c2dc80f908d60aec0358e7505723a6c6b68d651a8a3a0a6b2d3510135351603386491d6d1f1e98980671fc23ac23adc06b00ce39d4066825d0663439c74142bb80d6019c73a805d06660c947418e9b04ba038415c818f0eb5092e990806719a2329469e409b8136019c0c293131d1a0ec499884d30a76124443880ff11e2019c0348e5300d639b415d86a68137026c06e80d7030a0ecc1d680670f460e9419890272042092c78043318136035c0c283ad076e0e9406780c30662129425487c708a6150c83047c78a863c5a198c06d030a0ecc981809b01ae3c546f280670f460334061801305360a5c0c983390662091c05684570dd1026e2dc8037013601c2227d3272652033c06680c3219612942548297089e1c5a2b4c4410949026e0c283b9076616e401b83a5019e0334061806d00d601a402e80210e5a1cbc3d091fd0ad24c349888fef1ede41dc2a180f9094610bc220845320e23c642378345081a026c3b385e50446086c80845698e5a1d643978185076616e403580690f8e4c4c9988f6b1fd603e488790531a8a14ec2dc818507660e9499491fd006e008c0098385003e10bc224844708963c5404c816902d6))))) (q (q (q (ReplayFast.packedGroup 6 0x71e5ff843d16aa31746038c73119a29cc4688c390542122c203843908760d9c1af82b30562071c11487eb01f61c94803443da7aa10f45a593c717f910f6a1784e7165a295c60282a10d1e101c15886a9038a16f421e835d0b06154c4718c62887b101c21e8229262e13e2a17d0bf285a2cb29eacb3d278e2fb25ffcc3318ce2d345ff8c5518ca1a3c20386ab27aa1aa2a16c48b0a6150ae2708d32968342fc5a08b311a662d629eac3c127a950a68858d07275e161400c86e32849509e5668adb26432b842039320a84b062407280ae98f3311460e8c8b06c631e2a11c4b1218d508600c802f0709507e8858d070b01507632d82b0a83715642ab93e0a8330bb488586110afe16041bc913127c1318e60184e718c5450628d8611014a45029bcc51b0c22006c052838126954aee93081d705560b7a637cc6f18e94a16150868f0579442e33e8559275d423617682e105c6504c15592baa02f146c30886850d961a049f582ad22360b24230808b27fe394e0668314915322a456484db15e922a6454908d09ce2af2454cac109ca2b72351d3a70a36184417686a302b622a438082e105c619fc33e82ad011e143c94280a50702405c0c448a985da1a8c0ad851b0c2214ac06580cf082a120c24386f922de0de41bd83810ce219ec33f84bb0062449c671932b0b76178237cc479082a116a351d3a70a36184434286cb0d460de41bd83810a4e1be488592a711524ffc9f0937900564cac72985e0a54f022c04880c101964a9a454c4df00ba20d445446f98df24e9c293871105814de617693ff27c20b7c37d93788df3149c351837b09e61be4a0bc06700d2051237cc2ed06f20e0428d93fd274e4f8437c9378a827023400e940289bf137c26a84dd2831501699592baa6f300ac25e93eaa65f4ffc16f42138042070c10980d289bf137c26c9416a57750149f044df98ce137c5ff5167811a009c9d7514f81e6453a351d3a70c221a8c388941305aa4aec308851b265e116c034806700420b549a582c105da459c0ba8145275e0fbc9bc54138d46146c3089415282507ce13482b903e5505e26b8c1ca82b030ca0b541385aa4aee9d3851b0c220bb49a5941b0116029433986fb25760b7a351c51b0c220bb4a0a932905aa4d2ca0980a50d464fac0eb85850cfa05d49d7541b8a3618449a59413011602949f593e0a833136c60354158c220b549d3851b0c220bb49a5808b014a027c95d9417282a4f82a0bc0cf265e12a422d54158e320aac19582dea5774aec066821327c1504e176867b0cfe12f42c281571a0d0b56017801b0aae0b52a08c309281f20f4a06c4870a49502e54c839b1529502623f8428a09328d45758aaf157e2ba414484910c364122a03c47f0a555016066821aa8070b84171808f27fd5006046808f05c54f8617693ff0062055c9d74c79a7c231e29ffc2ab055a00c29fec08d011606229f9c2e305c2023c33993f2a7f7124485e53f996be2d1c8688b748cb7196c355534ba696118a9fbc46301d212a29fac67325214fce3888309227e0b8c948c27b0e154a160ad82ed274e106437c870125224a1489f53f18dae1c2a97fc61d25fd4fbe1a58426a7db101c2f853eb8d0a1b2c15585590d014f8662293e118394fa62038fcea7cf1a4c9f2c61d0ddd48362a78625241a45529f1c5d10d814f86203848d08714f7e14f82b0a7bb051c86353dba6c2160a9bfc57f26fe161a9ecc5b70b664f5e242911ea7ab0f1c21c53298c224ca29d3c6850c224ad22f8c4fd09f2051c32e86590be21bcc0fe93a6a7a74d842c253d18c3a17ac32b86f0a79f045c15b53cd8322034a9e5c4f119a54f2627087c6a78f139c85f53c58b8e19529e1c4e10a614f0626a8530a77f135429953bd851219429ddc5bd0b0531be9888c6e9ca71a8472953b984560ada9dbc34b08554ed602880aaa767072c4b853b1839625e29d7d12705c209e410d53ad8ce60b829d5c1cb12dd4ea617181fd0be14e9e17b82e2a74b0f1c1e083b521214e8e33e82dea63f4c7c3554c6985fa0c6a537cc69271e29ba95dd2bb04354e860e589faa73f072c4b3514f8a36453a9cecb4925d6313a9cdc36b06d22fda95dc55925754ad636592b4a733016c1c453978c4a4e5634886eea7270dac26353918b7a4e3e0e59352a71b199433385b0a71705849c35389a6ea433c5745387862a0b8a9c2c01919d14e0e15086990cc546d62c38581070246d28a5c2f722954e068e78b5289a31a4c25784d0a6ff19f4683537d838a16029bdc4af09894de633e857e8a1b14343404af195ee1894578535b8d164d6a9bbc1cb239d47a61ab91e8a6eb153c31285eaa6e719a4374537180a602b29b7c2a126c14db6142824ea6d7138c770cee10d554da61b59367822e4d961598661098d4d8e2798feca6c30714158535f88ea109a9adc5c10d514d5e1a8847d084d4d565a582fd18bd4d4e2a5856ea34f1b2c8d3535188ea12a29a7c69f0b754d2e164847508c94d2601682c8a6730bbc8f9503f8d1a40fa99bc26f04414cd6015802d04420344164449d893a034a997c023265d4cce34187130dd14cc634a82fd0de14cbe06782c88fd71fac2f8532b838206cc2c0532195b64c845704c1b89c6139460d532986f622fa993c10702c14c8e07984a8a6433f3c572531d8b921ab298dd31f0d514c5e32e85f0a62b) (ReplayFast.packedGroup 6 0x123c9de486d8be2497c203939718690b562c58a9304660bb43089379112a0234436837b05aa15fca02867d2836394c16f486da6f222540a3808d177e0d7453a886d182a320453d8bdb09220a249e2486da6f222540a3808d177e0d7453a837902ae184459d867d27fe16049b7886c967718449bc940505da0b7c18a80cd236a07148e7920d16b529d65e38a7509621f1c2708b3b25d630aa53acc7117a229d45ae8c08978f497c9cb861d16a24cc45e54bbfa6f2146c3089415283615fa5a9ca8b16a62efc150881520e22f5a5dfd39716b52d4e62c8bc726aa4a52545c5f124be101c5df88151679162e54982330d46162c5a98be926ba2a2a5a9c69f0aa62d4c5bbc14716e30bb45b886d710d61aea5b8d41f0b0229e614f93608ca31a8c34f92f70aa60bb4308851b274e4de499485810afe4a9c1bc93e1257606c46a185b28b1729e46378b7117d22a2c6288c9919062ddc144848f0d3212c432a86510b16061253cc61126f222540a3808d18ca29e244ac61105da2252632c37b0afe2f6607f941a94f331bc92f8c7f17b2304453c8b5d8b8e311a5a9cb5324be2f6440a8b5c96a72f3440a8b529867315433f8bb7a80e143a549c6a318662a4c2e885d70b7a08cc5db89d5188e25ea5dbc61d0c9a123c2488bb7188e295262fcc3b18be31c4631c40711c530ce35185d705da184428d92a71866056c885930918c636bc2c2837927fe3152631ccc72281315689391e305c130ce61993790d464e9c357851b0bae184495382ed221636bc2c28379211a315433f93ff260e405a62ac2ed1883478c8934c3384664de4351851b0bae18449538a930ba216f41768147186619f415581d70b0a0de407f93fe986730cc620925f12dd310662089d5188f0a2485e864f0922309a620d20d24be2822619c96d186631c45e8861b17c530ce906861d17962f8e144864e95271a8c11985d10bae16f45498b7196e21a5440a8be30ddd2dc69888b70985f00ac01784bc95272a2c61790bd17d108ce35182ed04662a4c5e9c82d02b65042549c6a304662a4c5a0ccdb160f05044434a938e1a4e9c2de85d70ba228544f587250caa193c246861b183108ce50c82ed0466285430e86ef0dea195c17b8b06887b442c21e8b4093cf1a8c2e89397142523d630d8c88912b4dfc1c08379019a0c5484643818a361844176937f06f60e0495394188e4b25c414489ca8467064c0ad814704661c9444a88f5188e508c63d48f5a4be2f4c40a8b58912b315461988718966431a392c9e718c908ce0ad86a3274e27e454988f50c3a1c941198bd326622d62119c61d02b60bb43089379028e02348bf840304662c8444a869528361bc42c082f7257508ce28d933110e2290ca0d828904651c960a3872522fe100c62048f582b64de428d8611028e02345ef88f5150231ec144941b22fe100c119861b0bd2322485b85d126f923a630e851b05da483414482330aa623a4a0d4c418a3618442de864d091205d42304a9382b6051c4f3d25f18ed08ce30886510c9e12242de84610b02024c0e282328e4b29dc5e982890ba21adc14a863920591a8e351865b0e4a2b5c5718c2d15e91c96351865b13ce2a4c27187d90e492a4e9528a929827031c29549e78cb6279a5e7c48f0a6920b618493f28cb7064c351865b105a2f3c6098c2d1785304e351865b105a2f3c6098c2d891e4f02609d35d14cd2f3e539935d179d230618a913e905b196c53f935d17b91aae23f84268cb7071c351865b1dae1374416465b8d1a468c17681c702b6196c28a86a30d56442c46088c30a46304c36b8c2d05c60b849fa913e985b0c349e64c1385da1a1436586e918261c0408f940306ee0b52355c4df105a1aac85f8b1b1632306e1b19134905b1aac85f8b1c8d57056c28a82ed263e044ca128019275e0c7433f82f70a1e20b4171465b85da071c0ad910b0a2a1a8c3558c1b05ee196c8a68a7524b22f4260dc2ed02b60b8c0479147227d1aae3558bdf26ba2a02355c15b0a2a0bb48a682f705c60b8433f829f0a1e20b415981132849196e271865b1dc2044ca12818900aa1aaa609d4250312014c02a8584968323ec8e0850e960f0b8c0fe85ec838f071c5838aed11a22b6a583c1c716822b8c3518ad7096243445834b418d46071c4f38b4117fe304c27190bf2815304e271872497ff0e6c5664b4195c2138c85f8a9893cf234456e443da83e4dfc15582ad10dd071e35181c7087a28345a084b113ce2ffc86889f297ff135464549e7968212c43e384c5022628a4258835d13ce2ffc45a90d1189a154c2e993da97ff12c49fc49e7853e0a844f393dd168d2d06639839b187110f621e8b411dae27da5a5c6d70b0d2d064688c54887b1a8c468843c8d571ab435582b0965b07142c14a958aa6160a4f3c2ed2851234634691a2887b279c1cd89fe838f1a8c0e388a9087a2b5c5648ae31a662bb221ec1c70d4622a421e88d1217e2a52468c7251a6642fc5474725a17e2a4221ec1c7115242fc54941c78d46071a1afc4e11a61071e0e3835f087a1c946098c4109c250b2392c72509be12c43e3836321a230b2392cbf909c242d429846ab838a4eea21ec4e3087a1c9485f84e3165e0d8c26186590d551c9621e84b109c61f1c85f836321a22cda21ec4e3217e2cac1b3c4910a610d7e63c8b4109ca306c5f8923f1815)) (q (ReplayFast.packedGroup 6 0x21b632d886d15c229c40e5938090db196c51a890706ca122c4368ef0946b189432d8abd16824e4452b4907959a2cf49bb8a628cb718940e386830e1a0bb4365865b146a3124611836309c21f1c4838c7c946b196c341870d05da1b2c51a89df120e1384a168c3c946b12c451a942b13d928d68688bf28cb71a0c38682ed0d96196c51a8907141528d651a8a6189c228fe1b49132946b23a41b58ef10b7a221c4f3c4d32265241e28a89e68cb7196c9cd93c9166e29849bb8ac68cb7196c25890d111d3295459593771575196e27083690f8d18961768bd30d061c340e382ed0d9613c444385bd0baa185c37485150c4a282c32d8adb14d64e3c62b465b931228fc51a8a068c4b221c2de865b13fe23a44838a6f147e18944b64907959a28cc53a8ade8cb7221c2de865b120e27c4247865514ca2a0c1448be094cb0dac89b856d0a922a12483cad515f628ec1b5848f120d196e25888870b7a196c8688a3f92d64e3c4f64a3586d63bc24f3c6170dd123a65e48aad271e292a427c6cb275e449c015802f097a4a4a10dc83d04f6086a351c27f037508ce2bf805b03ad071e11988e915ba23a40e382330d46213c38693a713ce134c26d82d51579279e3ec8acc91d3071c11993bf0d4623a442784d305aa135c56048e9838e213c9df86a304661c349d384af15a2130c1b18ac1112b13c416a484f85da056c28a819318650b562eb8886838f0b5442793a70e1a071a427c2d504661a8c4278af315ce2b4491f8adc909f50444278ad514762ad424782890caa21b62de888710b3134c298484f909e2ffc56d484f8e1a1a7432d8acf146a2abc24793bd0c32186c41e8ae90fcb154c3f2465ba47e2612328c0d10a490e0614483808be31a843854381a77a0c6c30c82f710790d7e14489c685ab0d7c0e382d50bae29a41198b09156a205454c435f84660d7c57382d507020d7c0e382d50466175c5678aef0c3a123c5348a35277a2aba21ec28913910d7e16a835f07030dec9bc8611038e0bb42eb937f0afe02345ec435f86be08cc57282330962434456c435f8466509c25890d125fe2a4216ac1c704660d7c2e882d50e2a4e9ca13838115a22bcc5738af7080e4e221c0c38115aa2b1ca158aea870326241c08acb28562b621c0c61d070250ac9ca8ad287034fa455d42d586be17442de823305aa4e9c35a838115e62ac451b8af117c50e061c08aad14664fec55e4381852a0e0431c8b09147e2b2c55c8b0509c20a2430d904c87030a5431c838114762b1c55a8b0109c20a24310904c870318e430e838109c2437424890b0870328c46238aa885ab0d7c2e885bd04660bb416a8af313ce2bda16ac4a1052a18e482482d51556225456a435f84660d7c21e851b26f218449538bbf06f217c457b8af315622b7451b885915ce0e049ff814722fe100c47445f186be08cc2f88a3315c22af45728651155917c61af843d0c22146c9538bbf06ba08cc2f88aeb15de28d455f8aaf0ca3124430e93bc8be34f24119884f070213460a3925e887b10f41af823315b22aac40a8a90887b08cc176843d15ee2bcc9f68ae6887b10f416ad32128560b54563443d95de2b6c2688abe86bf08cc38a93a706be2b045688add15ce0d8c26b87c686bf0d7c56c8a9125fe2b521afc35f087a50ac990443d95964fa4563435f95b6306c55f42d5880e12c42f8835f159508ce176865b05aa10f438a93a70466056c3288a6916751946339886c8467196c16a94110cb60b5421e82330ca229a438a93a714f6051c5324a7b94f6494462d4a7ba4be320c60884d189c21342328c65107364f9c50746518cb60b5421e823328221c549d3865118a230dc5a28c3f0d2a0a8425882ed0cc61bcc2a382f724be051c9d68b7094d313c415f8cce8ca31c549d382ed14d219440a38a7b18be4bfc59e4a7b94f61874176910b16e21a1c3774a7b9692310c62782a109622d6a534c69f10db0afc42446518ca227a4258886d2739194661d886d186110f635182d50e2a4e9c11982ed0b7a175c2e88a6902b620b421e82ed02b620b43284a698e2a4e9c2eb85d10b7a504421e86518ca2123c326861d0c36289a328cc6f091e19349e18c26887b27c421e84910c9a187430d8c4e887b2fec97f8b2a85ab1a8c16a8b4104661a8c16a870d274e175c21e89c5091e14c426a84db177110f611986a305aa1c349d385d70ba216f421e8651185a123c32a828912d92996176910b16760a7c15982b1022607142c085830dc65094520c055031122563288407091e238c85e89748ca325ac14490bd0c9e124430d8bf48c4b101c2a78d0b0bd6186441e82f709f20c6c3308225056110f64e8843d091e42f44bb443d94ca4fec5fb42d58d460bb454982d50a2a056c07f838118aa19fc339850f012210f436b86bd0b17050435d42d5952608cc351858b05aa154c34f86510c4a283c2a9869f0c4a0e6c5e2935d14d11896312861d112a4bfc58f4895a662290444a8b3e8c4b0bb45bb8a8a85ab162c11982d50c4a317c53d84b116a62a1c9ae8be496a72d6c1508b5296b722d45a9cc6316912cee88593af1a0e006401783850b0518961768b3b16b61a44312854f0de217b417b81fd05c6051c5a94bc190de15fa5adcb5b17ae2d7630e9330967717c42039397178220545a14a7b9886320453d8bdb14eb123c30d93bc912b) (q (ReplayFast.packedGroup 6 0x1046ec42338cfa06d41194af3805645d2273c34b006113962738b8f09ca2e7a273c4e309cd2bc6215855706961612577c27904412bae2f4820295d3165c05f4ae786ae1092352c5550d492b9613e81f495c32ed417c8b7895bb0bec18e4adb87563aaa56cc51509760564355850e959b12cc2578c5c955b2ab45664ad585f62c52569c03700e5270e4d689c305f22752567cacf250e2662273c4e717152b462aa860724c21602352c6a50c05128e23c84a2959f0bf418189ae8fff01743ff4acd970e0c0c5944acba2a20622563c0a925812ad6157834e95672df41818b1c955b0bf417d8b16955714649994a9f820604143404a9989e21aea549c5d10d3e16da546c51b22391a9635285550c1e181c240852a95170bec4bf46a585e6183c28c86c70d0a34f2194ca8d06062a7a011c2f30aaa183c10886030652008c0ad8d6d05c5008e2aa860f0422180c3038481156a1094011809105e61a945458a988d4b155430782110c06181c2408ab5084a008c19480910d4a0bcc5498aad04a52a4e179809d02fe37f417146a58d4a0ca434285550c1e0844301860709022ad4212834b05e61b1c3748719066a43946da8a9304a51a9655a86a50c1e155410886070c061204212868505e6146436393330dd21c3c01180910806186455582e3028e2aca55ac3290aaa183c108860311562ab613a92468d4b155430782110c06181c2408091084a008c3528aad04ea0662556c2110aaa183c30186070902109417986a5004602441298a9315570a040cc4a9382ea0b8a352c60f0aaa08443038603090210940118a930d491c16382868095270bcc545c09d01e2094a352c3290aaa183c10886030c0e12040488a990d4a0bcc3428719234e2a2c6b482e295170bcc0bf80d304ea094a194c5550c1e0844301860701221a145498aad065208442aa860f0c0e180c2408a8b05e6024420186190d8e2aac212802315322ac4171814701a60a3c129817f26722ace55984b309fd2ace7de8c8486531a1454982110aaa183c303860309022a2c194867301220bcc054851b231e22ac20d8255224a4ffc87292f70ba615ec254846495572aac10885550c1e181c3018481084a0d2c2bf868d0b7a1a9a558c30701a52aae3428a930422155430786070c061204545832901222ab4555918f0836113c9ff4aad95160bcc0ad851505c644949848dfc955708442aa860f0c0e180c2408425069615fc2de88c0953318cc0694a938c1e1b1c28c87168653024417982e505be056c18380d3004610949d3832911552a2e179809d0522094a543c15b0a1d2a0e1158e24950340a483a864920f929f6062831494f709cc18a4a77839625b2538c69f14e129d60ca81c694e31c4c2758a6f8baa1aea532c71309de475a531c2fd24b129461b5836917dd293e0a384fa949b0c3494882de9487044c76d455da4160c6a1adc55d1c95086e26e8688838f0d6c0e38a43043623446304a438436071c1ad8ed713f5086e1ad81c70436287a51bc4e3283a1f1c2b586ac8cab4d4c3278225115d0aee12d82ba86b70d6c10d865511a2086c50b48f5895e152c51a465591ea319a1add3bf043619541ad48f58b92230634686a88cab137498e435b94e62b8c0e591cf16a9086e10d835b038e284210dc35b04362bcc5b2937714f9125e17b923084370d6c10d849728224f9c4608a80892f0d6c24b865511ea2a045ae8a4291eb4f9c460cb6926ee2bda32acbdf25fe2c8224bc35b0a96086c32a8497146e29dc52184b11469125e1ad8655118213c487e84971581230644385bd271e21b4558465595ba29b49bb8b4c8437056c1ad82ed043620b432a867b0cfe065c8b382e1224e4ebc18381fd19c60084069848709064d3c30b88ae8437056c176821b0caa19fc8b382e1224e09e446046178c3a23d210dc5150d06071c17686cb0e1a1ba410d86169497072c4bd4a3b86d628e626a9132946b0a8434d86629467072c44d435b83260d6a483c2f7028e1bcc1c0c65909f50d6e1ad83810a4d22be2a585ec8cb7152c30e85ec87030d6c0ad82ed0702195628a815b176d10562a78a1a870319fc62a4375882a14aa1adc2ed17a6071c1ad8375070227344b9886d0b7a2d021c0c3810caa25a4298c49109b614c232ac289092e12442e58654892f072c8e7899a8703241c24b437586ea2acc5618a3909220e021bac3750cb628d44578a32946b21b432dc5cb1305086e176815b0a46196c33f821b22de0b8c048830d01fe4f3224bca51092e292a483c1cb0562197c150856f0b962c62457ca3b14623bd451c486d8512496417b88af1079213e2e58968892f292487e8a4e84370aac16b821a891709ec41e437595522ad455990fd15590d6e24581c706ea13c41ad815b028e221c2de852508920bdc24b92511415125e18e9251149a4e3c5ea435b89e2221c2ea869d0e1a1afc341835b25690dd61ba814702b649444c44449890e20f21bac70d0d06122c95a869d09e22d0435f85d506b71124427835b019614921adc525055a0aac23f835b06ea0df488d435b892e033c33e867f0a36117405293ff072a0d6a427c2ed109d1126291865b0cfe45bc20c844308920e8c09e83f88cb7148c1769167275e449c170802104f24f32312c47f0a49127624b849c84a301b4128448b90da196c31281c713be27b424590f90a61) (ReplayFast.packedGroup 6 0xc5e06485bd011e02347318309062e19cc19288489c83022c00a808f004e093472081dc9c871844953837b16ed3906045808f0c264fb271fce4127e638fc1128e42a7e7089c1148e64a7df06f49874b198116023c58c53ed85d6094a9f0c0c90fa60c3a428c091011a19c442885110a1d1d1e03280db0e8d398e047808d1cc539de047808d05d60b8a731c2e905c539067208e63045639da7eac6a10ab63f529eec29b049946d630891b4a7b700bc01682aea40718442bf493d8aa6480a49cc93d231a24e29eac27301a526fe36289bea79315540168211055a233c6fb82e50902057421253c7811e02446fb42a784220bac5ff825501ce02b208ac2a7022a0aca9c8c68527214ec666a93b11c594f162408db4a787495c44c53afa75e2b8a3cec3b3077e1e729ddc4170c014ee608b890c8f3b1e7470d53b18766386a57cc5c90b8a2be29d7c36b15ad4eb62c485daa743142c292539d81be03746e5539ba5e616ca0f5c1a703d54e5e23f84870c01371602d8dc507114e569d98a10a723090c0ec53898cbe0ac29c0c96d0d0a4e829bfc6850d06178a838c44501d241c23cece0b00b64bda267c79d034e0974267537d84d609746e95379834e4db612e81e8a6ab101403b534d88960e2a96dc3fd07fe4b6c995c45322c94c861e883db1c154c7e06f8be0a62f256408b8c66a60f013c6a652f78d0a3532976c117122d4b6e07480e307fd31e60228c78a58f1b7c33480cb16e2149295dc60f255b156c30152a59fde3dbc15c905697730c24224883d05d21c445dc52958ab618ac301529185f242ec18d81fd26d94a1e2a58184a4fb0be418d520b880644ea457c285115d480e77985baa3e70d5c28382c8a3c747242dd51dd841a0b928ebc6190c993f5631585b09cd339a41db8fd49b7300646dc51c984fa06ea8e0c6130b01117e386845f10792ed62438bb4a37f1a8431585b2804300bc013802100320bb499751a3a11a4a020b0c5110a3205828d0c341081a4b6c1b74b5b80922d6a8cfcae9069602fa286c6cb0a1a449a8c7c60f04220b8c16f867d021a0cc4303454d8456003c003877323fa1ca45fd81d10a9a0d842b651878c22161a5f2c08f04f62f1a5c1d0510b223f8a0f6c26903d92c965f28b8306062c92401c473100545d606b8072a2d7121c31e516784f608828a6c47707410e061c086ee86cb0d942b64df58c7e37d4320513f803601fa885c427005a049287ed0fd143e16fc5125105943e4ec44c950fd8b92171450d476d807e08ac3b68bfa8fbb1f740694097806a025a87cd2930431430e23f92c6a1634a4c670508da4fe0a32838c475094941368c58b60a09309a43db502d87a2491280bc34508de0e4a805c47527dd401e15482cca00b021c0428edc8eb7098c3ad475d9d8e3ae475d8ebf0eba3b0255ac02f005a2ad27fdc08704b608948b54fb78f2a1d027d9c04d03ba075c7c7c6130afd3d96179860f15553c2607783f30952211c250847508c53bf62a985d10b013bce0dc8277235d3ba623e835107453b9e13a92d521c931961a586aa8ecf182c632475b8ece1d6a770c41d22dd394e13f81f89c9709fc94541df80b61d940ef4e258dae0cd26ecc6d70b0136be33d850f06b21aaa6d3c47f084935a6363860d23e5237617b88dc9acb16bc1fe48af8a9622bc2b74d3d80b6139a699c44523b934c638984eb0d7534b62cd858f20d5342e12e8f649a0f085410481c699c7023407991c8999f061c9a64c998c2a0a52645c7830f4d321602f92ac9907023c045824d0fcd32062d48d5e98ff023c13b80d2843b0f0c21a90c28383087410c81c10c0131f608383308ea300dc3a84c7b86560c843744c79867e0ea4260836c98ef17f49584c6f81d211d422280ad00361092632c5550c0531867f682b920a9317e06e807298bb156c4674c578cfe0b8262ac0ff089e14cc4074c518ce6056c1769186989f41642cd905098930bb41704c4788e6069c5f44c438bfa109a61fc14b24a130f608b8eda98770eb484e4c378546198a619ce6d0b363a2a618c03924fa441215ec2a905f20af2457c8af038a07f41274c1b85d6467a549c55300da01ac54948f1919e08449d148cf8c1e4682227c44f119e13544784a8d81522a32543c515150d305630a918e97ff0bac6b24bfb81b23fea47fc60d11fd2fde1ed8f8e8ab3184c2ac4beb80c246fa3f2c2631b4d117e34f87e488bb117c371845c97d3166c696809a97c30efc01d807297b701c400281e897b34ee418f4bd785220a3c0694bd58d4218dc3854bd3822e43ba5e4c05907092f1e0799222949b1c2c13d8a4d05c604340b04bbf8b8a1a9a5dcc33b176b09d42084b9f8616034a5c3c23506460b8a5bec09d25d92de6584829696ef022c048846296e30234048850e95b73f7c7518adb1d692d96338867302212d7617680c9062a504a5adc0e3015d2d4e25884c6885710ac05f45598ab2074c2c04b4da65608825a2c159023a0622570cae117d52d06018815728052bee5d28afb16fd2cfe4c3898306c6261259ec22506352cee0fe8de2963b0234047912696333b9c8028ef304563eca273c09109cd2c5658a900b1e1208a47e04b15962a08941158efc962b3ba41138fb6953b0be454e4b0984de09d43014b059f963c5c115902895a315542c08ad11603016c2bf4afba2fa480c1138b9895ef)))) (q (q (ReplayFast.packedGroup 6 0xe8c1aa8f38a88f2b8475c80f7024550ee5708eb901ee063c0914da395c23ae4030943f01ee00b4a1d827504e209cc1378ed51d7e3b1c760818f010e368c8f394291d9e447c1ed8ed30b1e07bc8bb8761221d50ee00f802508214926a1d92491da9368e90b8da303dd511603c83a5223d510e76685891dd151063818680a87f096401591af003e009475f826904ba3b1c7618d1f1d7e09aca1ec4871da936fe1ed8dbea87711b423984711d9e3b2c76680910c4d09b6236826d23cd50e676294379d8e063c0968eb8a20709bc88154318b1250c2911c2752445001e3bd91990f3e1cb41c9800700ed2bae1338aeaa86b3e1475f54339daa23be4778ec4a863166c0fd8ebea85f3b0c769942d8c8e3b52a15c7b1092950a606f941ca20708d48815427a5260882a12c55b0bfa16caa11c0dd2839507e06e9280a83b338471e52ab87de4aaaa0dcef3010e3b02a0cc235052d4fee036801d01a609cc9fd51f381be32120b3c50702ce47caa0ac4cd02823b42a09d2391d79504623483410819502e13f84850c7944fe9fd8ed4a1b70f7489f90daa80b191476753fb8c8e3b0a9fccf5705354fd61d283c5073a0d2476453f384e23b0c13f8f38a7db09341128968a7a306a413181e8a307460c03951a39be23b526acc25b044a468c6ac924ca73f457c75e52f781de3b3c0768ec307c24bda9c5c06701da034a9c2c3b3076e3b3c9b0c5391da10996043826523cd07b605b80bb08d611a42368ecb1d9a3b540488ee9176a07b4761534d88f61c2429c852aa67702dc05d925501e211ac234846d1d863b2c7668ed503da3ba2912c34f24494bde3258ed2a5cb192476152a781d6495471e8bd1254700e470b5285824a3ae28c3c02f223d430e88f80c700fd402e2668ed09eaf0ccc7624f398c923b52783c6491d9d3b7e3258ec29c2f037c0394ce1827a3b125e8c3b3075e38f409f8ed0975f4e1403f4ba388fe47ca5c3c3d705310a4e063827905252e06043933a96e7191c7694b2181c209ac589c3b31005210e220900a8ebb142c8954009831a142c75d40018002002442141ed8b12120c03685af0b463afc769825d003a2c8427b80d31d9e03ac71e83cb0eba07b4766475d811211a496941ed8b463b4c0758e3d0b5e3afc2c48cdf19ba2dcc7638b131d721d7415c8ec903da460c89e4b7389061c245abc19f0a552c862d18ed30c6e2c82592ccb31d992c86241852b0a7e2c923aec3490b5e337c66e81d716ae1aac8e885e50bfa17d4590875c96af01b42d18ed3003a2ed47618441164b192c7674b2185021c2463d831496270494085810906a92c469728eb895c304b476242d385a60bcc6704aad87aa3912480c9011d460ecc84d4901874e0eb475848c785f626d2462cb25175e0be45b948c3964a0bf417d8b12914f2ab4570487b96420c0c5c0487790ee3d3421a8ece90ef10dc2188ecc90cb33044168cc88e9b1a143a64833830220ca42ece391c36166c6ca485380b60e2a426c0d7254520ce0288120905b0154342882c90630164090482d86964d323b2c68500321d92414c683105227e426c8a1690531a0c26a84dd140120364fd84d9143d202624283a2900b20142c785911c3920166cb858d1b0d1fde22293568fdb1a0c1608dec8fcf015497b47df89de1aea3ebcae7084a4f6c34047d18d8e1a0416b86068f9b0bec17e8b108d131f5c06945cd96ae2e8c17c8bd0888f26049cf89cc887339348fc431787660e9c75242e781da0a66027807e83c70ef485341d7888e140c8614183803200bc1c4401d862e3d5c3448183278e007418b80c9018216f42e2880d080e075c0f182990d124f1c2178a7508720c5c2e285bd0b9a154c41882e68b9b231c43b8c3d0fbd0b9e20384f505ce1a842d986191dbd10e6414884d05121f42173c0c90052009400a808f011a2d7418a938b05ce1b9414f9361261d078e06580c9011a4a9c1748e630ce619f441682f70c7e4f4443d886512024a140f185b283af00740c1880d019203043fb829703ae07fc3f341d78d12101c048808f2192191c8044183803a0c5c00a80270b7a17342e2880503ae18448c3930f06f6229a00ec01d1186184c9e3868901920304045808f053623141299329117e0bcc1ae8805103a101c21c8015004a0484048864b10121f343f681171e71007646186130b7a23140c188bf0aa6032c064801d01820f4c3ee885c8307184c045808f05de094c12a8853117e154c34280c9004a00540138833235e21741eb81250305217606580c90122023c2db85b50d42385a0c1c14503060482429c2ef011a2e1c3e747d18122022c42e88530fa2101c04a8f0691874fb4400480da78e2072344c80d062e1a2441a882789b2137446146898a3e0c5c404882709b21a229f6c5cd062d4d6625784d9098923164628316911707fc048808b011e023404a8ef91dba101c0a5888aa5a314644df52a785d22c7286ac61521a92c668d785b2960f024404792d0904719cc33e85b08fe7385c302458b8b7a0ee49ac431790460c5c06485bd254e1fcc3fb8b07062a162a583d2a70b7a2c1a2c5c08f011a0b9c17186730db6162a3f9c7f305522c640e282b10fd92c66064831705860c3c3fe87f305f2030414d8b1919054a9e2de8cdb254e1af442880cb0a594a9e2de8cdb01961c4c29543178b7a0c5c3e788610ae9) (q (ReplayFast.packedGroup 6 0x1d7c76a806d1c063b04133812317ee10bc51581ab052e09cc1968ec7088611447668ec908e217a41a0840d0f4a1e9c90b87830f6a07bc10383030c5105367ab814c894b129409184a90e2f185438b414da486000c769814d24923b2c6708e3d0f323b345898ec9075a3b2c0018ed3249205343cc8ecd16263b2419f875f0fba3b52589c3e50ad11e667658003029a1d7c76a8473249228ac1a2832307261e648f7829b052a09bc1118ec103562baa3eec47317d2311c0d58ebd22063b02191cce11c7a0e941db9361095105369248ecb14563b3c5898ecd06463b040478e0325e63afc93480691d72338471e87dd029a09a470b47dd831e385a191cecb14563b3c93987dd1d7e0c8c5708eb88fbb492403582710fb949ce5898ecd1d963b3c9399243a4863afa939ca2b19c238f4966879923de06ac131814d01723b1476a943715d609cc9394b1396263b3a934d2fd1c052c4e924809125e63afc7658b1328650c8e2358ce11c7a50a402f8ec506463b1ca1b82b904ca485c0f7524981a24fe2589c26b19c238f4a148b12a3433bcc91c8254865b337c66e832d1d89460e2f487c29c2f0c9c7634a2b8c4e3afc2c480031da63d5c05c8ed50b363b2c515838d1c2e3b3c5fb90e308ee0a54091911c9c2f3d5c89080031da63d5c05c8ed50c4e3afc2cd8ecb0b1228ac1c68ecd19c238f47608e1722b23b2270bc5e9091211c401d83bf10ee46842b385dc9457000c7698f5701723b541ed83d51d92120c0368e031d8216247748ecf08da50a46708e3d1d9a21dc1a085e9081a1e943988be08ee3069c01c8e170edf07443b787348e4f186c51546278b123e12001c0030b1250d4001801d0b1e164476a8ecb04a309d412841eb83d602de01c918280073b1400180b7019a49a205bcce11c7a01ac75f8069016e3b1c13488ee80071dc476a801d0b7a338471e87270c4e3afc2da92491c06034c760800323da4664396807919c238f41e283cd1d9208c61188ed08c4f1dc476a801d19c238f497986271d960ee493a8ecf08ea3b341a2913f0f3e1cdc91c8ebd007201da93ad42924ea504a313c271003a189a393c727286949d66708e3d0072458c23f8ecc8e4f1dc476a801d19c238f413592491c06034c760800323da466439692751d9611cc393527599c238f49fa8ce100f238f2924c26b003a338471e80d108ce49243938ecb0c4f189ca02472787721c9a924cce11c7a2b8405b4771803a1dc286dc0ef21b5488e1379418a347120413a938a9b2311ac1d38d90a01702ec26692849623508c6a84aad9da6168c76a48ef9d72063c58847e58aaa16123bbc03904c2508c40180731d7e1cb4035877d04c248644018ec118fe3afa3afc8ef1d863b4c7628cef1da203cca11847b0eee2ab4760872d0efa1f9475f827f0ebd33be079847b25552ab66708e3d08f601e41e183b71d923b2c2d18d5e8fcb46648f68cef0b1204b475c82b91d8e0a04192863d0bca1f923bbc0f308f6023c13d8be51c5601b475c8ecb20160fbc9a1475f80d6169463f928b0c7a3b0475e85e524311cee1a48aac8247129428b84a8816f0074a118ec328523b3c03780030c4e1cec76540039c7a508c76180b704ea09c41378ed51d7e3b042c791ed00063b2c1dc8006800738f45708eb928463b0c1388ebf04e63b1c15c82751daa163c1378ec123da466439687770ebe50a476780b50246000c03b83a5078a491476451778c1e095a3cdc34508e246441c9859b1d7e162403287a10efa022405d91771d821e6c2f484f523463b0c13881f5034a081c16182c722a23aea8d1c77d284648643db8ebd031e06349458eb91d76034499381950a4945de1a28471232250c41c9513f877248526dfc0f52445349605d8027002a00a4048801d1d9a3b4c2378ecb0b460f6c96c40bb81763b2c3b0cae10e773ae4a0a8ec48b27121c384873a852711fc9d040bba27e38f43b0858901762b8475c943f005a45dc75f82b91d8e3b1414980b503163aec241832524223b040d581e923321cb4a224293a2ee3afc016802515c23ae405d82b91d8e50fc3b085890b2644fc71e91a31d8a36fc76183230c4e3b3ca148b811d82484475d80851a4a4b4c0d383a51d7a0a4c88f4dbfa27e38f42c987610b1250fc01694231b7e121488f83a500024b4a6dfced50c8e3b4c76a802d0c9236fc76751a384e609e47618ec128462e028bbc761005616bc2d48ce9285d44fe05d8ae11d7200ac89f8ec705723afc8bb91af07ba4fcc767513fa2ee1d8400f802507320f8497b8ed301a60a04139913ea2ef00b400b90c28b2750742c980b708ce00b4a224593803e164c0f68ece8b2700b4233911f01760f6c76985931d864cec396919908ce1d848bb8ebf0b5e50b28bbc7610b1202ec5708eb9003e0ae48f68ec7246a3b022c9cae11d72007c01285928ec300b470445938b2603d476392f305723afa1aac649234502ee241802d223e0e9405d875f0e66338471e83551d7e1d84761942300f132066408ed29b470f6c1e88ed324ea3b223b0c02b1b4609c4924435599c238f405d875f0e661d848bb83a5287e4fec1aa8ec3016e368a1aac3a5287e0d5403953fb98be0d5600281e681772b8475c802d19be3374a1d8ec7288e02ec0c58ebb021a043c1d1944906aa3b3c92a8ed507b64fec76954499b463b0c0168cdf19ba) (ReplayFast.packedGroup 6 0x34d2647d3db06a51d6e0d5875a990b15e42ee4c818c1a4ad263fc30916251f9630587e4988f13544b64bf780820db47db809897d34e242b74be187de12825e8c5a51ca52c4e388833b08e32ed4385426d88e209b2588cb11162627b25c0c353223d2dce13e830e964b00ac0179421236a0e22590cac315760dac55e4b13a5362c441b189de96233c9494d4ae180aa383a563c4650a260b2422e43718ad601dc79b8370955b03ec3a8475583561d546794a2b9baa068a477c57f1c6e155c9a5481d81ca206e02880ac90030d4c1cf47f18c0e095424092ca8fbb1f742df85c713bd1f764f085cb1435099e64782668f6b183497a47178cca19b438b47a785b63b623cdc60f04220bac12a4799891e19323c1c475088a10a23bbc09108fe034a3b4c49b21fd1d8648083bf1d551d7e39c872d113212348ba474b8c2616122d0c4af2589164e30782110c0d141620e8e3a88a3030c8a780f31a7a1182221c60d0c2a071a1c6c615158d0d5614080d28647112c9db4277888a475400d935e84db0d0492042679e3a3c12118c05509cd07b631c86410902181a05dc4170007183489d4001800600040788ec304be3b1c1308ed501763b2c80585931da102ee001825b1d82098476a825d19863afa001c0010186000c0f692548007000413382310e5a1df45708eb903163aec00182771d7e09b476180d5018a338471e80bb06aa3b04191939e86ab49e40cb9210864706a46ac4267800609dc75f8323000203546708e3d00be099c8b443238002031405d8cdf19ba021c04480851d823b3475d81b905b6483c86691510c1e141463d830e84ef000c13b83251d8909de1368ec3000600046708e3d24aa09dc7658b211ada3b5213bc00124aa000c3258649155a0d52118c00124aa03546708e3d17c201e47648bd1079208c4765426d81e20002001c00101aa338471e8ae11d723b1c0c7800326323afa001cce11c7a000c133c0391d7a06c40008123818a46ba001cae11d723b1c0c78ce11c7a017c00080d502461edc39682671d92031492a81bd00063af2133c00119c238f498f925482472b8475c8ec728363afc15c87f0801314ec149400399c238f400080d5018e01cc9538ecb07963202000c00104ce3b3c3b08ecb00da000c5708eb9031e062c7638ebb011a37f479c400184ce3b3c09187611d96000c0048ebf04ba338471e942304da3b2401d83bf190a0004044944284db09dc760808f02461d84765806d0006002475f825d19c238f4a11805f069209b48f380891d9a11f4069827b1daa0c8c2c48001065b0e9465943238ec23b2c0448ecd08fa002475f8d5f1032163c769426d8ec23b2c136911f04ce3b3c3b08ecb0006121479c427784ce3b3c09187611d96000c0048ebf04ba338471e942300be021c5c091e70b121cc498f8ec9069209b496b8f3884db338471e8003074a2c42133c1230ec23b2c036800300123afc12e8ce11c7a508c02f847704ce1d7c00e80d304f63b04043826d23ce2e043988589227a438c764426d84ce1d84765806d08ee1d7c00e80d3050250e2133ccc71daa1d84765800307b62dca091c7611d9601b400180091d7e09746708e3d2846119c57088ef1d8e48d4760826d1d9e048c1338ed521c611c47648ecd00760e3403883db0e5a3b4c8cc858f23d909b600180091d7e0974a118ce11c7a2b844778ec70ec23b2c036846d08d23b5476680911bf9099e3b08ecb00da048c76a84711d9a119c00180091d7e0974a118ce11c7a2b844778ec7246a3b042c491ed196646643968da28247000c0048ebf04ba508c6708e3d15c223bc76387611d9601b46928dfc8013000c091827f1daa3c1c091800300120e9413b8ec1010e09f4763827f1daa0964a118ce11c7a191c76983db07ca3b2c7648473007601cc642872d031a1e6c75d8ecd029b14fc1494009824609fc76a800316e600243b48eca8013048c13b8ec1010e09f4763827f1daa0964001942319c238f402f8473029a099c76688430696110486c85e50ece0e1c004805b0e963af43c1921884cf048c13b8ec104fe3b542f4814d01a2000c6708e3d04ce3af4191877684cf06c4913414d99c238f476483ad029a048c13b8ec100060a147bb93ed1d790536091827f1daa11cc13b80d10006508c6708e3d0b1216840f8814d1d9a2c4c3e28ec8829b3b54760828519c238f420185e90c12278c1d68ec9244e3af4126822512ed048e03581231d9e472c7668267029a3b2a133c1231d9e01ac23b80d30052007476985a907b643a20a6c1231d9e01ac0018ce11c7a11e463f80d31d8200743af8ed50bd205341d287771d7a4a2c583881c829b11e46708e3d09524e14400412380060a140918edf1da5048e00181230b4a3ce2091c003050a4b94a1e8f1e80073b0c0018ed3029a048c75f85a91f09048e761814d00da048c2418e0282473b140918ecf1d8605340368a2b00063b4c76091ed242e09b4133848301a5099e76080911036099c766426d9d82021ca148ce11c7a017c13a82731daa3b1ca1b826c84cf167c2d186091daa17a440e41239d86000c769814d08ee0cb475f826700da380c76081ab07b612a4091875f1daa2fdc51582951932088c221877323de2bac5924443852a337c9e88ebd04823b1499982c0865b09c42d48f1e84cf000c769814d08ee0f6c66e8cdf094a))) (q (ReplayFast.packedGroup 6 0xc34319870a8fd3183c37445f18c2243fa227c5dd110d0a2e0789120849703d4979401f8ab6183c3048837269d004e1258013057e007c62a428784d64922125c0130326207c00981a1100e203c125936a81ff183c30140cf85f22cf485d40c38c362642033c2f30185004e0338013032a03fc16040c38152185412b406985e6184c55540678fde092c76d87e880bb1c3c2f84013900e0174009885f1dae203c00fc7ff09da007a009c05d0026019c4078ed7103d019e089853b282d007e03480c280271fe402e87ff019e0e940348067003e0514009883302d206542278e8f1e2e2f6467340cf89da47e440740cd98c23db2061c195002501b634f86be80bb1ffc02e806b89e234fa02ec8250fde1fe402e85d5019a0c54067864101860a6c1d282fd00da01ac033901f20b241447438fe3050e0a2c401405da5b2033466d83150ff2017488b8cdb00da01ac43488ad11420bf45498d431706229288bccdb222e017443488a50b7e350a96cc7bb19b64c22347c68f0d51350e03580692549290602c8a4098ff1b2c3078211237a0b8c335867d0dd2350c46742dd8d020b7487c4c3b85d20c24a008c7e90472e7c5894317862e3acc61d90a88d4719f433986790cfe16dc35188229847308c1658a5ca5af1804303827b21f1392617b8b12862f392418b8eaca5a73ee435c8fc0a57f0dec9014b4b8bae2d2c2eb92b98d7619bc2c14a6d89ba136453652ab9bfa1ddc300519b809601fa881d3951315430e0a5919ca15b02340694f019eb237b2070d0ad1e2a038478050ad81b2036c81350a5a18600648524f59a15a17247ac50ad9e4e2792852d1af01a2447a821c3d722b141061c483850c224c3a0f1c3ab03c504c685090ad074e42ba091c1b1009a04c40914ee58106022477250358a0e11fc5734f7d85d60b7a7b3c42f084d3d861448908826304c47bb457d8c421c9a098c1310afa3dda0bbc1770a493c2e7b58f0b1ec115f6026857c897312ec25c4f0b8c923dc225cc4b900611ea683e8649205104c609881b1009a07742a98fb28e8f19ec881457d8362466a0bcc6150ed104c60988f7682ef14b4387870a826306c4953812b03620fb403391af04fe0964068915f24723bcc098801d009a1d344378f7d07ae4aac83f83ed0aee16c4350931506f615f48cf858902ee3adc322864b208640d43a38f0a82ef04745b2819502ee05e40c987a88e8f41047b38089068a063c3a3507f88d611b423490a49efb0fb409e81b10262438491c91af04fe41e4323902687d725e414489d2826343841f5907f1efa43840989076a0ff1dd491c813d2056192483f52ab86960dec3b3842687d70fac1eb92ab027a41aa955c4cd027a41ea953c04d03b9432e86580d1095145168a28cdea5473d8c4188584a53713645df52858b261204467527980a6077293ac1ab04c6080a939c60f0ac6083c301526980e63c9401b8000a4ab0bac1088d4a9887120462142d1811e0b42718c3b31a15129607a8e3108f6129405c524981ae200a922c30924870ba416f4123824601fa525ca4b132934b683f8d2d1fdd49062b084230c1148761889052992f0a5481344a981ea12a238fcc970e3d3bde04380831ded48461088766a41f19cc33e85b2a37f11846a2845aa34702a430a934a8b870bcc48f43658b8615241b25195883a000a8c7cf7306f617828bccb09219545d6315913a9e134384784516981d616628a7c481084944f6045824c8027004c00f806722794516317913a978315645e050078296401a22ac05b08a944f609081449b93035c6e44aa7874a01ca54eca9d154d44e617c831ca20704441ad50e3a0a6407c3249058a1a726f45e9891a82cb03640b250c582120492853c4331099424618191429a4b156c6924ebf99023afa18bc3b1062d402e175918e96fb0bc45be500588de44e27dbc43128213d961e592a29003199c40041cf81ea073a38bc5170e2d3d7e2d7940a975f03b45d74f578122468a57dd19515f52ece0458bb29e73156c8df4f378d8e3d92792c03522e934ce23a8d3298ef120463b4f1f8dd63d7a5aec02916b920760c0881c9c6f182c71b4f1d81064012783c6c70d8a19b433a86390b6e1214364912b257e02fa782c0e926553b7e86285e2949b0c3452642138556084a5a0c2ed16813b5634f92b89da703748b14b5d802a2d7237cc5130df13b46659924508c13b3e07291648f9303943e44ecd80ae451204bc227012d0e1e02a834b08960e1a2b4c4750ad13b2e2859178920309ec2fe91968ec31d8448083b7075e0ea475047618ec23b2c1e183bb1d513b2e84883c91d391d863b090929d93434c83348018cde19f433a88009d8f145c308849b06f6116a762c3f307da32fa761c27d03f13b0626c9132977f1a2c5df4623850e188c3274ebf838e3af630a92b49d77159c2ed45c18b821a9a75cc6210c9938f634f931525e21dd49874e17880236ac1ff4e0f8baa21826d1c44d0d55356628b89be89f7052c27d4d35861a0b8a64ec615234d205e34288168ec31d848534c9b8baa4f2a1e7c491079d325e30e8621192d1c7e64d861b19391536289861108320de423141cf88f612a201fc1a700c608ac01f80830ee615348fe87290e3e102408a81ce9a4b18ac89d86090c1e20da670c55b0abe088266fc6070c02337613d86409987021c90e4c998a86) (q (ReplayFast.packedGroup 6 0x134c44385bd0bba275c291836b25923bc42a389e30c5620f41878b7304f2490476a44fb8b42275a1acc01f06b2147c60e84df0a650d664ec84d9263a0d62258c51f003d0d661ac8c00859b185499c401f803e1b1432a86830e1a17dc1668bfd1716300455e82bf19b612cc2de84fb128243542588a57271e3012258c2f10a3635a2166c5f70caa007c16689b10962303455f88cb14b112c634e8a6523b2134c44f819309620afc66d85bd0fa61a9c3eb82a90dca216c3ea868c85972a3c15482ca913f14cc60b42cb94620b2c4c847d780261a7458982f719b616f425886a705521a3430690070fab1a6c27c91f7080645d448d46a789f624aa346c2a90e1a13ec49182cb12950b362fb86550e1a1a0c00f86c505de435434682cd113e1c3434186c521aa0bbc34e84b1057e13ec00989270faa2c4c17b84f9125628d42018de30a8e152c0fe8e3b12950b36009869d181a228c56189470546052c16682bf1c911a3636286830e1a43544998aa11eaa0a8458545f793b2195400f85f713621a344ed85bd110e134c3e3856b0e92260a346c6c50d061c3435390d5177a297459982f924b117de32a801f13621f5c3468c0d17762afc52c81cb17c64e3c30c8c110c1a17da346c4b10d1a22945248aa903962fa2452c86d12d11a365de8a5d158613e45f182a30806186441e82f718461a346f147d78d8a1a0c38690d50fae227e55f8bd312851f5e362870d10b61ab634190d512251a9e7268ac31db62cca346c1fd0c1a181232ac9d905a73d6416989e48597152c32a82cb0cc6186444f45f7a16e15bc0fe85470c05170630a80a904a912b6457864e86b33d6461283590d59113e20388e686b31364612401f93ae276c1cd801f13c50b4e34686a6803f275c4ec801f05a60d64256836b114a12b41b5801f05a60d6422744ad803e051c92f8c0c86b31a7434186c50ab63b64917868085a712b413385c104ce2e0c454836b2626303c61484b109b2130a00fc6c505a619a4338867b0cfe0d6481a85f70c5645d4692801f06a6120c76a45f793ae27641ac89df06d6297c452435986b212b62f18fd51e7214f4692435984ce17041338b8305a612b4456836b2626130c26c8c2885a70b4c37183590bee156c8ba853d0fad17de4eb89d913be0dac452835914be277a1acc2d30dbe1b6437186c506b21a842ad862b22ea1c2c29e91e286b3099c2e0826705a62e0c2ec8267070622a41b58fa1114a0dac2fb814b26260d62452d313181d0d664a4851909423064247909c85a71b1416988a50d3a11fc1ac47d78d8a1a0c34e862b269e472441e4359884a0d6434187d6914b0b4c29e88a50bc63f52452c2d31556099c5c184b1080613e2169c2d3137e229451b8bef17da2c442274a378d8a26fc3868a37155626fc52889d914bf0dac227c44f09a61f1a528c69d137e29745288bbd23b2299426987d9182d29463ee886c946f1a0c30786070dd2151c1798a3717de2e245f68bf317ea2aec25882a324f528de51b8c0d17fa29442578a5e946f28dc5628b8b18062af415184b325b92b16258836b14bf4c4c5628949022e131a51bcb911802308456184b105464b72452c2d3137e099c2e089bf070622924dfc55b0c561822452c2670bb222b45c1836b203a3e842fb82c7210e1c2430485470ad917de1b58ec1172917065fc8b3d17e90b4e36281fd05a6297c2e086830e1a1a7441e92930c6617dc2fd82190dd21a04179829f114a2fbc5c48abb218624fa452caab114a26fc56484b106d64c4c27d8b92937f25044a484af24f5229651b89468b830b4c52f88a517f22fb45f98bf50d1613642e048a585a622944df8a5f8d4218ac9f89174937f099c4568b8306d64c4c2b88a5f03962b12456c8a9180122960fe88ad164222b430791751556183c8ba81fd114922b630791750bb2099c4568bef17f22e245f68bf3127e2fd425882f30d1615244df8d4f253237ea4dfc9bf1c8e2fc2555cc0d17fa303c5289312915b183c8ba8b8d0bb2099c1c18aab11592e362e182f312824a6c4a44aab8c1e45d45558b83980e300c59ec68b0d512aae30786c506d6382c37486fd0c02151c96448ad8bb2099c6008c251842251c34582f3115a1b543328e271c161c2c21891d6915b26fc7238c1685a707f436282f705a622b4341869d2162183c8ba8aab16432fbc5c490c315752aae5908c0d15562ff2590ca3715562b265c590c315792aae1b593131726378c5624a379722430c56148ad85a607f451b82790432158c36287090c021b744564a3785ee28dc3079175114a30345fe8c0f15270dac98948a5914a2a4c8618b8a952712c408b93931153099c6128c210d1622a251bcbef1712052c16742d384f21b1416986dd0c1e22b638390f891533094353c4d90d4d22965648abd16423b02169c27905a61c240e042d385ee07f4362820f114a1a0c38686e905a624cc6f18926914b229433387090c01229610782f703fa1b14452870f0dfe44ec4548de317222e2c5c68b8f146e2e52454cac911522efc56248a58dd20b4c2e188d1128122861758c7e910b19f46b686028c8708449d18592816702cc32180530fc921a643482db1dc121a6306841d0a0a18142ad8df090bf121c295482593ba13544ec481f85da4bea407cc1716624ddc52d480785da471a3ffc01311091fe63158c5c8fdf) (ReplayFast.packedGroup 6 0x30a6614858f0b2241b2614cfe70b1a3fc2612c01b073d308e7f383b31fd530860f68602983303c45bc4c17982243940f6856122353046301860501221ffa607d0a121360f2c7514c0d9cd63f641d98fd698170e0c4154c07a26a27f2114cfaf1dda08a47ed4c05980a39cc1d78e70980b0edc1e48ff6980739d47fc83b31ff93006232842897b7037412e828d0f121cc490b8bda895311dc2544bfda23e1d822c5c037006a000218bc58b062d2fd673c8ea70bd23a7a5f9cfdf26592fc66508ba7074e2ea25f7c61d0c9920ae764882b26023a325eccbd920c120ae41583a71d112f9626a8c6a97b33a3c1d6906897af056401848c191a223025e3ca5d10692f16047808b25652f06047808b04a91da630884ed26520dec763849b0ed23ba48db83f8977f211c8898256977b12cc9c14bbb9dd20fe25dcc50b23252ed62bd8cbe973f019c14585c0973b0fbc2f14b9584aa4cdc12b4b91997e139c1c6421d81ae0872456c3091159207e365881e8963146c258409781ae025a1abc02706ad059e23f81668f3b0e943ce47d796261f5a403c515100d190e175864295b300b456c4b138aae2c4a5c6c0851dc91fc63f8860288a3027c228437180720dc23efc7130fbd248e0458922843b010410e4213804e084a49fc5d11c7923be30888ee86af006449f416786ae059a3cec3cb0f390a9e30782a6966345f48584ad188fe442a401c26b100525463058ad08d4b183c35248cba802232a26ec4dd12a12b0e84d90390c92428a346c30d0d19234656188d1133d2b0e5c8819515852b1636b86db049d0a76121829c86bf0d7c4b64ac3958a2cc456185c5123630f44d34b31972a154c5c685bd1662473c0e28a9523820d740d08b9d26ce24447b0831e973b25b49ae89c696632e542de890d1662267a5cac5c913f6246461e89a4971b20d45c78b8d1723297485f4b8d921a2e344cf4b31a79e2cc49b34b8f89ba262a5c6c11726b12e2e30e8c909713101480b4b83a03e191c82c48c58cfe19cc0dd920e9187230c46246a38cd61a8a5a0d35710860ff259ecbc505f22e724e1cacf13852af655e824e8b17162c7f08e9d077a3aa2599c6850c223562598c1c506ba2a52595c35b0b652c9692c896296430bcc40b4b1386f2480a57dc7671bee18c42124ae18aa64bc41a493d8959324444d7814b13912b1646889868fab00bc3ea49438c26250a561c5c513f91f56016801b22ae184c3ea4ac1818a03442534abf81e6129a52fca5f017d1f5600e85bd0faa23d42bf4a5d89b229724a8c4d912a12af69b88252846719f41198580957745a40a24ab1818e068a555c11709892aa660991be838307043024aa1a5da27e2547d3ab1311297e5d68afa94bb13744fc4a5b86924f5a52cc24f24f2094a52bc45b15c2118231bc19f06a918d631b863501a523c617588f094ab18743cc4a5188461802524c62d0c5e034a51bc62d259e11f489d435986b244ea518c253223249e24f2d16b0e15278e0cf80d293bf3a1c4268f0c93b703140d149d78e220c9c23849bf937e275c21984311e1d275e82e84371e2526fe78a906f086a417a456d3e1115926c69fe819892d30bcc0548aca8b830bcc2e0477f8efe093a4a5d3db1701004e00992aa85a3004c1684949802642b2411c013104512e600984b88e8f004c3a34947802630ea4a2c0131d9911c600984709287004c5e0494180262ee23bbc0130eed24fe0098b2486b7004c1ad49378026472a118c013046124ce00992249257004c69e4927802636fa1aac01306a9248e00993d491eb004c8d5468980261a22474c01317c9232e009932e915f004c5eb48ad80262e7a454c013178d22960098ce29147004c5da489f80262d02437c0132799139e00984e690b7004c558449d80261272427c01327fd203e00994028faf004c8da47d5802621ba356c0131c05104600984108d4f004c91a468d8026496a2d0c0131a3d13de009917a8333004c0cc4499802613da21cc0131bf9054e009815281a7004c06942d380261262018c0130061007e4ec801f1226260c08b82cb9db6266a00fc2d30d06007c38681951d7e277c34688e90b421ab440782cb26ee10e2346c9df0d1a1a9a356c4d515811a9e4cd89e311ea260a346c2d30d06007c38681951d7e277c362860f103e1fe42ee888709a6275c1b587d90f8e302a32ad1cf038a019c142831e89f71ffc46744b1993a320453a4439947629521acccb30b750b2e5958a3b1661007e4ec801f06b213ec258851f0caa1b1428982cd13621c343468d3f19b6134c2de843913ba1ab435384af23f20b2c08b938f12951ab629186ad06ba44ca356c60d083a144c9fb84aa8d4f248c9468a308873007c28f86550872305a346c359057e12c232ac193096319544d884b1126e2f4c55444b18d4e12c44d883590d1a13ec4d88359096219543ea86c50e1a47e43eb81170d591f5e89c8a8e8fab2b045e989448d4f19544d88ac31c9a43ba32ac3590e1a1b1427d84b113621954353868321aa29244658aa88d4f12c41ac89b10d8a13ec386868321aa1954346c68d1306232c427468d8d1a0bdc41e861917c64efc52d468da4b225a232ad3bf182d13ee4ec865509f60d6434682bf1a7e134c2d084af032624fc262811715751a365f98c2d182d195627d83590bef1a7453244fb93b20d644ef801f09f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42562e891c09fc32f449074f0d80b601545ca4d3d8116024423042879fc63a1c8288f0d050e416256dcbf321d22b6a65cc3091fc12a1e17686c90c1a107454386690cf614dc88444ad8c3612b2382c61123f5190e17586cb0d0a190c2aa92110422305469e88cb109e0a048de909519721c127c1c311017d2c0e3268b030bd508b61168be3038a3e0a4a5c94b223d2d5608b8b54a44b168c938521f987a276288cc4690862346216cc2d9245d30be617911886a70d4c70452179c9a20f2907cb731079480e06892d4a3e33bcc7c2824c988331049734c81802e32028f4d1e908494766139883ca3973b0c729883ca39336f4834464188f619028e3c60b231d1c76243871ca37f46b492782528d7b174435e51b9851225ca294c47f0a51221601680a90a9a22123ebc559006207543eb445d908e11728dbc6c90a260b328dac11d034546ae30d864c8ca71a0c362870d21a910fe21f822b0ca5468e6938d88a33f135c55551938a0e14928c7c5551841456e2aa87b491a7456c945827f107920de2ad883711a526de28d89b6992b188464a517d89ce118260bcb09182d45ee3078423177545ce08b8a00a2d729cc08b8924a297130c32e856c98eb31d425049779322072c4bb4b038912100c3b1441b88362a3257ac5bf16052b8e6598ed108c52a1657a84d515c51f8e77885710fc626440e58a849d9b1834766456f839615ba89eca490b6512ae2d684aa98233044303848106a944d6047808b04a5008610680208fd342b4069437d8d8e1fa20bcc0a706fa05e2893c01500520e245bb5125a6a62642890c08f2279029628d80a52371170610785c0a213183488486011c76027c168511782ae449a5ddcbbb0c01442e92b8f248dfb1bf4543867b21691bf6306851b0d8e0bb437e9373150d3bee7488ec91e311bf60ad86fc8adf3bec2b74e738ab639ca87cd34922a1231e1cb88c69fc33f8492a4d0199a2339c68050bf8cda4bba739ca491ce52a1e20e8a869ce7183491986011a0e39ca85ac85f0f6942c60179302a15f3934478486990d2227a856c60d1c9a4eea346c60d05d608443cd80a7014234f4045884f11961a3472684170c09248e175821117fe1e6c69e80a711962f7c491508d853e071484650a1814e0e2284ec549270542561088d7490d3085c4654643883a164c321867b10d1216e1088c1b250a487c42d5093842231743178d74a11b306c843d14b17fd41be27a853c911b1fe4446505d81ba42326fec6d71bf9059e33d81669a7b158469e49b18a3226c281cc6c725ad25a69fe886e910b146c4b442dda45a0b723afc0350ebd114628d845085af0b5c44244a5843e1292718c46b1c610dc61e283709247039c491501d85420a8c4cb50078c5601725bec60f17fe1e6c5be808b01463f8442d92850cfa1ffc0ab91bc9ff3164c94284249fc3190c4788481115d3f7e30c88f09fb3178c6f64cdf99be1aa27ebc5c912e53f569ed91e89f430bc45d54f6d895e30da7b0d0350c013c3e06883129dcb2a7c9514ed7a19a459c2dd4af195e202fa1bfc37f06ee227a766c41d17761ed23f8c2eb04221fc225cc6c7083a1ed4282820f006212e48b7810d28813b269e18dc89d8f211c889824c9d831b9c12b42a7854e01543cd4eb5824a051221ec43d12dd3ace1f484f29d53100c7544a5194922942754c619112135962d28d649d4b12741ff4e9f811e022c06080c927b93a769e38e4c97fb2ff400f4e75a3e249d204ac91f13e602544bc43598ab60d62739c41701a539c672686049cd73ba4404860480230d1400890049c9b18cc31880d2853b014c14e4bd58e220c2c5ea4e49880637da723c50322491d1e33e8746882b152c20a4c4589aa311237ecee10cf61bf43da4e3da31e1f92633c36b0fc5297652e8a1709aa2802481c95909aa254a154c2a923ed237e633836b188922ee28d91a2911b18ac95d805d04160c3a2f6c61b0bd9222e1408312908b101c3f547e192061f8444688451176222c46f4afb95f60d2c6fb45e78bce45cc3854e03861e27926fec66f0dee18026f1c6030c0a15842124dbf8e06369c3004a519822023c3ff8a510061337e32b856e9777121c66f4b699776116a43dc60d1ab11f365b487cd10f535d618a82de96f703440fa45f38ac617ca586cb0d06060bf45bd4b0d961a0bec58d4aa98b5a2aa26a1cab1264531d69a884628be71ffc2f9808f18212f7e068831483c7078c30e930a895b16fc2564bab8d924bea5b4cbab17be0be45b44ab3818a031c32045f38c721ffc2fd85f30192350a0f1d2e118e904c609893a5156642741d79094826304c40f1909b0762424a559c3bb075242a2463c351072a337a2e6c5cd118e2aca5fcd0b517f135b624d860d21fd35a63638d7491a716943014827904e234c26a88f29a9f18843784d438ac2304488d86409a7b106c71d4b8b8c362e2a68fc24d04ae183ca134c018da21b2436786c7017e467c6004ce3883637da648cf6b20a60ae47f54c0f84e206ea5f9cc91181e0f341e083c71d412b6e56d8fdf267e2fca648cc0f19220f0c1dd8eb299233a941e4909c990300b41c44c7f892212344f54c1d9d0641141d9903c981f303c60e83bd077e3ad260eceb1078a42ba5fccbf9091e3072630c51b0705315665992711121308e6118e6c987720ac00f406d8e2a01b25ecd34117b1) (ReplayFast.packedGroup 6 0x1a9c16881768223153c2f640bf9e963942050c3c91b3901d633a8c15020e184c0508b13238215fc1bd807523ea114c4238ba51942192c58740758da601d403f82e7018a10b412940758d9219d433686c50d8e2c3c52f8403225611041648075194212041d885b1184e32a2050c6d10d921b1c3658107085e184c1118111219a02840e982350af608ec5779167223a1194947840322561224655807523b62e9c8268ba516fe32a423980411aaa0592050c1110da619e433a866d0cee184c367837b06f22efc05082570f7a2eb2050c6c7011e1b2419180a108a608dc05f8ca1174a192421c8ca8822319d460a86d30d921b1c08386130222095490d8779064606b2088c6d30da21b2433a866d0d8e041c309857b16ee0444129911d08ca087c895847501ea32ac6548ba901a6092c8268b9904e62e5c2dd8b270b360b1c3cb41118d921b1486f80a1020e47d430986d10af62ddc369822308b604440a982bb108e04f49948e130676080215dc6c90d8e44ac8ed8403209a2e645d28ca100ea46cc5cb8ca908d606ac2408355164e0b1c0c682ba8223041c8fa81110246105a088c6190d921b1c368857b0c26116c89580a1020e47d433a866d0d8a1b2c2dd92370222105c09e8847220e175c0f183110e3e068430b84e31bd50446368861308b61864050810723ea2ddc8c586790cee0a0c06984131206044420bc7231749044609581330221080636286c70d96211c99485d7118218e44538dfe82a708040918ca8821f054c1c64107820e043c08e84170aaa30549e389030b8200c220bc3790835043e0838023110a0bcc28d80a90312041c9e386a50d8e155460a86851ad2008c0c9854d0e3212e4565922f021e1a0437b8dfd11ca105c43746a5820e4f1c28d868505e635a436380a90c264b4429b86a511d6082c0cc454d85e6146c0548189020e4f1c3298f3717ae05642934107832602a428d82f30c26041c8a08cbf258234f41bc854d03122e7c0e9890302ae05645c8933501a2491c455454d8c26041c65f83790a3634f408e8bd6820f065435881930a9a238c2a681950d62156408387d68d63146c72141078a9a23bc32981930152146c17986130d0a04740c4810702ae043c0ac810d172a46fc45d90d9017e0dec2bb89b70d021bec3588aba91df15340ca80a90a360bcc37d89df0266062428d8e43032602a43098b9f1e124384481815911dd1bee0ca851b1c86064c05482f30c2604d40c48b9f12061bec0ac815711760dec99190cb01a22d3445549df8a9a277c0ca851b1c8602a417987d7023a06240ac8107117605141bd84f293bf064c0ca851b1c861534471cb9f0df702a428d82f30af6240c5a288ba8a9b06440ca81930152146c1798169085e184c1118685005200b458983790aae1534546874b225624dc23a8cab196a26dc63a8bb5074a4ca437d820911564bcc05c82c1118228944718c3319ce3c442cd8eec91c73a4c6738f1a8df7065438c8403005a2b2c09a8fd50df623044ef8a2511c60be64608be716ea0be45d84cb58d962b2c09a87a2976b064c2eb9323176a2e7a5ebc19312062e7a5c8d0f90a9a2f5a24ecb091579029630a849d014a2e42626d0fd0ad930162598a34980707f472484fe98030afc64d4bf194222fc450887d913da4f9c7de9311143a186450d80030806107485c8a0697e313544fd4bd188820e0a367c6850b0a1b3c34045958b2a29225c2c5a51c952d565aa893095eb178c780409b8a16369a003caf515f90016239859b000e026c007800526aa0e4a5b0cc0518052c2e27a85268e8731349888c5289cf45ac51e440f83b244146b840ef803603bc3d18743003603bc36286c70d9600b4017840f161618e478392c30b4602fc5d484e7174e2fc41d48cef19492c2e2078743003603bc36486750cda1b1c016802f16c22eb465a912b09ce01d42dd8bf1174e0eac5854b61803603bc20787430d8a1b2c5d28ce319521b2433a866d0d8e006c016802f080644ac27380750b762fc45d3864716170ea45878d2f1949103e3a1801b01de1b24363802d005e497467491b1235e2e645d2840f164e02fc068827f240e100c89584e722a610a4654807517e22e9c5b0842f00ca11cc838818d264a2dfa3a1c01b01de1b24362802f18022c2c5e88ce919521d0c5d24b0b8f461b1436386cb005a00bc5cb90932586459c5938b9922a62d84163812d16160ae45c250938f4619d433686c50d8e1b2c6548c270b760d44671d171017d300633a866d0d8a1b1c5878c011e0e32a42d98c26980333a48d78ba504fe191c65440ef8d8a1b2c423807f018e03bc8b08c0085e30bc434286c50e2226da41dc7131075216e34f93e28fe33bcc3b346bd8aaa30541758211119e164c67188cb109e4f1442d90928a0b1a7c35e42a78c26155401182110fca1fc428282a6a45b154c2e8869f27b206f4068827f223e4c528dcc02320153fe68588ff886b3183c95d8ef306b13e9e22f801e9cd30ecc9344e67a3722732606cc0d1cd20f241d78e669e974cf47a54e5d9cc20ebc72e4fa39f460edc7d3521181d643aa481c1d503a600c226ec4dd1205483e032808908de479a75dc25d268d1e4621b81e7874e1cf43c891e1067e36441b785891d7500fe0d3803f04ba079a8fdc1a7007e4db2884c25504ae09bc7ad50e98db61b5c14a86ad04a9)) (q (ReplayFast.packedGroup 6 0x12ec7f7410380b23f9408280410a7e3fac20b81331cda040c4198eec82f713347f6405980b23f9c028c05102f63fb209cc47f1b4e4b2c2178eed01b6125202cc34900b239b41eb8df280b301648168fea80b301647768349020610cc7f4809108fa04e47f886451b063fba09cc0d50e763fbc3258fdd04ea034a081c0511fda0f2479287370f621cbc8fe80d7008214bc24a846d08d23fc47f48091064608147ee405980a23fb40828f051fd6016473680df0792137c081405980b203541eb807e820704147828feb01aa206c0288fed008214bc06f83c9058d0146020841b00a20c3c0818fe500b20d246a68bc90a2e184457141038082084c187841b027239b418084690a99014602082130912010406a81051036145c9da841b00a21d8c2768cb280a310b4082805108360d241e9883122b2040c820442d80820354082881b0a2e4ed46bf8d810a8a092220dc041027239b42978fe7061e106c7f58c2308d6037c22c842f092a10b43d7445986023f9406f8105008214bc06a916517923bb41a58f251fd21cdc219942a8837150c020430f89da0102180c105008214bc20b931f252e3462163c42f0896106c24a40979fb6025c7ee414f83161d640a487b719d6053c12c830105860c3c7f142138a863faa082c1950081040629f8fea808304041d2810504263f942d382c702d2116421784451dda010434c8e6d02720f740948fed09ca3f9a34ccf2501ae430222cc10508b2169a33acb8f15090b1e2d3810501aa0b1c222881a858f0b1c0808eed020a169c23a867502020e9408285a708ea0354253842f109a088c3e04675874a3bb4792872f23fa03547d784a7085e21345fd82290d5a3f722f6c47921f5169e093810502023d742d383ef07b60d547f645a7826e3fb47f7801d1eba084c082810109a613347f3847907ba169c24c8e1f0a562f548d145a79cda3fa41098fe502d208740c08eec8427041408083e307a2084c7f644e5899a3d72082c127020a3f9409b8fed02023d74272801d1fde0f541aa44e59eba04dc7f68355020204147f2805901aa0f5424180d30a5636ac350863517aa46d459544df9aa21eba082c13301aa040409b835d1fda3fac73683f9020a120c10c8d3f104e349c2d38e08885b3544736441781aa10bc21b881b1dd90b1e0998e6c820b05a40c08104820304dc08041059a2a3bb2080cfed09be04047f280d51a7e04147f5919b0433149c27a8e6d263e1cb43d0840b280e3fa2080c1371fda0404109cfe702f7133421641059a7e16b2080c0591afe36046a68101106245642a98a9f0d3e137c9b14103820a040c1a48d7f1b020862080c05906920e146a6851b1c86047402c8d4d06920e140808f8b006223d409b810702f60d5c39d8ff1034a159c20b83571fda035414b80d104de09cc1098d5f1fb63f8c42d82c709ca270220bcfaf085e3f743b68eed08a6105a0bdcfed01aa11547f782991cda0f34412410180b235341a483850c22023408088f5254601646a68349070a184428d817b1da1170698f87370f6244642a645a78a56034c5ea81a28a9b32cc7f444e3a63e10c41a093050e5d116606a8458897311e42534459958224da1c6c3191cda037c0428d7f1b020e3463d90f31fc63f7412f91f2871b015406a8d4708b23ebc94e9209047e3f747fd8fda86ab13347f342dd8c8a3fc210cc5a7073d081623688a31fe1076e21b8bf6837f495c88640d581aa3f9406080c7018a10447ee84f71dda03ac73682050ce619fc1aa80f31fd635fc6c08f250e5a1df40ed842f08663fa41a5809b0d563e2c2f2821919ce05ac797810300b200c44a281bf1f5e48647ed4219840a031406082230456089c7d78fdb036a016c427821881ab030406380c508223f7427b8eed01d639b410286730cfe0d540798feb01aa35fc6c0843705ba3e2c68a884d02d6088c1158f2f1f5e040c02b89451b420cf42b38fb085bb031406384f71dda03cc7f58437018210447ee80eb1cda0d5442682050cfa19cc33f80c51afe088c11382dd1fb508161c684b91fca081406080c7018a10447ee80eb1cda0d540798feb1e4a213439682230456089c3d08faf1fb619248cb8ff10bca17f47db8fe88973081406080c7018a10447ee80eb1cda076e1aa884d044608ac1138faf1fb6016c0ed857b0971106e2348fe8840b030406380c508223f740798feb082610bc0798feb08663fa421b8fe50696026c7c58c650bca40d40eb80c1018e03142088fdd01d639b46bf8d81083617e42fa8fdb0d02096c113870309c608143be875e89c735fc6c082c3058e3f8c63d888a8977192c7ee44b981e63fac3258fee885b049c7ae441b885e10dc621834b1fc9105e3248fea882719247f8438d81ca3bb21aac0f31fd6031c1d283551fda0eec1d78fe51b7a3f9a1aac0f31fd6031c1aa838d1fde0ef4209438d86aa0e949128355018e3fc41c68413a2da3f921c6c0f31fd60efc73680ed0c923f721aac0f301d6308a191c84d17f6088c1138faf12023f6a164c70d0d3a0c3c38542bb9a3a346c374424b8d061c3475f41d38d320bf46a7410f815223fc0e9841d0d9218543da92730c0a19ec33e86670cde082c770810f1266347a10fc77709320e32100c15b1141074e0ac84bb1dc106b62d985b7090a4ac20bbc69f0d75059628b8b0280230194044801082a7) (q (ReplayFast.packedGroup 6 0x247f48fe708de019404484cd1fda04fc7368c23006e01cc1c6814f0e59003607d8f8a80171dac8f2843108160dbc27a8567003e149a004c00f01aa0024776800b08ea1114128400b812203547f5800d1fce11f40698091001e3fac01e800d1fce11f465983df025e3d740058fe51cda4c7c3988feb1cda037c02f80d500a23f8c0c78059040a1ab41328fda80b33fbc25d8fea80a33fbc7f5828105b9003600781db08d6003c0058fe5007a39b498f873101be017c06a853b05261ddc7c58259010a062c8f340098016003c09f8009074a32cc46a40098082003c0058f2f00123e2c0b5813f1cda3f940228699085e0b1a004c009001d002e00780411e5e002c7768051001a05ac0048f8a80a3003c23a83e30601002e1a5844b00aa0e2c02a80d5089602b402892cb0a2a002a028c00f23a60fa41f18feb1fde120416e400b801e474c1f480d508964a742ac823100823cbc01e8e6d006e0e941f18feb01be01cc3968055015a0d2c965842702b2002a01ec13f001f010479780511dda3fb406a8d7f007a10bc222844b089a3fac7f2800f01520264736931f0e5e1dac63c8fe70eee051402c912d13b6391c10c40999fda026401e80511dda003c05380a908961114226835101363fac05583e10dda39142098fdc815701047978faf1fda3f9426080d51fde161c88a856b11a231b204dc03d00a23bb400780a9088a3fac06a91f51a720412007c04100a23bb401e844b1fca0354797800f1f1603ec21784451fd6026c05581691fda36c430f8733263e39b402283bb09821d5c3ca836d06861d3c0a4840309f20544095818b1eb9026e0208f2f1fda130402283bb0092014c7368faf263e1cbc3b5918106e629dc7bf403d88fe0104797800f1f1603ec0288eed1fda035404d8fe5007a02c40578b5b02d2006c7368db1155a10943a780b509ea379a01ec0411e5e026c7f28045001e3e2c07d808500a23bb47f680d50446043400d804900a61aac7368faf0bca017c1e1877704b2082c7ed81a904061e043988721263e01cc19f8feb007a3f9a086c09b1fca11fc0208f2f001e3e2c07d80511dda3fb406a80ad02d236c43a78149030e002c21484f502a202d40c587511eba036e0958e6c8017183c2f282f302d240d423f8f8b012203546bf837d0eee15041058fdb00163f8c21c8701176e378a04dc47f00a23bb404880d51afe4a7402a834b03ae31948b282f306fa0e2c3bb854111ca393429540978a7e129a007c0511dda024406a847f0a16034c00781690662058c0158017005a043405680ab1d96306c226820905d610e413988e514b1003e04b8feb1fda0144776847f0a164b2c7f283bb00823cbc260804501aa024406992131eba03e46d8874f0eae1df43ca84cd1fce14f43ae842f06da003c04d817502c5026e2f28259058608541038fda812f014477680d51afe360422280910a16026c3c18c6f005a006c2b0817d22a202bc30788cf0a6e393491040519fda02440208f2f01b639b406b81391fce0edc79280511f1605ac5568097001a084c7f240518a161d147f681391fce00340b480508273036c736804102723e2c0a6800d02d231f40a2413986a20104797816b065a105a06dc0db06a2332c06d811908fa024c0208f2f001a05ac7c58cb323a21d742858d6d0a49046606a8b8681b73fb404cc35502563d72028cc7d09c900f67f680411e5e11143fb8cb307a20f6c1ee8fe51fde38dc73684c101ba3f7414e8faf0ad627ea006c0411e5e003407c8f5d01f60142006c00d1fd60104797803d02723fb4191834b08360264736869919ce10bc111811901b6016c0ef83850af60ffa08cc0411e5e00f47f5800d02723fb4191841b013239b467382230d3210bc9ab80db00b6077c2bb81191fba089c9308fda8233182c06a8b7881b7088c04980d5061e49b41144099801a03545c38feb064600341a58099085e013c1c283ed1fde19143258ff11eae3f7204ccfeb1fce11ac09c8fed0646106c06d80411e5e00f404c873d0e821d4c3d883d70231106e1d7832d1fcd0c8e09c8fed001a3fac06d80411e5e00f406a8fe90866026439e875302320c8c736841b074a0a6220dc0411e5e00f47f58fed1fd210cc06d80990e821ec423483d789aa1252191c3c90d3104e67f580db00823cbc01e813f1cda04e47f48d3b24a504e609f8e6d001a3fac0208f2f007a0c8c6118699091e04e20edc12f1eb904e602080db01260c8c7f38e690e6e1ec4235834b012214ec09c829307ad00367f58fe51a2a39b400683bb03b500367f58fe51a2a39b40208f2f001a076e09f8fec801b2bdc39e875301b613046d8800d03b5105e04880411e5e00f47928699085e14f404d83d789ea025c7c5432387a632ca187ce6d1f5e2a0c7ee43018882326204bc0411e5e05ac07d872d0e5e05248fe809702a10b1e0208f2f1f1605ac73680d701aa3f9468a8aad1fd63fb423a82518a86129a04bc0411e5e05ac06a818d1fc611fc35385a1012d084e27a90d882073fac1ea8fef003a035432586451fba09447f84101a63e4a5c88c40599fca3fac29780d51cda4c7c2e0873708021ec488c8fe901220d4423e8ee91c56168c7f8846d0c92068468c8fdd085e09bc14a92bb084d01469098f8a8083010408081331cda040c0288fe700b23f946bf8d81060211b42d58ff0820b) (ReplayFast.packedGroup 6 0x34fc25181171f7a18744ae8ecd0a4d128e03689fd08e311c469f9311140512767618f85067511c62388117262234fc0c9892088e34c4469f8994850f168423841cb83960a1a240c0ef15d111f687789b888eb1724512446992324c4c48d445d84ea476222cc82b06dd0d0e4b582891389086e4608a4681772f3c9f3821b017630fc9df8c5a84371a4c377861d0176086c1a193bf18e50d0e22c86930dde187437982fb01760d0c4c893bf179a46dc4bb874888b302ec22c93e718d62f942578aab132102ee988834302d2117405d8add08ea1834375852f0a261074255835d155246dc51c8bca81772b741a180bb232a18647de40bb88ba02ec61f85d50d3e14cc26986bb0e2a424458f40bb88ba11a423e869f068602ec2ad860d05863ef430c890b2466180476a911f25d20d6441b447da62211d661f93bf18b111a622e86830686183436384590dd614bc289841d08d23b3433e866f182643c452b44698ab642d222ec3432622086c512869308ba30fc506445da32a186437744598686116422e86eb06f6184429786f90a551176375923c88b314c41a1923106061a4c37793e70c322cdc8ad8c3f165d0d0e22c8343262211748488c01168511761618693161a1bca1a1c1690a620d0a22cc21b277e30e2226c55501fe463c559849c888b185c64344398d3e29ba191c2f306f90c3e35e8323061d10ce18d8749050a071459d824e81b7036c20b42f58aa60bd2216c519164110ae27582d4884f0d9c1b742518e260942212cf7723e1106e3ea90b080a303cc02844178aa64252209ca870df902ee31680ba88170d4423e85971a410f8e3378dbe87af0fb4763438d8ac2231a1c2c55b0be50dce30a8611014d0dc62e88a9486df0dbc4ee93bf13b10dbe0ca834286ab1b1c36480ef08550d0e4c18913243e266a19ac76703fa42da06dc5d1245a2c4c06d915680eb1b3403a4331a6ca0d7459682b6865b0aac52c4323861246e2187c1070c850c1e256899086030a5481e42f58d3e1744570858285bb239c32684310ad90b6e3bb8d250e390b1e14489d4854b0034393429da406388a132cf3d0d723d3a128c70d0e2a1f32118c11713f108a666a82199c360eb4705421581ae48ec93442139db62d9a103ce4d09f50816177837c82ef17440bb42018a2e32720efcef322be093a0edcb010b01075e5aa8a9a8397415482883b71d0d062e400858482f7155c2c24151842a0bd20a7c23924c105366148d2c8293301c4f0413992fa25940e589a48237292c5104119a20a3f32052c209014904365248c5c82170ba4104830705c5001e57c8006820b037490c80391a91040e28b933281b7184c19a8efd127e016c94140d58a2a080205ac3d522b102be1448980814f02ac05780a719be026a055c09b016a440c22380ab0512029c4b689632636045c0ca863a816b111c0558289013614bc5368834816301546a640af8582399c0ec82951f7202ae18f8446814f026c2e489cd1cce0c7a04dc29507d6076488282c11f7102665f4912480cb1c447cc404185463e1a01ecfff2166166c854400fa0021644855400d8c421874511400b818a09d49cd400980123f94007800b07a2040a004c00b074a0104797803d1cda00dc004872f00ed00260208f2f00ca3fb4260803d1cda00247f48341001e002c01b83a509c63fac1ed8fef06e23ebc06a876b23020db421784351dda4dc40b48175001a36c2032c00b007a39b400780091fd20f641e98feb1fca4c7c39687a1081613d466b400b8016331c7f5400b80123fa40328fe506820104797803d1cda00dc1df931f02021cbc297800a80cb003c1a48df2807b003c08c813f1fda00f47f5800f00123fa40208f2f1fca01141a083bb086213041b68f030f2613d43c7806507c23fbc46884e90a5e44b2032c0411e5e3f940048fe9007a3fac218813f1fda13041dd845d17d900f600783dd198d003e007803d01363fb405580651fd61d142d68d3f09ba00240208f2f01aa042c0929213002e3e2c8b7816b015a3bb2032cfe701363fb4007803d025639b41db80411e5e00dc26484cb00123fa41a2846f00ca022406f80a700e61354396872f2322460480b812501ee1c6c04c811a81573f9c04d8fed007a003c0048fe908de14bc29f8feb075e036c053c0091fd20104797803701be04040398fe50e6e1ec424a842f08663b3c776409b825e003a01ec00f025e00f47f38195001e00240858125242603dc04d85150a1d026e7f684c9099639b41db80411e5e00dc0048fe9068a019404485270e8a34fc7f5867501be01cc39691910e36405c04cc551054a198a01ec12b001f3f9c7ae803d001d025e16d8aee801f026c736800f1eba3f9c2668fed012e0e946638c22812f14ec0208f2f006e00247f48fe7068a11bc04b8feb01be01cc39691910f42405c80280990819025e7f380091fd21d1404b84f508a6401477687a50e623c9204dc0411e5e39b401b800f1eba00247f48fe71fca23542668fed0a76026c7f5874509ea40143d2873100ed026e0048fe908de4c7c06f872d0f8a1e847db840b0133186c27a940d1fe1025e29d80d50971003e7ae80d5085e003c7f58479012d01664688a1e80a314fc251400f885e00247f48fe7086610c47768fe500aa3b3c3e48169030e3e2c00780df1cda00f609f817a801f062c24480411e5e)))) (q (q (ReplayFast.packedGroup 6 0x110c86e92c0812f0444041808902b2021c77c820d04222e3404b80d5281e149a0acc0d502b20844a04415981aa044478e81f502b250220fac2d908fe1b2c341842923d2495434e8a7a82b31e6c01188f10bf23fe2087d12903ea3bba06ac111021e03540ad8b8d02b20204403815b171a021404380831dba08341048ad910de047c20f911a82b3092c1ba410f82b2194c0838111021e08ec11b410f8c2a0bcc04080890106021c20e810f258223a477c423b847602140438889233a264211dc089010e46ea11bc089010e23f48c2890482b30bcc3418159041f1c342a841598222021404180870be6083c0ac8edd235a3b8c8c4861682b317cc0ac820f810a021c2cb88f682b313a46098081022214540ac801b0c1e0bcc08f820f046e03fc300820b084225a211bc60f05e6020c043855b103208dc12a82531cd63bdc77f929f0b363baa11bc55b10321a0c28a832305e60224041820b0bfe25a479584831e42163479486b71e25083e30780890106021c2ca820f1df217ec5dd420f8c1e108463b90e504a50566307815905e60e1411b803109f6083c9398b090b2a308211bc60f02b20e140178a5122f504461798683046e1c342a88111010a021c11d85871106467442b4587810a02248bf423b810a021c440919d10a9044611b870d02ea027405180a90d0602040428089010e169c2d594091f2608ec2c384171032044445c918911d9161e040868302ea08dc38685ab014602742d380850112021c2c388d90fd623e22d5c09d05e6207c11f852305c60c3406945878102028c04e85870b4f46f415682068b0f02140448087230a23248bf88da8b0b17bc4314237815208dc2d385850b0d169e2d588f68b0b0bcc0ba8237013a028c05485a70b0a027405182f3010217022d3c0810b4e17068de860f042219f41568c1105c5169e044918911623f3c45c423782ea169c2d680a9010a021c2e085f3046e187c7ca91ad1f3d187e0428087091e22f48e6887e846f02a411b848f0c2f22f417d887e846f0bcc34180850112021c7d28f95047e08dc63b8bab1f363eac3238f9d0d6e3ea22f9c085010e21f48ce884a8b83035427445aba31222f22d3c089010e23dc2d380d5237623b22d3c8f7112e02140438597a39a26e22c3c085010e13fc44988e1239a220a2c2c085116623b443888d68b070e142c944e9a312160a086c09d014602a406a815704222ffc08684e9070a305a18bc31706dd160e0448087117a46ec45c4577845e1ba20b7c16f104215be277804a82df05bc4108081057e13fc42b8527128217bc44144ff8966021404484fe82df021404188210d061c542b0898b13f208bc7d0816f0fb51586435804a8aa308bc5d542bda1761f0c15e454d8b3647ea23ec47d1315032e04780910192032c3f945458d963e0a109c213131513ae00a84ea8a7b28c412744fba4d6095a274c02f09d113ae01393c709d513a63078563041e13a2276c031109e4772275c6e303ba2f02274c603229e181a272c2b305462702271c3eb0636274a010c021038d137e02d804d07f1132e6868d0f0dd112ee3c8910c897306c493c44a387f22ff21e7c3cf1be511c67798f85049d0d4e34186c50d3a0d4a1e7c4831c1217546884303818a49ba025c2bf00950b3634b869b134d0b2e964865d27250a960319048824f1efc8ac8bf280db50043e7404b80da34fc025899480db01b4025d311009501b6036835d00961c5487b8d3f024e175c9898a20824f068469f8127054a049c0d082cb09ae27e2165c4db024d0a9660f84d51811049e0d0806d06ba012c38a90f70b7a34fc1b783cf143101b669f8127135a1c5487b82a50bae01b2152c127134a049c02582a505de04e444d42a58096188438a90f70b7a1afc34388dd0de108c6177833b046a490a0a4cbf11441049e1188eda819b0e7c1d0802f16f501b669f806d0096049c1b7823122d20332093c36f17b245349388c5524ee0a9483283bb20f103363f282a50c7241947a1907d078604cc749404b80da128c50985310e2a34fc87b806d0462128c06681270bae012c35f866f0ce62cd491882f706062e4c1749243067609bc078829724461d2a025cc891856136c24890751e7e45345ec804b1b99049e38a8471046201b487b81270b7a15bc50d412780da34fc51389a721221c5435f806d1a7e289c4ba89a70cde19cc4de812725fe288a093d285119e36d460d40cd819a11c438a90f70b7a01b409385d712ea0d7489b8a1a824f128c0368a1308e208c429882ca819b0bbc25187150d7e19b40368683093a052425c84bb22460b3486a861508ae049c4188f7904ae0c9c50989fd134e135406644bb8326349a25cc1490e2a43dc90884b902aa3ad225cc4a31a7e46dc29341498e2a43dc036835d0bae0522255c49106dd128e0cd847104621c5487b806d0946175c25584af1db624bc8cf8b34894711c4118806d094612ae76d8b50894711c4118871521ee16f435f806d0946066c48d93690ade27bc38b8974894711c4118806d1db62daa238c47100da2b7a238c1a1277e262a118c47100da263c251847100da068411889f9179e30d2118c1170342128c238806d032608c4616894c894711c403681930946068411844a39a7e01b42388193095614bc25144ab92be045c63842318462255a251c19308e21c5435f866f00da) (ReplayFast.packedGroup 6 0x2254025853b004a134c0b6836e803f079400f8051009600946fc82bf00d900f663f836e804b2f5434e804b0e2200948d78027093200f4385845f064a336c70785a9027e3e9c6dc882a807b2f5401291af004e0182012c04b0a7600f441e8449157e0094030c19d0c69009634e804b0d061c443628027002a009400e87cf0fa60abc0308e0f0a0a43d42d1813f187500f6025853b17aa1a741909265064a067401e871d19b6167c38885051c1e007c0258cdb17c201b609f8c0a807b034c79988ac8027004c0ce86a10e2218ac385832506420c24583855b17aa0b6c41140139182004c01e806d060243f408c8223002600f4036830121fa0cbc18492651d860c2c4608a250e220c646f6820513e6287c44d81c522ee061c75b836504a90cbe18588c10e220cec6f6811902de081427589d686172304177811983b20462180c03d0026176a036c3250e2201b40b7870a80db0cbc192819d00da393201ec69d007a08ee15f8946807b00f42ba819d1c9900f6009883d064a0c0466d400f801e00f2009c19d1d3a4f1c2aa860b047620f41858012847723040d0860b0d0a1c442a88fa10475154644886510eed14a6243870a858b11ec16245278d2e3db2007c00f0b1e16347fb452585d6276c5588949188113fe3098555279208446fb894311f507be73a81ee89d30bb443444e18aa61fc42d942778e1a09da164c555119e239416444a98566198426242a58d0a3b92040c081054912760408c308923020438d446781021c82226c4871af1110e82f857b1f910b1e163897a887b2acc31c864108f615a48a2441f93161d244dc44138a42054a1c2c14b180646721bacf7708e10cd624793bd01aa18640e2833486cf4dbc06a430fa55a2892180c5db03ca177203ac6130d8e01d457842d997be14aa167c5050dae3bf213cc279140e0b3c507870d044e0e9427781771bf20c3c21e8a0907220b64180430f9342262450786c50e1a10b448a8c3d13ed0b6626b89f685ab3aac35c8eac859f17dc507427993ee09e416782270b960c642b383a5141e3bd416a84ef1416221c44685dc85ab089c51f84e114090b3e1138a0f0b960b3c11383690b962a3c2b842cf90da29aa13cc9c913ee283c34e822714c2299450242778d3a2a6204fc309013e402a116c2890459089e507822704d32304506422793120dbc38684f1110e0b5421c85bd13ee281c4d08a09054228cc4b78c671eaa27a4329891483cb13c402541cf844e08ac7da418f875e0dba0bec3a906dd05661d3836e829b13ec9534061809604bc0408f6f00c247fc534804b10c21c541778137027e3d0474880f9093a00240f2817d064e415c0ac8269221e063c45791c508ce479c06f90770952073c0a641e5809604fc7b781371e8203e474891ff14d2212466d8527236e214425081e501be41da0f2c0811ede218438a82ef093a07940048327115e415c952846704d2063c5f541e59d220bbc38a8861093a0024111831917b640aa0bec1a104460c64004817d009629a41b781370b8e09e47a0902b1d22079482e878682fb002413b81a104460c6450b817d20563a4412a825d01ba0e94248828d20ee1e242508731085e01c477d803b08a6418a0bec58921fa28044c982cf041e05f2167d36506ba4be40e282b684f314c44d14255801240ac12e825484ef1a2c2e286a884ab40ac74880dd051a49fc03c424ba4a2051c17089c08477264c50b891f251a280211bc69d1356264c48f8c3d140108be34e8a5c83af473c0eb82b6841f45cc4c941f583ae13920b7c1a102dd070646089aa82df1a740b7817f9356264c5008c3d02fb064c48f416fa07e268c4c5903f13f23b6c08b8193122d05b61b38a13229227e20b3cbd50a46034a0acce630ae904464fe89a7131e30f448d410f86ba2d4a06ac48f0fca3dcc1ae85bd0f723aa4326409f861232e4478809d1c99025e7aa908d279d02262de8be2810f1a34491408584220c3c2264081918205b43e5882102de065404084ff1015020604082ed0d06083c0408097038e104c3fd808511ee20e45318872810b46948c4882e81030214040808710fa48ac43340878102021c3fa408181020222043c2fb010a021c16740898b0a223a041c69f24cd02060448083012e1c3434e868301aa020441e809f1e3a1b142fa8cce813f1b147ea8f1d1b46333a040c085010e022404b808301aa3c7408782771f2a1c247cb847f0d3a1b1404085250a2a04446d7809f01a609cc3248f8c8223059c3418681010e02147cb93db16e63e2476a88191dd2166c7c8410f8106025c04480d50e12021c0428f97021e08bc301410f810a021c2ad856310323ba47c8859b15ca3e2206ac47f0e1a1a7434185e70bfa20f48c98b3081130a4c041c70d0d8a025c341808301aa043c04b870d0d3a021404480871f26179c13c8111045e0702088c089010a021c7c980970e1a020c36286830221043e04b80830e1a1b1434180850112021c41e810f1f26044665e8cce821f025c041870d0d8a1a0c06ac17d02fe15da041c70d0d3a1a0c0448083010e3be45c685e701aa20f476c8cbd108240e206ac69d010602240438ef9171a1a0c3d38b30812f035404b81110c4a44443418089010633ec5c69151245e3b6401586810a4a020c04480871df20344243848319c2043c40c409781aa044404b824b0a52)) (q (ReplayFast.packedGroup 6 0x6749ec8cd5003643b200ac16f00de005404d86850d0649c42ef8e1b19aa211c6578927009d05be037809b06de1a14341816f0bbe099c66a80ed05ce01fc705801b073e386c1d48e33028637b20b7c19d00de026c34286670cca1a0c2d9938d02de3d6466a416f81da01fc00d90a480df05bc04d806f26fe1a0c1b7902d047208c4080c54309e501be04d816f19661b7c36e806f035e2b8a037c19d013605bc659806f06de1a14341838317e613cc2978f591c4e38b40808e0a840b178c716416f81364dfc037816f01360dbc3428205070610bc10c93b108a63b2468142198d0a026c1c1842f02de0dbc1e583b91c2a114c7648cf4840b01bc102821884730f341e18e0a8463381c1e28e32845300ec01c8d60840f08a4102c205268a3312102c3ab077233020d7c7e708b505be0b7819d81364dfa0b7c223026e057e46081d6826f026c097c6850d063d62027c36f0dbe1a1436e8e2d19aa0e9c705838319020d5c027917c8137026c00ac015011e009c045902f2541026e33286d50136491c0688273050e19ac37086830582375c14582df01cf2304453409b8666026c07a80e7197503d609583e107ea34ac6ee84cd1bd1039e0c9832706660e9436f86850cd61b8436a86dd01ce35749c881d91ef208c47b18cf10446057c2658ce702d63502073c1a10666026c1d286df0dc21b5434186dd105237a475983df07de04dc0978ddb1bba37942658d2b067e11ac06f80f9093a1f14313800881370e9404d88c1033a03b407a80e707fe0fec26981af0d0a199c33286e10d061b743f6816f234207d62db90fc835f0d7407380f501da031c3428683052207d488281d7195a33946b18d6b140243f4792846b0b121cb48c88393096a130a0cec6670dba06745848297035e1b740ce82070d0a199434190fd146e22ba0d7c19d040e230410288af03ad067610388c1035e075c45788c103ae0a3c04d819d03f2121c9c6419d9182026c33386650b6e275c0ce41af81361a1434190fd271a121c10388c1035d081e46082070cce1b74584829a8137199c36e809b161208e490184108473199c36e809b0d0a1994341823921fa28dc4578c1884730ccc6f6409b9182120c04d80f1035f06bc14780d2846f1a0c48f41af8d0a199c3328683035e0a5c0eb800b21f9026e1d286850d061b74901820701da03d4073819f046e4d5c1a8842f158e0d748b6809b0472088c66a884d1a0508e6341868501364814500822326ce297468042378dbe1b7423086830d0a026c1118237240a280411c823b199a388467e843526ce339a11dc683091e285a11cc68313e508de66a8e2d1c4e08be8538d02840f480c34286670cca1b5434180d304e609d4005870b21fa0672102c6670dba4e5a0fac685255222bc0ec416f8d060b0434281d902dd075e3428683081d067634186390e3e38e20c3c68321f9061630d8c9482ff2e2c646414f9c5a33540a7836e82df35740b2c8c12209053e9d88d99077e382a065c20b1612352a042c0cb05d6008c04241198a960b7206cc5671bbd035644e80d481870364115828c80c3022c04e80a30b4e055c10340518a92149a012c517224e126c69e400791821a744c988c10d3a009428f8061000e014430586a10e1e19bc36280c30bc238dc7b981db15f60714930842d03ad030e003805100c2182c012851f01861f941bb83e281870094030800700a2030c0128665000e014430592d1038a1a740eb40c38c16147c06187670472455c1f140c3a78e18c431989e280c3014400380250cde2ccc030837b0e0a35f46b64061804a014459980070c164f1c350869d0cde38f42f081db029e48cc319819f0fd1014634e89ab02de05fc012851f0d3a2b343508a25000e1a1c337866500a222dc43d819f032a42b408c4051854201445498f55032a256a028c1871895001e01281a1000d01064608992800f230402080250a3e1a7456686a1144a1c3c343866500c22a6c57e8aed13222adc061800717c628f40b285170c2a469c0284165889e2b5a030c8c1144a01840b2818516dd05964608a2500c205940c3c2a123ed05962df851f118226a45af8b290c362f8c6319313148e2d1c1ae816480831a740208187033a264c0128b330d3a147c56686a1144a1c3c36292eb148e10b417581f4833b1a7451441878082009434e817f0e1e1b140c389a913222a24150842d1eaa25820c3c69d004a147c56686a1144a1a1c4c9854f030a147c5af8c63168d010634e8993004a147c34e86a1144a19bc0c389a916be186c6318b47166601045948be30b7a171c95f8b3880831a7417882e91262010458b418785421a743508a25004a147c56688b5145105fe34e816d918228020a8c5190645046672680d32466082c0a8402591820092030c5490a9e324a028c2a91549009634e89930d3a285c02880250d3a1a84512822f00c212bc555891f02da2704293854f023105b634e8673058631441768a0d0e0e092a08cc9ab14520d9c4f94061804a1a7435080611c7a0714036d1cf1355018602880250d3a1a84512822f00c212bc555891f038e0bc427182f90a9e4e0c4d54061804a041c11b40518d3a2802012c0250d3a287a012c69d13560a8434e86a1144a15243438a17140228ec25789f31466226c61b88b512f207144e0868d1451007e00f88c102fd007e34e823b003e) (q (ReplayFast.packedGroup 6 0x229452041378b7a199c332827f0b6204da0b7c16f004a04bc08083d108f200742de81b901d24b6c103c199094d06e60b7812f07a233140028cad002a32dc1d280250d0a1a0c64f818d02d2102439e91e101f2405a0c6ccad002a32dc64f822b0dba1b8412b868502aa1a0c41888c109ce328a0b7c12f07a233141a2846f08f200146568015196e013c1d28025085e114c64f8bfb0e7a1ce48f087a1242a405c2068cd90b12179413f863c825f04bc0124101804a1a1434181011eb10416656856b198104061ec80250b7a1a1433386650d0604042d890fc82030f640278025003a09fc24c40ab826e0092027c0250b7a1a1433386650d0607d2012c101074a013c1f78cd5002a374406e83d91c36009429c934d258e38e44018d9504fa1262027c479020200143428683009e38cc6b783db0452176a027c18d02020e940128005009e04140b783e5027602ac10e81b90e5a01da0dcc0150dc21b7412791912332081c0dc868326f235dc1128c470a7e08664608a7e840f354c8f68d568373370c6bd8dc1067e0862055c005020200940c6804f020a05bc1f2813b015606e48d840ab874a005437086dd049e02ac396823901ef1a1434181648157005437086dd049e09f41f283a5232203dc0558da51b520cfc80b83931b5a11cc04882d3089a36da07bc3a51ac6405c1258d668157017c00a81a90156370c6e0833f0922133407b81251a5102ae1d286850d06037412d822500e61cd43c5828d063202aa0b7c3a5002a37446b883fd1c36037401c80730e5a464480b8e27108608740b74105809e063408083a5004a001400a83db07a237446b8813b01ba01cc396872f233247f49bc8d95043a36cc08285e51ebe081c71c85e91c4d087607986a6840f00541ed8dd116821fdc2178bfb1a05013e0c68101074a009400280150dbe1b8436a86dd0b12013c1ed83d12642374409d80dd00e61cbc3b58ee90746389c00d833d040e0aec260836d085e10d468180e923aa1a9c1274207805a389c6938169043a20cc681419d9ae2005434286e10d061b740b3c25702c9013e080816707fa1624012882909361d945728df1009d059e2c48166831b1a0c3428cd5275a040466a83db198a00146568cd1002a32dc01286850cce1994341818d19623b7c14084cf074a405c4148cc9093e24da0c6c005195a005434286e10d061b747798187849e0592080c0050d0a1a0c08085e319aa35c47198187040d00960c6802519aa0fbc9bf4025831a00942c480150cce19940ce823b074a0f641f785b71c364e346e8827f01ba08dc880424b8122126211dc18d26fe05046f641018d0604020cec18d000a1a143418b9d1ae106360128589000a1a0c0ce8cc7074a06346568d711ac635bc1f2813b1ac20cfc11c872d2322466480b83931ace13342398d231ae616946a991ed14ba355c24d85fd15a108e600a8c5f1ab508de079872d23221ddc80b8e26831b00940ce8cc7031a08a2118c039074a162400a80770e5a46448cc8393043211cc6bd85a51ba501de1d2807684530e942c480151c6633446e78e1907ca00e406e8e0700e60cfc396919123320e4c2398e350b4a364c10cc1a725bd081e1b780150d0a0f0c1db8e011b860e0c229842f19ea08ac764419d833a1a1434183db0bc50676719818d8a7e20a20c3c47706de36f411c416f9b66179408240c1a2162fea037c01501ba035c6764025800a005436f86850cce199433586e10daa1a0c36e866908f201bc0478091018203245b89121163a181c4f28689004a065446087e080df11e4002801500de04ec0b38e0b19aa37446b88dfb01ba097c0798cc7093214fc25383a5085e01cc396872f0e621e848fe876b17f6340c6998e2706820db40b783d91c36483c802818d24a105be00a86df0dc21b5436e8e3309820aec0c089db026a0cea0b3c6850d06176a09dc2291982011c656406f8d0a1a0c03783e50bb101be002801519aa37446b880dd0072331c24c853f074a2b04039842f08a61cbc68191fd17f500160378004809f201442e4005800a013c0e286850d064814160819311a228049e78236826f1a140c340f98b1243f2002c137009e1b7c37086d50dba00141ed80f9026a0aea07cc68503b204dc00283db07b2013c34280f92162362207cc6e1002a1b7489a83db07b238cc9908cd51ba2037423b80f90ea205a4079853f1c3e1d140b3852a81f303e41034005826e0e9402786df0dc21b5436e816f033a0ff409d82bb000a081e0968d36835f29640ec40059c3606bc0028f771b29001600a8dd101ba2b4c396875901f200148878e391be237ea0d7c6670cca4e343ba85b6833b1a1434185db0d0a0764954804f002a1b8436e819d03623bcc52c419d81e6199c33286830b7611ec16081a10c6a14aa0b7c1370d0a331466a83ef1ef233442668125194d04de1b7937f040e1a1423b90b1223d026e342834b08820e2a027c04f1bb601be02d80150d0a1b8436e81d9216245741c5845309f5013e0e280150d0a199c3328683216236ec65d803b009e37b42f185db07b60fbc1d285891bba37a403780090b76317c685872d08de46646f091ed1b3e297424d8c4280df00546dd80dd170a37bc036c4730f89013e3418685240a1a0c468806c802b04dc04d86850d06178c04d801500de2ebc66a401580de026c3338665002a) (ReplayFast.packedGroup 6 0x178c2d1879f074a026a036c3a51b2a16240368d85263e1cb48c88d911b0e168c3248d9680db1a1422a882d10a6361c6c580a9259a04843cf8d090e6e2b4a027c04f24c600140d9915d00b6015c019868503b2088c01a80250d0601b404a8ccd193e33043258649221a10dc66a8cd903ce168c66240958dba1b7c23286850d06025467e8e051a2e2c441d282150143230410740958b12192c32480951c1636147068e310b46380204ac589263e1cb4397919123fa36448868d031a0a168c67a406d802a372c65b8ced1b8206fc98f404f806a16240128005002a1a1433386650dc21a0c36e806f1b9632dc6ad8d7b0072069c03685b7009e374411182571eb23c9c7b28771072e1cb42e4856b233228046e081e900aa0f4c05e838b1b9e10bc26a80a080db00540378d5b004a35ec0d38cb7000a4e746e58683006a162434285bd0bc601b41d2822322021dc43969191233207a49be85a31b86364467b83470ad901be3418025006a162400280150d0a1b8436e806f012a3334658864b0c924de466a8cd90ef6178c03685a30f3e0e9412b809b998a405c6c88864812b00d4341802500de162400280150d0a1b8436e939d012a363c32586491b2a365c2f1806d0b460e9412b8d8722021cb48c892cd1b22362c4168d84812b00d4341806f00721624002868526f246643968c5f074a3c9c05585e31c5a067498f87e71c1501be2c48025000a32b46a98d6b1c62192c3248d631ae2168c6b9406d806a162434286830bc60e9403685bd004a001400a806f196e356c6bd939d03d61a3c882406f8b12192407b8cad1aa635cc71885a31ac501b60128005002a33346c7806d1b95013e01a8589004a001400a86850d06057c793804f0c9633346c7806d9ad64e7405b9378809f1a0c342801502ca356a01ac025000a005434286830bb643f466a8dd11c5a36549ce825d0c9238e40a783a5006a204c713804f1ae2440439a87ed0f160c64146822303ae06845e3404f8d0a07649318223045d00d6341868521fa176c01a81c51182289444d8a1e806b005434286e10d061b740c38d70804b005434286e10d061b7401285db21fa07ec01a804f1ae2093c882897526b625ca027c0150d0a1b8436e81b1035d00d6342822303b200546e88d71044a36ca012c035004a00140378025012a02ac0278035000a026c03640ab800a1a1434183a50bc64ec204dc09b0b4a057a04dc36f0d061a14053831903b2162433386650b620fa404d86491ae638d488284d92702261a04dce2f1c2a35ac130803918be1cb439a91910f16405c0618e21105a33f2036c685012a013c0ec8035004a162400280ab0b4a026c0368e1481574ec41fd836e813704ec2c486850cce199434185b10bc60e943248e1d0156383204ac035004a00142d485af1c5a192471c404f806a0094002804f00df335466685a50c923362027c035004a00140278e151c3616943248e1c809f00d40128589000a005437086dd012a169471693b106de0fec02782571ae220b401c8c5f00de389a04ac0350b12001434286670cca1a0c2d885e3074a0254036809b1c1a00ec055cd910f3e1cdc62f409b8c9200d2036c015273a38bc0368e04812b005437086dd009e095c41680951ad6388401c8b8918bd02563248d731c5200e462f806f880a4b3201ac015000a00946e885a91b86372c0378ced006a356c00a8cb7007200146e58dc307660dbc06f8589012a0fa46e0912f1b21025600280151b9632dc6e183b306de0fe44168dc7068a08c2037c0151ba2372c01a8d5b0d0a1b8434186dd0126059a01ac0150d0a1a0c027874d097207646e0803319da088c25d4025802a009465b80051b960f2c1b785bd0c8a374c2d783ff028200546dd80258b7a162400280250c8e192c71785af1c2a0ee41b783fb006a013e02d874c806b00549ce86850dc21a0c36e8d6b0072458c710882d19fa095c1158fd722090096002864b199900160028025020200d40278cd1020a01ba027c101004a00d40028015009e373c6ad8dc100e715ac037c6850d062032027c025025e00d4002813b074a1a1434180dd00e61cb48cc804f00de43f42c48a5d0936230450f8a0113e60dac6b093791b0901be09783a5000a00d409d80dd004a01cc39a87b3020202ac2c48d650c8e35cc706856b1182173a02cc5bf08e9013e00281011ade009401a8e070ad61a143418058806b00d401285bd025e0f4408092db01d2026c0278137003a11e41034035813602540b78005004a04bc1e8806f018206346b18ce5006a03e20c6c6dd002a1b8412b868502aa0e94341803918be1cbc8fe80f919ea08ac2048169106223042738d1281f31a1434180f91da503060028025002a1a143418dc31ab600e407c91628137009409783d1009e04dc080801d0b7a3a9204ac16f025e0e940028015012a10bc22084531ace371c0608cf8812b05bc0028025025e0f440278137074a040400e85bd002a1a1404a80e925b620b402a8e111ace371c1c5803918be0cf43969191227e38a423d8206812b05bc0028025025e0f440278137074a026c00288c10dba005437082570d0a1a0c04a910519c9025646086830129026e037801502d2026c6b38dc719f2440492b840881371b7c37081b9013505be0028025025e0f4402781370dbe1b840b78cc9105a110404d818d0373))))) (q (q (q (ReplayFast.packedGroup 6 0x26e48818748824f049c1b741cf9b12073a0dcc61503710cee9e384fe86670ab488b432f838208a440a8266865b0bac196432586d605b2191c8c1262d0c864608a1e816f230405b431991821392109c8c104250c3e4608b5486172304512430191821d0a17cc8c122d50bc646093ae85d3230446f42e79182311216ec8c117f10b6e46083ea85ab23042e142d3918221e2166c8c111e50afe4608bdc8577230461c42af91822d1a154c8c114cd0a5e4608bc28523230448f428f9182253a146c8c112b10a06460892484fb230455b427991822a6a13ac8c1165109a64608a1684cf23045164261918229ca12fc8c114a5096e4608b6684ab2304629424b91822e6a124c8c1174108ee460893a8473230449a423791822702118c8c113e508be4608a3c845723044bc42299182274a113c8c1126108764608952840f23044664185918228a20bdc61106f205ea0bfc18502fd05364238caf029907d6307855b04162c24317828283a3156c77991af0c5e03fa0afc6c701ea4a142c98ae705d6164c108815e839f2b6c1b741a7a03a0ac20bbcfdf1321055e30a84612142116a052c15701520bcc30a88ab09f6029209dd2a91d3d04465868b3c81b30d8c1b740c189ae0dba021c0610f35005e29d8016804b04ec1c44017834e044429f8017009600940ca8d3f06de0a5406080430d3a04f40cf8d4500360362088c887004a012c0bb82f7033e175c2de80170c321c4c21c829506ba010c0888153063e485c3f18e66834f20f417b81a702ef005c44381950e2610e42eb8177009649640a941a78a4220f40608025008634fc00b836f027a06540cf853f21ae1a9c6a280d981b205de4b18965121230f44b640d9962a38fc1e483b71e46073c81d40c1804a0d2406c4025910e16f402580170a3e01b434e86c50e2603042eb8439004a38241a98029072a081c14f819f01a60c3441e861902a60c7c5f184b3059a399c8fb8974804b1c4c0608439002e012c44385d7004a16f428f806d017e12240a990bd12c625944b9897502c715245de4153888e273444d89ce8223320c5f187fc818314fc01288870d3a1b1405f852101b207ac9128029107a0c344f14043910e34fc00b81d90af6010c060813d017d010e28f8744802f14fc021853b002e030485880d98e260f3a060c71302ee10ac6fc40438a76010c05f801700b614ec443857b03ba147c34e86c503e902fe3b083f906dd010e29d8025827a34fa00bc01701e2005c22e84ef00960a6a00bc69d002e09340cf801b8a3e104a00bc0170dc61b9c127912101ca148406986a70915005e27781952242147c34e852109ee03140a988870b7a1b143898043004a0dbc2eb8439002e1b9400d835d259639c408880bf0a92105450e40bf80da11a4928806d029615b44dd401b8e2610e444385d71a7e006c3898439093604f45b4401b8a42147c75b80ad003638243a284a2802f07a43bc80ad0032005c00d80c1055e12f407a404385d62932012c3a5108e148469f88870096088c28f869d0d8a058c7f081eb043a4b2c7828b61181a04d40cf812d09ee054c12c8043004a02fc72e8e5e817f2b2406c83af1cfa02fc72c40d99cf6395c05fc755063900961e483b71f4640ec7ba8ac901ba0092021c1a700c60e942de8c1d017e010c11380dd25021cb439791990e524de406c81d0844f0b547578eb11cb639841a2846f092616e210ec69d074a148436281eb0a3e211c3a28760842b1b8c76041518a3e01b2002c00502a1083e002853c840f00146474205800a102a100c005064507d60028c2e83d700144a541e9800a0df20f3c005181d075e00292d0837f001446241bb800a12c20dcc0051ab106be00284a4833b001481c418d800a3afa0c3c0051d7905be0028b8082cf00144994165800a1f420afc0050a19053e00291e28277001455a4137800a4352097c0052569048e00291a6824300140dd4105800a0922080c005069d03e6002853681ef001437440f5800a1a02060c0190036159204ac51300db02544e4819300d902564d088151342030404a8a0481d3171c1b740c385f610ca060c27904d102f61608c96816f1864310830e813712341b7406d918228344d0806d102a09e404d40ab86d20dba036c06d1391026e502891500da026c557928d138d026e4d08095863a0bf4298822680e70014100406d84d2012c277856100d901be298836e80db262c4aa8b59187a27e2027c36f18fe128481840158dae3bcc9564005802a04f40024015800a1a140278de5002a0dbc03683bd0762376c9838ddc80db005434286831fb10056002801501ea37b200ac0151b76013c3258de4809f001434286670cca1a0c02783f307ba37b40fa8005009e0fcc6f683e71bb60fc46f4812300e63572027c6850d062bd201ac3bb06dd009695b831c800b009400280150d0a1a0c01a8589009e01b465b8d9b1af64e748f691990e5a01e41d28f270bc63742036c683009e00d42c48025000a005434286e10dba01bc0ec8a59034a02549ce806d1b1e4db48cc872d00f20e94793820480db00549ce809b06de192c36e80150dc21a140ec8a59034a006412990b11ef2162403c872d23324db4036409b8d0a1a0c1d285e30f39025602786dd002a1b84342806f03b229640d282530d0600d42c48025000a3334658864b0c924db466a8cd90ef6) (ReplayFast.packedGroup 6 0x2de00e80b30472092494689b88167029411484b3008202dc00380a50166007405e80cf0472045c12440cf8aaa057c53c82a6817b155415982b7053e07140af87e5021e0922059c041003a1b8c2aa86d1000e0a9400e80b3014a155437386d10dc603e427c84031bee22440fe8619017a0aa4140826105f221dc9b340bd8dc608b205bc041003a1b9c37180b704761d2405e8281019e089a05ec749038a4a4411340b7814a12cc1c2409f851a0354147409da19e13f40a5821c812327e406a82ba803b0d4c04e801d0dc6007c073809104cd007628c801d0a6a09a200ec51906a6027404f90cf080648fc0c284310dc645d405b8619003a18cc318886e816f1b8c30088910a8e3134190409f891e27e204ec51b046102463798f1f0de61964048401d803a1e6416640918dc6434427c86f50c32482c0c2408f803e008c03e860b14e9007e0c982290382008c16d8c69003e099a032c28900c901f60c980b680cb157485b4061a2ae05ea00fc02305da1b2c0eb81c7003e056c1a980f700c20e54032809110dd01961768d071a6901861a9815b05da01b43808c56803f007c05b82ed03ae42e403080650046071c201867d0c0e023c003867f02ca0aac14f82330bc201041bf93d280c3018400fc711025e007a030c02305da075c0e3809f03fa42e420184b300ca042c17081470c321bfc2fd812f013a018405e8229045a01f41174147861622441908147038242749ae822e828f097c519827c821712cc52740bd843208b415f40618436018412d409fa172100c01184b300ca0c2c17681d7038e37dc3038605248a0b7c19085470dfe0bdc0dd82f1213a027c13a40b78046029a04fc30b24b207049c1822e813b0c2c19082f1213a0702032c02305da075c0e38065014e008c17681d7038e4a54683862b22ea0194003893d013a02f49f78f38813b4ca4659407d86ce0aa2030c275066a0aba011c02300fa02743658701026d008e04e807d061202dc18682f70046018404f836d10de0b344138532816f027403e830d00820bb429081991362290c169409f864208c4203809f057e271c1b587b8813f101c473809f05d20c6c3238ef0813f101c19287b880fb027403e8711030e007a03ec06100fa07f4104809f016e042c0a3815b24be211415d410b85da027403e809f1cee082405b8023064201842a5810b07ba4ea2085c36d082102de73b80f1043d027e03e809f00ce02dc176809d0372082473b821f018e43ea05bc615041a082473b82ed02b60b841568451043d027e03e81fd00c20104011832105da027c0ad835305c219fc03684032309027e190854b0966434460282ae80fb008c19080610a96027417682e305be056c339807d1156027c36b832c80fb0bb416f867305c6056c011832100c2152c04e807d0dae185404fc70b0c323e04118407d813a0bb40eb82e302b6491c06890fa80c30274011822305da05a40c2860f0ff2010c108806121fa0dd42ed92a924aa027c160800920223c6413181ab0e7e3a440a68f5b00fa0c34180409d832a099c349809d05ee1bca04ec09d02b60bb4170867f021502760cb82ed016e18540c68719067244d404e40b784ce02dc0c293e9044902de133819705da183c10882e3016e0bdc37a419784ce065c9f38184832f099c0a3819711e218641c04197920e099a085c353280e01b204ec10b032e087a011c2b5013a066c0118185020e0bb412a861d013a099a12ac0410c26095420385eb2192197432f81fd218e0ac40a381c505c6492c3bf42dd85da4e1a15ac09d03360bb43658353102e150438c419b813a0bb436582b502b60d4c40b819b08fe01b433f832b05c1066e0cd852a856b02740cd8b0a8227101c9ba409d813a0bb4309811306ba075c0118185020e0ad415d82e70f8d0ad6203923f0f7227e2089c107003e008c0c283df080e041c176861303ae044c04982b505ba10ea15ac8bf18c60c2a089c3df0046041c1d382ed0c26075c16085ed137d02760208023020e0bb4365815b06a6205c1b687011cee0b8c17082090cfe0a7c33e80d300da027463281890e96044c0e282b487bf041c11842559f7a09521eec40704610f6e003870a87b303049bd43d381b2130a1e8c19b0ade02860508290874f11fc1d343cf934e16fc4d243cd81d2269a1d8c3b320ed0e961d2849480f30e9403c436f87620dba1d6c3ad06dd0ece1d9836e876f0edc1b743bf877e0dba1e5c3cb06dd0ee61dc836e87870f0c1b743c7878e0dba1dac3b506dd0f161e2836e87830f041b743c987920dba1dec3cd06dd0e461c8836e8777136c1b743af89ea14721d5c4f50a590ea627a84bc874f13d4214406d8a1e01b21cbc41d00d90e56210806c8727141c036437d884601b21bcc41900d90db6291806c86d3142c03643658a0601b21b1c50100d90d5e284806c82bb0574036415b82b601b21a9c51500d90296288806c811b023405240858c1602121a8c0191e19032e30780ca864f0c9c53d40758d9201d2199c2ed06650d3e362854480170324005434b85d63102180ce77215d06fe33c81be85e30c2c19082f12625019631586a100c902f62e984a105ba0b6c05e421384260c8c4c5422584aa3ef49f383010c3231740c241a98072507c11281a90edd0d1e2e5836e868b267c9df89a2868319ec7b0413187ee04c41b7433d9316)) (q (ReplayFast.packedGroup 6 0x25d414489ce804b0e446fc90668007004c7e4803f09de000c8818859007d000e7e4803f0446053c81380031e2a053409f8e8c8007211c746941f0e5a02ec8cc81510b1202f400193790011000e009803f0d6a18542d285a900ba0e1c22b80030246009205ec013007e13bc66d80bd20ed05462ee87dd20ed053e0a78f150096004c01f84ef0e5611748a3414f844601fc746814d817610bc764407f827e00fe009804b007e1a7c42d86bf0dae1b6c03f8847019a4424009803f10b601fc34f86bf0dae1b6c0668fc9107641d41dd9102819b05340ec407f802600fc66990751d1a0edc83385a900120f0c82f873b20f2216c2c484551a9a3f2402a92e31e2a46643968dc8807f41d40a8803f029e3a3201fc0130096054469f80cd001201fc7e4803f07420e7c5ef802d024a324203fc1510742031c2cc403f8026211c78a8d3f00fe03b4559902720f2191c01f407f82a2309403f4151a0ea419c1db8e8d108e004c83a83b5076e3a340be8d3f20be3c5414c804b20ee417c8899027018a2acc2ee9079088615ec2a6800903f60f5c8e3800d058d053e1e1915920bd052e017884f041a3df2097c04b05d6213c6ba40978096076408d82c7052a025c0a54115940626540978117022a47e450c412f9242045450c84af09aa04bc0098a2109864b1405589f509e2052c02589d5132a19544d6414b8096076408d82c7052a3f02097c04b1242275409789f5020e0b1c18f412f8026045450c899509aa12bc261835d01b213c45a5936f135904565018995032a26b461e8920802301844cf898700260454501812f13f209dc2de85d70baa27ec025869b138e27f42a48a33113644e40b1896d038a07240e689b5028e27fc943861b11ce167425b84c90fb200420a3c01300960bac386869d0422183c3f7877e825f045403789f8822b004c00b8a0300c3012c4e38815133d012e00981e50096134c213812f00c2045476d412f802615bc4d1819300c2267c946890c822b0f440c98aa100c1043e5e9891681b719fc03640bb87062c4482f4061802607940098061130e279c0254061967e064c08a8147002604bc08780bb131a184477e8061245902ee097810f01b62bfc0a5898b017648c49f38fbd05ee05da0a5c56f0025036e06d8012825f04bc0a3c0130096005c4c584d3084d04be4ca8121a622263a05dc92901762a8a087c10f022b0794009410f868e043c0558986821f261c009804b09a6452a086c0d7154d042e00981f9024219ec98640f982b63122044c0892419010e17694010c1e010c108879b16fa043417140f7938e13544e540f580261a7c2e8850515c23892077c9a309aa267a05bc9cf134e205451340a7801a15f451340a19d0e41541db83c320a2456482740938c720e34404408f8c8e1bba02cc0ef1b1a43ea020cedb16c5008e8a38776803f3a3c83083ad20d10076018815d016d004e020816d002612bc00e826909aa2aac148401380260f4476d81c0803b023c18c801307a205b49df82688027010402c80130cbe0072009c16d095e004a00dc4d50156006a009c059002628d41874013865e0164262801321de08e426e802307b1004e1978059098e0d7400991f90142007c0a8851702e213e4049840306e6118a050c059065e0f648fc82130047004c0118769014d022614f8f5480b3023c114823722720702011c32f0e1e01ca00fc32308f9007605082b28027004c1188c2d02d9006e1a3914a8027004c134818501ea08c2009c2690026183c362815100361a8431590070ab645d41a0906f029d006e02080130036007416a801f061605441518697096647dc1c28320803b1c3c111801d03d1006e0d082688027004c00f801b045e09f4144927d04f1006e1348229014e08ac00f8749038a08c47b9801b0111007e11b823100b2007c011818501eb0e6c0a84059808201640e04023803e008c0e340efa1f614a458540e78d7232942e885d51752063c6508bd1069d035652c81b11589009606a83830c2a449c0c180e701de1b4c17982ef1b8a009402a869f0d7e03d41268221018a13bc0d140f5907633fa012c69f004903be1c1861501ee0d44077838881cf32041c186150d3e060c36686db0e2a1c4c1a8838906b60d349a78ed70242079c06288ab034503561c18cb3205a0d240ab40cf819e0ee41b78e8c819f0ec474840bd868e052205bc6ab00d902ce04a839708b5027e7278f5107723d2204ecf151f3a05ac79e40979f7e02461e48e6480fb0f24745405da0be3a341d690668037006c1e890ee8037054421786190e1e0b0c00d8185080e186c18586a100ba179c1d382f7052a0b6c18d900903fe097a00dc61905861d9c38783db000e375400d401f80fa182c00f405981423b6a00ec09f01220c8400e8059051e0aec1548bd3012e092a02cc01d0166027402c889b061502ce140936904c101660e481cd038a00742f2809d061601649898c670c460d84174821d040e029408a84670f02080c8618249210e402a04ec6e322ea1fe42018365013a433c124409f852e007411d809106424da44e340918452010404f809126ba086a04fc0910dc61554368801d000e02cc1d7836306ca03d46fb9175033a0ab416b81fb024a0a5416d82c1107d0246059801d016e0a8c04f8f55012102de0598555278e00741d780b727920a9c2c9837d1205) (q (ReplayFast.packedGroup 6 0x53e02589cc829b012c4e341498096271209fc04b122104a602583108237012c0d1410d80960a6a07ec04b062903ee0258ab881af012c4e840cf8ba2004a05ec5d5002502ee0258b22816f012c14a40b38096272a04fc04b139d02762eb8012811f1ae4009407f8d82004a03dc6bf002501de0258a2e80ab012c4b3403b809626ba01cc04b052a07647df4001800604d40004033809603dc40a80ee8003004c001805500ee1ae42eb85d5007200cc7a6800103ba3ba426f4001800601ec009803903663cd40d88f31005e00640198f4d011e3cec03f822300aa01dc2eb85bd00763d1c1c5842f089600042c5889924ae0432019c0130166023c79d803900fe088c02a80770baa175c2de8403013e393c8588033003206dc0d881b31e623cd408a803b1e8e0e2c71d8639001a3d4a01dc0dd0076027455340338026015403b85d70072027c727808f1e760374201807f04460774913803300a63d1c000887711321cf43988aa68167004c02a80770baa00e405b8f310166027c72740b791a6004a059c08f1e76037401c807f0446000c03b80550b7a01e4059809d1e6902ce00985d72162175435c81b303ba382426f409d83561cb43be919924ea46ac9b6408f8026012c03b80030d6e1acc9579203050e004c025803900aa01dc2ea929f1e6201fc12082350bae3b9c7a990b1011e393c1f08f5b009a3d2413988cb0b36230c7a2408f807201fc121800100aa162c06b8aa70096004c02a80770bae00e485885d51dce3d4c94f8f3100fe08d479a81ab0486000490182230e5a1cbc3be91fd24ea2bac44c85e51ece3d3201cc013009600e479d805500ee01fc74f85d50bae027408a8ee7011e3d4c3108a1a813b012c00980771e76480c00186b70d660a1a01cc039013a045201cc01300aa01dc796807f0446175404f8e4f01ba00e4553872d0e5e466439480b323963cc2059cebb1db63eb204fc13d00050276142801300ae01fc02a80770baa175c0478a1b0c423d4c31c8bff21de26ea047c01300aa01dc030805700fe175400186b70b7a0b2c75c808f2782284a047c04b13de2e7c03990d280ff012c009805500ee17542eb8265052a3cec73381d91e5a111c144897512c6311c9d980172622045203bc01300ee015413b811480ef004c02b80611ea2015403b8d3114e219bc76d8331079d01de02586eb0d263d448a38c130536023c79d4055802601dc7a8826500aa3d241db8e4f242201fa02ac07f22b2004c02580771ea216a479885d10b1201fc04e8e4f0e763d4c1a4838927320e0c02a8f2d085e00048fd92e31e761dcc14a91fd0446226204ed0eb018e36f203fc013000601dc7a882651e8e0f0c03dc13d1c9d01de001807f00f601dc79d804b240636f203dc5bd00063d2404f83b500f501de001807700ff3d1c1e283c11c9e01ee0a18f4e80ef296c3238f52804313a4010406b80960b62031c2ed02b60b8a02ed08f208a3ff475881f31ef5015e02b831d008d015e4be82fd008f012c4c0404580962a2c19440258c1a02ca001c0130096000c27880250baa34fc08a85bd1d7202da012c013004a000c66d90770f7613c464d86c121ee01143378dd8804b004c0018c9b0026000c03580252426004c001805720ee175c7b590b109e241d4704804680af004c02580030b7a1eec20d802524263dac02b9027240614aa02bc0130006191c83c84f1101241d4023c4cd20cd0096009804b000613c464d8d3f004a41dc023841b1eee002402b90270c8e045483c880920ce16444e79331134d015e009804b0006326c2788025008e3ddc00486c10ce641dc69f82951dce08d483c82e5249e163c4619052808f004c00184f1004a43dc36b86c10cde47fc83b8d3f19361604022c3cf009604540a485bf102a273a01fc04b102a111a012c0130096000c2788d3f193616f42eb80251f9200fc14a811b088e409c1448eb912e900fe009804b000613c469f8c9b007e403c02390790c7233741088f0f0089011e009804b201e011c00184f11a7e045464d800d0c4208444e789bd05f60c4c82940478026000c2788d3f022a326c105827b001a41e201fc01303fa088c0128003193613c401f8009008e1afc36b86db08e1011e009804b000613c469f8c9b0ce63b0c17280459386414a01fc013000613c469f8115004a3f242de8f9d00ae1cb40228e8d07da0f8401f905f20ce011c19f93110eb5011601c8076804b004c00185d70b7a13c469f92a921623de40ec8223004a00c40d981b1201e00240228e8d022a015c39680791b92037478a8243204d015e3be8bef24e9011602580130006175c9548f792162009401881b10012018c0d9900f034a0764276822309e234fc7ce83ed07c2417c833833f007e0114233878119e64872022c04502663cf201fc0fd01f63dac0948f3c804b004c00184f120ea3e7403d805b00a6015c746905f1e2a027479e80d71559000e01280030906419a001c003004a031c2cc8e8d038a0e3c06783ad00ba110c6e24025804a000c01f80f50742419c03f805d0af6033a01fc003007e3714858911f027e1162012c013000600fc0d884ef235e46c4068827f107a14aa001c01300060b3c05d8613007e13bc269802513f2284c1c8913320ce0d740c54025817600fc2698025131e27f494684af1236041c1e989ee8177012c14a9027004a) (ReplayFast.packedGroup 6 0x8a073c01d0ce201ec36b86db04ae012433f81a102f6039c3e4822881cf06bc201867100f61b5c33d81a11776068409480d38c72075a04cc227030a00ce01980b8803b05ec04c807f0cde007486d90e11f6606cc073401d813205ac36d807f0cde19cc36b8185009a007c0bd81a101a2410c00e837b03ba06cc27d844b1c7618e4069812903822e0c82b40d3836601ac7be401d82f602640b580d1208606140d7840300fe19bc36b804d003e068407381b303ba0ddc00e8bbb034218e4069401d830a05ac36d8f3300fe19c436c81a106762c2c00e40e7830a06bc201807f0cde19cc0b586d702f6089c0d086070c72034c24b8f7c81a7089c34981c10de5034603f866f02d61b5c0bd81310afe42c47044099809a007c04e83f307da42c47bc81dd036e06cc04c86d70d9a1b6436d816302be083c27d80e301a2116c1d4839281a3000c045817b044606840d780ad0806181c1d4863902b24194218814b228e0d5c0734099809a007c04e81dd03660fb41f983e101d602640ca80d10dc61b9c28b8abc81a3007c1f9804d01d60f841f680990a5e01ec336809d03ba06cc0da81a5000642c409d82230342041407080590256034406983ab04b2078c16182eb05ca232c1b48637137e41fc1d287ad23de493480986492005078e0d0812902ff08ac097d05502fe4142068c13b0342034423f8487025e02864df814a813301ec336801f013a07740d981b71ef242c409d85bd038a068405c816501a2084c09781250132041402c81af024e100c4df80a102ff13347b440998342034405c817b0dc607b46108127042e02640bf4165834214aa0a5c1290142438a02cc61508c9007e0bd801f021a06142ee861302c9007e0bd814b00fa000c8a6801f034204342ee8c8502c615cc21e8059047207a4193807303ad01660bd807d0006453400f810d0f46058c0a585dd085a3c142bd8c850342095c175812900b1052e0c2810c80fb122403e408b83c63bcc106808b02ba089403d84b91589022e0f1808b03ee3b0c729801924e6052c0eb4217899a3dc20ebc227034200340eb420d845e2eca0f1cef3084a0574112807b0dae1b6c8d080d483af08ac82c401f83ae007a0bdc15d02f602f403d816302190566201861904f200240868159034202e410683d5024e166c22284d503c508361068649200640842f49275191609b2106c4310c9240820d7c1a10b5a06840868159035e304c05a802320e506be00181a10c92501c8124127824e09dc0014159817a05ea093d023021a0684325864920d641b405e80b480fb01f4093410d82b202e2066c03d0942000a05cc1a1017203343d485ad00050336086817b017a057403d822f043e000c06680ed195e211c11a40cd841a472410b40b9821a05ec05e85a320d203340d780b9000603b410640cd821a05ec2d190690b4a00240ae807b0db61b5c05e85bd044a162481480cd041a000c23d9322819b211c0668f1723f63f2a086c1a11826451c05a810d04ee2a0213cc6050c121b5c337807a84ef06842d64093812649c213ac20719b909065558916844f068408a40b5a28e477a03ec217041a02d403e9068842f085c01a83c91d11085e83083bf1d1d08360c783b31d1d075e0eb8e8b0786416a0ebc17d076e3a220e0c16b034209040eb81c109aa41f4834858d20f505960758163030a01ec9088599235103ee08a800d0de9011600b897104d202ca013c045004e0f240c78e96808b3a6484483b7211d00be0228a9d01f5009e74d83b3211500860178027003200820acc0c1077627e2088c1112116423c0ac908482230444844817d2105044601a818f2101031611590e2805700ac01380190ffe085c30140a1822208345a44007800e031c5ab405984560282003c0f301d6062c00380cf00b2060c05f4059818e461a003c0f301d6031c017839d017e062c2ee857928420164003405d89560172003c165000e03cc07280c5012a11841cb822717464faa02cc01702ca001c017802b00b20ea49f540f79db62672025c04b01ed0166025805884e7012c3bf40e780960b72009c04b01ce004a00bc0170025054e02581528277012c09d411180960442134c86d0025099e025852484cb012c16480128107020c0094263859e004a130c04b255d097e025835e84b7012c392425580960d0a128c04b1a85092e17a80128493012c16342438fbe004a120c251002508ee1b880128473012c14e40af809602ba081c103002508de20b8012846b012c87442339076004a118c04b1ccd08be0259202845b194c009422b8096270a114c04b0695089e0258e02844b216c0094221a572004a10fc04b2195021e0258086843b012c74f421b80962f1210cc04b173d084e0258bde841b012c586420780962ac20ffc04b13b507ee025828a83f34b4c009406980d2004a0f9c04b159d07a6025917883cf24fc00941e5809628aa0ebc04b118507360258f5a8173012c05c41c98096111a0e0c04b0b9906e602589388363012c77341a39dfa004a0d0cd3f002506760258b5c8337012c53e41999532004a0cbd3330025064e02592468317221c00941878096470a0c2c6c3002505ee669801282ef012c67f417189e2004a0b6c4ef002505ae87b801282d31aec00941658e1a004a0b1c7130025057e357801282bb1a7c0094157809626620a8c04b1635)))) (q (q (ReplayFast.packedGroup 6 0x16cc2da82670abe039407982571ef2059c200816e80db05740b48163001607fc103817700321b6c36686d7031601e431f806100da19ec670820e80c305740304079831605740b481630ab601b442f84e080db01e40c5815d02d2006400485b30c321bd408a40618ab2154c58c400b803205740c58061045e0c9c0c9826f001619f47be822b031648c408a406182ba05a436d80190dae058c0308175015201b40048ef303be068c17181c5083e062c08a8bcf133a20540a44079831608aa036c003026a00640ae81690db61b5c10d812d00c205d4051874702c6062c2d985b7090a14aa030c15d02d21b6c0c880190dae086c0c582531de601840d68553000605740b486db00321b5c1298ef304ae13ec10d813d02c6077402d806d02620ff42da8303115101b6001815d02d21b6c36b801904ae13ec0ee805b02c61b6409a81c5031204f403684010732122455f808d0a6a107a036c15d02d21b6c36b801904ae01ae8588df280c305742ad913c8033000c0c5815d02d2058c09e8061003201ac1ff401980c205740b48163091203cc00c80c903fe2b04994803f1ce6071a00cc003027a01840ae816902c6062c00c806b873214aa01fc535067900660c5815d07fa00fc0ae81690d9a1a8c08086d703ce062c77991af021600642af922907161104303406182ba05a40b186cd00c24c8c181847b08ee042c2da406182ba000c0b48163016e04f403580610956096a030c18b016e01ac12480612782096a035c06b00da411c1de8e8080db0f241e38e8480d73a0c82283cb209501261c18b111585008e05e85a3058a008a019c9b9091e26ca013c28912c9008e00180bf011e0c5a003c1170021000e00381710005002636d86d71de60354138923904e5000e0018027004600244c589a30166204406680331422205450c9377045a25c2019c553019e098c3088107162600cc07a81db15e607c4018403f8b6a37d431692288067098c0de80f48007000c0b88006804f001c0b880268053123c54840278012033400480230006268c50980e9004e04541168044804f074c0594003801212ac00184792645008e00381710022002400384d3095e008c120898a8047002425582510005007e9dc897c803b02ac9b240098a76001e00e853f02f6002400f8003044e01f44238007016e008c5828965102a0152011c003003e008c04d807d021a061442380352422002405b85f104aa4082011c003003e01f400480070046089c012c03f0271001e2cc92bd22ae2bcc02680070061008e7e5818f006a3f1c8ac8fc4803f089c004801d030a02740a98693240220544d3401d8066089a006c02705320442004c00d2426008c004822f024a04249738479090e0684062400980460034045800902f6088c0d08025005200740d88125005a0e8c11581d7201a313c2f287c2803b00a40128023003a007c045800902f6088c0d0822b1d0e407c806825d01ba06ac03c872d0efa080c2f280d280530094011800d003a05ec04581a119ba049401683a303ae08ac10584f7039500960358023801a484c0d082130336431409486a705c9003600e817b0342003417b8213033604a417583271c8203f435381450046046c0b98181023a047c129824d09da184c858402383420bac0b180730466207433780cb01f500360d0817b001a02d400681a102f618e4307809302c601ec3398c1b02fd003600e817b001a00941d18023028a06546934023801a05ec774801d004605140fd817704f20bcc0b982e303ad008e006817b004a0e8c0148dab1dd2007400f808b028a349c546886f157e0a0c70b820900450096241800c8047007c0d0817b1dd20f5465f881d0141003603680c7004605ec00f8025025e00740d0847908fe0ffc05f809d001a2c2c08d80f902b60d4c06d400d91e20bac3d1816300e601ec3398f7d05c200340248196801b022c0048227047e03840068f0b256e3a4a036c02500d70baca00816502c601ec3398f7d0412278a024c15502c1008e01281a1045e03c43568f7d0ce601ec0b1852a803b007c0d0801d045e03b419386ad004604ac02480251efa19cc155807b00fe08d404e92a68093008c00e80ed003e08bc0bd8dab07c2436c0b580d1046900960d0817e8047007411781cd048a091c0d091470756058c11980a5217d007600f808b0342007410e809907e60fb4011816300f619b4339866f004a145c30a810302f243fc095813308b608f45dc847f03862d941d5837900610096011852f003e02641f983ed07c200740d0802501c2093407582d100b20124095812e8093068402c8003003e022c004822700d61ddc83f89bf074a01243d5406b82f6082c10481d680b3084c353404981020bfc1828150804b038c02481950159008e0d08023004a06bc201805901c6012405687c916160d4c0364059803e02641f083f3003a04ac093817b03420164559863922ee0bcc08d4059817213347854025803e02641f683f3003a009410a8058804b007c04c8ec50c2a0fcc1f6801d02f6068402480e7047a03fc0128b0b00d6025422d829306f2203a012c1a102522c2c01281d681ff05ec0d0827481cf18540bd81a1158a093c03d82eb0cde039c0ff81ec81cf06840948ac500f619bc0bd80ff03ad008e00f809907e60fb400e867100f61b5c36c86db04ae038c073845b0342) (q (ReplayFast.packedGroup 6 0x3c9e084ab017a02744c7889b1319003e0078013045a007a009c0010b7a14d4255848f013a26145f489ec801f00040018007239e258a003c5bd04d1000e00085bd0006001c0ab826912c9001e08a8003000216f40ab897d12ca001c5f180cf0049002e09f81370291000e4be80010b7a000c08a80171346001c04e80cf0956269c8d589a923ae0992001c0010b7a000c003cbe91349000e3758003003e0004067809d0012041c00280690c72029c0f0835480070004067809d0b7a007c083803d1d72269a000c001005e009c01a8003038a00640038013003e003c858801d0016267a00ec81500160532007c035000607140138029000e007c017801305d6006405386391eee184c2ac81d50436041c00e802d0aae250c7c7803d09424a0c859800f079a205404f4013805e00a40138003038a071c00f4007805e00a401380350006071400c8013010a182c71b8af312a224ac01593c50042001a009c02f000600640ec8f790c1e084400981b124aa0cb40298f7d278a160a005c2eb001613440ad402f804e000c0e281a6805306540018027038a007e00891cf003e0ada003c011056e007c0038815027d009e02b8034801744c400e804d00b6000400581ce803b0674018889f0666066c02c4003803a000c01a80270ace205400a86930de1009e8a181568007000c0138f73006a007400c80a7004600647b980a7006a00748aa89a6804f000c01a801d231a286a001c027000600d440a89a480070574121801d261e08ec11b86d70c2202dc0cc81690942092ca1080031de646c401e8e99202a013c0d48fd0804f00a40138035003a450c05d4029829e3dcc01a801d0032055c05380238d2a1bc200ec0350032007401180291ee6029c7de4023806a008c00e8029004f0574121814d04760d7451c80b2803b008c00e85bf0002027a011c01d006a0bf40118567079e05741218344804700d417e80291ee64f9c4d4401d80460074121815d024200d2011c01d0486057401a80232622009a014c14f05fa2692013c9a705fa027a011c023003a090c0ca80190d0e057401a80110de2005461e88150371008e00e824302ba00647b980fb003a058c0b6822106ba00d401182fd032a00449b3890c804705341ae9367032a04fa00ec01d004600d434a803f0032205497f80d70de60bdc021822a804700d400e8695007e006405b802700463dcc0e38991005e47aa011c02905fa008a014c1c900ee02bc7e14027803a00fc01a8815239e07247b981c700aa035c43a803a803b009c00e80b702723f0c1188be912f9007601a8027002a00fc17980370432183c327864d050a2ffc014801d02ad00de01a8027002a00fc327828500ce00da014c0291315009e01f80351ee6009c0838037934626a452a899c804f071c0ab8019025202dc01a8027006e2b54819403f807e268c48b89f9187a262a01fd3bf002100de30e864e806b006408a4023964a011a00cc00b0315005600a86210c3218744d489a702ae1bac00c8139016e0764094822b12ca0a247dd401982ba00641ac401d8186265a00ac6210c32187400a8b6b01762db454b8c5d027229145a793cf125a0bb49ef8064802b186430e802502ba008c2de83470332007400a89a8804b18844d3402392fa008c09c8be880471bac00989a8803b188430c89a70c3a020c2ad89a88033183c939815d017a4aec0e894252275004e939860f05d60844478832714b100365ff832711e1000e0a18002801705040014009866e000a000c0030016006400480bd027a033c04785890706008c05f85a9001a004c00e8001004a02dc8738261045e1684137822303ea4d5c01a8e951cf22fd40f782b9025a395201ac3c9213e40648c19096804b39fc1e49036803b3fcc1e48e6e8003000c0068009017a04f400c80cf00160e0c01180011d42192475340018006004c0068009011e02f409e8019019e002c1c180bf0046162406e83c90002427c01b80710e5a4664971806b1fa5004e0018009011e02f409e8019019e002c1c180230092000c00480bd027a002c06783830046003404790a3003202fc2d48ff504d6426c75180df00be11b42c48285016e439c130822f0b42406c11181f5210a06ac9ab909915d617a43c281ef19861e341828628801b002406780bd1622002e0018019001202f409e80cf011e003433b8679194a32840058035040a2e9c0588a5e801b009401f80030012023c00c8017003a02f40ae81290456067c006848300250096001803f003a0064004813d02ee07fc09681e50022000c05e80cf011e009426a8041017e16a402e4041830646bc02e40259316043c4dc401d801202f406780250022018401c898b022e00740204061922e00e625593c0804b000c00480bd003204f40678337011e005c0398097004a01b401c825f051202bc9e7813e8073076405b8061007101b60088909279e258a01fc00300120cdc0dd8003007e002419b8137032a02f406784ab067900fe0018009066e04dc0018009019e0cdc0ca818d007d018604881f88033002405e8cc6802704a424081ea8017000c05e808f194a004c5d3817d17510026001814102ba062c0b481630032002c0bb820703fe01b403c863f00c2002203cc4f724a90026001815d02d2058c00c800900da002c0ff820702ee1b6c36b821b027a1b340c5863f037e) (ReplayFast.packedGroup 4 0x3c1b58ef10026051c50a8c67003602f451140138446005c00085bd06d63bc42178c670ada195c00982bd006614d44dc40139346269c05e801a801f005c5e78a10801b005c08b84a9187a03ba005c0050002003400b80b3029a1b14004800f091e002c08b804b0951003e00b80b327820532006c0170166053400180010392027401c40058006000400485bd022a003c0a6815705421a5400281c900aa0274067809f1eaa188409f8d4f03e64e9c0a480d9013610fa002c11502ae1a54150814d000607140008013029e3d5400a86f10002000c0e28115029e005409f814d00121864310861d030e027c06b800b026e02f40068201000a0dac630809b025212848414015827e002417b81f300861b2c06b800b0c3a113c03181fd0cb5004e0ab82a1029a00240678613013e004c17b81f300ea048c15380d71eaa04fc005811306a5004e3108022801f0004001800f022a071400989a70d2246349ae81f32512259400a89a5054e4f944d4401585d6267c08a80090b7a319c4ce8137010e243404489a880270004001800f133e04540e285bd017a033c00a89a5027202ac9b3890d063a0bdc0f98043043226a408c899c801f205408a40038006003c08a8815008e473c001400f8006003c8e78046801f000c0078017239e262a007c0010022))) (q (ReplayFast.packedGroup 3 0x16f40048011001a02f404e813904d23b6c4ba8973262612fc84e400d802216f401c80448013005c00085bd001202740678011001a003c01e93c1142646ac50a400f845a000400b80090022027403789a3187a245a006c0010006071400b8011013a16f43f2826506ba18649b3864d095600f411689168013004400780010006071400680170d8a002400a801905e604dc4ce89b30026183c9484019921e246448b801b017a014448d4015802e000c0e2800105d6051c009822d0c2a246448b891d095a006c05e891a802700042de899d13da03dc4f589f10542006c77880bd097e22d44f7400f8002000c0e280170b7a) (q (ReplayFast.packedGroup 2 0x2642005c97d130e011c00580ab06d602f44c2898f0c2a44e44bf82eb028e0c1a005c0171316261c26a89870b7a452a004c001000a261c2de8009131a048405e80ab229600144c38001024202f40604009800a00040678120800f00140238001015e001c08a8c6912f9001e0038046800b002c00280030002) (ReplayFast.packedGroup 1 0x6071400085bd000a261c00389630012045400b898b0016263404e80cf09aa263c8998017131612ac1ae87e52356)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35305 : (runProg 6 (evenMask 217) (s35305,get4 s35305 0) p35305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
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
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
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
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h43 h46 h54 h56 h58 h61 h64 h76 h80 h84 h90 h91 h106 h107 h111 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u79 := (R u111 (R u80 (R u71 Z740 71) 80) 111)
  have u16 := (R u80 Z758 80)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35305 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4144 u20 20) u84 84),Z7626,(R u1 Z4 1)⟩,⟨Z1044,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1044,Z1044⟩,⟨Z1870,(R Z5666 u106 106),Z1870,Z1870⟩,⟨Z2766,Z6602,Z2766,Z2766⟩⟩,⟨⟨Z194,(R Z4383 u106 106),Z7769,Z194⟩,⟨(R u71 Z1175 71),Z5297,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),Z5831,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2964 121),Z6834,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4708,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1564,(R Z5408 u90 90),Z1564,Z1564⟩,⟨(R u111 Z2322 111),Z6086,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u111 Z3247 111),(R Z6982 u28 28),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1757,Z5514,Z1757,Z1757⟩,⟨Z2608,(R Z6412 u28 28),Z2608,Z2608⟩,⟨Z3521,Z7308,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4183 u20 20) u84 84),(R Z7689 u28 28),(R u65 Z26 65)⟩,⟨Z1075,(R (R Z5182 u20 20) u84 84),Z1075,Z1075⟩,⟨Z1911,Z5693,Z1911,Z1911⟩,⟨(R u56 Z2830 56),Z6654,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z289,Z4490,Z7813,Z289⟩,⟨(R u57 Z1239 57),(R Z5328 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u120 120),Z5956,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3055 121),Z6858,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4920 u20 20) u84 84),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u80 Z1635 80),(R Z5436 u91 91),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u111 Z2435 111),Z6172,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3321,Z7016,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R Z1816 u107 107),(R Z5549 u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2643,(R Z6456 u28 28),Z2643,Z2643⟩,⟨Z3661,Z7375,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4239,Z7717,(R u1 Z42 1)⟩,⟨Z1113,(R Z5214 u91 91),Z1113,Z1113⟩,⟨Z1951,Z5730,Z1951,Z1951⟩,⟨(R Z2876 u120 120),Z6719,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4562 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5356 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2151,Z5998,Z2151,Z2151⟩,⟨Z3121,Z6889,Z3121,Z3121⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4992 u106 106),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u1 Z1666 1),(R Z5457 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 (R u80 Z2490 80) 111),(R Z6254 u28 28),(R u111 (R u80 Z2490 80) 111),(R u111 (R u80 Z2490 80) 111)⟩,⟨Z3380,(R Z7135 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5113 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1832,Z5603,Z1832,Z1832⟩,⟨Z2668,Z6502,Z2668,Z2668⟩,⟨Z3866,Z7518,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4308 u90 90),(R Z7744 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),Z5254,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1974,(R Z5768 u106 106),Z1974,Z1974⟩,⟨(R u57 Z2947 57),Z6775,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4647,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1496,(R (R Z5378 u90 90) u106 106),Z1496,Z1496⟩,⟨Z2253,Z6036,Z2253,Z2253⟩,⟨(R u126 Z3206 126),(R Z6922 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z647 u79 79),Z5052,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1718,(R Z5487 u91 91),Z1718,Z1718⟩,⟨(R u121 Z2550 121),Z6370,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3428,(R Z7238 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5133 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1854,Z5639,Z1854,Z1854⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6546 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z4116,Z7584,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4152 u20 20) u84 84) u106 106),Z7637,(R u1 Z13 1)⟩,⟨Z1051,(R (R Z5167 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1888,(R Z5671 u106 106),Z1888,Z1888⟩,⟨Z2771,Z6616,Z2771,Z2771⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4407,Z7777,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1197 56),Z5308,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2030,Z5846,Z2030,Z2030⟩,⟨(R u57 Z3019 57),(R Z6840 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4904 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1583,(R Z5414 u90 90),Z1583,Z1583⟩,⟨(R u111 Z2334 111),Z6118,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u111 Z3257 111),Z6988,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z703,(R (R (R Z5080 u20 20) u84 84) u90 90),Z703,Z703⟩,⟨(R Z1762 u106 106),Z5521,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2613,Z6424,Z2613,Z2613⟩,⟨Z3547,Z7320,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4192 u90 90),(R Z7693 u28 28),(R u65 Z30 65)⟩,⟨Z1082,(R (R Z5188 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1921,Z5700,Z1921,Z1921⟩,⟨Z2851,Z6670,Z2851,Z2851⟩⟩,⟨⟨Z293,Z4506,Z7825,Z293⟩,⟨(R u57 Z1248 57),(R Z5340 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2081 u120 120),Z5964,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6864,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4946 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1641,(R Z5441 u91 91),Z1641,Z1641⟩,⟨(R u111 (R Z2451 u79 79) 111),Z6190,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,⟨Z3327,Z7025,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5098 u20 20) u84 84) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1820,Z5565,Z1820,Z1820⟩,⟨Z2649,Z6466,Z2649,Z2649⟩,⟨Z3670,Z7390,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4252,Z7726,(R u65 Z62 65)⟩,⟨Z1119,Z5235,Z1119,Z1119⟩,⟨Z1956,Z5739,Z1956,Z1956⟩,⟨(R u56 Z2888 56),Z6731,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4575 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1464,(R Z5361 u90 90),Z1464,Z1464⟩,⟨(R u43 Z2191 43),Z6006,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6893,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z606,Z4997,Z606,Z606⟩,⟨(R u65 Z1689 65),(R Z5463 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z6268,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3386,Z7153,Z3386,Z3386⟩⟩,⟨⟨Z873,(R (R Z5119 u20 20) u84 84),Z873,Z873⟩,⟨Z1836,(R Z5611 u106 106),Z1836,Z1836⟩,⟨(R u56 Z2677 56),Z6512,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨(R (R Z4050 u20 20) u84 84),(R Z7526 u28 28),(R (R Z4050 u20 20) u84 84),(R (R Z4050 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4322 u91 91),(R Z7750 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),Z5267,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),(R Z5774 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z6801,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4654,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1530 126),(R Z5392 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2268 u12 12),Z6052,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 Z3210 126),Z6955,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z652,(R (R Z5061 u20 20) u84 84),Z652,Z652⟩,⟨Z1726,(R Z5493 u91 91),Z1726,Z1726⟩,⟨Z2570,Z6380,Z2570,Z2570⟩,⟨Z3488,(R Z7248 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5140 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1858,Z5649,Z1858,Z1858⟩,⟨Z2735,(R Z6554 u28 28),Z2735,Z2735⟩,⟨(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7591 u28 28),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4164 u20 20) u84 84),(R Z7650 u28 28),(R u1 Z18 1)⟩,⟨Z1058,(R (R Z5172 u20 20) u84 84),Z1058,Z1058⟩,⟨Z1897,Z5683,Z1897,Z1897⟩,⟨(R u126 Z2815 126),Z6630,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4427,Z7798,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,(R (R Z5316 u90 90) u91 91),Z1222,Z1222⟩,⟨(R u56 Z2047 56),Z5856,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3029 57),(R Z6846 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,(R (R Z4908 u20 20) u84 84),Z436,Z436⟩,⟨(R (R Z1602 u79 79) u91 91),(R Z5424 u91 91),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R u126 Z2377 126),Z6136,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3294 126),(R Z6994 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u43 Z1773 43),Z5526,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2623,Z6432,Z2623,Z2623⟩,⟨Z3635,Z7336,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4212,Z7700,(R u65 Z34 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5196 u90 90),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1925,(R Z5709 u106 106),Z1925,Z1925⟩,⟨Z2865,Z6688,Z2865,Z2865⟩⟩,⟨⟨Z297,Z4523,Z7845,Z297⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5345 u90 90),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2089 57),Z5978,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3103,Z6874,Z3103,Z3103⟩⟩,⟨⟨(R u76 Z580 76),(R Z4964 u91 91),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u80 Z1646 80),(R Z5447 u91 91),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),Z6208,(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3353,Z7102,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5103 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1824,Z5582,Z1824,Z1824⟩,⟨Z2660,Z6476,Z2660,Z2660⟩,⟨Z3696,Z7497,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4268 u90 90),(R Z7734 u28 28),(R u65 Z66 65)⟩,⟨Z1125,Z5243,Z1125,Z1125⟩,⟨Z1962,Z5749,Z1962,Z1962⟩,⟨(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184),Z6744,(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4583 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5366 u90 90),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R u43 Z2210 43) u47 47) u171 171),Z6014,(R (R (R u43 Z2210 43) u47 47) u171 171),(R (R (R u43 Z2210 43) u47 47) u171 171)⟩,⟨(R u126 Z3198 126),Z6897,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z621,(R Z5014 u106 106),Z621,Z621⟩,⟨(R u65 Z1698 65),(R (R Z5468 u91 91) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2522 57),Z6292,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3413,Z7165,Z3413,Z3413⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5123 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1845,(R Z5616 u106 106),Z1845,Z1845⟩,⟨Z2694,Z6526,Z2694,Z2694⟩,⟨(R Z4060 u90 90),Z7534,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4342 u91 91),(R Z7757 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨(R u71 Z1161 71),(R Z5273 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),(R Z5782 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z6811,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4666,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u126 Z1542 126),(R Z5398 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u76 Z2288 76),(R Z6062 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z6972 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R Z5066 u20 20) u84 84),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1736,(R Z5499 u91 91),Z1736,Z1736⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6394,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z3498,(R Z7256 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z956,(R (R Z5144 u20 20) u84 84),Z956,Z956⟩,⟨Z1862,Z5656,Z1862,Z1862⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6568 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7596 u28 28),(R (R (R Z4131 u20 20) u84 84) u91 91),(R (R (R Z4131 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4171 u20 20) u84 84),Z7662,(R u65 Z22 65)⟩,⟨Z1070,(R (R Z5177 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1902,Z5688,Z1902,Z1902⟩,⟨Z2825,Z6638,Z2825,Z2825⟩⟩,⟨⟨Z269,Z4447,Z7804,Z269⟩,⟨(R Z1232 u120 120),(R (R Z5323 u90 90) u91 91),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2061,Z5865,Z2061,Z2061⟩,⟨(R u57 Z3033 57),Z6851,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4915 u20 20) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1606,(R Z5431 u91 91),Z1606,Z1606⟩,⟨(R u126 Z2390 126),Z6152,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3315 u120 120),(R Z6999 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1797,Z5538,Z1797,Z1797⟩,⟨Z2631,Z6448,Z2631,Z2631⟩,⟨Z3644,Z7346,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4227,Z7708,(R u1 Z38 1)⟩,⟨Z1107,(R Z5202 u90 90),Z1107,Z1107⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5715 u106 106),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R Z2872 u120 120),Z6710,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4539,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,(R Z5351 u90 90),Z1358,Z1358⟩,⟨(R u121 Z2126 121),Z5988,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3117,Z6884,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z587 76),Z4986,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u80 Z1652 80),(R Z5452 u91 91),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u111 Z2485 111),Z6232,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3372,Z7122,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5108 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1828,(R Z5588 u106 106),Z1828,Z1828⟩,⟨Z2664,Z6492,Z2664,Z2664⟩,⟨Z3823,(R Z7512 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4286 u90 90),(R Z7740 u28 28),(R u65 Z70 65)⟩,⟨Z1129,Z5250,Z1129,Z1129⟩,⟨Z1969,(R Z5763 u106 106),Z1969,Z1969⟩,⟨(R u57 Z2940 57),Z6759,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4627,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1485,(R Z5372 u90 90),Z1485,Z1485⟩,⟨(R u43 Z2245 43),Z6026,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z3202 126),Z6910,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z632,Z5040,Z632,Z632⟩,⟨(R u65 Z1704 65),(R Z5481 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z6356,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3422,Z7208,Z3422,Z3422⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5128 u20 20) u84 84) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1849,Z5628,Z1849,Z1849⟩,⟨(R Z2713 u120 120),(R Z6536 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R Z4084 u106 106),Z7557,(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4364 u91 91),(R Z7762 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨(R u71 Z1169 71),Z5288,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5821,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u121 Z2960 121),Z6821,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4679,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1554,(R Z5403 u90 90),Z1554,Z1554⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),Z6078,(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,⟨(R u111 Z3243 111),Z6976,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z5071 u20 20) u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1744,(R Z5508 u91 91),Z1744,Z1744⟩,⟨Z2598,Z6404,Z2598,Z2598⟩,⟨Z3505,Z7276,Z3505,Z3505⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5150 u20 20) u84 84) u106 106),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1866,Z5661,Z1866,Z1866⟩,⟨Z2757,Z6584,Z2757,Z2757⟩,⟨(R (R Z4138 u20 20) u84 84),Z7614,(R (R Z4138 u20 20) u84 84),(R (R Z4138 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4147 u20 20) u84 84),(R Z7633 u28 28),(R u1 Z5 1)⟩,⟨Z1046,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1046,Z1046⟩,⟨Z1871,(R Z5667 u106 106),Z1871,Z1871⟩,⟨Z2767,Z6604,Z2767,Z2767⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4391,Z7771,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1177,Z5299,Z1177,Z1177⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5834,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6835,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4716,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1566,(R Z5410 u90 90),Z1566,Z1566⟩,⟨(R u111 Z2323 111),Z6094,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u111 Z3254 111),Z6983,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u80 Z691 80),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1759 u106 106),Z5516,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2610,Z6416,Z2610,Z2610⟩,⟨Z3524,Z7309,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4184 u20 20) u84 84),(R Z7690 u28 28),(R u65 Z27 65)⟩,⟨Z1076,(R (R Z5183 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1914,Z5694,Z1914,Z1914⟩,⟨(R u56 Z2832 56),Z6656,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z290,Z4492,Z7814,Z290⟩,⟨(R u57 Z1242 57),(R Z5334 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z5958,Z2078,Z2078⟩,⟨(R (R Z3069 u91 91) u107 107),Z6859,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R Z514 u12 12),Z4925,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1637,(R Z5437 u91 91),Z1637,Z1637⟩,⟨(R u111 Z2441 111),Z6178,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3322,Z7017,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R Z1817 u107 107),(R Z5550 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2645,Z6460,Z2645,Z2645⟩,⟨Z3663,Z7378,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4240,Z7722,(R u1 Z43 1)⟩,⟨Z1114,(R Z5215 u91 91),Z1114,Z1114⟩,⟨Z1953,Z5731,Z1953,Z1953⟩,⟨Z2877,Z6720,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z319 71),(R Z4564 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1447,(R Z5357 u90 90),Z1447,Z1447⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6000,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3123,Z6890,Z3123,Z3123⟩⟩,⟨⟨(R u76 Z592 76),Z4994,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1668 1),(R Z5459 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u80 Z2498 80),(R Z6256 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3382,(R Z7136 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z859,(R (R Z5114 u20 20) u84 84),Z859,Z859⟩,⟨Z1833,Z5606,Z1833,Z1833⟩,⟨Z2669,Z6506,Z2669,Z2669⟩,⟨Z3868,Z7520,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4311 u90 90),(R Z7746 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5258 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1975,(R Z5769 u106 106),Z1975,Z1975⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6794,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z361 71),Z4648,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1497,(R (R Z5380 u90 90) u106 106),Z1497,Z1497⟩,⟨Z2254,Z6040,Z2254,Z2254⟩,⟨(R u126 Z3207 126),Z6923,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z649 u79 79),(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1723,(R Z5488 u91 91),Z1723,Z1723⟩,⟨(R u121 Z2551 121),Z6374,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3441,Z7241,Z3441,Z3441⟩⟩,⟨⟨Z917,(R (R Z5134 u20 20) u84 84),Z917,Z917⟩,⟨Z1855,Z5643,Z1855,Z1855⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6548 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R (R Z4122 u20 20) u84 84),(R Z7588 u28 28),(R (R Z4122 u20 20) u84 84),(R (R Z4122 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4159 u20 20) u84 84),Z7639,(R u1 Z15 1)⟩,⟨Z1053,(R (R Z5168 u20 20) u84 84),Z1053,Z1053⟩,⟨Z1893,Z5680,Z1893,Z1893⟩,⟨(R u126 Z2803 126),Z6622,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4408,Z7778,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1202 56),Z5309,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2041,Z5848,Z2041,Z2041⟩,⟨(R u57 Z3020 57),(R Z6841 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1588,(R Z5419 u91 91),Z1588,Z1588⟩,⟨(R u111 Z2336 111),Z6124,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3259,Z6991,Z3259,Z3259⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1763 u106 106),(R Z5522 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2614,Z6426,Z2614,Z2614⟩,⟨Z3550,(R Z7322 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4196 u91 91),(R Z7695 u28 28),(R u65 Z31 65)⟩,⟨Z1088,(R (R Z5189 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1922,Z5701,Z1922,Z1922⟩,⟨Z2862,Z6672,Z2862,Z2862⟩⟩,⟨⟨Z294,Z4508,Z7826,Z294⟩,⟨(R u121 Z1279 121),(R Z5341 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2082 u120 120),Z5968,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6865,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4954 u91 91),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u80 Z1642 80),(R Z5443 u91 91),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u111 (R (R Z2452 u79 79) u107 107) 111),(R Z6194 u28 28),(R u111 (R (R Z2452 u79 79) u107 107) 111),(R u111 (R (R Z2452 u79 79) u107 107) 111)⟩,⟨Z3328,Z7026,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,Z5571,Z1821,Z1821⟩,⟨Z2651,Z6468,Z2651,Z2651⟩,⟨Z3689,Z7391,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4263 u90 90),Z7728,(R u65 Z63 65)⟩,⟨Z1121,(R Z5237 u106 106),Z1121,Z1121⟩,⟨Z1957,Z5741,Z1957,Z1957⟩,⟨(R u56 Z2897 56),(R Z6738 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4576 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5362 u90 90),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2197 43),Z6008,(R u43 Z2197 43),(R u43 Z2197 43)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6894,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z609,Z4998,Z609,Z609⟩,⟨(R u65 Z1692 65),(R (R Z5465 u91 91) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6272,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3388,Z7154,Z3388,Z3388⟩⟩,⟨⟨Z882,(R (R Z5120 u20 20) u84 84),Z882,Z882⟩,⟨Z1837,(R Z5612 u106 106),Z1837,Z1837⟩,⟨(R u56 Z2678 56),Z6514,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨(R (R Z4051 u20 20) u84 84),(R Z7527 u28 28),(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4332 u91 91) u106 106),(R Z7752 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5269 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1984 7),(R Z5775 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),Z6802,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4656,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u126 Z1535 126),(R Z5393 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2285,Z6056,Z2285,Z2285⟩,⟨Z3211,Z6959,Z3211,Z3211⟩⟩,⟨⟨Z657,(R (R Z5062 u20 20) u84 84),Z657,Z657⟩,⟨Z1729,(R Z5494 u91 91),Z1729,Z1729⟩,⟨Z2576,Z6382,Z2576,Z2576⟩,⟨Z3489,(R Z7252 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5141 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1859,Z5652,Z1859,Z1859⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6556 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7592 u28 28),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4166 u20 20) u84 84),(R Z7651 u28 28),(R u65 Z19 65)⟩,⟨Z1060,(R (R Z5173 u20 20) u84 84),Z1060,Z1060⟩,⟨Z1898,Z5685,Z1898,Z1898⟩,⟨(R u126 Z2816 126),Z6632,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z247,Z4439,Z7799,Z247⟩,⟨(R Z1229 u84 84),(R (R (R Z5317 u90 90) u91 91) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2049 56),Z5858,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z6847 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z440,(R (R Z4909 u20 20) u84 84),Z440,Z440⟩,⟨(R Z1603 u79 79),(R Z5426 u91 91),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u126 Z2382 126),Z6142,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3302 126),(R Z6995 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1788,Z5527,Z1788,Z1788⟩,⟨Z2625,Z6434,Z2625,Z2625⟩,⟨Z3637,Z7337,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z35,(R Z4215 u106 106),Z7703,Z35⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5198 u90 90) u106 106),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1928,(R Z5710 u106 106),Z1928,Z1928⟩,⟨Z2866,Z6694,Z2866,Z2866⟩⟩,⟨⟨Z298,Z4527,Z7848,Z298⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5346 u90 90),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5980,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3106,Z6876,Z3106,Z3106⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4967,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u80 Z1649 80),(R Z5448 u91 91),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64) u176 176),Z6212,(R (R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64) u176 176),(R (R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3355,Z7109,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5104 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1825,Z5583,Z1825,Z1825⟩,⟨Z2661,Z6486,Z2661,Z2661⟩,⟨Z3729,Z7503,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4272 u90 90),(R Z7736 u28 28),(R u65 Z67 65)⟩,⟨Z1126,Z5245,Z1126,Z1126⟩,⟨Z1963,Z5752,Z1963,Z1963⟩,⟨(R (R (R u56 Z2903 56) u64 64) u184 184),(R Z6754 u28 28),(R (R (R u56 Z2903 56) u64 64) u184 184),(R (R (R u56 Z2903 56) u64 64) u184 184)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4584 u106 106),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1475,(R Z5368 u90 90),Z1475,Z1475⟩,⟨Z2242,Z6016,Z2242,Z2242⟩,⟨(R u126 Z3199 126),Z6899,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z623,(R Z5019 u106 106),Z623,Z623⟩,⟨(R u65 Z1700 65),(R (R Z5469 u91 91) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z6350,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3415,Z7166,Z3415,Z3415⟩⟩,⟨⟨Z897,(R (R Z5125 u20 20) u84 84),Z897,Z897⟩,⟨Z1846,Z5625,Z1846,Z1846⟩,⟨Z2695,Z6530,Z2695,Z2695⟩,⟨(R Z4064 u91 91),Z7541,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4343 u91 91),(R Z7758 u28 28),(R Z163 u12 12)⟩,⟨(R u71 Z1163 71),(R Z5275 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),(R Z5784 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6813,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4668,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u126 Z1546 126),(R Z5399 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6068,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191),Z6973,(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5067 u20 20) u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1738,(R Z5502 u91 91),Z1738,Z1738⟩,⟨Z2589,Z6398,Z2589,Z2589⟩,⟨Z3500,Z7268,Z3500,Z3500⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5146 u20 20) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1863,Z5657,Z1863,Z1863⟩,⟨Z2746,Z6572,Z2746,Z2746⟩,⟨(R (R (R Z4132 u20 20) u84 84) u91 91),Z7607,(R (R (R Z4132 u20 20) u84 84) u91 91),(R (R (R Z4132 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4172 u20 20) u84 84),Z7663,(R u65 Z23 65)⟩,⟨Z1072,(R (R Z5178 u20 20) u84 84),Z1072,Z1072⟩,⟨Z1903,Z5689,Z1903,Z1903⟩,⟨(R u56 Z2826 56),Z6646,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z270,Z4455,Z7808,Z270⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5325 u90 90) u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2067,Z5868,Z2067,Z2067⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6852,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4916 u20 20) u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5432 u91 91),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2394 126),Z6162,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3317,(R Z7000 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1813 u107 107),Z5540,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2632,Z6450,Z2632,Z2632⟩,⟨Z3645,Z7348,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4228,Z7713,(R u1 Z39 1)⟩,⟨Z1108,(R Z5204 u90 90),Z1108,Z1108⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5716 u106 106),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R Z2873 u120 120),Z6712,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4548,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1361,(R Z5352 u90 90),Z1361,Z1361⟩,⟨(R u121 Z2128 121),(R Z5990 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3118,Z6885,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z588 76),Z4989,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1654,(R Z5453 u91 91),Z1654,Z1654⟩,⟨(R u111 (R u80 Z2487 80) 111),Z6244,(R u111 (R u80 Z2487 80) 111),(R u111 (R u80 Z2487 80) 111)⟩,⟨Z3373,Z7123,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5109 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1829,Z5590,Z1829,Z1829⟩,⟨Z2665,(R Z6494 u28 28),Z2665,Z2665⟩,⟨Z3824,Z7513,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4288 u90 90),(R Z7741 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z5251,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1971,(R Z5764 u106 106),Z1971,Z1971⟩,⟨(R u57 Z2941 57),Z6760,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4635,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1487,(R (R Z5374 u90 90) u106 106),Z1487,Z1487⟩,⟨(R u43 Z2247 43),Z6028,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3203 126),Z6918,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z635,Z5045,Z635,Z635⟩,⟨Z1706,(R Z5483 u91 91),Z1706,Z1706⟩,⟨(R u121 Z2544 121),Z6358,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3424,Z7211,Z3424,Z3424⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5130 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1850,Z5631,Z1850,Z1850⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6538 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z4095,(R Z7568 u28 28),Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4368 u91 91),(R Z7764 u28 28),(R u76 Z182 76)⟩,⟨(R u71 Z1171 71),Z5291,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2013 71),Z5822,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),Z6822,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4688,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1557,(R Z5404 u90 90),Z1557,Z1557⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),Z6080,(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,⟨Z3244,Z6977,Z3244,Z3244⟩⟩,⟨⟨Z683,(R (R Z5072 u20 20) u84 84),Z683,Z683⟩,⟨Z1750,Z5510,Z1750,Z1750⟩,⟨Z2602,Z6406,Z2602,Z2602⟩,⟨Z3506,Z7283,Z3506,Z3506⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5151 u20 20) u84 84) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1867,Z5662,Z1867,Z1867⟩,⟨Z2758,Z6594,Z2758,Z2758⟩,⟨(R (R Z4139 u20 20) u84 84),Z7616,(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4148 u20 20) u84 84),Z7634,(R u1 Z6 1)⟩,⟨Z1047,(R (R Z5165 u20 20) u84 84),Z1047,Z1047⟩,⟨Z1876,(R Z5668 u106 106),Z1876,Z1876⟩,⟨Z2769,Z6610,Z2769,Z2769⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4392,Z7772,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,Z5303,Z1182,Z1182⟩,⟨(R u71 Z2022 71),Z5837,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6837,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4719,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1572,(R Z5411 u90 90),Z1572,Z1572⟩,⟨Z2330,Z6098,Z2330,Z2330⟩,⟨Z3255,Z6985,Z3255,Z3255⟩⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R Z1760 u106 106),Z5517,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2611,Z6418,Z2611,Z2611⟩,⟨Z3525,Z7313,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4186 u20 20) u84 84),(R Z7691 u28 28),(R u65 Z28 65)⟩,⟨Z1077,(R (R Z5185 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1919,Z5696,Z1919,Z1919⟩,⟨Z2836,Z6660,Z2836,Z2836⟩⟩,⟨⟨Z291,Z4494,Z7822,Z291⟩,⟨(R u57 Z1244 57),(R Z5338 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u120 120),Z5960,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3071,Z6861,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),Z4935,(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨(R u80 Z1638 80),(R Z5438 u91 91),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u111 (R (R Z2449 u79 79) u107 107) 111),Z6184,(R u111 (R (R Z2449 u79 79) u107 107) 111),(R u111 (R (R Z2449 u79 79) u107 107) 111)⟩,⟨Z3323,Z7018,Z3323,Z3323⟩⟩,⟨⟨Z811,(R (R (R Z5096 u20 20) u84 84) u91 91),Z811,Z811⟩,⟨Z1818,Z5561,Z1818,Z1818⟩,⟨Z2646,Z6462,Z2646,Z2646⟩,⟨Z3665,Z7383,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4248,Z7723,(R u1 Z44 1)⟩,⟨Z1116,(R Z5216 u91 91),Z1116,Z1116⟩,⟨Z1954,Z5736,Z1954,Z1954⟩,⟨(R u56 Z2884 56),Z6724,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4568 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1459,(R Z5358 u90 90),Z1459,Z1459⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6002,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4995,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1672 1),(R Z5460 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2499 80),Z6260,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3384,Z7140,Z3384,Z3384⟩⟩,⟨⟨Z864,(R (R Z5116 u20 20) u84 84),Z864,Z864⟩,⟨Z1834,Z5607,Z1834,Z1834⟩,⟨(R u56 Z2671 56),Z6508,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨(R (R Z3903 u20 20) u84 84),(R Z7523 u28 28),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4312 u90 90),(R Z7747 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),Z5264,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1976,(R Z5770 u106 106),Z1976,Z1976⟩,⟨(R u121 Z2949 121),Z6795,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4651,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1498,(R (R Z5381 u90 90) u106 106),Z1498,Z1498⟩,⟨Z2256,Z6046,Z2256,Z2256⟩,⟨(R u126 Z3208 126),Z6926,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z650,(R (R (R Z5058 u20 20) u84 84) u91 91),Z650,Z650⟩,⟨Z1724,(R Z5490 u91 91),Z1724,Z1724⟩,⟨Z2556,Z6376,Z2556,Z2556⟩,⟨Z3443,Z7244,Z3443,Z3443⟩⟩,⟨⟨Z935,(R (R Z5136 u20 20) u84 84),Z935,Z935⟩,⟨Z1856,Z5646,Z1856,Z1856⟩,⟨Z2719,(R Z6550 u28 28),Z2719,Z2719⟩,⟨(R (R Z4123 u20 20) u84 84),(R Z7589 u28 28),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4160 u20 20) u84 84),(R Z7643 u28 28),(R u1 Z16 1)⟩,⟨Z1054,(R (R Z5170 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1894,Z5681,Z1894,Z1894⟩,⟨(R u126 Z2806 126),Z6626,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4416,Z7780,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1203 u20 20),(R (R Z5314 u90 90) u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u56 Z2042 56),Z5853,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z6843 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1594,(R Z5420 u91 91),Z1594,Z1594⟩,⟨Z2339,(R Z6130 u28 28),Z2339,Z2339⟩,⟨(R u126 Z3291 126),(R Z6992 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1764 u106 106),Z5524,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2619,Z6428,Z2619,Z2619⟩,⟨Z3613,Z7332,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4203,(R Z7696 u28 28),(R u65 Z32 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5192 u20 20) u84 84),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1923,Z5703,Z1923,Z1923⟩,⟨Z2863,Z6682,Z2863,Z2863⟩⟩,⟨⟨Z295,Z4510,Z7828,Z295⟩,⟨(R u121 Z1280 121),(R (R Z5342 u90 90) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6867,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4960 u91 91),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1643,(R (R Z5444 u91 91) u106 106),Z1643,Z1643⟩,⟨(R u111 (R (R Z2453 u79 79) u107 107) 111),(R Z6196 u28 28),(R u111 (R (R Z2453 u79 79) u107 107) 111),(R u111 (R (R Z2453 u79 79) u107 107) 111)⟩,⟨Z3351,Z7090,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5101 u20 20) u84 84) u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1822,Z5577,Z1822,Z1822⟩,⟨Z2656,Z6470,Z2656,Z2656⟩,⟨Z3690,Z7489,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4264 u90 90),Z7729,(R u65 Z64 65)⟩,⟨Z1123,Z5239,Z1123,Z1123⟩,⟨Z1960,Z5745,Z1960,Z1960⟩,⟨(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),Z6741,(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4581 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5363 u90 90) u106 106),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2198 43),Z6010,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u126 Z3195 126),Z6895,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z615,Z5007,Z615,Z615⟩,⟨(R u65 Z1694 65),(R (R Z5466 u91 91) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),Z6276,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3390,Z7158,Z3390,Z3390⟩⟩,⟨⟨Z884,(R (R Z5121 u20 20) u84 84),Z884,Z884⟩,⟨Z1838,(R Z5613 u106 106),Z1838,Z1838⟩,⟨(R u56 Z2683 56),Z6516,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨(R (R Z4052 u20 20) u84 84),(R Z7529 u28 28),(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4338 u91 91),(R Z7753 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5270 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),(R Z5777 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),(R Z6808 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4659,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1536 126),(R Z5395 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u76 Z2286 76),Z6058,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3229,(R Z6961 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R Z5063 u20 20) u84 84) u106 106),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1734,(R Z5495 u91 91),Z1734,Z1734⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6384,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z3491,(R Z7253 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z5142 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1860,(R Z5653 u106 106),Z1860,Z1860⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6562 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7593 u28 28),(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4168 u20 20) u84 84),Z7655,(R u65 Z20 65)⟩,⟨Z1064,(R (R Z5174 u20 20) u84 84),Z1064,Z1064⟩,⟨Z1899,Z5686,Z1899,Z1899⟩,⟨(R u126 Z2818 126),Z6634,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z267,Z4442,Z7801,Z267⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5319 u90 90) u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2052,Z5859,Z2052,Z2052⟩,⟨(R u57 Z3031 57),Z6848,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z446,(R (R Z4913 u20 20) u84 84),Z446,Z446⟩,⟨(R (R Z1604 u79 79) u91 91),(R Z5427 u91 91),(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨(R u126 Z2384 126),Z6148,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3303 126),(R Z6996 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1792,Z5530,Z1792,Z1792⟩,⟨Z2626,Z6442,Z2626,Z2626⟩,⟨Z3641,Z7338,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4216 u106 106),Z7704,(R u1 Z36 1)⟩,⟨Z1103,(R Z5200 u90 90),Z1103,Z1103⟩,⟨Z1931,(R Z5712 u106 106),Z1931,Z1931⟩,⟨Z2868,Z6698,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z304 7),Z4528,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5348 u90 90),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z5984,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3114,Z6879,Z3114,Z3114⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4977,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1650,(R Z5449 u91 91),Z1650,Z1650⟩,⟨(R (R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64) u176 176),Z6216,(R (R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64) u176 176),(R (R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3357,Z7113,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1826,Z5586,Z1826,Z1826⟩,⟨Z2662,Z6488,Z2662,Z2662⟩,⟨Z3756,Z7505,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4275 u90 90) u106 106),(R Z7737 u28 28),(R u65 Z68 65)⟩,⟨Z1127,Z5247,Z1127,Z1127⟩,⟨Z1966,(R Z5761 u106 106),Z1966,Z1966⟩,⟨(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184),Z6756,(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨Z334,(R Z4588 u106 106),Z334,Z334⟩,⟨Z1476,(R Z5369 u90 90),Z1476,Z1476⟩,⟨(R u43 Z2243 43),Z6022,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3200 126),Z6900,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z625,Z5029,Z625,Z625⟩,⟨(R u65 Z1701 65),(R (R Z5471 u91 91) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),Z6352,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3417,Z7176,Z3417,Z3417⟩⟩,⟨⟨Z909,(R (R Z5126 u20 20) u84 84),Z909,Z909⟩,⟨Z1847,Z5626,Z1847,Z1847⟩,⟨Z2700,Z6532,Z2700,Z2700⟩,⟨Z4076,Z7547,Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4344 u91 91),(R Z7759 u28 28),(R Z164 u20 20)⟩,⟨(R u71 Z1165 71),(R Z5276 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2007 71),(R Z5785 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2958 121),Z6814,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4670,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1547 u90 90),(R Z5401 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2295,Z6074,Z2295,Z2295⟩,⟨(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191),Z6974,(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5068 u20 20) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1739,(R Z5504 u91 91),Z1739,Z1739⟩,⟨Z2590,Z6400,Z2590,Z2590⟩,⟨Z3501,Z7273,Z3501,Z3501⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5147 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1864,Z5658,Z1864,Z1864⟩,⟨Z2748,Z6576,Z2748,Z2748⟩,⟨(R (R Z4135 u20 20) u84 84),Z7608,(R (R Z4135 u20 20) u84 84),(R (R Z4135 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4176 u20 20) u84 84),Z7665,(R u65 Z24 65)⟩,⟨Z1073,(R (R Z5179 u20 20) u84 84),Z1073,Z1073⟩,⟨Z1905,Z5691,Z1905,Z1905⟩,⟨(R u56 Z2827 56),Z6650,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨Z287,(R Z4476 u106 106),Z7810,Z287⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5326 u90 90) u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2069,Z5871,Z2069,Z2069⟩,⟨(R u121 Z3045 121),Z6856,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4917 u20 20) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R Z5433 u91 91) u106 106),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2396 u106 106),Z6164,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3318,Z7001,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1814,Z5541,Z1814,Z1814⟩,⟨(R Z2634 u179 179),Z6452,(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨Z3649,(R Z7357 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4231,Z7714,(R u1 Z40 1)⟩,⟨Z1110,(R Z5206 u90 90),Z1110,Z1110⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5726,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R Z2874 u120 120),Z6713,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4551,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5353 u90 90) u106 106),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5992 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3119,Z6887,Z3119,Z3119⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4990,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1659,(R (R Z5454 u91 91) u106 106),Z1659,Z1659⟩,⟨(R u111 Z2488 111),Z6248,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3375,(R Z7132 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5110 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1830,Z5592,Z1830,Z1830⟩,⟨Z2666,(R Z6496 u28 28),Z2666,Z2666⟩,⟨Z3825,Z7515,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z88,(R Z4300 u90 90),(R Z7742 u28 28),Z88⟩,⟨(R u7 Z1135 7),Z5252,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1972,(R Z5766 u106 106),Z1972,Z1972⟩,⟨(R u57 Z2945 57),Z6772,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4636,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1490,(R (R Z5375 u90 90) u106 106),Z1490,Z1490⟩,⟨(R u43 Z2248 43),Z6030,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 Z3204 126),Z6920,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z644,Z5047,Z644,Z644⟩,⟨Z1712,(R Z5484 u91 91),Z1712,Z1712⟩,⟨(R u121 Z2547 121),(R Z6362 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3425,(R Z7217 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5131 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1851,Z5636,Z1851,Z1851⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6542 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z4096,(R Z7578 u28 28),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4371,(R Z7765 u28 28),(R u76 Z185 76)⟩,⟨(R u71 Z1172 71),Z5294,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),Z5824,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),Z6824,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4691,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1560,(R Z5406 u90 90),Z1560,Z1560⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),Z6082,(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,⟨(R u111 Z3245 111),Z6978,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z686,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z686,Z686⟩,⟨Z1751,(R Z5511 u106 106),Z1751,Z1751⟩,⟨Z2605,Z6408,Z2605,Z2605⟩,⟨Z3517,Z7285,Z3517,Z3517⟩⟩,⟨⟨Z1023,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1023,Z1023⟩,⟨Z1868,(R Z5664 u106 106),Z1868,Z1868⟩,⟨Z2761,Z6596,Z2761,Z2761⟩,⟨(R (R Z4140 u20 20) u84 84),Z7623,(R (R Z4140 u20 20) u84 84),(R (R Z4140 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4150 u20 20) u84 84) u106 106),Z7636,(R u1 Z7 1)⟩,⟨Z1049,(R (R Z5166 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1879,(R Z5670 u106 106),Z1879,Z1879⟩,⟨Z2770,Z6614,Z2770,Z2770⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4399,Z7774,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 Z1191 56),Z5306,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5843,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3018,(R Z6839 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),Z4732,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1581,(R Z5413 u90 90),Z1581,Z1581⟩,⟨(R u111 Z2332 111),Z6100,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u111 Z3256 111),Z6986,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u80 Z693 80),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1761,Z5519,Z1761,Z1761⟩,⟨Z2612,Z6422,Z2612,Z2612⟩,⟨Z3545,Z7318,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4188 u20 20) u84 84),(R Z7692 u28 28),(R u65 Z29 65)⟩,⟨Z1079,(R (R Z5186 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1920,Z5698,Z1920,Z1920⟩,⟨Z2842,Z6666,Z2842,Z2842⟩⟩,⟨⟨Z292,Z4496,Z7823,Z292⟩,⟨(R u57 Z1245 57),(R Z5339 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2080 u120 120),Z5962,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6862,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4940 u90 90),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u80 Z1640 80),(R Z5439 u91 91),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u111 (R (R Z2450 u79 79) u107 107) 111),Z6188,(R u111 (R (R Z2450 u79 79) u107 107) 111),(R u111 (R (R Z2450 u79 79) u107 107) 111)⟩,⟨Z3326,Z7020,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,Z5562,Z1819,Z1819⟩,⟨Z2647,Z6464,Z2647,Z2647⟩,⟨Z3668,Z7388,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4251,Z7725,(R u1 Z45 1)⟩,⟨Z1118,(R Z5220 u91 91),Z1118,Z1118⟩,⟨Z1955,Z5737,Z1955,Z1955⟩,⟨(R u56 Z2885 56),Z6727,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4572 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1461,(R Z5359 u90 90),Z1461,Z1461⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6004,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6892,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z599,Z4996,Z599,Z599⟩,⟨(R u1 Z1675 1),(R Z5462 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2507,Z6264,Z2507,Z2507⟩,⟨Z3385,Z7147,Z3385,Z3385⟩⟩,⟨⟨Z869,(R (R (R Z5117 u20 20) u84 84) u106 106),Z869,Z869⟩,⟨Z1835,(R Z5609 u106 106),Z1835,Z1835⟩,⟨(R u56 Z2672 56),Z6510,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨(R Z3915 u91 91),(R Z7524 u28 28),(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4319 u91 91),(R Z7749 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),Z5266,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,(R Z5772 u106 106),Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z6799,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4652,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1499,(R Z5390 u90 90),Z1499,Z1499⟩,⟨Z2259,Z6048,Z2259,Z2259⟩,⟨(R u126 Z3209 126),Z6950,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z5060 u20 20) u84 84),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1725,(R Z5492 u91 91),Z1725,Z1725⟩,⟨Z2560,Z6378,Z2560,Z2560⟩,⟨Z3445,Z7247,Z3445,Z3445⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5138 u20 20) u84 84) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1857,Z5648,Z1857,Z1857⟩,⟨Z2731,(R Z6552 u28 28),Z2731,Z2731⟩,⟨(R (R Z4124 u20 20) u84 84),(R Z7590 u28 28),(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4162 u20 20) u84 84),(R Z7647 u28 28),(R u1 Z17 1)⟩,⟨Z1056,(R (R Z5171 u20 20) u84 84),Z1056,Z1056⟩,⟨Z1895,Z5682,Z1895,Z1895⟩,⟨(R u126 Z2807 126),Z6628,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4419,Z7787,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,(R (R Z5315 u90 90) u91 91),Z1210,Z1210⟩,⟨(R u56 Z2044 56),Z5855,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3022 57),(R Z6844 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4907 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z5423 u91 91),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨Z2346,(R Z6132 u28 28),Z2346,Z2346⟩,⟨(R u126 Z3293 126),(R Z6993 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,Z5525,Z1765,Z1765⟩,⟨Z2620,Z6430,Z2620,Z2620⟩,⟨Z3633,Z7334,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4211,Z7698,(R u65 Z33 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5195 u90 90),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1924,Z5704,Z1924,Z1924⟩,⟨Z2864,Z6686,Z2864,Z2864⟩⟩,⟨⟨Z296,(R Z4516 u106 106),Z7844,Z296⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5344 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5976,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3102,Z6870,Z3102,Z3102⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4961 u91 91),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u80 Z1644 80),(R Z5446 u91 91),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2454,Z6200,Z2454,Z2454⟩,⟨Z3352,(R Z7097 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5102 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1823,Z5580,Z1823,Z1823⟩,⟨Z2658,Z6472,Z2658,Z2658⟩,⟨Z3691,(R Z7491 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4266 u90 90),(R Z7733 u28 28),(R u65 Z65 65)⟩,⟨Z1124,Z5241,Z1124,Z1124⟩,⟨Z1961,Z5746,Z1961,Z1961⟩,⟨(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),Z6743,(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4582 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5365 u90 90),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2209 43),Z6012,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R u126 Z3197 126),Z6896,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z620,Z5010,Z620,Z620⟩,⟨(R u65 Z1695 65),(R (R Z5467 u91 91) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z6286,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3412,Z7163,Z3412,Z3412⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5122 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1839 u164 164),(R Z5615 u106 106),(R Z1839 u164 164),(R Z1839 u164 164)⟩,⟨(R Z2690 u20 20),Z6518,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z4056,Z7532,Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z141,(R Z4340 u91 91),(R Z7754 u28 28),Z141⟩,⟨(R u71 Z1158 71),(R Z5272 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),(R Z5779 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z6810,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4660,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1541 126),(R Z5396 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u76 Z2287 76),Z6060,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191),Z6965,(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191),(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5065 u20 20) u84 84),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1735,(R Z5497 u91 91),Z1735,Z1735⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6386,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z3495,(R Z7255 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z943,(R (R Z5143 u20 20) u84 84),Z943,Z943⟩,⟨Z1861,Z5655,Z1861,Z1861⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6566 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z7595 u28 28),(R (R (R Z4130 u20 20) u84 84) u91 91),(R (R (R Z4130 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4170 u20 20) u84 84),Z7659,(R u65 Z21 65)⟩,⟨Z1067,(R (R Z5176 u20 20) u84 84),Z1067,Z1067⟩,⟨Z1900,Z5687,Z1900,Z1900⟩,⟨(R Z2821 u120 120),Z6636,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z268,Z4443,Z7803,Z268⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5321 u90 90) u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2057,Z5864,Z2057,Z2057⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6849,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z459,(R (R Z4914 u20 20) u84 84),Z459,Z459⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5429 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u126 Z2388 126),Z6150,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3306 126),(R Z6997 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 Z798 80),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1794,Z5537,Z1794,Z1794⟩,⟨Z2630,Z6446,Z2630,Z2630⟩,⟨Z3642,Z7342,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4223,Z7707,(R u1 Z37 1)⟩,⟨Z1105,(R Z5201 u90 90),Z1105,Z1105⟩,⟨Z1937,(R Z5713 u106 106),Z1937,Z1937⟩,⟨Z2869,Z6700,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z306 7),Z4531,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5350 u90 90),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z5986,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3115,Z6880,Z3115,Z3115⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4979,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u80 Z1651 80),(R Z5450 u91 91),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u111 Z2482 111),Z6226,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3359,Z7114,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5107 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,Z5587,Z1827,Z1827⟩,⟨Z2663,Z6490,Z2663,Z2663⟩,⟨Z3799,Z7508,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4283 u90 90),(R Z7739 u28 28),(R u65 Z69 65)⟩,⟨Z1128,(R Z5248 u106 106),Z1128,Z1128⟩,⟨Z1968,(R Z5762 u106 106),Z1968,Z1968⟩,⟨(R u57 Z2939 57),Z6757,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4623,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1484,(R Z5371 u90 90),Z1484,Z1484⟩,⟨(R u43 Z2244 43),Z6024,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3201 126),Z6905,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z631,Z5037,Z631,Z631⟩,⟨(R u65 Z1703 65),(R (R Z5472 u91 91) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z6354,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3420,Z7203,Z3420,Z3420⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5127 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1848,Z5627,Z1848,Z1848⟩,⟨Z2706,(R Z6534 u28 28),Z2706,Z2706⟩,⟨Z4080,Z7548,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4352 u91 91),(R Z7761 u28 28),(R (R Z165 u12 12) u20 20)⟩,⟨(R u71 Z1167 71),Z5285,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2010 71),Z5819,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2959 121),Z6818,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z387,Z4671,Z387,Z387⟩,⟨Z1553,(R Z5402 u90 90),Z1553,Z1553⟩,⟨Z2313,Z6076,Z2313,Z2313⟩,⟨Z3242,Z6975,Z3242,Z3242⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z5069 u20 20) u84 84),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1741,(R Z5505 u91 91),Z1741,Z1741⟩,⟨Z2596,Z6402,Z2596,Z2596⟩,⟨Z3503,Z7274,Z3503,Z3503⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5149 u20 20) u84 84) u106 106),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1865,Z5659,Z1865,Z1865⟩,⟨Z2749,Z6580,Z2749,Z2749⟩,⟨(R (R Z4136 u20 20) u84 84),Z7613,(R (R Z4136 u20 20) u84 84),(R (R Z4136 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4182 u20 20) u84 84),(R Z7688 u28 28),(R u65 Z25 65)⟩,⟨Z1074,(R (R Z5181 u20 20) u84 84),Z1074,Z1074⟩,⟨Z1908,Z5692,Z1908,Z1908⟩,⟨(R u56 Z2828 56),Z6652,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z288,Z4488,Z7811,Z288⟩,⟨Z1235,(R Z5327 u90 90),Z1235,Z1235⟩,⟨Z2074,Z5954,Z2074,Z2074⟩,⟨(R u121 Z3046 121),Z6857,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4919 u20 20) u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5435 u91 91),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u111 Z2430 111),Z6168,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3319,Z7011,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R Z1815 u107 107),(R Z5544 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2642,(R Z6454 u28 28),Z2642,Z2642⟩,⟨Z3651,Z7365,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4236,Z7716,(R u1 Z41 1)⟩,⟨Z1112,(R Z5207 u90 90),Z1112,Z1112⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5728,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R Z2875 u120 120),Z6717,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4560 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u76 Z1439 76),(R Z5355 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2145,Z5996,Z2145,Z2145⟩,⟨Z3120,Z6888,Z3120,Z3120⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4991,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u1 Z1663 1),(R Z5456 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 (R u80 Z2489 80) 111),Z6252,(R u111 (R u80 Z2489 80) 111),(R u111 (R u80 Z2489 80) 111)⟩,⟨Z3378,(R Z7133 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5111 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,(R Z5598 u106 106),Z1831,Z1831⟩,⟨(R u56 Z2667 56),Z6500,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3854,Z7517,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4306 u90 90),(R Z7743 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),Z5253,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1973,(R Z5767 u106 106),Z1973,Z1973⟩,⟨(R u57 Z2946 57),Z6774,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4644,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1495,(R (R Z5377 u90 90) u106 106),Z1495,Z1495⟩,⟨(R u43 Z2250 43),Z6032,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 Z3205 126),Z6921,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z646 u79 79),Z5050,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1713,(R Z5486 u91 91),Z1713,Z1713⟩,⟨(R u121 Z2548 121),Z6368,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3427,Z7223,Z3427,Z3427⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5132 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1852,Z5637,Z1852,Z1852⟩,⟨(R Z2716 u84 84),(R Z6544 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z4104,Z7581,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4379,(R Z7768 u28 28),(R Z190 u84 84)⟩,⟨(R u71 Z1174 71),Z5296,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5828,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z2963 121),Z6831,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4704,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1563,(R Z5407 u90 90),Z1563,Z1563⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6084,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3246,Z6981,Z3246,Z3246⟩⟩,⟨⟨Z687,(R (R (R Z5074 u20 20) u84 84) u90 90),Z687,Z687⟩,⟨Z1754,Z5513,Z1754,Z1754⟩,⟨Z2607,(R Z6410 u28 28),Z2607,Z2607⟩,⟨Z3519,Z7288,Z3519,Z3519⟩⟩,⟨⟨Z1032,(R (R (R Z5153 u20 20) u84 84) u106 106),Z1032,Z1032⟩,⟨Z1869,(R Z5665 u106 106),Z1869,Z1869⟩,⟨Z2764,Z6600,Z2764,Z2764⟩,⟨(R (R Z4142 u20 20) u84 84),Z7625,(R (R Z4142 u20 20) u84 84),(R (R Z4142 u20 20) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35305 ok35305)
