import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s24377 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117015860944044056) (lf 57349) (lf 57349)) (node (lf 126455515504802) (lf 16643981398) (lf 126455515504802) (lf 126455515504802)) (node (lf 941365585509941392) (lf 7969786155846221561878) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162383)) (node (node (lf 112710479093893) (lf 119858310889524) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550824083) (lf 1130500273828397082) (lf 12550824083) (lf 12550824083)) (node (lf 9224362949183415074970) (lf 972878685588357156) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211591)) (node (node (lf 83418980732527781374738436) (lf 704564) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9445602263833815416992) (lf 1130514569895690302) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731273252903) (lf 999907981276201030) (lf 57731273252903) (lf 57731273252903)) (lf 3539327)) (node (node (lf 2080595991) (lf 125357748027464) (lf 2080595991) (lf 2080595991)) (node (lf 128107668906181) (lf 8191029990041315360788) (lf 128107668906181) (lf 128107668906181)) (lf 2056403) (lf 85767544340504))) (node (node (node (lf 1335443) (lf 981870486713958428) (lf 1335443) (lf 1335443)) (node (lf 837765199746654346) (lf 16644866168) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 52232775720983) (lf 8560226081394077073430) (lf 52232775720983) (lf 52232775720983)) (lf 3326231)) (node (node (lf 1433745) (lf 1035937877001551944) (lf 1433745) (lf 1433745)) (node (lf 1414164371814563866) (lf 1130525562998865952) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1008928926708908190) (lf 972878685722574886) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490133)) (node (node (lf 48930482233367) (lf 8043645209526441345082) (lf 48930482233367) (lf 48930482233367)) (node (lf 11953868501719538221060) (lf 1130525566220091472) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121032807) (lf 7305793463174249873470) (lf 8121032807) (lf 8121032807)) (lf 85767544340491)) (node (node (lf 8191210140627843104918) (lf 15302492244) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 981896882577490058) (lf 828753600833699860) (lf 981896882577490058) (lf 981896882577490058)) (lf 141303956185305) (lf 1409048))) (node (node (node (lf 11074117765) (lf 900805693018800156) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 1130488178797658132) (lf 4228259887) (lf 4228259887)) (node (lf 53332287332425) (lf 7231916398394055458848) (lf 53332287332425) (lf 53332287332425)) (lf 3244321)) (node (node (lf 10035389090458612408332) (lf 14631141466) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 4362592315) (lf 1130514568285077542) (lf 4362592315) (lf 4362592315)) (node (lf 123710025179297) (lf 855785095679164458) (lf 123710025179297) (lf 123710025179297)) (lf 3277151)) (node (node (lf 120409073901723) (lf 8265123232001670463546) (lf 120409073901723) (lf 120409073901723)) (node (lf 98530627489893313900199942) (lf 7010429357724455305228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080077512) (lf 8560181070686570725444) (lf 136355080077512) (lf 136355080077512)) (lf 5637570571)) (node (node (lf 123708011454609) (lf 136354744336504) (lf 123708011454609) (lf 123708011454609)) (node (lf 6376005711) (lf 7305766418486741418004) (lf 6376005711) (lf 6376005711)) (lf 2105533) (lf 1035933474257109016))) (node (node (node (lf 106507) (lf 125354795253788) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 1130493676490096662) (lf 16040452263) (lf 16040452263)) (node (lf 16644776136) (lf 8191210140623480274976) (lf 16644776136) (lf 16644776136)) (lf 3440955)) (node (node (lf 10403094675) (lf 109956800512052) (lf 10403094675) (lf 10403094675)) (node (lf 1441187619047604256) (lf 1130512369932877872) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 8781695110963702595632) (lf 15504023779) (lf 15504023779)) (lf 3375481)) (node (node (lf 1279039888305586188) (lf 12885606464) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 57730333745223) (lf 6493974566855176880140) (lf 57730333745223) (lf 57730333745223)) (node (lf 860241) (lf 8781695136252470034526) (lf 860241) (lf 860241)) (lf 688139)) (node (node (lf 12013854883) (lf 1867860) (lf 12013854883) (lf 12013854883)) (node (lf 16040714439) (lf 828747003898052630) (lf 16040714439) (lf 16040714439)) (lf 3219847) (lf 15301509144)))) (node (node (node (node (lf 155655) (lf 94568469397532) (lf 155655) (lf 155655)) (node (lf 3288653861) (lf 9150593986731289870426) (lf 3288653861) (lf 3288653861)) (node (lf 5839167571) (lf 936849887629803542) (lf 5839167571) (lf 5839167571)) (lf 3293455)) (node (node (lf 7526974222789667537028) (lf 112162669690938) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228177943) (lf 1130514567479771162) (lf 4228177943) (lf 4228177943)) (node (lf 15101305037) (lf 7674701308757696561188) (lf 15101305037) (lf 15101305037)) (lf 3457353)) (node (node (lf 10000416900) (lf 1035947767908483124) (lf 10000416900) (lf 10000416900)) (node (lf 5033746499) (lf 1103512763341062206) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 999910180299456586) (lf 131407277777095) (lf 131407277777095)) (lf 102258473893899)) (node (node (lf 6375596055) (lf 1008916274136924232) (lf 6375596055) (lf 6375596055)) (node (lf 15638077641) (lf 7969687075554907602964) (lf 15638077641) (lf 15638077641)) (lf 1728691) (lf 125354794778648))) (node (node (node (lf 1089541) (lf 1116978477548339228) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 1130488178260787212) (lf 97318390292621) (lf 97318390292621)) (node (lf 12617996333166656897046) (lf 8781695096670051434518) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3162395)) (node (node (lf 1695883) (lf 1671340) (lf 1695883) (lf 1695883)) (node (lf 102816351084699) (lf 1130507971080994852) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610177917086) (lf 7305766428382346068006) (lf 122610177917086) (lf 122610177917086)) (lf 3424599)) (node (node (lf 1261056276323049492) (lf 105565599039546) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 125907840311491) (lf 1103512765085892696) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121032777) (lf 7969885257028256448574) (lf 8121032777) (lf 8121032777)) (lf 125354794778635)) (node (node (lf 53328528777241) (lf 119860458373206) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912724082829) (lf 7674593213570546450452) (lf 114912724082829) (lf 114912724082829)) (lf 9445854497302812360920) (lf 15301247000))) (node (node (node (lf 13221798021) (lf 125358017052700) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 1130496974890811412) (lf 7449468971) (lf 7449468971)) (node (lf 48933972287513) (lf 8560081971703559094304) (lf 48933972287513) (lf 48933972287513)) (lf 3309867)) (node (node (lf 14026940557) (lf 15033794656) (lf 14026940557) (lf 14026940557)) (node (lf 106115691405487) (lf 1130531060959739942) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709890896033) (lf 909828291610361904) (lf 123709890896033) (lf 123709890896033)) (lf 3440993)) (node (node (lf 8043618172539944263818) (lf 9150566947541339553850) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 127007486189767) (lf 7674512144379207122956) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040902862) (lf 8781560015069509140550) (lf 16040902862) (lf 16040902862)) (lf 1008908577555300359)) (node (node (lf 8265006124671624773776) (lf 15301525588) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7449731147) (lf 7969876226739257507860) (lf 7449731147) (lf 7449731147)) (lf 1153058959936684220) (lf 109956934729752))) (node (node (node (lf 1155211) (lf 8486484144393913319452) (lf 1155211) (lf 1155211)) (node (lf 401455) (lf 138001058545686) (lf 401455) (lf 401455)) (node (lf 1558297154224275530) (lf 8781587015776552484896) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375425)) (node (node (lf 12013723795) (lf 126457528238132) (lf 12013723795) (lf 12013723795)) (node (lf 141300197744825) (lf 1130525564072607792) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007331) (lf 972881985465417790) (lf 15504007331) (lf 15504007331)) (lf 3473785)) (node (node (lf 88521223348365) (lf 9150566950839874437184) (lf 88521223348365) (lf 88521223348365)) (node (lf 57730333810761) (lf 7010501415318493364236) (lf 57730333810761) (lf 57730333810761)) (lf 811059) (lf 704523)) (node (node (lf 8338730055520019054755) (lf 1008926169741606998) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6510223439) (lf 7010501420816051503126) (lf 6510223439) (lf 6510223439)) (lf 3350935) (lf 119852807929880)))) (node (node (node (node (lf 548899) (lf 94568469659676) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 126458467762266) (lf 1400875) (lf 1400875)) (node (lf 6107586579) (lf 1071957876451164182) (lf 6107586579) (lf 6107586579)) (lf 3195157)) (node (node (lf 385041) (lf 900825490133680192) (lf 385041) (lf 385041)) (node (lf 1573049) (lf 1130494776672829472) (lf 1573049) (lf 1573049)) (node (lf 53332690034775) (lf 8781695104366632828964) (lf 53332690034775) (lf 53332690034775)) (lf 3342667)) (node (node (lf 84023517438318590189256710) (lf 1117015860944044084) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161600707) (lf 1130517868967493702) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 1044949475108126800) (lf 131407143297191) (lf 131407143297191)) (lf 119852807421963)) (node (node (lf 12819112095) (lf 9150566955237920948296) (lf 12819112095) (lf 12819112095)) (node (lf 12175256455500754599946) (lf 7305631310497920057364) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712130791) (lf 11543150616))) (node (node (node (lf 2483200005) (lf 102265050841116) (lf 2483200005) (lf 2483200005)) (node (lf 846773498580123812) (lf 1130496974353940492) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 66526426882133) (lf 7969714100451206758426) (lf 66526426882133) (lf 66526426882133)) (lf 3326235)) (node (node (lf 927837191354318986) (lf 126455380754516) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 9224218816401005428890) (lf 1130534359360454692) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332689952801) (lf 7969885243834116915238) (lf 53332689952801) (lf 53332689952801)) (lf 3227993)) (node (node (lf 85231410240267290920763402) (lf 125358017298490) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311429) (lf 5534689831825006821388) (lf 125907840311429) (lf 125907840311429)) (node (lf 136904835916005) (lf 7969930293024530235454) (lf 136904835916005) (lf 136904835916005)) (lf 102266124582923)) (node (node (lf 87046200935750735069642768) (lf 125358956970074) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 990906280989769924) (lf 855785094202769428) (lf 990906280989769924) (lf 990906280989769924)) (lf 9445854496202495295672) (lf 864793387331960856))) (node (node (node (lf 13490069637) (lf 981870486714220572) (lf 13490069637) (lf 13490069637)) (node (lf 11879702699) (lf 1130507970007253012) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769369) (lf 891813892027105312) (lf 66526963769369) (lf 66526963769369)) (lf 3424565)) (node (node (lf 11879587985) (lf 15436447846) (lf 11879587985) (lf 11879587985)) (node (lf 105565935583390) (lf 1130512369530224682) (lf 105565935583390) (lf 105565935583390)) (node (lf 8302034753247350751392) (lf 1044936280431722544) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3359079)) (node (node (lf 18143888236565) (lf 900825484228100160) (lf 18143888236565) (lf 18143888236565)) (node (lf 126457663258823) (lf 8781316788803793485836) (lf 126457663258823) (lf 126457663258823)) (node (lf 131407076245678) (lf 8781623065464292442182) (lf 131407076245678) (lf 131407076245678)) (lf 105558753935371)) (node (node (lf 2617548835) (lf 125358956036180) (lf 2617548835) (lf 2617548835)) (node (lf 14027448523) (lf 7969903248337021779988) (lf 14027448523) (lf 14027448523)) (lf 25636356158) (lf 119860458373144))) (node (node (node (lf 1155085) (lf 8486511165991677591580) (lf 1155085) (lf 1155085)) (node (lf 105564995961004) (lf 1130517865746268182) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765570287405265141786) (lf 8781695102167609573408) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522881)) (node (node (lf 1220629) (lf 119852807913524) (lf 1220629) (lf 1220629)) (node (lf 106115288670369) (lf 134703329247300) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099005867797004484) (lf 891820490707484740) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3219847)) (node (node (lf 8117414157133615939724) (lf 126456722931776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13490512069) (lf 936849886958714892) (lf 13490512069) (lf 13490512069)) (lf 2056437) (lf 15033171979)) (node (node (lf 125905692565637) (lf 1117012562409111638) (lf 125905692565637) (lf 125905692565637)) (node (lf 123709085573325) (lf 7231871356900223533078) (lf 123709085573325) (lf 123709085573325)) (lf 3514795) (lf 704536)))) (node (node (node (node (lf 1335429) (lf 125355869569052) (lf 1335429) (lf 1335429)) (node (lf 102816082665643) (lf 1117018066946818144) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933972254741) (lf 8560145016600784257046) (lf 48933972254741) (lf 48933972254741)) (lf 3162391)) (node (node (lf 647215) (lf 125357211877440) (lf 647215) (lf 647215)) (node (lf 16644571321) (lf 1130507970812559392) (lf 16644571321) (lf 16644571321)) (node (lf 6376087639) (lf 882806693175001126) (lf 6376087639) (lf 6376087639)) (lf 3342673)) (node (node (lf 1294487) (lf 16643981364) (lf 1294487) (lf 1294487)) (node (lf 8338874188302428700867) (lf 1130534361642156102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 1071975470918910040) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 85765396856843)) (node (node (lf 14966579355) (lf 15302459464) (lf 14966579355) (lf 14966579355)) (node (lf 120410282221763) (lf 828752501322055700) (lf 120410282221763) (lf 120410282221763)) (lf 25233924200) (lf 11543429144))) (node (node (node (lf 1220741) (lf 1026926278626246684) (lf 1220741) (lf 1220741)) (node (lf 846773498580074636) (lf 1130514566540247052) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53332287348761) (lf 828752502127362080) (lf 53332287348761) (lf 53332287348761)) (lf 3490077)) (node (node (lf 5435957261) (lf 15302230102) (lf 5435957261) (lf 5435957261)) (node (lf 12953559213) (lf 138001058676774) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457250336) (lf 8560289140584953397286) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440987)) (node (node (lf 102814874558611) (lf 12482936890) (lf 102814874558611) (lf 102814874558611)) (node (lf 1026932878448541828) (lf 6124985642184786214924) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355080093924) (lf 8560262132181328658494) (lf 136355080093924) (lf 136355080093924)) (lf 119858310889483)) (node (node (lf 123705863954589) (lf 125359359623264) (lf 123705863954589) (lf 123705863954589)) (node (lf 990906280989720716) (lf 999900282278887444) (lf 990906280989720716) (lf 990906280989720716)) (lf 2056413) (lf 105558753935384))) (node (node (node (lf 1638532) (lf 10469670940) (lf 1638532) (lf 1638532)) (node (lf 11745452199) (lf 1103512760522489876) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930377) (lf 999900283084193824) (lf 136904298930377) (lf 136904298930377)) (lf 3408183)) (node (node (lf 1543675923) (lf 105558753935412) (lf 1543675923) (lf 1543675923)) (node (lf 1581121) (lf 1130525563669954602) (lf 1581121) (lf 1581121)) (node (lf 9445746396616225063072) (lf 7969930285327948841008) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3482023)) (node (node (lf 10477894764999764770828) (lf 13691781184) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 48933166964805) (lf 6125012663782550487052) (lf 48933166964805) (lf 48933166964805)) (node (lf 909361) (lf 8781623070961850581072) (lf 909361) (lf 909361)) (lf 119860458774618)) (node (node (lf 11476967587) (lf 125359358738516) (lf 11476967587) (lf 11476967587)) (node (lf 13893198023) (lf 8781623037976501747732) (lf 13893198023) (lf 13893198023)) (lf 141303889002688) (lf 1671192))) (node (node (node (lf 1206980094371930122) (lf 126454307012636) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 434227) (lf 1130534358420930582) (lf 434227) (lf 434227)) (node (lf 120410684874907) (lf 855785095276511268) (lf 120410684874907) (lf 120410684874907)) (lf 3227973)) (node (node (lf 46731190542357) (lf 136347495596084) (lf 46731190542357) (lf 46731190542357)) (node (lf 9445602264933595545776) (lf 134704671424600) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099005867796758692) (lf 1044942878038360132) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3408255)) (node (node (lf 2214846491) (lf 1117004871196672072) (lf 2214846491) (lf 2214846491)) (node (lf 14564270279) (lf 6051207677487115059220) (lf 14564270279) (lf 14564270279)) (lf 2023651) (lf 16643981323)) (node (node (lf 125355869642884) (lf 126459138850902) (lf 125355869642884) (lf 125355869642884)) (node (lf 123709085556881) (lf 828759098526138390) (lf 123709085556881) (lf 123709085556881)) (lf 3244301) (lf 14630469656))))) (node (node (node (node (node (lf 155653) (lf 126459138850840) (lf 155653) (lf 155653)) (node (lf 15436406946) (lf 1026943874973302874) (lf 15436406946) (lf 15436406946)) (node (lf 1008921229322190992) (lf 855785094336987158) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3211535)) (node (node (lf 112711552835717) (lf 1409076) (lf 112711552835717) (lf 112711552835717)) (node (lf 169328347856932) (lf 138001058578458) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101305051) (lf 1044936279626416164) (lf 15101305051) (lf 15101305051)) (lf 3227975)) (node (node (lf 85771907383428) (lf 136347495612468) (lf 85771907383428) (lf 85771907383428)) (node (lf 1597507) (lf 1130517868430622782) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 1044943977549987910) (lf 61029808136231) (lf 61029808136231)) (lf 85771235328007)) (node (node (lf 4228112411) (lf 1035937872303784008) (lf 4228112411) (lf 4228112411)) (node (lf 14564270277) (lf 8559964871516177481748) (lf 14564270277) (lf 14564270277)) (lf 2056371) (lf 85767678558232))) (node (node (node (lf 1597587) (lf 125354794975260) (lf 1597587) (lf 1597587)) (node (lf 837764100167843978) (lf 136354877866086) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48934106488855) (lf 8191327228716233981974) (lf 48934106488855) (lf 48934106488855)) (lf 3408153)) (node (node (lf 1695889) (lf 13423181896) (lf 1695889) (lf 1695889)) (node (lf 1414162721943142426) (lf 1130534359092019232) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269373598) (lf 999900283486847014) (lf 123160269373598) (lf 123160269373598)) (lf 3539285)) (node (node (lf 48930482233365) (lf 8265006138411358617658) (lf 48930482233365) (lf 48930482233365)) (node (lf 1459212463387459588) (lf 1103509466014089296) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7047274569) (lf 7674728344649111994430) (lf 7047274569) (lf 7047274569)) (lf 85767678558219)) (node (node (lf 1318945) (lf 126457528238164) (lf 1318945) (lf 1318945)) (node (lf 981897982089117834) (lf 7010510426915794632724) (lf 981897982089117834) (lf 981897982089117834)) (lf 141303956185273) (lf 109955995041816))) (node (node (node (lf 13221601413) (lf 109961632350236) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 1130491477332590612) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769429) (lf 7305703374689027883040) (lf 66526963769429) (lf 66526963769429)) (lf 3277089)) (node (node (lf 1187981) (lf 1117012565899018330) (lf 1187981) (lf 1187981)) (node (lf 532543) (lf 1130517866820010022) (lf 532543) (lf 532543)) (node (lf 141302345490641) (lf 855785096081817648) (lf 141302345490641) (lf 141302345490641)) (lf 3318163)) (node (node (lf 120409073868947) (lf 1026940574290886714) (lf 120409073868947) (lf 120409073868947)) (node (lf 98531217785703672605851654) (lf 7231790286609372577804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 7969930296323065118788) (lf 1957999) (lf 1957999)) (lf 5771788299)) (node (node (lf 864779649745649808) (lf 15436709990) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7449747535) (lf 7674701299961603538964) (lf 7449747535) (lf 7449747535)) (lf 2007261) (lf 12885426200))) (node (node (node (lf 221195) (lf 1035913683047989276) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 1130494776001740822) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 8560145022098342395936) (lf 1794139) (lf 1794139)) (lf 3506491)) (node (node (lf 12013707411) (lf 1035937872303685684) (lf 12013707411) (lf 12013707411)) (node (lf 175926222913568) (lf 1130514568956166192) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789635) (lf 882809992917844030) (lf 15369789635) (lf 15369789635)) (lf 3408249)) (node (node (lf 88521223397517) (lf 8265123235300205346880) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933703852101) (lf 828750301761896460) (lf 48933703852101) (lf 48933703852101)) (lf 663601) (lf 136347495596043)) (node (node (lf 15235080355) (lf 136354743648340) (lf 15235080355) (lf 15235080355)) (node (lf 16040845519) (lf 6125039690877872898070) (lf 16040845519) (lf 16040845519)) (lf 3227907) (lf 126450682986520)))) (node (node (node (node (lf 155659) (lf 864785696924631068) (lf 155659) (lf 155659)) (node (lf 7046750245) (lf 1035953273251348570) (lf 7046750245) (lf 7046750245)) (node (lf 6107603027) (lf 972878684648833046) (lf 6107603027) (lf 6107603027)) (lf 3326223)) (node (node (lf 7527046280383705464964) (lf 981886984891613242) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 170428463464486) (lf 1130525562596212762) (lf 170428463464486) (lf 170428463464486)) (node (lf 15101304989) (lf 7969885242734605287460) (lf 15101304989) (lf 15101304989)) (lf 3162443)) (node (node (lf 10470203524) (lf 14630469684) (lf 10470203524) (lf 10470203524)) (node (lf 13356277955) (lf 1130534361105285182) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 1071967774337515594) (lf 131407277777063) (lf 131407277777063)) (lf 13690404875)) (node (node (lf 6375858207) (lf 13422477384) (lf 6375858207) (lf 6375858207)) (node (lf 15638143177) (lf 6051252713483388846100) (lf 15638143177) (lf 15638143177)) (lf 9224480056518695862450) (lf 1035913683047514136))) (node (node (node (lf 1409392645) (lf 7084387479601361141788) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 1130491476795719692) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777753) (lf 6125039693076896153626) (lf 1777753) (lf 1777753)) (lf 3195163)) (node (node (lf 1433759) (lf 11543429204) (lf 1433759) (lf 1433759)) (node (lf 9224227824150620029098) (lf 1130514568150859812) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 8560145025396877279270) (lf 1843297) (lf 1843297)) (lf 3490135)) (node (node (lf 1269787) (lf 9150449853951027707962) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 1130534363252768862) (lf 125907840344261) (lf 125907840344261)) (node (lf 991337) (lf 8191246185913173721150) (lf 991337) (lf 991337)) (lf 10469212167)) (node (node (lf 53330676293661) (lf 123158993305686) (lf 53330676293661) (lf 53330676293661)) (node (lf 112713566560397) (lf 7969741118750436147220) (lf 112713566560397) (lf 112713566560397)) (lf 9445854497302812360888) (lf 126450682724376))) (node (node (node (lf 188423) (lf 1035940074951065628) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 1103478675661520916) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865689) (lf 8781442900588476366880) (lf 66526426865689) (lf 66526426865689)) (lf 3326251)) (node (node (lf 1319057) (lf 126459139424358) (lf 1319057) (lf 1319057)) (node (lf 106115691405471) (lf 1130534359494672422) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709622460577) (lf 936849889374634032) (lf 123709622460577) (lf 123709622460577)) (lf 3490145)) (node (node (lf 8043618171440365453450) (lf 123157785346106) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 113263121064130) (lf 7969660049559096819724) (lf 113263121064130) (lf 113263121064130)) (node (lf 16040902830) (lf 7969930297422576746566) (lf 16040902830) (lf 16040902830)) (lf 12482723847)) (node (node (lf 1008911880453079184) (lf 126450683002964) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6375989319) (lf 7969885233938512265236) (lf 6375989319) (lf 6375989319)) (lf 7449862207) (lf 1008916274136809496))) (node (node (node (lf 1269899) (lf 119857237147676) (lf 1269899) (lf 1269899)) (node (lf 532529) (lf 1130507970141470742) (lf 532529) (lf 532529)) (node (lf 1558297154224275482) (lf 8191327234213792120864) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440961)) (node (node (lf 14161207443) (lf 1671220) (lf 14161207443) (lf 14161207443)) (node (lf 106115691323553) (lf 1103509463866605616) (lf 106115691323553) (lf 106115691323553)) (node (lf 1035953273856082082) (lf 999903583229689918) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3506553)) (node (node (lf 6936696433977169445004) (lf 1026943873228472384) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12101532535098593321028) (lf 828753600296828940) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 679987) (lf 1008926169741606923)) (node (node (lf 1351717) (lf 125358956036182) (lf 1351717) (lf 1351717)) (node (lf 6510223433) (lf 7969732112650693017622) (lf 6510223433) (lf 6510223433)) (lf 3416479) (lf 123151745466392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94568469676060) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994520702000933650442) (lf 136354072559706) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698569923) (lf 7305766419586253045782) (lf 14698569923) (lf 14698569923)) (lf 3227925)) (node (node (lf 647185) (lf 112163072344128) (lf 647185) (lf 647185)) (node (lf 16644571321) (lf 1130496975696117792) (lf 16644571321) (lf 16644571321)) (node (lf 6510338139) (lf 828755801064947750) (lf 6510338139) (lf 6510338139)) (lf 3178833)) (node (node (lf 10604437650) (lf 1867828) (lf 10604437650) (lf 10604437650)) (node (lf 15235342531) (lf 1130525565549002822) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394310) (lf 1071971072872398928) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 123151744958475)) (node (node (lf 14966595743) (lf 123158724870216) (lf 14966595743) (lf 14966595743)) (node (lf 1486230763019452426) (lf 7674566191972782178324) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 16645021926) (lf 105564659515416))) (node (node (node (lf 4630683653) (lf 864776895999770652) (lf 4630683653) (lf 4630683653)) (node (lf 792728653582860428) (lf 1130500272888872972) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106603545) (lf 828753601236353050) (lf 48934106603545) (lf 48934106603545)) (lf 3375389)) (node (node (lf 1187857) (lf 1409108) (lf 1187857) (lf 1187857)) (node (lf 12953559227) (lf 1130496976098770982) (lf 12953559227) (lf 12953559227)) (node (lf 53332287299617) (lf 8191246172719034187814) (lf 53332287299617) (lf 53332287299617)) (lf 3277145)) (node (node (lf 85232590831888008332066826) (lf 13691732026) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026932878649893058) (lf 5682263784414951669772) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108608659657) (lf 8191291221909447508030) (lf 128108608659657) (lf 128108608659657)) (lf 105564659515403)) (node (node (lf 87046201075363972919820304) (lf 1035947774753685594) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 936861435992506508) (lf 882806691967041556) (lf 936861435992506508) (lf 936861435992506508)) (lf 2056411) (lf 981886979388424216))) (node (node (node (lf 1179780) (lf 1008892084881096732) (lf 1179780) (lf 1179780)) (node (lf 11879702695) (lf 1103496267847827476) (lf 11879702695) (lf 11879702695)) (node (lf 66526426767385) (lf 909828290536620064) (lf 66526426767385) (lf 66526426767385)) (lf 3506485)) (node (node (lf 14027071633) (lf 981886979388424244) (lf 14027071633) (lf 14027071633)) (node (lf 864796144299262110) (lf 1130514568553513002) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9445746397716005191840) (lf 1071957878195994672) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3424615)) (node (node (lf 18143888236557) (lf 109964048269376) (lf 18143888236557) (lf 18143888236557)) (node (lf 126457663250626) (lf 6124994649384040972300) (lf 126457663250626) (lf 126457663250626)) (node (lf 131407076245678) (lf 8560289158177139441734) (lf 131407076245678) (lf 131407076245678)) (lf 981890277923356683)) (node (node (lf 2885984291) (lf 1035947767908483156) (lf 2885984291) (lf 2885984291)) (node (lf 14027448519) (lf 7969930269934786052116) (lf 14027448519) (lf 14027448519)) (lf 17249018081) (lf 123158993305624))) (node (node (node (lf 9887580933094851559428) (lf 123155772080156) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318457409680) (lf 1130525562327777302) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610245066955) (lf 828753601907441700) (lf 122610245066955) (lf 122610245066955)) (lf 3547567)) (node (node (lf 29139004465171) (lf 15301509172) (lf 29139004465171) (lf 29139004465171)) (node (lf 141300197695649) (lf 134703463465030) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099005867797004452) (lf 909834889216999492) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3416479)) (node (node (lf 8117414155484147122316) (lf 112163608494152) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 119311039013063) (lf 1044936278015803404) (lf 119311039013063) (lf 119311039013063)) (lf 2007267) (lf 1117015860944044043)) (node (node (lf 94569074278532) (lf 125359358738518) (lf 94569074278532) (lf 94569074278532)) (node (lf 123709085573321) (lf 7305658333195195957270) (lf 123709085573321) (lf 123709085573321)) (lf 3383707) (lf 136347495612440)))) (node (node (node (node (lf 1597573) (lf 11544002588) (lf 1597573) (lf 1597573)) (node (lf 102815948431523) (lf 126458870415456) (lf 102815948431523) (lf 102815948431523)) (node (lf 1531272257522516036) (lf 8560181045397803286550) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211543)) (node (node (lf 81605370723245044590002182) (lf 1035933478955040832) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1531963) (lf 1130512368859136032) (lf 1531963) (lf 1531963)) (node (lf 6376087631) (lf 891813892429758502) (lf 6376087631) (lf 6376087631)) (lf 3375445)) (node (node (lf 10604437650) (lf 918839889582620730) (lf 10604437650) (lf 10604437650)) (node (lf 1613893) (lf 1130517869235929162) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 1044957171689521246) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 864776894657298443)) (node (node (lf 12819095703) (lf 1117018065336205384) (lf 12819095703) (lf 12819095703)) (node (lf 8043708269824413548682) (lf 7010501419716539875348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 25233924184) (lf 119858310889496))) (node (node (node (lf 1351813) (lf 8486367050803601473564) (lf 1351813) (lf 1351813)) (node (lf 1433647) (lf 1130525561656688652) (lf 1433647) (lf 1433647)) (node (lf 66526426882121) (lf 828753601639006240) (lf 66526426882121) (lf 66526426882121)) (lf 3522845)) (node (node (lf 3288604689) (lf 126455380754518) (lf 3288604689) (lf 3288604689)) (node (lf 12953559197) (lf 1130507971215212582) (lf 12953559197) (lf 12953559197)) (node (lf 123710025212121) (lf 8781650069469870669862) (lf 123710025212121) (lf 123710025212121)) (lf 3539291)) (node (node (lf 120407060603027) (lf 981886979388653626) (lf 120407060603027) (lf 120407060603027)) (node (lf 1026932878649892996) (lf 6272559594774731063308) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108541542600) (lf 8781695118660283990078) (lf 128108541542600) (lf 128108541542600)) (lf 123156845821963)) (node (node (lf 106113677893777) (lf 1117015866581385312) (lf 106113677893777) (lf 106113677893777)) (node (lf 1695823) (lf 1044936278552674324) (lf 1695823) (lf 1695823)) (lf 2056381) (lf 105558888153112))) (node (node (node (lf 1638544) (lf 1116978477548601372) (lf 1638544) (lf 1638544)) (node (lf 12819226795) (lf 1130534358286712852) (lf 12819226795) (lf 12819226795)) (node (lf 136354476007624) (lf 1044936279357980704) (lf 136354476007624) (lf 136354476007624)) (lf 3424567)) (node (node (lf 1812111379) (lf 981890277923356724) (lf 1812111379) (lf 1812111379)) (node (lf 35738356162593) (lf 1130534359763107882) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 8191327243009885143088) (lf 1859683) (lf 1859683)) (lf 3391859)) (node (node (lf 10477894764999764770828) (lf 105558888316992) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 57729259987013) (lf 828747003226963980) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944145) (lf 8560289163674697580624) (lf 7449944145) (lf 7449944145)) (lf 1671179)) (node (node (lf 12013838499) (lf 15033172052) (lf 12013838499) (lf 12013838499)) (node (lf 14966972619) (lf 8560289130689348747284) (lf 14966972619) (lf 14966972619)) (lf 3162371) (lf 5772050456))) (node (node (node (lf 95118293082253) (lf 109962706092084) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959857203) (lf 1130491477735243802) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675210) (lf 882806693040783396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260741)) (node (node (lf 46732801155093) (lf 119852807929908) (lf 46732801155093) (lf 46732801155093)) (node (lf 9445602264933595545760) (lf 134705745166440) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892455) (lf 1071964475802632260) (lf 1892455) (lf 1892455)) (lf 3441023)) (node (node (lf 2214846487) (lf 109956934828104) (lf 2214846487) (lf 2214846487)) (node (lf 15638012103) (lf 828744804740546580) (lf 15638012103) (lf 15638012103)) (lf 2023635) (lf 94568469200920)) (node (node (lf 319523) (lf 1867862) (lf 319523) (lf 319523)) (node (lf 123709085524113) (lf 7231916392896497319958) (lf 123709085524113) (lf 123709085524113)) (lf 3260685) (lf 1117012562409111576))))) (node (node (node (node (node (lf 286725) (lf 15435874328) (lf 286725) (lf 286725)) (node (lf 15436464295) (lf 8486511200076538052698) (lf 15436464295) (lf 15436464295)) (node (lf 1008921229322158224) (lf 891813891356016662) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3244303)) (node (node (lf 112711552966797) (lf 864793394579767354) (lf 112711552966797) (lf 112711552966797)) (node (lf 169328347856916) (lf 1130507970409906202) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832853197) (lf 7231979450987862016036) (lf 14832853197) (lf 14832853197)) (lf 3260743)) (node (node (lf 85771907383428) (lf 1008926169741606964) (lf 85771907383428) (lf 85771907383428)) (node (lf 4765294659) (lf 1130525565012131902) (lf 4765294659) (lf 4765294659)) (node (lf 13208364209916567371814) (lf 1071965575314260038) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 85763786211339)) (node (node (lf 6375596059) (lf 13422461000) (lf 6375596059) (lf 6375596059)) (node (lf 15638012101) (lf 828747003763834900) (lf 15638012101) (lf 15638012101)) (lf 1859795) (lf 981870486713761816))) (node (node (node (lf 1597603) (lf 1035913683047710748) (lf 1597603) (lf 1597603)) (node (lf 837765199679471754) (lf 1130484879725854732) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 52232641372183) (lf 8560262110191096102934) (lf 52232641372183) (lf 52232641372183)) (lf 3490073)) (node (node (lf 1302667) (lf 123158993928288) (lf 1302667) (lf 1302667)) (node (lf 105015911276699) (lf 1130494776941264932) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708908190) (lf 1044936279760633894) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359063)) (node (node (lf 10330573015638421454868) (lf 1026926280639512634) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1459212463588810756) (lf 1130534362313244752) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 860263) (lf 8560172060188781084734) (lf 860263) (lf 860263)) (lf 981870486713761803)) (node (node (lf 53328528793625) (lf 1671252) (lf 53328528793625) (lf 53328528793625)) (node (lf 114912724082885) (lf 7231871355800711905300) (lf 114912724082885) (lf 114912724082885)) (lf 141303956054201) (lf 5771788312))) (node (node (node (lf 11074183301) (lf 112160655704092) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 1130493676355878932) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332377) (lf 7674638256163890004000) (lf 53332287332377) (lf 53332287332377)) (lf 3326241)) (node (node (lf 10805715085) (lf 125359359361120) (lf 10805715085) (lf 10805715085)) (node (lf 516155) (lf 1130522264866586662) (lf 516155) (lf 516155)) (node (lf 123710025113761) (lf 882806693846089776) (lf 123710025113761) (lf 123710025113761)) (lf 3342687)) (node (node (lf 6862900449933387776138) (lf 8486484160886587736122) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 98531217821735768226848774) (lf 7305577262904345001996) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909415) (lf 8560226106682844512324) (lf 909415) (lf 909415)) (lf 119852807651339)) (node (node (lf 1008894837821505680) (lf 119852807929940) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5302214727) (lf 7969849205141493235732) (lf 5302214727) (lf 5302214727)) (lf 2007229) (lf 112163608395800))) (node (node (node (lf 352267) (lf 1116978477548617756) (lf 352267) (lf 352267)) (node (lf 8781505959783715651750) (lf 1130496975025029142) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232909840411) (lf 7969903254934091546656) (lf 52232909840411) (lf 52232909840411)) (lf 3522875)) (node (node (lf 14161191059) (lf 13422362676) (lf 14161191059) (lf 14161191059)) (node (lf 106115691389105) (lf 1130517867491098672) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 891817192172601406) (lf 15369789603) (lf 15369789603)) (lf 3424633)) (node (node (lf 121506840682651) (lf 1026940574693539904) (lf 121506840682651) (lf 121506840682651)) (node (lf 57729796874309) (lf 7010483400919983849484) (lf 57729796874309) (lf 57729796874309)) (lf 7047094321) (lf 119852807929867)) (node (node (lf 12013887651) (lf 15435874388) (lf 12013887651) (lf 12013887651)) (node (lf 8781650092566125297862) (lf 828750302432985110) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3252619) (lf 688152)))) (node (node (node (node (lf 548875) (lf 900814493943660572) (lf 548875) (lf 548875)) (node (lf 7046832167) (lf 15302606938) (lf 7046832167) (lf 7046832167)) (node (lf 6107619411) (lf 999900282413105174) (lf 6107619411) (lf 6107619411)) (lf 3457297)) (node (node (lf 139275) (lf 125356809224250) (lf 139275) (lf 139275)) (node (lf 170428463464470) (lf 1130534358689366042) (lf 170428463464470) (lf 170428463464470)) (node (lf 14832738461) (lf 7969930278730879074340) (lf 14832738461) (lf 14832738461)) (lf 3195211)) (node (node (lf 47830836387863) (lf 1117012562409111604) (lf 47830836387863) (lf 47830836387863)) (node (lf 13624713411) (lf 1103509465208782916) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 972891881070067792) (lf 135805324288199) (lf 135805324288199)) (lf 5637341195)) (node (node (lf 10805829787) (lf 1117002666804428872) (lf 10805829787) (lf 10805829787)) (node (lf 8560262142083443769540) (lf 828750302298767380) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2040053) (lf 10469212184))) (node (node (node (lf 2483134469) (lf 918836589034422300) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059277) (lf 1130493675819008012) (lf 103915460059277) (lf 103915460059277)) (node (lf 53332287348821) (lf 828750302701420570) (lf 53332287348821) (lf 53332287348821)) (lf 3244315)) (node (node (lf 1695903) (lf 119858310889556) (lf 1695903) (lf 1695903)) (node (lf 9224227824150620029082) (lf 1130517866685792292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690018385) (lf 8781505954281794551846) (lf 53332690018385) (lf 53332690018385)) (lf 3178841)) (node (node (lf 50031738724379) (lf 8486403096093294919738) (lf 50031738724379) (lf 50031738724379)) (node (lf 112713432342661) (lf 1103512766159634536) (lf 112713432342661) (lf 112713432342661)) (node (lf 860233) (lf 8560181067388035842110) (lf 860233) (lf 860233)) (lf 10469212171)) (node (node (lf 53330676293657) (lf 15302492246) (lf 53330676293657) (lf 53330676293657)) (node (lf 121509793849485) (lf 8560036929110215540756) (lf 121509793849485) (lf 121509793849485)) (lf 9445854497302812229816) (lf 426008))) (node (node (node (lf 319495) (lf 13691486236) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 134702523645972) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769417) (lf 855785095008075808) (lf 66526963769417) (lf 66526963769417)) (lf 3375413)) (node (node (lf 1450129) (lf 1867948) (lf 1450129) (lf 1450129)) (node (lf 864796144299262110) (lf 1130500274902138922) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345375905) (lf 972878686393663536) (lf 141302345375905) (lf 141302345375905)) (lf 3514795)) (node (node (lf 8043618172539877081226) (lf 15302344762) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1035941177416278210) (lf 8191020978444014092300) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 131407076245678) (lf 8560226107782356140102) (lf 131407076245678) (lf 131407076245678)) (lf 12482723851)) (node (node (lf 1008911880453062800) (lf 704596) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7449731143) (lf 8191246162823429537812) (lf 7449731143) (lf 7449731143)) (lf 25636487262) (lf 13422362648))) (node (node (node (lf 1400971) (lf 9150566931048665137180) (lf 1400971) (lf 1400971)) (node (lf 106114751783085) (lf 1130512368188047382) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558297154224209946) (lf 8560262115688654241824) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3473729)) (node (node (lf 12013756563) (lf 136353133035572) (lf 12013756563) (lf 12013756563)) (node (lf 141300197744801) (lf 1130534360165761072) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108474425541) (lf 1044939579503476798) (lf 128108474425541) (lf 128108474425541)) (lf 3539321)) (node (node (lf 8117288054694580748428) (lf 8486511185782886891584) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 119310502125765) (lf 828759097855049740) (lf 119310502125765) (lf 119310502125765)) (lf 203416228479026) (lf 14630469643)) (node (node (lf 3557072931) (lf 1035947767908483158) (lf 3557072931) (lf 3557072931)) (node (lf 12396644407632502259728) (lf 828753600967917590) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3449251) (lf 15301525528)))) (node (node (node (node (lf 1138821) (lf 981879287236476956) (lf 1138821) (lf 1138821)) (node (lf 1342097980609806346) (lf 1035953273654001760) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14698569875) (lf 7969849206241004863510) (lf 14698569875) (lf 14698569875)) (lf 3277077)) (node (node (lf 385031) (lf 105564659695680) (lf 385031) (lf 385031)) (node (lf 16644571321) (lf 1130500274231050272) (lf 16644571321) (lf 16644571321)) (node (lf 6510338135) (lf 828759099599880230) (lf 6510338135) (lf 6510338135)) (lf 3211601)) (node (node (lf 10604437650) (lf 136354743648308) (lf 10604437650) (lf 10604437650)) (node (lf 14161633475) (lf 1103509465343000646) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 999917876880851032) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 136347495104523)) (node (node (lf 10671579287) (lf 9150593976835685220424) (lf 10671579287) (lf 10671579287)) (node (lf 113813212455107) (lf 7969714097152671875092) (lf 113813212455107) (lf 113813212455107)) (lf 2039929) (lf 13691617304))) (node (node (node (lf 4630814725) (lf 864776896133988380) (lf 4630814725) (lf 4630814725)) (node (lf 846773498580123788) (lf 134702523580428) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53332287348809) (lf 882806692369694746) (lf 53332287348809) (lf 53332287348809)) (lf 3391773)) (node (node (lf 2214731789) (lf 119858310889558) (lf 2214731789) (lf 2214731789)) (node (lf 12685107373) (lf 1130500274633703462) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457315920) (lf 7969930279830390702118) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359067)) (node (node (lf 85232590957989897410068490) (lf 981886979388637242) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 918844288368394372) (lf 5903624713299868942348) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835915977) (lf 8560226103384309628990) (lf 136904835915977) (lf 136904835915977)) (lf 11543412747)) (node (node (lf 87046201075363972919787536) (lf 14631403610) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 990906280989769868) (lf 891813891221798932) (lf 990906280989769868) (lf 990906280989769868)) (lf 2056379) (lf 1008908577555300376))) (node (node (node (lf 13422952580) (lf 125354795237404) (lf 13422952580) (lf 13422952580)) (node (lf 12819243183) (lf 1103509461987557396) (lf 12819243183) (lf 12819243183)) (node (lf 103971162662587912732344344) (lf 936849888300892192) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3522869)) (node (node (lf 14027202705) (lf 1008908577555300404) (lf 14027202705) (lf 14027202705)) (node (lf 105565935485086) (lf 1130517867088445482) (lf 105565935485086) (lf 105565935485086)) (node (lf 9445746397716005126304) (lf 7969885249331675054128) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3285391)) (node (node (lf 15944730714125) (lf 981896881838440512) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 6493929530858903093260) (lf 1646665) (lf 1646665)) (node (lf 909417) (lf 8781650087062056714310) (lf 909417) (lf 909417)) (lf 12885426187)) (node (node (lf 2886000675) (lf 14630469716) (lf 2886000675) (lf 2886000675)) (node (lf 14966989007) (lf 8191327227616722354196) (lf 14966989007) (lf 14966989007)) (lf 17249018049) (lf 15302492184))) (node (node (node (lf 9887580933094851559428) (lf 9150593952646429409308) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 105564995960976) (lf 1103509462121775126) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610245066907) (lf 7969741127546529169444) (lf 122610245066907) (lf 122610245066907)) (lf 3178821)) (node (node (lf 46732801122323) (lf 126450682986548) (lf 46732801122323) (lf 46732801122323)) (node (lf 141300197630113) (lf 134704134553680) (lf 141300197630113) (lf 141300197630113)) (node (lf 9003056068993060733092) (lf 936856486981271620) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359103)) (node (node (lf 8117414157133615890572) (lf 1035940077903855688) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14027399367) (lf 8560145011103226118156) (lf 14027399367) (lf 14027399367)) (lf 2007219) (lf 1867787)) (node (node (lf 125355869642914) (lf 1035951066443415638) (lf 125355869642914) (lf 125355869642914)) (node (lf 123709085556937) (lf 7674593214670058078230) (lf 123709085556937) (lf 123709085556937)) (lf 3178765) (lf 1008926169741606936)))) (node (node (node (node (lf 1204363) (lf 864776894657495068) (lf 1204363) (lf 1204363)) (node (lf 102816082649251) (lf 15436906598) (lf 102816082649251) (lf 102816082649251)) (node (lf 1531272257522515988) (lf 8781541974282720559126) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227927)) (node (node (lf 1187979) (lf 12886310976) (lf 1187979) (lf 1187979)) (node (lf 34638576050203) (lf 1130514567882424352) (lf 34638576050203) (lf 34638576050203)) (node (lf 105784551419033653416149022) (lf 909828290939273254) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391829)) (node (node (lf 18143619768341) (lf 864793388674187322) (lf 18143619768341) (lf 18143619768341)) (node (lf 11953868501719538221060) (lf 1130525565817438282) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870067985174806694) (lf 1071978769453793374) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 900805692213133323)) (node (node (lf 14966579351) (lf 136352864600136) (lf 14966579351) (lf 14966579351)) (node (lf 927853687049044106) (lf 7305649324896429572116) (lf 927853687049044106) (lf 927853687049044106)) (lf 141303956300009) (lf 15302230040))) (node (node (node (lf 1613957) (lf 105563585773596) (lf 1613957) (lf 1613957)) (node (lf 3288719403) (lf 1130534357749841932) (lf 3288719403) (lf 3288719403)) (node (lf 48934106505241) (lf 7969741125347505913888) (lf 48934106505241) (lf 48934106505241)) (lf 3178785)) (node (node (lf 5436088337) (lf 125358956707930) (lf 5436088337) (lf 5436088337)) (node (lf 12684992669) (lf 1130511269750145062) (lf 12684992669) (lf 12684992669)) (node (lf 123710025212113) (lf 8781695105466144456742) (lf 123710025212113) (lf 123710025212113)) (lf 3211615)) (node (node (lf 120409073885339) (lf 1008908577555529786) (lf 120409073885339) (lf 120409073885339)) (node (lf 1630279) (lf 6493920523659648335884) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 7674737355146901635140) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 15302230027)) (node (node (lf 123705863938193) (lf 126459139686502) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436465227) (lf 1071957876316946452) (lf 5436465227) (lf 5436465227)) (lf 2105589) (lf 981890277923356696))) (node (node (node (lf 13422952580) (lf 981870486714236956) (lf 13422952580) (lf 13422952580)) (node (lf 16040452267) (lf 1130488178931875862) (lf 16040452267) (lf 16040452267)) (node (lf 15034163400) (lf 7674701306558673305632) (lf 15034163400) (lf 15034163400)) (lf 3359035)) (node (node (lf 1812127763) (lf 12885426228) (lf 1812127763) (lf 1812127763)) (node (lf 175926223028272) (lf 134702523875376) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913024067) (lf 8560262124484747264048) (lf 6913024067) (lf 6913024067)) (lf 3506547)) (node (node (lf 1279039888305635340) (lf 12885590080) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 48933703852103) (lf 7010456379322219577356) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449944113) (lf 8560289168072744091736) (lf 7449944113) (lf 7449944113)) (lf 5772050443)) (node (node (lf 15235063971) (lf 1117015860944044116) (lf 15235063971) (lf 15235063971)) (node (lf 16040714443) (lf 8781695095570539806740) (lf 16040714443) (lf 16040714443)) (lf 3187075) (lf 119852807913496))) (node (node (node (lf 112710479126669) (lf 11543412788) (lf 112710479126669) (lf 112710479126669)) (node (lf 483379) (lf 1130494776270176282) (lf 483379) (lf 483379)) (node (lf 9224371956933029675162) (lf 891813892295540772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3342661)) (node (node (lf 46732801187861) (lf 123151745466420) (lf 46732801187861) (lf 46732801187861)) (node (lf 9445602264933595480224) (lf 138004682702958) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029942616135) (lf 936857586492899398) (lf 61029942616135) (lf 61029942616135)) (lf 3473791)) (node (node (lf 4228128799) (lf 981894675970031688) (lf 4228128799) (lf 4228128799)) (node (lf 119311039013061) (lf 7010438369321756573716) (lf 119311039013061) (lf 119311039013061)) (lf 2023603) (lf 864776894657298456)) (node (node (lf 843815) (lf 136354743648342) (lf 843815) (lf 843815)) (node (lf 1008921229322191048) (lf 7305703369191469744150) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3293453) (lf 125359358738456))))) (node (node (node (node (node (lf 548869) (lf 16643981336) (lf 548869) (lf 548869)) (node (lf 126455515504802) (lf 123159932829786) (lf 126455515504802) (lf 126455515504802)) (node (lf 1008921229187940496) (lf 909828289865531414) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3260687)) (node (node (lf 6346382602072256233604) (lf 900822191598796858) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 169328347742228) (lf 1130512368456482842) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832853149) (lf 7305766427282834440228) (lf 14832853149) (lf 14832853149)) (lf 3342663)) (node (node (lf 10470203538) (lf 125358956036148) (lf 10470203538) (lf 10470203538)) (node (lf 5033730115) (lf 1130531062570352702) (lf 5033730115) (lf 5033730115)) (node (lf 135805726957799) (lf 936859785516154954) (lf 135805726957799) (lf 135805726957799)) (lf 11542921227)) (node (node (lf 4228112407) (lf 1117002666804412488) (lf 4228112407) (lf 4228112407)) (node (lf 14564335817) (lf 7010456383720266088468) (lf 14564335817) (lf 14564335817)) (lf 1859763) (lf 1008892084880637976))) (node (node (node (lf 873787397950750852) (lf 10469408796) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 97318390292645) (lf 1130485979237498892) (lf 97318390292645) (lf 97318390292645)) (node (lf 12617996333166656897094) (lf 8781623039076013375510) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3522841)) (node (node (lf 1433739) (lf 126457528811622) (lf 1433739) (lf 1433739)) (node (lf 105015911211163) (lf 134702523777060) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160269275294) (lf 1071957877524906022) (lf 123160269275294) (lf 123160269275294)) (lf 3408215)) (node (node (lf 1261056275853262868) (lf 8486367067296275890234) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 125907571876035) (lf 1103509466550960216) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047274569) (lf 7674737351848366751806) (lf 7047274569) (lf 7047274569)) (lf 1008892084880637963)) (node (node (lf 35736342732825) (lf 136353133035604) (lf 35736342732825) (lf 35736342732825)) (node (lf 121510062301387) (lf 7305658332095684329492) (lf 121510062301387) (lf 121510062301387)) (lf 136904835801273) (lf 119852807651352))) (node (node (node (lf 13221666949) (lf 981896879422521372) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 1130494775867523092) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865737) (lf 7969786161343779700768) (lf 66526426865737) (lf 66526426865737)) (lf 3195179)) (node (node (lf 11879456909) (lf 1035951071141085280) (lf 11879456909) (lf 11879456909)) (node (lf 516127) (lf 1130525563401519142) (lf 516127) (lf 516127)) (node (lf 141302345490593) (lf 891813893100847152) (lf 141302345490593) (lf 141302345490593)) (lf 3408225)) (node (node (lf 8043492070650799079562) (lf 119859250413626) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98531217821735768159698950) (lf 7453151215494289850380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909359) (lf 8560262135479863541828) (lf 909359) (lf 909359)) (lf 136347495333899)) (node (node (lf 1008911880453079196) (lf 123151745466452) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 6375989323) (lf 8560145015501272629268) (lf 6375989323) (lf 6375989323)) (lf 1810621) (lf 109956800512024))) (node (node (node (lf 614411) (lf 1026940572277620764) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 1130500273559961622) (lf 1450033) (lf 1450033)) (node (lf 50033349713947) (lf 8560226086891635212320) (lf 50033349713947) (lf 50033349713947)) (lf 3350935)) (node (node (lf 10403111059) (lf 119860458373172) (lf 10403111059) (lf 10403111059)) (node (lf 106115691389089) (lf 1103500667773452336) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007363) (lf 936853188446388286) (lf 15504007363) (lf 15504007363)) (lf 3449251)) (node (node (lf 121506572230797) (lf 119859653066816) (lf 121506572230797) (lf 121506572230797)) (node (lf 57730333745221) (lf 7969714092754625363980) (lf 57730333745221) (lf 57730333745221)) (lf 1657385142991847472) (lf 123151745466379)) (node (node (lf 15235113123) (lf 16643981396) (lf 15235113123) (lf 15235113123)) (node (lf 1712209) (lf 828752501456273430) (lf 1712209) (lf 1712209)) (lf 3260675) (lf 136347495596056)))) (node (node (node (node (lf 548883) (lf 112161730035740) (lf 548883) (lf 548883)) (node (lf 7046832165) (lf 1117018066544164954) (lf 7046832165) (lf 7046832165)) (node (lf 6107586627) (lf 1044936278686892054) (lf 6107586627) (lf 6107586627)) (lf 3178773)) (node (node (lf 139271) (lf 12483657786) (lf 139271) (lf 139271)) (node (lf 170427658059798) (lf 1130493677161185312) (lf 170427658059798) (lf 170427658059798)) (node (lf 1826911) (lf 8191327236412815376420) (lf 1826911) (lf 1826911)) (lf 3244363)) (node (node (lf 5838675991) (lf 15033172020) (lf 5838675991) (lf 5838675991)) (node (lf 13624729795) (lf 1130514570432561222) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 999913478834339920) (lf 128108608413863) (lf 128108608413863)) (lf 5771558923)) (node (node (lf 10805829783) (lf 119860189937736) (lf 10805829783) (lf 10805829783)) (node (lf 1663051) (lf 7010483405318030360596) (lf 1663051) (lf 1663051)) (lf 2007269) (lf 1116978477548142616))) (node (node (node (lf 4630618117) (lf 8043618171436002656284) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 1130494775330652172) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106603593) (lf 7010483408616565243930) (lf 48934106603593) (lf 48934106603593)) (lf 3277083)) (node (node (lf 1695919) (lf 15302230100) (lf 1695919) (lf 1695919)) (node (lf 9224227824150619963546) (lf 1130525563267301412) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690018337) (lf 7969876236634862157862) (lf 53332690018337) (lf 53332690018337)) (lf 3211609)) (node (node (lf 50031738740763) (lf 981896881435787322) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907571875973) (lf 1130534363923857512) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121032777) (lf 8781541996272953114686) (lf 8121032777) (lf 8121032777)) (lf 11543150603)) (node (node (lf 87045020344130017658339344) (lf 126457528238166) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 114912724033677) (lf 7969786154746709934100) (lf 114912724033677) (lf 114912724033677)) (lf 9187586568371679461560) (lf 136347495333912))) (node (node (node (lf 581639) (lf 85767679016988) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 138001058529300) (lf 7449600047) (lf 7449600047)) (node (lf 53332287234073) (lf 882806692772347936) (lf 53332287234073) (lf 53332287234073)) (lf 3391797)) (node (node (lf 1712273) (lf 136354744074360) (lf 1712273) (lf 1712273)) (node (lf 105565935583406) (lf 1130507971483648042) (lf 105565935583406) (lf 105565935583406)) (node (lf 9445746397716005191888) (lf 999900284157935664) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3539297)) (node (node (lf 1286173) (lf 126456320278586) (lf 1286173) (lf 1286173)) (node (lf 126457260597442) (lf 8559955859918876213260) (lf 126457260597442) (lf 126457260597442)) (node (lf 16040706222) (lf 8560262136579375169606) (lf 16040706222) (lf 16040706222)) (lf 12483387450)) (node (node (lf 1335331) (lf 136347495612500) (lf 1335331) (lf 1335331)) (node (lf 7449862223) (lf 8560181044298291658772) (lf 7449862223) (lf 7449862223)) (lf 25636487230) (lf 13690896408))) (node (node (node (lf 1663115) (lf 1026943870812553244) (lf 1663115) (lf 1663115)) (node (lf 106114751766673) (lf 1130514567211335702) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558295504352788506) (lf 8560289137286418513952) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506497)) (node (node (lf 7748434236364146507923) (lf 5772050484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557105825) (lf 138001461477438) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474179749) (lf 1071961177267748926) (lf 128108474179749) (lf 128108474179749)) (lf 3187075)) (node (node (lf 8117414157133615939732) (lf 15302393920) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 128106595147973) (lf 855785093665898508) (lf 128106595147973) (lf 128106595147973)) (lf 2023669) (lf 1117012562409111563)) (node (node (lf 125905692565667) (lf 14630469718) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912858317001) (lf 7010510428015306260502) (lf 114912858317001) (lf 114912858317001)) (lf 3482023) (lf 126450683002904)))) (node (node (node (node (lf 1204357) (lf 1008900885000749084) (lf 1204357) (lf 1204357)) (node (lf 10994520702000933650442) (lf 15302656096) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119860928987282) (lf 8191210135125922136086) (lf 119860928987282) (lf 119860928987282)) (lf 3326229)) (node (node (lf 647199) (lf 981890283426496576) (lf 647199) (lf 647199)) (node (lf 2031801) (lf 134702523744288) (lf 2031801) (lf 2031801)) (node (lf 6510338127) (lf 855785095410728998) (lf 6510338127) (lf 6510338127)) (lf 3244369)) (node (node (lf 1237138) (lf 15435874356) (lf 1237138) (lf 1237138)) (node (lf 15235375299) (lf 1130531063107223622) (lf 15235375299) (lf 15235375299)) (node (lf 8781695141208057757862) (lf 1044953873154637912) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 94568469200907)) (node (node (lf 12819095707) (lf 1035953272043389000) (lf 12819095707) (lf 12819095707)) (node (lf 120410416455883) (lf 8560009907512451268628) (lf 120410416455883) (lf 120410416455883)) (lf 206716307046488) (lf 11543412760))) (node (node (node (lf 1155205) (lf 8043645193033766928412) (lf 1155205) (lf 1155205)) (node (lf 846771849111306380) (lf 1130507969470382092) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 66526963769431) (lf 936849887898239002) (lf 66526963769431) (lf 66526963769431)) (lf 3440925)) (node (node (lf 3288473613) (lf 123156845822038) (lf 3288473613) (lf 3288473613)) (node (lf 12685107357) (lf 134702523793446) (lf 12685107357) (lf 12685107357)) (node (lf 1585320401457315872) (lf 8191327237512327004198) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391835)) (node (node (lf 102815008792731) (lf 125356808503354) (lf 102815008792731) (lf 102815008792731)) (node (lf 1026930679425286276) (lf 6051198665889813790732) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 8191327250706466537534) (lf 136904835899593) (lf 136904835899593)) (lf 11543429131)) (node (node (lf 106113677910173) (lf 1117012568046501978) (lf 106113677910173) (lf 106113677910173)) (node (lf 990904631520952460) (lf 936849887495585812) (lf 990904631520952460) (lf 990904631520952460)) (lf 2105595) (lf 12482723864))) (node (node (node (lf 13422952580) (lf 1035913683047972892) (lf 13422952580) (lf 13422952580)) (node (lf 16040468655) (lf 1130531059751780372) (lf 16040468655) (lf 16040468655)) (node (lf 103972048137830297449857048) (lf 972878685319921696) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3359031)) (node (node (lf 1204243) (lf 12482723892) (lf 1204243) (lf 1204243)) (node (lf 105015844126878) (lf 1130522265135022122) (lf 105015844126878) (lf 105015844126878)) (node (lf 9445746397715736690848) (lf 8560181059691454447664) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3457393)) (node (node (lf 18143888187405) (lf 1008918479602712640) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120453701) (lf 828744804203675660) (lf 44535120453701) (lf 44535120453701)) (node (lf 909393) (lf 8560262142076933308496) (lf 909393) (lf 909393)) (lf 13690912779)) (node (node (lf 11208532131) (lf 1117012562409111636) (lf 11208532131) (lf 11208532131)) (node (lf 16040730831) (lf 8560262109091584475156) (lf 16040730831) (lf 16040730831)) (lf 17248821441) (lf 126457528238104))) (node (node (node (lf 1206973497100812292) (lf 15302098972) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 105564995944592) (lf 1130531059885998102) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610245001371) (lf 828759099465662500) (lf 122610245001371) (lf 122610245001371)) (lf 3195205)) (node (node (lf 29139004497941) (lf 688180) (lf 29139004497941) (lf 29139004497941)) (node (lf 7121298999747529801888) (lf 138002669437008) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1099004218327990436) (lf 999906881764573252) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3383707)) (node (node (lf 1302559) (lf 13691846728) (lf 1302559) (lf 1302559)) (node (lf 128107668906183) (lf 8781695091172493295628) (lf 128107668906183) (lf 128107668906183)) (lf 2056439) (lf 15435874315)) (node (node (lf 125355399856260) (lf 1117015860944044118) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724066449) (lf 7969741119849947774998) (lf 114912724066449) (lf 114912724066449)) (lf 3195149) (lf 125358956036120)))) (node (node (node (node (lf 1335435) (lf 900805692213329948) (lf 1335435) (lf 1335435)) (node (lf 783720904639398026) (lf 1117019166726881382) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 52232775721031) (lf 7969903249436533407766) (lf 52232775721031) (lf 52232775721031)) (lf 3277079)) (node (node (lf 1302673) (lf 109962706190408) (lf 1302673) (lf 1302673)) (node (lf 1414164371814629402) (lf 1130517866417356832) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269373646) (lf 936849888703545382) (lf 123160269373646) (lf 123160269373646)) (lf 3424597)) (node (node (lf 48929945346069) (lf 864793388808405050) (lf 48929945346069) (lf 48929945346069)) (node (lf 1459205866317692932) (lf 1130534361910591562) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1908841) (lf 1071984267011932264) (lf 1908841) (lf 1908841)) (lf 112160655245323)) (node (node (lf 14966841503) (lf 119860458373204) (lf 14966841503) (lf 14966841503)) (node (lf 981897982156300426) (lf 7969732111551181389844) (lf 981897982156300426) (lf 981897982156300426)) (lf 136905775456441) (lf 126455380754456))) (node (node (node (lf 10000375941) (lf 918844285615931420) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 1130485979774369812) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882073) (lf 828759099197227040) (lf 66526426882073) (lf 66526426882073)) (lf 3211553)) (node (node (lf 5436219409) (lf 1035947772606201946) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 1130512369261789222) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 828759099868315690) (lf 123710025179345) (lf 123710025179345)) (lf 3244383)) (node (node (lf 102815008776339) (lf 12482953274) (lf 102815008776339) (lf 102815008776339)) (node (lf 56630687899719) (lf 828743704692031500) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080093896) (lf 7969885260326791331908) (lf 136355080093896) (lf 136355080093896)) (lf 105557411659787)) (node (node (lf 123708011454621) (lf 1867980) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436465223) (lf 7231979442191768993812) (lf 5436465223) (lf 5436465223)) (lf 2105565) (lf 125357210992664))) (node (node (node (lf 1138699) (lf 1008892084881113116) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 1130491477466808342) (lf 12819226791) (lf 12819226791)) (node (lf 16644833497) (lf 7969849211738563002400) (lf 16644833497) (lf 16644833497)) (lf 3391803)) (node (node (lf 10134659219) (lf 112163608395828) (lf 10134659219) (lf 10134659219)) (node (lf 175926223028256) (lf 1130507971886301232) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913024035) (lf 8781623053369664536624) (lf 6913024035) (lf 6913024035)) (lf 3252619)) (node (node (lf 1279038238836817932) (lf 981890277923536960) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729796874311) (lf 7969687071156861091852) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449747505) (lf 8781695132953935151192) (lf 7449747505) (lf 7449747505)) (lf 119852807913483)) (node (node (lf 11476983971) (lf 126459138850900) (lf 11476983971) (lf 11476983971)) (node (lf 14966972615) (lf 6125012669280108625942) (lf 14966972615) (lf 14966972615)) (lf 3195139) (lf 123151745450008))) (node (node (node (lf 112711552868493) (lf 11543429172) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550824099) (lf 1130496975293464602) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029609626) (lf 936849888569327652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162439)) (node (node (lf 46732801122309) (lf 126450683002932) (lf 46732801122309) (lf 46732801122309)) (node (lf 9445602264933327044768) (lf 1130512370872401982) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029942616103) (lf 972886383511928902) (lf 61029942616103) (lf 61029942616103)) (lf 3506559)) (node (node (lf 6375612447) (lf 1008916274136907848) (lf 6375612447) (lf 6375612447)) (node (lf 14027399365) (lf 7969669061156398088212) (lf 14027399365) (lf 14027399365)) (lf 2056419) (lf 900805692213133336)) (node (node (lf 11678310562) (lf 15435874390) (lf 11678310562) (lf 11678310562)) (node (lf 8265082710607389065360) (lf 7674638250666331865110) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3326221) (lf 1035951066443415576))))))
set_option maxRecDepth 524288 in
private def p24377 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b040a8872b10d6026c2328601158e1774252863d095606ca2f2cdf500be18742f085b314c617940bd818915222b1c6c08ac480bf16d402f806300ca29f455981971c4918760598e508bcb37d4531804b0bc2394c12185b50136180430285dd0bca18f430e8683157a37dc5484ac58abe2b0a55ec04b1ca6392408e8121148e2b1401c805906f20e0c029838b157e2af404f80a315920c1472784fd068d3926724804b0b6a16cc08882cf05b206d4255849f092a2b1a72ac0191bfd394e2d983c9079a2b046d78abe9ca302dc6f88a2e9c93035c06e8e489c9f16cc21284a9158d393605f809a83c70a0c0f1829e9c9713fc2818b169c9337bc53e4e4782f6060453d45f78de217da722c041010d390e37886469c830f7c7134e3f82f2054c04d80751c7b180437785f49c7701a401b80869c7316d44a74e3780aa38d62dd85b9006e00e40b94dfb87a237ea587c3c9079a2c3a2f4c687013617a43054e338c0a026a718c55f15a938be182809b06861814716c6df0d0538ae026804f157d37ee03485b31bf538a61848425068d389e2d984a89c4b17cc12d80210449388e2d983c9079a2b8c6d78ae083f301ac0fc4e218076362a522c053007200ec5224e1f8072014a70ec06f1c370f440584e199bfa07fa70bc6df0c39385630e86df0c09383e031806514fd186637786189beb37d4703c25f03fd37d66fa8e01813e37f600c80528c5f1b543174df584be38026f5c5b505ca0b3a2f0c5e11bce37c252dc1631c0d22d66f380528bc317840528dfc8bc328f445a8e111c162a8c05a825500c216ec70a8adb046e383c6fe819f0336065c5958a79151a054c2f0811d14b517860258deb1bea178404d824503fe2b2a6fec8b51c2209542da8dfc94b7296c0228db29c1f22d470882550b6a383c6fecdfd05a5383e51e88b51c22382c55180211bde2a340a98e1515b616ec11b81d7159609140268025016a37d403085b3015a067c0cd83a3165629e458f8deb01ba1194707462b8de218aa70aca3d116a38447058aa3016a37d412a80610b6a16cc113822515620084012802d1bde2a340a980730bea17743148e1505a602b40cf819b07462cac53c8b1f01ba11940994e15916a37f4708c5bb0b6a08d411c806d04b63842709c2391c230764112467f8dde19fa707c1330136383631586f10c05382e0c885b504aa0bac1694e098c7a06c22f0c0dd00961782703c5b50b66381603581489c0716ec2db85b5059e0b5c12a83008bc3180430186050bba17842f2863d0c5618740d8813309220442700c5b505ad37fe06180529bdf065c2f94ded81be044a6f4c63f0c231bc430848b5916a16d46f482d6916b37b445a4de99bd2097c12a8acb15da08240fa8ab0916b16cc0cf819b032e2cac53c8def163e36bc58c8425116937f61728afc9bf70ea41cf4d9d80de36726f6c5bb0b7216dc2d9809f014a02b40cf819703222cac5468aa30932124c2328ded163e0e7c40988b702e20ea426a4df1806e014a0fcc5b50b6637c20fac1f5003207e26fcc5b51bef0b9c1674df582ee16d42d9817902f62a3453c8df380d637c6073814c9bdf2a342d98465118137b60a7815102a6296c51e803f010d37ae2d983cb078e2c646d78b1e9bd3379c6f080529bcf16d46f2c09f01420b5a6f1c25f0daf075c0ff45ef8bde1b5a6f0c57f0ae200ec01e84f69bbf35a42cb4dd386160d3a375c01b004a07ca32cc03d1af917ce2da85b305a301ac0a642cf85a202ac16745eb853e197432f85f30bd61934370865905061664105828a83c7374c32e41e183c2078c2c545f18be21baa6eec1a9096d376e03e83b89bb31b8c327c6f30c9d109e19f84269baf02bc253465783ba009a328c6f70cad17b632882df0bda19aa6eac6f51ba71bdc3264dd1821e0a326e7c6370d3f1b9c34f46b58d6a1bdc31946258be218926e6c6f70d69372e0df84d89b9317b432d828c8d4b1a6c37b86a49b8f16d415682af04fe087a6e2c6371b871b9c3284dc1887236fe08784289ae715fc2b98d729b7b0aec2e446c984b2087a208c40b08220c7400986750dde176a203c597096a1b9437386c887fb0ff405184069b7710bc6dcc4090835076e0ed81d91b5936de1568dad00da076412d821e9b6b0f7c6cb4db3819a014a6d8c38b00b136be03783d9061e0e8a2d8c5d30b610ac62da82b5056136b62da82b09b570ae42e44da9814602b40e24da7819601526d2c6850c3f1b5430f4da3833a046a6d0c0a9004d07760ed81dd0b15367e1ec834a9b3b0f6c1d14d9b8b5216441a94d998196063c0e14bcd87c602c25c0cbd51702108c5e64d97832612826cac5d50b61364e2c885ae9b23032c0c781c49b1f032c0294d8d81960e0c02a41cd89120ee20e3c1cd013e071a6c5c38900ad36262c685b09b0f13146c2c3d50809360e06680569af70e1402b44cd81a20bc413a44c984ae1542261c4cd0992172225ec4c3097a1722251c06f061a35ea24fc4a3015a127a6bbc3d31aed36060c984c507aa12926bfc3d306ea0d326bec0cf06fe01526bdc3a507a20e6a6bcc3d306ea0d2a6bbc375080935d624682bd0b9135ce15d8d71891a17226b7c25d044135b624485c887e70fcc1fd80b09ad716642e78d698dc2359e37b86f49acb10fc2cd4d6384c207fa103c1df04b2081a234c491081a11a24ddc3eb1375) (q (ReplayFast.packedGroup 6 0x1a347604ead867a15fc2bb85b51d5a2b0a73ec2611cf93b0e05180af04e53b06031801107253afe130854e9d7b0f8c7374ea99d522b5275dc0af09513ae61ea84a89d6f09041258ab49d6b16cc759c3e309513ac627e894e9d5f2b1c595857f0aee16d45898ead8a3a3aae281894e9ce309447384b0b8bc22c2a754c55f15993a9e05182749d4b16d4036825d044a00942d983dd07453a8e12e854e8c17182c04d4ea194e611945374e9f8dbe178a74ec5b315fe2c146d7846516012a3e547846515b1085e04f80ab04e50046123829d0022085a587cb0f16320f1458f4e9b8c02026a442c2db053a221274cce7f04822b3a74bce97049a093c55d4e979596092c5854e958b962b3a749ca790b6615fc2bb85b5042e253c323851d0de236bc3018a6f0792026a748c193033e2a6236dc6f30db615b2747c37308093a362d985b5058a2482745c499123d3a261788ab89d0f0c2c19a4e85815a3a0e055854e9caf02ac05285b5039e075472b4e818b7216dc032806100ce2a4c5188ad3151e37ec21284d515aa12c43b34e7f848e08f456f4e7d8a22154a73dc0ab04e939e61e3809a94cf2b7c1448a668d870b0c49446498d86192206fc0df1b45397e0ec8e5e8cf31b7c33c4e7783b208d273ac18f02291a1e33386869ce70b9413a4e7180d216d411482209cdf095c2a74e3d9c7a026a735c1d903e539a63788e678c06026a706c29d013638340984e61959a0a7456f47f980da1fe272fc5b500da089c1114e45881a12442354a7b815629ea705c0650425380e2f980e102e937be2dd85b5047208dc6f3c25104491fe62da87f895071be432fc6f30cbd2a0670b864094f7027c13a4a5b81a209d2522c6990cce17fa520c3d3147f0c2c1a54a29808a04222fec6490d8617f24a5c25304e924fe03480c7045e391249cc6e50cd51fe60ef8259044919762f887ad11ee03e441345f18be203dc07d88588be31f9407e878c8bbb08bc139411384a607fa02fc05f058a044a0a6c09f1c3d052606f81168227017c1618e51057e16cc2da8947029a177452e814901be044c0c7819d1516172c2498a8d0be2252a0a4c5dd00be0b0c72885b314820524545849f0b6a24e42dd85b90b6a1fe40b7865c8ff316d40df865d8cba1eda0a4c5b30b6a05244a3465d81f220c22f8c5bb0b7216dc17e84d50bd7095c6fb45dd83f2053402f85dd01c217cc05580ad033229cc2e5854f14f117762da893903f2053451f88d70b6a03ec3db43cf8be21a820f1c2530dad05362da87b7021e24fa02fc5b500be053472f8a8515de0f3c52887b7052204740f182f115310f3e2d985b5128e03842f9819902922c120f1ce6b15bd05362da805f11ae0b3c0a68e670b6a16ec2dc8a8314820b9c0b7883101fa24e20a6ca29150637ac1e78a808293126449f405f8cba09f42f581eb00be078c46e405f8bd6017c5778149150606447058def14b6008400b8e1103e5052670181971505017e2da814905ca053416b82631cce2a042ee805e829b05246f382e70bd607ac0cb819b033e29ec52e8a8b0ff2047452241498bd6397c5428e6b15be0bc4730806b0b6616d40a68e69029139860f5809f03322c143fc8e61148939a62dd85b90042005c0708e6903e539ae03585bb0b6616dc2da826705fa06340a68149002e06ec0294e69845e05d2731c6f90d6f1bcc35b45eb84fa17ac14f86610cca1b9c339865b0e020a2c0fe8e691cc61742734c5d10ae215fc7358e690b662844736c49913fd39ae2d98a0d093227ea734c53109e517ae2f58e690b321b8c379865f1bf139a62b8857f0a3e13cc48945eb84fa17aa730c03b1cc1399e6f78de71ccb005c029465d84fa1972731c5b31426126450047f98b661fe424c87f09cc304746c78a988cbb0a7c32e86f70cd209ac16e46e58dce1b92304c6090135397e54281f914d539767058e109cb71aac36686fe8d3b1bcc34e4e5984f60a1272bc225159d394e2da894c9ca316d416289289c9f12542e84e4b84f60a0a724cb0107922c2a723c06b0b6a088c1108021015617ca712c18d14b507e60ca81f89bf309f4162829e9bef0f5c2a746f58dee1bd42e84df587c6153a58dc3d701612af60cb82d69487030c71d4a2b84c6153a514c0e11bdd28965158a43144a05445144a4382ae054c5204a2b948629ec0aa8a2a916b014c051854e879f0f3c13185b505ae098c45a4a2d8336044a45ac0ad0a9d0f3e1e781770bba17cc00b8d8f079e17740bb85f301c2005c03585b30b6a05242dd85b91bfe05d22eec177116a005c71a872b02261772395c2e70196070a2eece4714ba05e452f43cf84ce017e2f0805f009a090c39580bb079e2af4033809b0c0217742fa88b5005200dc01d820900ee28b255ec5e11636157c55e4b1b80be17842dc85b31bea37dc58d806f07460e7c00d830d1bfe0ee258dc55f163536c601d8db09bef16d405680af05ad37d66fa85770afe14742f080cf00a6016c01b83891c22392c46843cf8b660eec1e183c9079e0f3455e8b13033e12a255ec5b31b5e2c6c067837500b52a3e2d98ad31b5e2b42395c05f0bc237e43958053019e291e2af8a9e8e5700ec30ec209151d17960cd811880bf17841218df50b6a187402f85e5033637e416782d705b2029c057811303f229f454881791ca616ec2dc85b30046037c1d18a4702de) (ReplayFast.packedGroup 6 0x2a8a3a5c5b508ca2a8451d8153106117ae56d85cb15b10fce08d819d031e251474b8073067a05dc05580a50b6a0fcc03185b50bd60a744a78b2b15422c841e48ec1017a1bc4301874b0135253e23285cb1d8d2516742811a905b027c6f845df8b7616e42da83b502e23ba414e87b305122a442ef8a2e8f6716d452f85df144d17ae2db85b909aa16cc2da8ad515262a3c56c84b1058a25022efc153105901ce08d8073160215dc55d80ad1cde2c2c57f85030afe14742dd85b90b6a3b944a78465025a2c1443c8193029a05ba039c11b00e62b0453780ad1cde24bc58f40738bd6046c0568e6f0aee15fc28e8e2b00c6027c05580a50b6a177c3d981931dda25141088e5f044a073c5308abf14c62a4476a8aa5061203740a9802d016a004c52e807294c30a245308de1041629da4a2c5770afe14742da8de1128a2afc5598ac9053a3ac23d9c5df023602b4737809f015602942da87b315fa04ba2f5c11b015a39bc2f58a6b95822c7c537892f833a172c58e45eb823602b47378e970aee15fc28e8b0f1c56018c0bb85df0bd6064c49780711ce225145388ed4928b0a24536829d14c924be74e8a73145d17ae2ef811b015a39bc7158063015602942da87b3034204bc72f8e71044a24bc0e780dd155e119474e8e891d19177e08d80ad1cde02ac05285b5031e06744a2812f07e72c64112412f9d2a2b6208dc12f14fa2a1408d85ea825f2cbc2da812f00da094411283f31616033405885df067a3aac771855b160d177e097821107e63b4472f8aa9005a2aec0268b2f1c922c2c58080631d2e16d40368251044a073c57f83090a06046c53580dd0302004c2ef86f10c061a0404d8e29017202d47678b0487e72cbc2da812f00da09441128e7107e6390474f811b15873aac4978eeb05122b0c2ad8ac89d57033400c8ea186f6015a74fc0d507a602c258cc0cd1bf90fce5978e97025e01b4128811b07e63a4c7388e5f00c62c3c71582111d3a3b545618aa5017200b455c8e3f16322a4274ec289144e29ce1628ec887e7046c77785b5025e01b41288225165e033405883e502360064780805707e60b145394e9381aa38f61ea80b0823716d4097806d04a2046c1124b2f825e39bc05185b500da094457ecdfd04492abe5908b13155e28ec184802d017201dc534c01314bb3a7c2fc492f8b720ed42d985b51d420d1e162892e8237008408d418b9c7a01da097c57f0aee16d41a3818b00be060c76d8abb1616390428e8aff1dca140c097894e831729745428ebd0315297675e8eda868f383c2d98119068e017c52e8a6915fa03345778b19165e12a4734c33d0b663a7477e837500ae00e401b8e35144a21aa597c3df165d2c6606682f11632070a57eceef053a16cc2da8afd128e16cc2548f0095fb0f7c5978a799e023b7c74685cb05e22bf2534c34700be15dc2bf85b50a3a29a455d8aff161603342818efb1dc929a608c8eef14ba0d1c02f81191dce383c3d98e2707aa29a2415c2c3105529a614e8a690aee15fc28e85b514da0b0c55c82f1125129b62da828914da3aac53c4a69853a2c3c7158a6914e32b0c7348a9094d338ac0ea828914da297c5388a790a0602f474947b3853a25143d984651d5d297608c8efe8eb300dc02b434782320d1c5428a7d0bd70a2452e434782323bfc1a3833d07c239042f582570b7216cc06680b100d20ed45348e9d0eb129a62da829d0e9d0d1e7078e2b1cde3af41dd8a6916022aec57f8b0514d60c24212846503fa3b4c1a34a699d7a17ac14e8f031dba1ece2d985b51d1a24ec17887b3021e29a2781c5b90b6e13545398edd9d423c041448ac094e73b745394f0188ca3a841448ac69dff3ba45674efd960a2a642dc85b30b6e135477f8b02947b054c51e4ec7965616e42db8ec69df7253c0968879163338d40294945853a25142e58eae928b15dc2bf851d019a16e42db8b19165611944a28de11d8f135477e8b24965f2cbc19e83d31df616dc2dc84d507763b9c7638b05158e2a84590804d1cd302f47348ec09d8f16cc2328ec71dfa2a6477fc4b1140d3bf62d985b5053a172c4a084b115452cbe051857f0aee14741f283e71bc22cbc77dcb011df32c7477bc5cb163d2cbe5978b05053a3aba597c5770afe14742328ec71dca25162d985b5053a172c4a28acb0a022cba6f0c3890a76378402b4ef5822a005c6c74ef3960602f454c4e959d2a2b6a02ec03d00b937fe01b8dfe9dcf3b9c123824515753b9e7738ace9de3095c13a46158daa185274cc2db035d39fe73f8e9915993bbe5378ac094e72b1c1448a729ddb29e4775c28915953ba6559828914c93b9e1258ab2951700840894a6f851229ba0c5c187031629cc0fc8a8a9dcb2aec58585b30afe15dc28e8aff0a062842746c2c31d193b8616d8e8c9c47388c5764ea99d522b6a763cec71dc23b8c2e58ede9dc72c0c1e98afe9dc33b8459283d316313b861eb83e116213b7e2d985b515b20a744a34edd8b6616d44a0849512753b6e0c1818516093b6606a8ed68d1b1bc43464ed780da0944058439f80de0e7a76acab31ce228ba769c6810de21a341c84ed1946e39c45674e15813638540884ecf8b662c0c6c08a989d9b031c7624ecb8b660e8e03783a29c73151471c4ec98b7201c41da85b512653b1e1ea83df16213b1612980b09d5b3ab45924ec18c8e))) (q (ReplayFast.packedGroup 6 0x1bc43238213019e0e2430e8057159e0054111461d847e075410a460796162b7c2a9c55d160d088e06785bb0b6a0e247108057003200dc11c822284272c2c56f855f1605068610981a084cb09742a942218076015a109c3e31d06389a0d0c5b70b760bf4582846515be09ac2d98966825f2c142328efc823701cc109811b025e068411085b31b02099456285b31b021ecc444426584ca064c2bf85770b6a3984065874f016238e41a3c3df0a3908861108aec825f084c77c811b034204bc1a38ad90bd70a74161880a868f24bc097c11b00e604bc5608ae30f662212097c073023604bc3a5806d0b7616d42ef80a10f6608e46fe822284431ecc2f541a180da16d406587b300a6006401b8def044504be09780730b76046c04f818f036e181c3d982311c7504be08d821300e616cc2da812f053a0d1c52e89468237084c0d08a6b034202ac05285b70b7601cc17e85b50236067436182210bbe08ac41e8a910c3a2a5241ec83d111517ae2f58aca9117299c55a46c38b6e16ec17e86c3107a2a441448a5e907b0b6c728411b8b6e16ec03982fd02362512405c5b5125106862db85bb00e60bf410985b303422b045718b1f153a0b6c4058ef7163a222c54e85bb0b7228e40b8882c90172b8c54e82db0b6e16ec17e85b515a6126e14e8928834301cc109849b0342046c40585b3107a12a456583d5158920f62d9883d111712a403685b5015e0f54110822b1113157c1048aac907b16cc41e84a880ab12ac06180370366053c04483f500a920f603685b5015e088411585eb84122ac208dc5b70b7601cc17e8213107a17ac08d892f158d17ae2db85bb05fa24bc550411b818600dc2db85bb05fa22242db85bb05fa24bc16d888b0bd6046a445c57f0aee1474589850312e1222659584651dc120f62db85bb05fa16e40b8883d1546172c550483d85b624bc51d882d82a620f208dc5b70b760bf42dc84d50236291c551411b85b6046c497855f1641046e2d98b2502362caa0d0c5b70b760bf475b818300c616cc55a8e2315da24bc574880b006e030c254804d07aa0f7c5728ae103420c2428186050dbe1a0c02b83550685202e2d98ebb0bbf01b42dd85b51c26088224dc5b70b7601cc17e82131d6e060c03182650d86289c24d8069018602c41dd83d507be38ac2ef829d111220b430186f11d81177e7188ada893701cc2db85bb05fa1b0c2dc85b5046a05c4405849b144e16cc75c8073042616dc2dd82fd0d8616e40b8880b144e16cc25481d5009a0a7475b818300c60f7c2ef86f10c060684444cead1621177e14e80630bbd202e2dd8235152628c416d815310151b0e2da8e610d85084e2dd8073042601b412e85b5044208940ec8e55047122161048aaa8d8316e42d985b70b6a2a5457480c308ca02c41eb84d515ca12c44b182c11281084e74282128c0f1b0477445eb86ea015a24dc8851521084e0398eb70306018c2f58ac115a601340ea829d0c0e1d2c5698ae30b7616e42d985b5046a28e405b888b0426191c37886030136126c58e8d811111181e569829d15c616ec2d985b705fa2a7416d8eb30b6616d44908e8b163917ae03985eb147a181c3a586c094bb16cc6c081191e011b0614e80730b7616d411a888e8c0f16cc6c08eb703062b345598ad9009a0f1c232874b0b66360456c80d300c628c405b809b0c0e1b543608a5d038a12ac265849d15ae108420f8a6515a204540118d7894bb38d46c74a3d8bd60f5c2d984a9144d28ce5668a311526054c16d883c945f181c04d4a278b6e16ec03982fd1bfe20ba4a2cae9125f1194746482f8b7616e42da823502e224bc14e882f128a11944428aa0928b16cc2da888a905f16cc2da8a9514662ba40a98465105d24be2d98acd14622a4c56c815305b6119441b45eb80e617ac559829d125e1d2c2dd85b90b6a08d4444c3b5111124be2f58ab3053a01cc55a85bb0b6616dc2da82fd15220b6c49084651d662b1a2f5c0730bd63ad41a3482d877a39321a3c3470e9700dc6c743478b7616e411a83b5068e0a743a547b38076363a3a5c5b511110d1e2d985b515b211941a345eb80e63adc2dd85b30b6e0bf4759804d0306018c0a6829d03aa084430186f10bbf191c109421183422b9454f8b21017639e20d0c3bd013602fc05e8a94829b16dc2dc84d50b662b345498ad915aa0b6c08dc4650962258a039c05f023602ac05285b500e6053455d81a1159e397c1128aa91d56082c58341a1829a25147248e9702362aec72b807302ee027c10881a11d2217ac1ba8759009a018c51b80b50bbd17ae08d814d00e62aec4a282110342064c7248e971cae013403181771de6177e04d86030de2191c10a43f386160dc41a641a183422bbc17882908423027c0c7819d1cd105360a68ac114de25140a68b1f125e046a0a6c94500e6046c05580a50afe15dc2da814d044a00942f5811b029a16ec2dc874b032639c40b8821107e60ed416287b305123b2476a414d82361d2c0c983f300e6027c2ef83750eb216ec2dc85b502e23ba414e8831029a28922efc193105a177a3a5c57707e62514039811b015602942bf85b5034229e47388225004a2b0c2f5ceab0a2a35fa1f9c94500e6046c04f80ab014a16d40c7819d07e60dd471b874b003200dc11285ea8e97027c02b45eb8b6616d42f5829d0e963b7c2e5882f147a) (q (ReplayFast.packedGroup 6 0x2b3616082a09597175c2674ac984f20b0c14646618cc2370c72c4ac7837e0bea560c48715812b1634e849515871b1c25a4ac1827a11f255fc4e5004d11b6249846c957b018c0338aa508161ae434f841c95770cac1dc4ab584b60b4a559c5e70d292ac627284e3004d2abe15a85c8955b03f40af42a384f60a8a2a6c3e30a992aae031806103560572554c6e50b352a96205846e9547096c1538abc9543005c0f94a9f890a120254ec30b06da0d2a31fc63f035d2a6e0218088839b0e7c1d1830d03992a662fb8680952b163c0fb4a93891605d2548c03701112a3e12b8a8587ae153226bc0e71ce9134626b85bf09a1072632385b103912a060668a79807a35ea2fec24503aa17f253bc0b9005e01da539c38700b529c623184a094df0f542534a6d85ca0b52535c25505a9299e6ff816a94c739ec0e1431186260c442c54a6180ca091c70642ef85ea0bbc2e4422f806e24fc117808b091a05bc15d827694bf035413a4a5d87821a2a528c4c5039529260668e1e948f39945164a3d84aa296a165c2cb016128ee12a819f1d2528de0cf8940946712cc1f64a27860a0d020b6c19b02d9258e08a80230695253e0d8863f80ea17dc31f494587be0d4a4a0c263179924be1ef83509253184c2fc488b861622261ef834a910b0084084483d87060162418c0cf1b1520be1e9834a905b12cc0d8480f8c3e004a405c4af084206c454081108eb31a2c704474f883204023a4c19f09411cae01d80528def1404379c30506851bc61958d7309e115b6355856c8ddf03241d7808a8dcf0c2c19b45fd80ea17f410a46df8ce20b7a36ec26305a91b660658e1e8dab1acc25a46d386f60882368c5a70a7d062e030818a882302d471f440f881e1042366c48f1d011b2e2c68d9a8d9316d46db407780c201da10ac065042904ce0318132826b018c09a4343809e0d0a1c9c06707250d060278340868b013c1a24111809604421c8c067072101d6030807480f3018403c46c58dce1b4a354c6e70d51196e373865a8c6b1bcc31a45e38dbe178a358c6df0d61184e36f86128d171bbc74d45db8dde176a339c6ef0d1519c633986708ccb19cc33246558ce6195231dc6730c75189e33986268d671b3436546ab8d9a1aaa350c6cd0d4118e6366863881831b6406046898db21a2234cc6f70da1199e33386c48cfb199c34c46778cce19f2321c6d50d65183636a86428bcf1bc433b456d8dba15b2060c60d0181004e2f380128bc7178c00945db8bb6004a022c045020504c60bc81308d830644395469180da1b222d8c58d0b611a0e2c68d928c8f16346ca4629819e35da30ec0d31b0d0e6e037839a811701a404544f38b1e13ca1cec06f07390e8603783a0844b01b4112421f80da087a156c5b5055916a62c685a888fb16cc23e447f8b6611fa240c5b3090111ee2d9847a811301a4044408780d2021a278c58f09e113e62c784f889eb163c27a44f78b1e13da2d5c58d0b5516be2c685ae8b5b16342d642af8b6a0aba155c5b50555051e0358146828b01ac0a2414b80d6052a02ac06d00a9181e1878d9e8c0b00ec6c14601819e38822f5c03d1b1905b61318b1a8263018c06d8151026105ae0b685c702d515c60c78ef48997132c0e3403f807e040a0b4c169007e042a2a9c1930982071224dc193094d0bfe6d484a685ef0bfc2e082f68447199c3484213807636ca108c6ef0c510046008812b00bd053601081fe825f008470085f28137027c029407380d6066474940558b6a379a008c05f013601cc008805501961fe42dd85b90f66014c1188039006e38d401e8a51025e28da04dc14d0bd600440658073013616ec2db82f900b6014c00c82110ae215fc2bb85b7052e080c29a85a906f2144a108c0730022032c02980191ac506860eb8d62829b004403987f90136032c2dd85b90f66014c1188039006e38d401e8a49146204be1db8155101d026e008807300ab1fe42dd80d103c60684068825304e5004603987f90b76088c0088b0100aa026c067812f00ae00e401d80371c6a08c4512881a825f2c2c56f83890aa5026e0088b0100e6088c109805584c237dc75f83e3025d00462db85bb04460bf403987f90b6a00445718a9d15a60b6c24d401180e6088c008814d00aa0a7410880cf0ae215fc6be8057071213c414e8e5280ab033c2db85bb05fa1fe473f8acd15b62a4c16d805506ea1d6454985bb0b7205c44168a3080ab1fe45668a9305b6172c56c80bb0792060c70785b315a2013c04d86010dde18f4302806900aa127a302c5bb0b7205c4519414d80e6088c2db85bb05fa1fe40088ea9053a08440a680530b66180e04f80a3095105360a6894f053a2ba455082db1015004603982611bee0042108c5b5007200dc71a8a2510610046039860704c2088c2db85bb05fa060c3fc8e7f1c1e3afc05480a3015a0f8c417814d0c3a1b0401b82110c06181437886df0c8e1a0c008854b0ff2181c30e84fb0a161d241aa80568e931d241a18b110aca2c5a3a4c3c5077a2c42361c03d00a5088e11180728c3b16dc2dc84d50b6a013c5688b1316222a6c14e84b10e91181e1f08e7c844716ec0f180cd04a61fe413981a19be208da08dc06d1add01ce02f80730236068455d8adf0f66082455441a1823601cc5808063153205e40d08e490c0e2b7c54c80bb1576013411f809b0c06) (ReplayFast.packedGroup 6 0xb8a786c01b03ed3c2e2b785c89e1309bc11c410b8b1a042a783c0ab03952b9624a842d058206ac5724f0587ea1164267432d865a0ee2781c6a30caa3722780c33103e213da77fcbb1177a172c5dc46e58dca166277ec5450b9d3bee0c680b08f0f03ec07e87869df3094413a4ef7892a240277ac1a90f7d26362208443085a2632776c441085a1f22767c4370fb53abe0ec81f694c32e545e984b117a9253e20e856b0509202e05a894e845f05fc405418383062982063c0c7045d17a61e585e89d5302d47544e61860e398260ec3d51839250603489409d5b036c7564ea5805a01da70cc2531c3139060c28e40979b0f345e64ea1817201d26c3c4091b0d11c620684709d27121c7764a8d877a3b3a252c19909492a260cc8eb8950f00ac7574a7f891a3a4a266c25709991446130851094fb0b0c2e84a47819a291a3fcc0cd1d411dde03185b300ce2a246d78a8700ca29fc3fc8a7d1d4a2a342bf85770eed052e2d985b50296008c70280ad0746065c0084ee99dd2022c779c01900363bbe10f80af07393bb609e847e9dd704f423e85891b590a8e031806505453ba605080a3043e00941ce4ee787c6097405847778a0614743bb4ee59b8a0a123b0c15f01fa1d82771c57d05553b8607d8d8a9dbf094c1024c318042005c0fb4b6783ae080a3a4c3e30e912d7e5af8b6718613b762918529143d3b6e06682749dab36b411386c8933714b4295899a932f266c29089969283030c4a04e3b806e0e2471d4ed3870e39a2548c0c315213b4627480269bbf377c2e64ecf860e0e4272fc2d705aa0acc6d646c58a12397a348c1df0d21152e01a8365063d12961ed8477094915262a480af0a9515a62a285cf0df6196c362828b0ad21412764c25304012ace1b1802f01720efc1828ab31cde1a0471685e70d2e0c7422283ec95670d8c01780b9086610e418e8ab307d93b1e2198439087e27722f4c063009e107c0c285e91cdd043618283bf005e29dc0c585f9021a38b41a04ec1819a39ea75fc05b00b2028c75ec01b06953aee24681748837102c20d4d699ad2166a754c02b1d513ae623b81468c9307cc27b46099c161924304463f82ae02d431f4eb78b1e36aa5afc15702a22d7a75ac1891d6710940884eb1874a0cd2757c157016a01d2756c02b02aa0402755c6130c593aa60ab894e925300ac05a89289d3b13842784b1d963a159a74dc49d0cce18821e7c3cf0b2d3a5e16185ce9bb316646ec82848deb1bd42cc4685970e372230fc6851c5a187c719800b02213a5627084f28a37150429f84e109ed104603184108a2f146c2bc8516985705ec615492982ae24a2749c08507710b4e15b82d29aab0c241c84d538dc6193c141492980ea24a408044278812109a65dca9900e932e60e582bb038932ce6a98cb9196613f465d4d539d26354c27f8d549d2714042818d609d2334042818d1c8a9f153c28d4e8d8daa1742745c5450b993a262e686d58daa1bfa742c2c30ba23a0e16e8e818ce21c0257ec2bd15f939fe24385c89cfb138428c46a5881239f43528dc09cfb03ec5744a958b8a2a5273dc38b00b539e615a82ac9ce3121c0ba4e6f860a0d641a04e69806e38ea41ec03d107939861de8391063a19e43474e5f87c20d3272bc0ad0146072a72ac0a301421542729c3ab1ca30c341cd4e4d83c207fa724c2b71ae1390623281349c7f0c5c2c54e3b8186015a5cec1c107f213523d4c7a91047208c3c480fb10a9208e07b80fd0fc11ea63d4882301f223ca35acb9d173e108c5bc415d8d6a057271cc5b5056617226d5c5d71b5538de01c80589c63122c26a4e2b83222c42707c4e11c1d38a615e80850469389e193832f004d388e16182de9c43164470ac5d50b55384e07c8d8a9c1f14cc2784e0d80de01ac243847e9c130fd426c4df7821205ca6f8c48d07692e165c68b8502a62cfa6f7c2850caa1bb42cd4de780d201b411a4de184f203dc1424dc984f20a126cfc2bb00d201ac6cf4dc3858a35aa6dbc52b0b31367e24581bf02e1366e04e801500a5365607d82851afa364e2228d8d881610726c5c409086610726c3c10f086603e421486a5083936061428d7d8caa1a8a6b7c069003a0054035810902d52e3e00a801f03e52a5654a823696cb005400f81f696bb2d746b78b8f02aa2d92617cdc90df52d765ae8c2e970f19545c34d7b880a0ed26bbc49308d535ce053809d04e52e1e376859896bb2e1c0ab8b5c9adf05440a98b4096cf05545b341e583ca079c2c5460980ca08f43044c1d894e306e04f8402979b140c1a24b2f81a22cae0c980b0964b0f841a84b1f96e600ac5dd4aa985be2aa433546f58dea1b8258ec5ef0dd12c66731846a962f0a442d64b139836307427f8bf28a231444100474f80661d3a588c06d04b602c2587c0d901ba2cca585c0ed05a12c1e0258e14960b028c050854e960708f40e9821496030f3427e8342956b0654073811484ef065c1538ab484e309dc050827095ff370c3354afd891a02140ba49158a562452576caed06012bbe1f184c895db28ec26c4ae9881210b420e4ae188122b82572ce4f096e2b8e35986fe95c310b4727841d15bf1a7c37d410b8baa1722083c10b002e041a56dc25b05a90cee064840286670ccc00d833a95af010c1d58ad5861a0cd2568c5a90af213ca238c49908e12b3e204869d0835)))) (q (q (ReplayFast.packedGroup 6 0x157c68c4e5b8142027c16a4dbf893236fa16ec2c305b936fe2068dbe9c13123c6df4b1789822c5a6fbc4290b99375674085ce9b8f16446e34d31881a34c26e3c5d308b2370629a85a8963312642068b190b9936ee2e984591c110fe61fc83f10161139e2738ed08853396c214446b8ad611aa6b4cd691c9d365652283ec8c1308f43044d93889610c43f54d31821e34c42354d8184f23cba03ec07d119935ee53e8dd51dd535de065817495ff2bfc1424d5d8c9e188a698cf65085131960d6879c983f032c02d4bd1881a2f42605c10f024d2f462488f671c892b165e88c1f023a31924c4c0fb1b0125ee1308e4c8f9709e46ca45938b2625ec21c87c68b4316844c484330f9511a67b28468910b0f6c1cf46dd8c221a022d0c42f08921faa2c9c435089e1f6a220c441158a36ea283c019110913b61f5897283cf1254745407d80fa079c2ea8f7111510cc6021817285e710342488dc083cf0adc2d082f3090e04f460581e709da0cc42d18589050212041ed839d00360c3428385928a7f389c27842f38b42232429f88a900fa164427082b7091a0f94790833109e613c410e8137065234c417981d70dba145229fc8a9066204ac45988c1092614fc7318d5c95b73e0c240489d9f02168e6d68adb05591686454807d04e214dc4648f710b42168c459889d114611041358ccc9abb29f44b885cc9aa715146694cdb81f63d3a283ca2909e90cc624682b71eaa0cac198821d0a0d32de05184a698db0f6c1ce4c0b827a121c774847e953f03ec6c949dd88963d724c6c5db0d2319d418f464989c213d203ec07d1151164e0b78173018a022a19ac019004a0cd229fc40b1aed141e15b81e709e213cc19481db1a610f96246801b01020cc479f42f39cd607cc13f82aa83cf161c2728ee480fb0adc03e813d05e613b424684a701520e5c1ef83e307ca2a7c194832b066215ec2c28589082a009c6d6869103ce147429f44ed814a371a1f2c3d5072e0ec2179cdf71d250876034806f013a02a46bd41e999b6082465b407d8c9201f419882b703d20874772813902110876140810883d30cc4442407d9816192419883291ee2123415b8f7f00fa0bcc10e82ed1dc607a210ec21d0c910bce0f38d3085d3355c63684b11ab907a615b848d1efe354a03ec2b7091a3dfc605849f0c920cc419583291ee213b4277898d05e60ba40b7817513ba04dc03e8ad7075e354c2be85930a0e14341f281e91a61263632482b7091a3dfc605832b06620ca47b8898d043a0bb44ee8d530afa0ab409c8f849aa734c401084171ef1277634889959f020aaa10ec32b056e1234734817483d307a410e80b0931b26544c6844d0fce3b1c4e7499593ba354c4ca4f858c920cac22d81170d911a9624a86a493bb271c4ee843b12fd302e2ec8f70932b265421789f68d93302c650828919d119267c28f210c92164c2468f3f0d9201a40408f791a613e16324848d1cd23cfa364c2b70b0a162420b84f702721b22324c0250036138c3244ac39c8a12445614f8387b6129a699c495092623ea294c52911c91f2615682af00da3e02226c451086e11343e44d31856e3e0401381391dc93186630843f08a62622630c7cb08761faa62ecc5d1a6612cc6304c5d895e12b462e4c5f98be34c42588d369f0309fc14080269eff01ac03481729e7f3cfc1db4f7d820237a40d84f7b861a0e727bcc58f0b6a09fc272858a9eef14c42d74e89892a10dc7444f7583760bf27aac4f11eaa13e27b9c5190a2a0f841a54dc78156067c6e34f718b1e39227b7ce9705863a0a7b6c495086e377a7b5c12b08dd3da607e8dc89dd3121c71f8df71dd1377624a8ddc9ecf1ae43548dc09ecb1aa435c4f3989263ce278cc0f7034e3c62772cdad055a096c10f4d3d86d20d9c1b08d3c82bf09e407b8ee502bd3d8e0d58e229bb712346ed416782ce08da7b0c0fb083939262da8e489ebf12644f94f5d81f63c727adc1ab1e313d6600d80529eaf15bc2b985129c33033470c4f4784122ce2089c01902253cae24a85cc8d331a643704abf89f213cc1988abe9c573cac4ec4df7856e12147a38397027a38fc23e85850b121b2415684f707560cc40b88df71c553d562c386c89ea73c0c5744f5188ba16a26a9c431088e26223bfc0fb0efd166e6a9859a9bef01f46fb4f4f9b023b82775c279050538fe24382b71dd50c5618a8e3e9de70acc0854eef8862110c4f94ee99dde3bcc77482b7027a37da777c02100463bba7a6c44301fa3c727a5c437109d3d262218f1c9e330b0c78c44eb862e13aa7a3c415028611f27a2c03d07191b7e36f87009e8710c442f4d5384f2354a557c5b5155d1ff60d581a70ff93d062ab84b49e7f0e8c1e883b89deb3bd441c4f3d815a0b5279dc02307453ce624a89ea9e6f0ae40854aa985862aa228dc51b09f13cd612882249e6700840118225015e0e8a793c0ab015a3c9a561c6b715853cc6011801b02113cbe07d82849e5b16342e985c89e5710dc4e44f29970e39620f3c1e703b213ca793c225004a0e8a792c5211d161b9637286fa9e4714a42cb4f218656383a78fc19501ce051a78ec59b129f1b8c327869d129d3c6e06984049e3317b46e44f178a62138478a4e9d8a623a7278ac5910a2525c62a2897093cb15144f24eed888a3bb2789c49913e91df607e80fb0ef93c466e48f0f95fe) (q (ReplayFast.packedGroup 6 0x2cd45238b4100b60d541c48343206a2d2203dc2bd00f605d2491cb5b1709202616182c512491e5e16189268f230b14491477b8ef61e4440880fb10111e4607b80f910f91dee3cb877b01fa1e42580c3051601286621188288673012419c49118b1a0a6451a44318b1e1634823891108622862823c58f0b1a10b421b89e2a08b2c1c30f9043801e0d02412c78b10ae03ec412504181da05127d2c0cf1f4940fe15d81069e2303dc788503d819a01726a5c3651a9540ee066805a9d030064012833697131024218841c96bf102c07c841c94fb2d7c5c4447f9d0229f2052c0a9014a01bc035847ea07301a403685c1046d3e6e2be85870a252bfe13d8afe843b08741958f9aa06f38b41a150358d0e401a819c0a9014a129a818c06d00d60ad4157502f85660aba816c275046540ae11b8ed7047140a615a902904362652814c02702861f226eac2c11baa3182812c2291485406610983009b2f11dc6cb50159d8a14525c3cb871dd52a5e2c7858d0a81240e33f86ac90531634812812310520a5c54b4829a04a4054414844b08a2048c07889111206032c02d8dff0b1a06fc814829915f628d41c4837b13b32bd45598af29223163c4ec48298246163c2c68829203224444f1501981e2163c2c690290832278a414c829203140a62c6902705322bec5788a97037a29e2813cdff1f2940962c787eca04706fc26948298b1a112c07d80f91051240e3d289030896213c07b88eea04317dc543501f8cfe19d280ec3af153532ee05c8cbb1f81406e0c38da092071634481858d139e03f443246e7807a1b9a488c58d088a03ec48842958b1a0a5457850198b1a23e43f380f710b5405e42d80fb105140562c7858d0a5627f23d2c7a50f0603f43ed4fb980663ee2809c21b0561404606581c4965f0f8c597444d86aa11327c2c1991f09403e012801f00320adc4ca4429885217427bec0d902f63df2806c4830916051a805c5c70469022e01b808a985b17b4186801094570f8c5154b5ba01630b45ad500b82ae2d6a5acc15702a22d62493c2c5124d40262118fa8a00f05f405e860a84bb0974112500587a60d42801d003190633441048ca4a007400c107820b1929400e63b820d18e53a067408e22a00320bc5cac01b00ad2e265a58b8902a62e525adcb6302a22d6a7ffc023022930b60aa8c2c943f14ac2928a1e9ffb03740884bdb857605c20efc1df0a1608025e7cbdb084a2f3a7fdc463028d3fe6125868a9fef067408c4ff5823a2cfa7f9c65909b13fc6543854b1fdf19dc2ff4a73819e29ca438c03b09e207da41dc8710f1606b441d4fed8196063c0e54feb819e0e242028e6907fa0f441db4c5f8ba61362416c0bd1059317662e8c5e9fd3138429884f29fcf077c12c81fe8daf1b5c01d8fe58142014a7f1c205015604624a5c0cd12953f8601c81089fbf032c0e54fdd8232045c04f801700ad3f6e1ec830f06a53a0e77e826b1d053f5624a87bb8f7606b40d587828f771eec0d488348993095c75384c894670d74519480f861a31b2147c28f1faa012c4074fd984c20812165c2b308fa12041ed830d05961f226b4c4371ad10f3e2048431079e10727ebc58508fa120418b8c6c9fab0a2c147818702213f4e31386a28d7b1274099862b0d79370e2a285211b853f4615c82f89577021455d4fcf80923de219dc3a906753f3628184ff1a05386e0c6806b01a6386a009c307006a004a0f0c1e104053f2e1a9802504053f260c484211b413f1e1e58e6e9f8b0efc2118e6e9c7b067c71e4fc3819613627e0c3c506120d027dfc0db02f204ca7dec0e715113eee044801b07393ee618283591f553ede72c8d7d15d130be6178e4e9f6b04f42c482ac9f673a046304fb199de140c6724faf827a0adc1564e45825a3912782c4891e093ea608e8fa89e9f02147a74dbb891236ea749c4871d2525060cf89409d4b02dc7524ee5890e3b92086c04b0219187e025861e9f5b00c41b083051f5710641904fa982f6368232bc03b0cad3c3e7878e589f4f09bc13680b093133b8413d89889f4b00e402b4fa381fa39626f7c0f71bdd2cbe12b8b2e95ff2bfc6304fa1847208dc13682249f3f124c2e84f0980f63c227cec03d00b13e6e034806f076d3e66035806f09013e5e2bd857d01dd022e061808a9f2b0aec0df8a929f2713940f784f29e0f02847834f91831a0b427c7c17502e23e360708a289f1706440b54139804e04e43e44f8384f63e0a7c4c5c102e93e1e6718cf70b9633ea7bcc06f1ef13e160cf82ac9f070b0414f4ee582763b92701c5c91c0605c223fc4a708fd3a860178ea09eff065c1684aa180422a827bcc30d004d3d1625785cb095a31a26d0c0d90221096e12d82248bdb3b2c00842838bda0a0a630c2c105bd24ae243892a950733a468a85cb1a3124ae20a813b125631b4240492b890e3d1423e839d02763682377c2c3125511362268c6081d703ac2c5404380861bba495c2c512550a8616085d115060a827b8c0851be1164e77685929ecf011c084491d858a24727b2c65b0df53d762458f2c9eab0a442d54abb891a2aea7a7c48d076d3d16243847a9e5f09ac7424ee985823bf2772c41508f93b8e0cf82d48dcb1b942e642cb85920b2a21fc43f0862112c3f84395876a07341ca8d9c887f273421f87e49da33d140294e93827a1202735cccd1a1a) (ReplayFast.packedGroup 6 0x26406b8023004205dc5458b3d20f207fc7f38e67015e2cec315829d026a118c1d18b471c8212a45a640ef9db228f4095851f01de09840a640ef9f2e3e6c289858501dd28f676c8b31004228f45a08289167241ac0ff837520a22d2251ed06b208e00740bb834906f641b45a780b104c6095451e506b8046005c82d505f81460d2a82cced9166200740bb9058a08f008c8238352a0b328ec06a8b411d8a41f2823ced91662026406b802307760f7c1ec83d3169a2d1c5a4818900ce3acc82c8b07069e411c59850599db22cc41ef8b4d004610841a783791695411e266837921122cd281bc01d02ee02cc75980b107ae2d2276cc177023109361128e79043d026611d802103fe08ec00e8177167208fc59e90691672092c5a0823b02ee0b5c1268b5107ba2d1c1f08b4506120f8c5a68ed91692091459d823f167a092c5a0809901ae0a6c1538b3308ca390431686311c5a088c5468b431502418c82f4ed9849a2d440bb83d71db128be2a284b10346123c5a283bf07ce156c5a7838b1696134420f85470ece28ba739cb43168a0c141df804f00de0d54759817707b639cc5a884cd166a03348348ec51dae095459c8b3b1682140c0be903720cd39ce0bb83db1c5f095c83445098a123f6a700c3e102ee095c6cd90688da313ec2808b4f07161b4258dc0cd1ce52c3e12b8b1a948f40d459e4a2f9d66013c2668a81166a2d0c0bf83571c5d249e12482148c3f0a2459845e98c3e0d021b9c0cf00b505de0bb8355148e2d14056809f1c0105de4938b490bd22ce40bb83c1169a06740cf908083230de43034177924e2d24759817703222cd41b98b410336065c0cf8b31161e2d342588a2f208e2d2c21090830221411e5239059168928be5238b450bd22ce404f812116960de48354373924e2d24759908703222cd45238b450bd22ce40268177015a027c1258a2f0c1a41fc598819d169a12c484681b5208e0dca846c09f01560b6416d827516790dce0ce8373169942260908b4aa10f17a459c8063166606540cb9080832317a459c818f032242068388b309d6702f483b4a47948e42025e6c357144d291e4938b49077e3acc59881951666018c0bb85e9167201340c78b35017a066c5a0824b1c6638b40ce8b4d015a02ac1aa86f71696107c1a28bcd09f6291a759c5e916723acc2128b4d033e41c237bc35507160e0c5a786f716853ace4938b49210e2cd405e83bf0bd22ce40268177013e41fc5a081971666018c75990891c6638b41a2908b86aa016a844c5e9167202b4126824516a23a8c59d4eb39d662d2c2f48b39013e140473d8b4ea10f17a48438b389d6717a459c8eb3166a421e0c890709d67249c5a4835d077e02f42598eb32107188433e83ec924f17a459c9083169e421c4934eb3824217a459c8eb320e1421e8418b4f0bd242161068b38a1070e24840c09f00b541fe2f4907d85122ce283dc1e5044941e605d9077899a2cd2759c1770336065c0cf8b31161e3acc5a65059815a027c823c3791c033af402b45e9815638040ff4373813e02ac029801906e607fc59c43739696133459a812116620654599809f00a600ec59b824b06e6082c5a7437394f22d0c02d837b07122d145a480bd0bd109ce1b98606844f089c1394a3da08e2d42266ca3d099a2d3c3d98b37041e386459e4d7f86ea2e546bf50558ab62d22823c55d167928f659c84cd169e28f45a89047124f249c59e505384162cda823c4cd208d28f659c8a3d20b22cf251ec25720a9133651e8b5120a6133283ac3070a95133659f84cd167909668288b4904b22cec0328253167a09845a8804b04761a2c31e80af0156172c5a684a70956131425f8b3516960b6c09081b4a0a3094c59e826120a141ce1298255167241c61448b40a09b41345a440eb81d203aa837c55b169d41b60678b49019a2cf41bd8f46a0d7015c01d8b37041240ec59e5069819a02c2833c065048e38ca76cc23f048a2cf476c8b3aa0cb0c3c6bc4f478aca2d3a287d0631e8e143c59e5061856e2a4a7a3cf47169a2a045a180cd017a0ef476080531696005c51986971c5a3f146d18b309e8f02f41de84b107da1a5c7168fc1083e3b045a5450f877a02f4027806703be143c5a6817f09621a2c3499060948f15445a8450f948e077c0278067077a02f4733868d0d161a4c28780bd077a28cc5a54a71870a3e72287c38b1b622cdc2878b4520ca12ac41e805b1686027c0518a711519143e497850f1e8d41961de8693107a2d0c1ab83ec83bf08ec11e823f04862cec59c81df16a1418e1ab8b43007a0d5402c5061877e0fb282fc3430a022d3a82ecb37041e2cf282dc34b0146015a829d053167241663d9905784122cda829ca3d16a2098428582010032363a51ec54320a62cc451e9057167928f651e825320a928f659c8b3f05120bc451e8b40a0af032c02d8389209d414e065905316920e2402d505396a2032c0c79051167a363c00a9053015e415652d82f1167d414e7628ed71672249459d50518abe2d42827c55f169141362b28b3c8227044c02b504b86e20172523c17b02f2291c59850498c02411e2ae8b4ea06b08341048b4f166e157c3008b489d7711dc6d74b858aca2d225adc2b71d75291e55a8b32924b24945a789278416084c59b4925a0760dec5a28a8116860334032824d009a140c1e683050ae2))) (q (ReplayFast.packedGroup 6 0x1adc235829e86870f241a1431186220d2a412c021004a0cd455f83368f57371c71b46b1904a1ac407c80fd0f551ac63f180f711e91ab62eb8e388127115435686b10cfe19041a08097012606c2481c3cb095e107c1a0890308a9291e091882d1bd21d3a51ec0ad1835051e0708146824b03dc0928d5d1b91265e76e8996945f15bc2bb8daa945700ec02c4a05956213d24fbc1a701ee3c3a4e7c2bd02dd2006400885101ee23c2400c0f901f62082228cec71002112c22889c6924f0f441d4839e924b01bc1ed8b2a90033b1c4fb8ec7088a273a3f9c9ed092a28123d8c18d20211bde37b88010fce10b43f946f78dee364c3ef46f788863b3a379c5d705762b1a368c2bb056605122f0ca2b0bc1148629089168c6309e46f7428d851a10842e8462f833e129a1ddc0bb0775187e5f0815316ad182e16182c50f6117a615d82fc8a1f0f0405c8465026618c431782230bf60e440038074899b16fc7c444c1832e3e2a250c0bd14b90d0e1838392862702840ff427789822a2a0fdc3550c0d078e25f8d8482ef095c05840999fce078c11b400d84ee13ec2f4800d03f62cf2006c5e901322d440068b4f1b3605dc1a18b4907ae0c4a1a1c00d1e8d09de0068b4f0a1e12845a2800d169e09dc59c850103f6083459e41fb89422d1404c8b51001a2d3c6cd84cd166a05dc077825703f62d240588b471d660efc1af83e306122d341a184b11c5a1a5c1f645e9801a2d3c287c0cd019e4132250c00d169e02645a88e01167a12840678b84894302645a88e01167a0f840068b4f1b3605dc189c0b104c2421204cc00d169e026427d84fd168a4154166c0cf1afd02660068b4f01322ce482982cd1692026459c80cf20922cf41138b3b124a2cfc59882891682095458d422784a2089a04cc09904ef00345a78edf16ce417204cc277168a0f340068b4f059a2d2432c8b4306b60c141a18e2d009e150c2668b35013205dc28b8313022a2cc40f18fe71bc605ec59e8b3b168241e483343138a86003413b85171fce0c4a1ddc2431c650c4e0068b4f059a2d2432c8b3704ee2d141e68b4306b60c141a186811c862cec0e9892684ef09dc1e98b49059b00348374277801a2d3c6cd809904ee2cf4106820f16722cdc01d81d7004e0c2c189887084ef366c0bb80cd1dae41a47628b3b04aa2ce44929080801b0b345a8800d168a077e1bd81358d8a006c02c400d859a2d4413b8b3d03be09645a48eb3099a2cd476c8b3102f6012c1df818716960e2c0068ff51f3a36c45a18b37077638cc7168135029a1b4459c43bb80ca2cec1048b390a16081a006c2cd16a209645a484cd166a143c5a383dd1db22cc404c8177001a10945a683bb00c62ccc54484770942418416843bb899a2cd476c8b3104b22d247598277167a077c0c38b4b07160efc0bd804b1c6638b409a8db120ae2ce2006c4cd166a3b64598825916923acc13b8b3d03be061c5a5838b077e05ec00683bb2089003613b8b3d03be3b64598825916920efc2668b3502f63acc0c38b4b071600342f483bb86ae3e745a14187877e05ec090835d0846061c0069044859b09dc59e8259209d061e090835d030d09de6cd82cd04ee2d42166c2591692133459a81771c0207ec5a2850f168d09de81d8a8104b22d242668b3506f62d14517850f169a39cc5a3425987120dca0fdc3dd1c5d061e0bd84230bd105361df83570de504d61df805b107a01640508b4300320d5c182820109f60d0a077c0d5161d02660118a3d168a03bc599809907760f2c1e282591699026683b81fb04ee2d4409a86f7169a29b40c3814d167228f45a28ed91662012c04c80d7002e05ec3054277802e09dc6d98b3c84ef053481a8b3883f7053459c8ed9166207ec5a882891682095452341fb829a39020c3c6f7169a061c759907914da2d2459e80af20b1061e76c8b31030e05ec83b4187829a2ce46cb8b41030e09541318b3d206a2d420c3c1871db22cc40a68b39167e365c5a08a3d168a108c5a580ef1666012c04c81771cce390c0fd861f167a0b9413b82cd16760a6c705461f8412083430f8b369b2f3b64598814d20f9061e37b8b4d01de2ccc0118067168e0f6c0c34259968e061e23b83a2829b05341298b3d20f23b64598825f1682061c12c4a8b87b6365a536c01d02ee02cc75980b107aa2d2237bc0210dee2ce47038b410dee2ce45458b3d20f23b645988189004209640ff46f79db22cc41448b410dee2cf481b817714da2cfa81bced916620954838413581de2ccc011802100ca019c59d8135168d1bde76c8b31031228f45a284250096026406b801720f2133459a903516a240dc305cb070c1604843438b4b0dee016281bc02100ca2cec12e80ef16663b6459882a720e104d61ee822502860e8a077c0ef1682007481b8b3d208e05dc83c9063026a2d440958023002e3a8c828461f9b622d3a077c0ef16723b6430f5037826a2d4400e817704ae40dc8349063826a2d4476c8b310302018c51e8b45009602641dd83dd07c60f5c3058b47169a2d243438309084a418c1a0505185ae3e0472f5047826a2d440778e4196723b64598826320e104d60778b39148e04d476c9073166104d60778b39148e3b6459880ef16722cfc1448b1b168103be0778021040503be0108e07168203bc5a7850b147a2d145a883cd1db22cc40c080630096) (q (ReplayFast.packedGroup 6 0x356a1a5c1ff015e0d2a5efc16b00fa0b425e6c3711ba52e76185837120bd2e161ad8d4a96bf351c6a783571aad0536182814d203e0c7a59bcb37029929161e683448def0ad41554077877a0fb4522807688a3114437b4b5796ae10942108d2896af34ac2118d3696a3108c5a04b4f8832240a5a5cc0916962fe2190c41900660c825a6c41f1809104e20a84129697157c60844138826009a5a4cd190abe333230fc03b03ee1384438450f97ca2f846038b57181a187c0bc850e916b014c050857f116a144a5a3c3bf07860ef46a44b458aba332a122c03b03ed01160728044842b13640c984ce808301040fb41d583aa091410a4b43968605e40c08be2968730ac5ef4b418dfa2cde54c8a76964301b477342a5832e0a9482048fd893223f258ec2b305552c5e58b8c67095a0ba2189c31300ad2c5e25782e89603347c7e68ca495db35642ae8cd8913b22741674abb859e339a528c27119951b7e36f8efc9483107c2108c12945f06641ed85f300463b2a516c57d0b0e14524c6c0851e7d24e61ee8e50925709641dc49199afa363247cc6591fd520ae3d388208a6714cc74a4801990233341048ca085bf0b7c49c85988a7f3e4c29f47af858a20aa3d3c8010fba03f43d3478f8f1e405c07c80f711f11e3e3f3878f01fa1eba48bc1ab18c1244e4898c450aba31a2489c5650ab6312a487cce71986157c677490b94e60ee2125cbb1189a047460142478496091c649490182a2318247bc0e9145923ae1628e4e91cb0b142e84187817a061a46ec2bb1ee9235e0c98a508acf00842b3488385763c22413c3c51aa9035606a85a08b9f175c2e747ad891228ba37ec3bf1799044e06681128df701a4766433b87a20cea37ac3dd1d451bce08f8fc88d57107c7e346a982a23efa353c5d31e0917be0ca8df28193032480e410d86ae043209cc2b70271178615c8fa08acf005c49545639d363682296c60714820ed2294c1f503ee0764805452183023ff2117c121045d137e1ad8b0089ab12241fa832b0761134e1c4838514fd10a612f8204884f1254746440d892a069202fc05f084e237202fc05f121e2404269805f121e240424a840d123223ac2948ddf080f155c203440d91d61eb448084d5121610342148dbf091a1a9c41388f70d3a2d7a26ac48512021354214c901021e17542c6805f121e125421482c51c72235a26ac40911ed134e21c87ac88ff137c4c64267821e099a213cf2f00be3bdc48741a18b223c5c73e81a11d290b8e2af82e2879f14d471042ff9b0a0f5404f84a684fb064c17f4267858a09f461741a5835611fa039c1a50315017e4808073104e017c24787ad1b0e23da039c0731232174c02f8267122e16441e784bf0ac50f3e039891904ce245c6e388e50a5a13542458c5f0f5a24041e78427021e30242d38c20884f017c24784270d561bfc2ab85cc884f240447b84090f5a10ac704805e84cf135424580731232017c2478e8b0df61aa413383e718be10ac22c88f71202109c472426780be123c74586fd0bde151429284d500e624642e9856709a6099c13585e10bd2237226ac073123206fc46e84d50b220b0c741891689ab06fc03989190ba62c5c02f44d3891601cc48c85d30b1a172415e8882879f3fdc02f43958bae122c15d8aed0de501ce295807285c3122c6e5407380be123c37a82bf05c2235c16088dd0bae2d040df85e9057606fc245805f09aa220c47585b304da02141ca807302e10b8602f848f0dea0b8416188dc85c316d426a405f91d60b842b0855700be174c48c85d711ba0b0c6b542e19226017c2e989190bae23741708f21122e14842a2826b163a36da170c05f0ba6246447288f7088e3c8c376867100be175c46e82dd84d60b7202fc90111d6220c48982e112321eb41e784d300be2c841fa8aba89a7220c489858f11d6122455788d709aa35d446e8b37104d0b865a188dd09a6240447b84590b1a1eb41e78913110623ac2448aaf11ae0b045908d75104e069c07c8d8b0d361a8c6b3867105c12c862bf85b31e02242c24c8b21019e015a5a1c4d308b2244c26a888311d615fc2dc8b9d1e02015a269c4d311ba173c5a0c05f09ab244c2c7888309aa36aa59ec31b1c1d173e245902289a70b64269851f0a56246414885b089a7134c2e789190b321bb43388c6116792cfe2c78d6c8b9f173c26989170a8a375459ec8d71226220c475858f1677122455744d38f5a068c0d384d30916209a2e7c5910ac716a429889128a5314a42908f2112250b862e7855905c10f3e47b83e7079e133c26ac48911d50f3e3d688eb12020f9c24484d5034610ac2048b3b104e03e420e86a30ce2158c1e789188ac7220c02f858d1e6e2abc46e88d70582158c1704b3b87ce122426a88830bd629fa59cc58f0b910f3e07c852b079d017e41385b50b66017c46b812d12152cde0d38d65127231824e3c545144525fe242839906520eda2d0c3d70809164e2c985a112fe1f7c21e89c6839703440e54125821e049259acfe7040a097c155429d99260a7464b4b3385863a0a598c02f063a3fbc03a4b2b81f622ba58dc2c11c9d1d266398c7905122f9a169c263033e1d24169819f04c60f8c254813d05ad2c3e0bd81b085a705c45ed82d28e93121c2458748958f048c3a74a6d81ee03ec4194a5d8a163f62235c32b09f10f2637c829f8cbe) (ReplayFast.packedGroup 6 0x3cfa71ac0cf1bb5389e2bb8f0a9bf300947864dcb83ea2122655cd2d0a0632aa40dc81b129e22ca6c9c0fd13910a366b38651051935b615e8d6c916b15dc45a41c1813a07026aac2d91b952c5e2478b168f4f053c3d34b3982ea03847bf4849808e26fa342c0a10d0920e67c284a68d0b38d417e45978a822bea20dc7d5109236b44d644138576348219ac2bd16710cbe2af8cd080ef02e403b432789ee0e1427942f58b1e13cc2bf85c885970cbc1938138808f269471f82dd1152163c44182cb09aa011c2218d92808f269429585970dc6017c13c82f509ee136c36d8047081626d217ac9a50636011c29585970dc61a746dc841b13510b2e2bf84f714f213ca023c05f0a5638fc4548487057a2ce441c82dd0b2a011c16585990dc6197c34280f1139e04ac6fc893285970af417a80a59bfe08e2023c48711060af459c9039027a029428d8335008e104c16548399c7e121c2d9858f1b560b72052c4870ace029409e8fd709ee0cbc1938e271aaa20e47c0821b033e0b2472f494f81fa253c2cb4e3f934a14ac2cc86e30c9e017c7b4884c9c0b033411c4ddd8b8e08e26e7cc79192e0824661480d901a3da443d4a158bae28526d6c4391bb9158e0c485629b1b297c23c8f709a8b37fc12c83b2921720f448540a780da01a404e80a72059242e2e38dff1215350e6ff8213046921d601e8d8f1fe515b62b682f290cb21d442d842d10c92636246898c9a83373c7094d3f8032021a3e2c7d30f8934f622f8e048f230b0c3c84adf95be36320cbc2ab032e36b2693c0af0401318e5e38c19023a318a48dc2c50586246a691c0af1e7932a627f84fd195134862d98e7e970b2e146918d2106ca349a5c2cd2d1c7e34d248fc2c50586247a5afcb5f1a7a39446a2835d1a812d7e5af8b851a860d7c69f4e5186c60d646a6491d858624724ddc9bb12f1390e25484d09c8304846014e3f86ae3492691c35f06b6348a50ac5b314291f066e587c0985b123c7924adb95b611f2286c5b90b660044616850c9c7330246738289193d38d604f82d68f1707f43c54e2f80460cda3e9c3eb0fa531a62ea8c6899bb337427f85011a09337664d84fd194d32be6588caf06ae32d2286c3b9073d0c462868310838b028405581c495db2bb46af8cdd0abe355a715c4251a09383e2988e209c1b278421689fa967316cc2438b388d331a642cc413b8276009a6c0ccdf1c5229fc7b881d900da01241868fcf02723b9479949019f06240472c47c3903603f4459446f9b1a106c078846e8ddb39a4540823885bb10fc37682dd0f851bb66c082dd8a56165c376867105b9360629585970dc6193c02f8d8112b936f62778a7e9a77337c69d8d649aef08dc79a823894db016c7348e371aed1df63be8a6d0f712296101881f803201623feca7f1ef23dc23d1c3eb11491dfe3d1877f103d1e262a28d18827f1e243fe8ef512d5007600e813e9aab38346aa4825803e2092519c0bd14652afe2718abe85c3175c1704d49832e352246bc0d311ad159e011856689c7138c6de4e0b9c1638d202ac5bb0472015411b4e0b802e052c2dd85b90b6a16cc01b80391a950b2e7cc82ca9c13174c7aa46bd830a1af2086c0b90219068629881a0904b006441244a182fe1282519c3bf1465004e0338012907340c4814478990721e240d6886e9c0f33e468183571a2137566ea84431e9538162288d169c0310ac26c84509be708346664c138f664062576cc1315d9365e0df848b1f2a03845ed446f863611ba6a3c5c10461179608c85e5031e0bea5c4c0fd17112d8e62c8c5516c6313c6288d4717c928b62c4857d1c9a28b24cacf391b2d04fe15a8023002e26543e48219027e02c24bdc57512f537be7778e2a8fe71fcc2498f129bd3070c2684dbd865213c20e0cfa703820ae417e44d58916175c6de43f586560fd426a8daf0719100e05080af0805168658285a09bc73f6c7684ddf956213c26eacf4310a5372e41d81a703561ffa6dfca2b1f3a13e250ac4830b91277e4fc8a1515d2277a6cbcf5f1405362e15d8e70996f027c65b4acf959e1be26c2c4a7033212022b0c231008208d20bbc3e302ed15562b085551d1135b62468d6c9aff04747be43c9858a3e7c249812d079135f615e8d6b810a12340b845cf82a237e21cac1bf1b3e0e542e7446f891a35aa0eec23503ba01020aec15d08dd04960d48439024927de13589f68387028c05681c29a97352c0b94d65857a35923bfc77f0f4703f407c87a2979f2f3c5c14d6d810a2bf453f8f4f1c3605ca6b5c2bd010a3d3c0b9838f1ed5359604282369abb0ae41804d59856e3ed474941038502040a6aace3f1582086c2094d4b9f2205d26a4c2a71c09351e2128b409a77034477c40eb81d6045269bccff1942140c68c4d2983fa14942b440dd81ba34a2699c3bf068134be231839a9a53118c0994d1f884a2fda656c27919b5305e69d8cad0a0234ba5abcb57182d337e15e8085047131be15e8f5c98d316442d6447f89ba11fa613c425184d0cc65ab8c14808f011c198497b8b0e15f42c185890a3225ec7cd4c61865613c2625c53709f130be2bc84f4985713940eb84f2983712341dc4c138ab6159466f490580d63bea47ecd3311fa2412603c99b15f52db66038b71017e2db2603c0b70172332a602cb7302ae316a1a5d05b00320d2a5f0cc6f0966))))) (q (q (q (ReplayFast.packedGroup 6 0x8c072c1091a9502a602a8e5701a604e427180a881a73dc406989008153123410e80e500aa395c05483a28273015429b8f1b1b7a34ea072c055049634ea054c0551cae126c7724055810a123415e80a9027201540f881ef09de3d3c53f83d105de06ec0db8fa7016238a410c813b02e60394011810881cb0af42468085015201540f881ef027213bc7a78a7f07a20bbc0db8fa71c5206ec0588219027605cc0df8027131a039456d413b9cbe25fc09d42ef80aa0af457e8f8d1ad50bb62da8f270be50156246808519be015457e82bd1ad60384042848d065a38fc272813d1aed015615e858f05de15fc02a812f09ee00847b38172827302a4042848d057a3e4c2718e7f12f6005c2f084f905ea04e4176832c815301bc04e80a91b3e24024bdc4e3057a39fc3d98afd01c235aa480cf711e9e0cac202429f892604b414f416181ee37840d48160916b34747158c108663290419848658a82301a36ac4950daa3caa169c94105a51eae231849e8c93119435e461f8b6a39a402b80a3019e379428645e9833e2c422e8c5911eed0fe610c821b07ca0fe43fe45a58b22319a145c28b1eca17422a7c64f0d3a153a2b5cfb31635153e142856b1ec1152e0d38f1089d3107c2128c2489cf09ac44c44cd819629e2126c6710caa1994480424b83e207bc01341f39baa21920e0ccb108422fca0b8c1c102e20a5a0e0cdff03462dbc0f9883d19c600bc0e0824b17622a1c2fc86791fba0d541bc8ce504030c1418f41c194e6339c71b80390716014c67680cd040105c60b881c103e707cc674812302922ec20e0c171049a033c6738dff03822dbc63c883d19c629dc2fc8679099a38dc1c5837919da3394182854a899b05c40d1809b049509360b88dff16de070463c805b00a600f401c8ce31762048c6748a731cf60de46738ced19ca0c147f841c182e2084c01d8053019e070467382018aca330a0f9ce4119d1070601d8053019e28ac0b88dff03822f1c1bd8a7119d22dbc6738ce3156633920e0cdb119d905c60e0817100761b5c51580530142028c0f985350b220dc42a741f3945614d42c881f30b52175414841f3945614d436b859106f21464274861e82e307040f9809b04022e6c0b88dc700b60164050801903fe2df20b8c29102e2026c1008b9b03e620f40e0851f0c9216941268e1916f909360d185e905fa0ae460c420182e207040f9851f107a19242d28d9b0b2237fc0d187ab1c6e00e470f8a4906f202844bd82010a3213a427380e1049a08cc632903f05f9080628f8039116a16442c68e4d01ca3f820b8c1f30a3e07042c885a90b8237fc0d185d30baa3fa409f84cd0b7e05c20f9c1c103e614d42d38bfe83e7070427d8bc703e634b41bc8ebe83e737fc5ba8a73107a34d459b8d24838307cc2d381a3038238dc02d80591456028404f8019002e080408a8c6316fa2e6a0e0c1f3107a169c0e081a306f22da427c821314092da60f98b6903ea169c0e08dff03462e1452480cd02d6014c55a80191736318c7648b7c970b068c50281c096d307046ff81a3057a2da4109803b0a522d725b4c1c103e6169c539883d170a053c6ff8ba31912321c5b48c851d420c1401785f90cf20c7a5d1c1f30b4a169c0e08dff0346026c1488ecd0bd229246318b7d84162e8c08e8bee96bb05d40b8c17101c23f820f9c1c11bfe068c0f98a49140b0a44368c5d50bd107ce0d18eb316f907060f985d3034628142d3845900b6027c02c8017014638dc14881c10da1281604d810716f907ce0838c150522041c0f98a050032080c01d803d0baa068c6ff85a714e6026c6318b5d05720bf481d837909f21ea45d18bc3001a2efc5e08501166d2d76083829103e6281401d85a7007a3102368cdff013e033402882fd0da236fc5ae8818940b17540d18dff00a6027404f80cd022a0bf45be82b90da2169c41e8b5d140a377c0fa4a05940a20625cdcb9b023a2fa20f9c5d50346008400b8053019a0bf415c81f3182a169c41e8c4189f2306640c81a91189305604d8b7c907720ec6aa81a912d92ffe02d80591c6e027c00b811516fb2df408e812117892df65be812318292f1e69c812302422f1c0a48c1897fb17041388a7b1dae08da5fdc06900de0ed25b0c2091502331a5abc5d7167d0f2e30c867f084a0f2c8218eb48137045c08c801701351e4e135879296ab2d5c5fe8bff16aa2acc5fd41e983d2323a5abc12116c129065208b5696c331145b08c411566310a3ddc7bb0fd5225613588949bd302bc7534c5f925e0d448028de894b7016c12c80cb18bd072e0e580ab14b53b367f38edf046538be00b8e2e9d8f095437b4e059bfe381402d4ec580b6033c7e14b9586a20d3c0518b949d672ad40b54e9b8b8216fc2668173031a3f7a632c89918ca231274ac5651a250d1e1f183469d27326c1e58ca29d1b2edc5d983571769319e29885aa9893297c71449139226319c638855f18913a26215839508a139fe7c9802703e22afa272c4e503de13da21bce690765101e7b68437080d39f62d984851e6d2b8e24a84b515c63a2a701c48d1c0537167bc83b482c337140b04e7387d6109a567cacf1e5514b6303852d076d39c606783b89ca3086c8074ddb8c520eca196c085057a123457e8e5102e10206246808106590fde1fb8dda9cbf3cec1684e5181c23d9a71fcf311ece) (q (ReplayFast.packedGroup 6 0x2cbc33f8ca30dfa1094071ce7517d9037e000805b07160dec6508ab3193503763118128818b0f0c1e08ca7165e328a01fc001007e2fb408e8e1f174102760008052807f2ad400080031742048c01f8ca080f3000401fce65107a32646198ba102a2368c651800506aa0e1c1bc8c9f1d2602f4258802d000f37fc5b540058002016a001ce1f00030fc40008ca3019630ec0678c9f09620f0412580b307da1a542fb8079000a2e840658c3b0006027c0a78153020900160678c9f0002328c0658c3b09620f0412580b30056055c6ca80748007118c00280071866000c5b581530651000e0018463000e30cc002814f018a30ec0a88ba101c600fa003c3f1000600140a780ed013e05140658c3b02ae2e8401c8102800b0ca40618b6b019e327c0008ca30782000c12580b3096205fc0038c9711ee2fb40168c99013a127435f86671c2e19147d481b1174204840028ca0813b000465180a3084a10841968c9a805b365475040078002328c2e58b05194d000600380cb1876000c0618b6b0002054c0ab8c33174203b406f4001800232640678c9f01862dac0038003019630ec04e8ea10bea084401688f7054a180c5f680dd186500b60678c9f01862dac0008c991d4217ec30680cd192a001c00180cb187602742c3857d0166027c55b8ab9192e0bdc16d8835035e03ac0878bec800f053c0008c990006032c61d809d0b0e15f40678c9f0166027c55b8ab9019a030c64a8b6b005e3a842fd860d0abe329c1698c9705b609040d983e901d60bd40c54005870638da000c001107a3282000c0c316d6033464a8003019630ec04e824b019e327c059809f096600b40a78153000e30cc64e9041077a01dc14d82a9000200143048c92805b077c00180cb187602740678c9f105a191433e8235005a0c2c5198c9a846b033c64f81df019630ec001809d0966030c4058b6a813b05f40bd8c9711ee2fb2016c0c316d6000c2be8589013a2adc55c802d005631cc5d080e30cad077e0658c3b0006161c2be809f156e2ae409080eb17d9001e0ab8006828f0ef464e4007846a2e82001c0cf193e000c64d80cd192a157c2b28ca703be3292001c0cf193e0efc0658c3b01862dac0018ca104ba092c04f8a330d2e1a54716868d0bee2a1c5d08147000e0d042118ded17d9051e0618b6b019630ec5438ba10166027c03a82ef029e054c2318105828e30ca001c25d05aa326c061800316d5037e01c81048007032c61d80cf193e0efc12580b3013e32dc30184ab08c60fb434a862b0d1a17dc1778827150e000c64e8ba108ee08d406f8c33168604ca177c0b3013e2a1c03a882705dd0c462b28c9485ab131c12e80cf193e2ae455b80a307460ddc188892e84bb0b5412e43a38aca329216acca3019e327c258832884bb328c1d18c9b01862dac1948061009e033c64f83c1049602cc12e84a10669097616a80cf193e0f040668c95048208f464b8c9307f21a542fb80b31d4a31cc0ec825d054e138c03c43e58abe329a1d1cca30746130c64e83e5098d138e0a98c328987033c64f83c107f21a5434685f70986131e0668c948987033c64f8241047a325c64980c316d6130c5ce8c9889872a34750846308ca053c6a48c3287f3092c0678c9f01660fb21d1c3a307e3030c5b543e5819e327c2af8565194e142465243a3819e327c65183c1049602cc030809b17da012c0c4868b066b1a4c1f6432d953a3282194c0cb18750c5655a8c328497033c64f80a306aa092c650836306ba326451f8c9a85eb012c5f642ef974208d464e424b819e327c051824b05ea32941b282ee85eb092c1aa813505ab0b5465342ef953a326216ac0cf193e0334168c55f1929092e1aa80cf193e326c1ab8f9d193108d60a781531866038475c422b9866087655a8bec83e330ac6b141ef8fbe06ac3c041cd94ae29542e441b98b1e35c209dc5d50a6e1bc209cc5a719a904de28a851907c23a8a084c59108c103962c885a881a71dfc3e3884101ee2382056c83b0f8102a62bf8f01015213c41958e690b76015c81e80a10bbe08d2054c5b9015a034c277822b0151034e2dd857f09ee0cac37640ad8afe16ec05684f7150208c2056cdff09de16e4054c601077101562c782bd010a01540548afd1ad603840698e491aea0cd47018f7f025e02ac056850d044a3122069c0a915fa0af46b580e101a628a46b240d381a616dc0548afd057a35ac070806b010a163c072824b065225fc7a7831505523c9c58540e581522bf415e8d6b01c201ac02a8cdf02120f9455884f70652009c10d80e48213337c12882bd015235ac06985b700aa163c09e8d8d20f5034e0548afd057a35ac070806b0af2034c66f8abf150213da072ca7b05a1034e06980a915fa0af46b580e100d60214125832912fe3d3c0728f2705a103960548afd057a35ac070806b0496138c2ce808512fe034c02a813707f21762069c5791e0215f40548afd057a35ac070806b00aa02146b28e2903de092c53d87fd12fe297c76382d08153021424682bd0b1e02a406980250046006c4bf87fd098616d407240d38152021415e858f01a60fc42618e5d0bd9034e0428df1015212345fd80d307b602bc0dc80551bd20b546c040d3837a06e415e858f039a34842638ee5049640aa054c0551cae034c2468085057a163c05485d91c9235d419a8ecb07ca) (ReplayFast.packedGroup 6 0x2e840438c9b1f7219e434b8a33011b1d2c61d4087804600145b58087010602140018ba119420eac64c841900660ea464f8363001630cc06d802f061e023c0468c9f00062e840a88c3b0326025c1bd87f90d8a0f9464a409780062e840a88c3b1942326420c8001194a13e40e480938a56278a047c023000a2dac04380850752327c000893f0da60442043c003174232840028b6b00460eac64c841900660ea464f8363001630cc06d802f000200dc043814f011b1d3c30b86770649008e011801b18d9008e4078c9907b6000c5d0800b1866036c0028b6b194200bc0008089029e1d3c3078211004630ec1cf856708c604cc0c080e28047000c5d08ca1001630cc06d802f0e9e184c0bc8a47193e025c0ce81de8017002c651808d029e008a046c131193e32840028b6b0016328c1ed84771ca632640018ba1005e02345f680d90e9e183c33f8fc51d76326a046c00b1946039c6d140758cf21a5c519400b8262327c0028b6b19420e3c0018ba1005e12b4046808f02c630ec0bf8093017a06c4320863d1c2e1bcc5f68195001632641d581fb00ea0e72005c0bd095a00bc0bf81b10c82184c31e806f071e000c5d0800106c62b1c004800b00ea037c250408f811a00145b58131193e00dc65084ad091e000c5d08a9107560eb464c841910a6134456584cf0ba60634419885b17da09ac295822b192a32943fc8c9a811b00145b58131193e328425683c100062e840a78a9107563264019841906c602341f686970cf20c92046c131193e32840028b6b029e0e3c54883ab19320d8c0018ba10066290c25683c1025600bc047808d017a02fc61d8c95031a08a449f8bed192631cc21081d30ac6103c0ae4131800a2dac00083d1075204c40a78fba826300040028b6b07520f447dd800516d604c465183a907a232840b18c3b073a024e2578003174200bc181830d061e326464d841906b2107c049413188ee249a002cca100062e8400080710056001461d80b502ae06cc0078ca3026230cc23b81990946387464c841904022fb46bf84ab0949080623b8fbd04c617bc15b8a93080504c60028c3b0366328c0018ba102ae003c65081df033a025c3098234812f19040984005800a0c3c6bc800507b232840018ba1193e003c0a78155186606345f680971d76328a04bc0b90782108414d4005812e00120a2c61d1945025e64d8ca100062e840178355040208741c48c99194a106404b8bed028a328c35586810c223ab418a414591ae191c0a2409799360c140018ba1005e108c1548e6f012e368430d85e706410aa620c802b0d02179c18e422b8de636943554201993632840018ba1005e327c00780b9029e0554619818d17da08ac5458ca3095a0802115c02f09560804651802388ee2a240118d9c84030efc1e58334831b06347de8d991b22039c8068aca8367000c5d08ca1005e02d40bf8157095e003c0d8821d0c82326471686ab036501d633f8c9d07b20f7464d8ca7083e1514522400f80062e84115800e80bb036c18a400f801e00048258c9f19360efc0078201194201740fd80b900062e84015802f000201d42fc85ff1c5a184c33e810107da28cc256842d1876328c1a2892513160e14652856519ba095c64a41fb86ba07ec64d405d8402003c64f80b900062e84015802f000201d42fc861302020aa41aa805c8553003c0018ba10056327c6508c9d017201d42ff867d077a00041f6842d1976412c64d4201907a003e64f8071005e3264007835506ae326c30383b3028e1f4a007cc9f193200bc0018ba10056003c650820119360de4152c14708b9080675085f90cf20802115c0d901b608aa007cea10bf2184c05c84190e9e003c598429d874a092a14dc06100062e84017800101b206245838da10476186c48285f7150e30ea131cf1f16b617ba12ec00317423ea4810861a84970f440008387080108d60018ba102a2036c0178ca10e9e087464c4131800238741e88003174218b40988235192a3b5c12a829c846b000c5d080db02f218b409984630002387411a8ca7049636bc64d424b82f2018c02783cd077508d6017825704c632540d78c96843b0c3401e837f1d61077e0018bed1742036c017865919321d3c3078619201206ce8328c9a835f02ec74c418b8d561b743a74173884a08720a3c0012096051c0b2c00106f2016a0a9ce6916d5051e64c8c9f19420d8c0018ba1083200bc3e3837b194a16c40a2c52b0fcd04461888ca4820b000482541038756051c1f640c582f62c3c21180c50c7903b61b8888a81d7196464c40df847602c2062c67f0c320d040078110807f12cc2568c3b1b6a328a017c02f193e29cc0178c9f007e30ec06284c51946328432c8c99000a0e241ba8ca519361aac34085e70db21ecc5d08fad18e5031601f8c3b018a1b645d040c5994200bc64f8659193200fc61d8001023e10645f6818f1b220314246848702ca30cc06f8c9d0806387206fc99f08ca127c65140c581e200fc61d8ca1023e2fb46c88001031e32e46ff8ab502e500be6ff802e813b156c653402f805e326400086c2805f00048458b6b013a005400b803b00722e8406f8ca5000a400c017803f1876031407580ed193619e41bc832508323282076c0b9007e30ec2fc86971d420fb40a7815509561ec461940eb805e00fc61d833d060a2cdc18f8cdd0cea))) (q (ReplayFast.packedGroup 6 0x240078087193d003e075800f194e001c650800906aa0d641b38c9b026a3292004c00f194e01d464b80071942328c0028c9d00062e84000808d0012010c1238b21033230cc06d8151012e196464c8307158e0c8433b8616812f000c5d08ca3001e329c0008075192e02340048043048e2c840cc8c3302a2036c0ce8bed02fa001c650802f193e12cc52380c5193203b464d4009800e328465180031742012c004804f17da326c0768c99083202fa046cca3000e32840d18003174200bc05e80b50176327c5b58c9500d203bc71d8199018e196427c8c9908321f82021cca3001e329c1f18075192e05f40038ca1000a32740338003174200bc0008e331cce1a2c33c85f70c7a010c5b58069006e02340a88c33033202c412b8c9505b606d425584b300ae327c314837f19363ee464c408d82fa001464e80670d1618f47198679005e1d640d7882d0956325464f80d506fe025c64c404380062a1c5d0400f811a32640218b6b0cb2003a021c08d1932001c6518001156e2ae405b8355010e327c1ea804301920ebc06f40b7811a326403a8c97049e001c6508ca300022adc55c80ed1936013c05b8c9f07aa010c06483af06fe037e15e84bd07fd02de0be8005193a019c0178001017a12cc80387590cfa053c0818a9a811b001c6508003174200bc20c808d009600245f6892916d602dc05fc005193a0c1c0018ba1006600bc18e86750cf619cc30a83910202118c0a781511e3e30ca046c005193a019c03a8c9702fa093c0018ba1011a02dc5b580b52042399a05bc3551cd102360038ca100ea325c0018ba108320c6c04680bd016a02ec64f8b6b192a38ec65280970cea19fc26f8c9b06ea181427c8980812f001464e830700060c845d0408d800a3274033817d049e0c1c0018ba1083200cc7198679063901d60018ba1000e32840468c990832328c017800100ea329c4a08a3716d601ac49480db186501d60018ba1011a32640198ca3033e000403a83d51622324c0d18249012e28ec0358069186605ac4918b6b0e06104204bc005193a324c64c8c95012e18046398b03013b192c1118342812f32542ae8ca4811b196403ac00f16d6001c6508c9f1946000c5d0808d1936025c64c80751f71025e64f80011946003c5b58069146e329c2ad8ca5070a022a046c00100d228dc653819f07be02c412a82d0810f32841aa836306ba32644458c9a800f328c00380870117003c0a940879946001c00081e2801f000c5d08157001d01be05a8152800f0e0c1c380070716326464f8c9b194a01bc61981991b3600042b2855b192a05dc653406f9b36001464e8c9f017a000c5d0803306120f1402780670002036c0a8800f16d615942ad806f192a329c6398257146e41d464b86750306176c64981cf0452087a037c0010aca156c64a8ca704ae1772003c379000d002e6c2849e800f000415283df097e3a3a002c00b16d6001c61d80031742055c0078a730009002e0058c9b03220012005c0071876021c1d48c9f00062e840058c99012e30cc0318179013a02dc046808b00de000411d80b1033e325c1238241192a08a469f821e816f000c5d080071876025c619817900c6023404580870752327c1d6800b193201bc0008a7f02de0adc04e823b0162067c64b824f048e046c653409d86ae0efc182804f017a00cc3458690812f022c046819908ee12a2046c0870752327c0058c9906ae0efc0038c3b017a000c5d0802f194602340bf84b103620fb40a88697186638b40b986fc8117021c1d48c9f001632641ab83bf000e30ec05e8003174200bc1ed8397194602340bf84b103620fb40a781510d2630cc1e58f1f17d9021e0038c3b005e021c64f80bd01160f6c04b408b813a001c00280031522022c05b84bb139e11dc44240b781162a4404e8007000612944e78487073d02760038c3b010e327c05e802f012f328c0bf84b1011a06c40a78a90811b0014046863d012e00bc0058c990c8238b465180071876001400186fd02e60f2c03cc07917d9025e0058c9906aa0d5c3038c9a810f092c0024007800e00140018ba1010e30cc0aa808f94e6003a043c061001632640028003174200bc26b8bed01b209dc6518189010e386c11d808f19363a4c75a84250c422c1c34380b7144e32541ad8ec11949023e1398004810f001426b8bed04ee328c0018ba101b2002c64c802f193e021c046c1911935021e1ab83bf00473ad421286210d0e289a005c00500062e840058b6b0046003c0ab85eb1875008e14e80048017002c0028ad707020df464f8ca507ba0272005c3ab1ef500160028b6b006e021c0058c9907560dc456a400b811e053c043830f07b2002c6198023194606140018ba101b600145b58ca1005e1d3c30782110266118c1cd83a9193e291c046408f810e00145b580370046328c0058c331942000c5d0802f000202241d483ab193e32641b184ad0832023c22a8457084216540a38bed03e636440a88c3a811f000c5d080db005e1abc308874f02a20232043c00516d600dc0118ca31942000c5d080011936107c043808907520eac64f8c990dfa407c7dc40878046328c6508c9b083e3a4c0018ba1001630cc06d800516d600bc0a7818b19320eac10e8c9f03f612b44c586bd070a118c652893919ba145c3f74023804600145b583ab19320ea464f8ca10006) (q (ReplayFast.packedGroup 6 0x31a415d8163808605762148edf05f103b602f80ed072a03f407d878c82a703f407d878281db017c07685930baa36240fe800114ba1e22076c0fb01da17546c485370fd903b602f85d51b12147c63480fd01ea03fc07d80ed03fa15a400082bf058a081c101900f0f6d03b613c851f0baa03b40fe85690002205c15f8edf1fa103b62a28409085a12540f380ed159e37dc37c804b0db611fc39485370e3905460878b7e829b2f4404784670ad9051613587be8267068c5d5811d17ee2ad4533413196aa311c600811d175d04b60f787b8825709e46bd82c31d0a082414540c7818e04ac5068e0d025a2b0c2ab8b18818f04ac063814714422784572896f1cfa2332095c0c7025604cc0a2814d03ce1be437f865f0d3a1acc6d681310fc90536790814d1e561bfc3598dad1009053679089e515ca25c473e88d0828b04ac0638f21028a0f24508414583ce1be437f865f0d3a1adc3598e4502622752099c0c702563c840a38a2303ce1be437f865f0d3a1acc098814713cd04ae06382c51c9e1bfc3598dad0256109c1f587cc8257393c38086710df20a7c0a3842d086a245c4a8897d130e39f444f40c78266031c0954133829e125447286ff0d66106a095c14d029e04cc4ac812b0b2214c425585d51ea104ce24a81450266268c6c387d68267054c1628e4f0dfe1acc099414d828e05340a881451446269c0a9c495085a054c37c88e482a71a7459e8db882a3051c24a84ab12f226ec21a84b50d8e193c4768fa3134d05364e08147892a1554203414583ce1be432f869d0dfe1acc09881339b5a1f3a098c495085a102420e85cf096d04ae095813112ea079c37c864f11be3e8c4b94131825612541f580ed086a12d4363864f11d23e8c4d1412b909620fc076c43501d9046e15e81668223379402941058b223702081c4590ba614dc1488d888203122405e408d8a6e02346dd40ef8af23182076c3eb15c503ae48c8dc8812f174c04b40e78b660bb2072ca5d03e1038e5b38ecc81bf29c46a240db8b6a3bca06ac3850dd9032681d88dd00b5031e0d5856a818b0b0c4b640bf8a6236fa01fc69d0d6e00fa05ece6900b63e7473840b791aa09e405b40bb976e169c5e940b981f6276a05bc93d13b6336c3da40978baa1e4204ac35f172100b605c802c81231df440e408f88d20bca046c7b308d5022e29880e4810f034c358833f0f49020e3fd89d70892264203cccdd160101d615a82391a8e020c10d802680df00f46d3405d8566086416482ae809316cc2c7805500fa135416e404383fa000201fc40b08dd00d634c8504806728ac70240319d3a3fa40d080491d0d00be74e836d0341008e1b78dd2801f003c2a083550a7213ec27381f504e20e141c4837b052631dc6628ccb198e00d40a6400f89ce003c138829319a1003e29588ce80132c5c5f082e8800f0f841eb838c800b2f746148d6118e22ddc6af811f031212bc75440038142095c80a4001800204140048ca1000e327c0008005193a000c5d0802f193200cc183836308320c74730867b08c6190c007837b194a14ac22b84ab007d003e0018ba1193200140038c9f0012328420c8363086e25ca004c1650001001e539865900020dd41e98007187600245f6818f12c500266508c9900020dd40028c9d060e000c5d0841900660c8c0018ba1000e30ec33a86190de60512000c007187615c464d8007187600045f68009084a108c6518ca10aa6053c6ff808f16d5002664d8005193a0c241e2800f0012186a009c2a704b5003e0028c9d19362fb40078fc106aa0c241e28003174203640278067005e0004290901b1866325c1108c7300620e4c34785e303a62a8c649400f800a327418483c50d0200263468392800f001c004808a800f001c0048c9f096202f40028c9d078e000c5d08355001e326c0098c9900660c1c1f6869706f219e47d58ca08027003c1b88c9a801f0d540028c9d0612001c0048c9f096202f41e383ed0d2e008c7168d328013003c1c3802f00062e84003817f001212ac7548b6b1da6003a004c00f0012001464e80031742001c1e3817f00ce000420283d31936013c0378e670bee2a1c7698b6a801f328432c8c99000a32740018ba1000e004c619800f000a327432c8c99000e000c5d08419060e00bc1aa83751206326a007cab5001d004e06d815108ca2b1c75586a88013001c00080090026008c8008c9a8047001c001841f02e6109403c8ca080270dd41c38c9b083e3282004c005193a196464c8307000e000c5d0802f00120d541ba838719362d3c650400980122fb40018ba100ba00245f68023192a181463980950122196464c800702fe001464e8003174200bc00080431926091c12481d3192e329c009816d01aa1834035806909562d640d8404380122fb40118c950476196464c800700062e84017806d0086329c1278c9703363a7c64d8075031632847698b6b1d8232945438a9909bd01d60018ba1029e055c8128b6a8087001464e8007078e000c5d080ef01aa06542558c3302a21922011c001048208f41218c971926329c036816c8013196464c800704ba2dac7348003174203640028c9d078e00bc1aa83750046326a003cca3000e001464e8009078a326c1de8c9f06ea222c64c800f033a3ffc417400f80062e846508419005e2fb406c8e6912522daa004c0071946) (ReplayFast.packedGroup 6 0x10842118d5b1a9a05e465b8f58832319640678164831f14943eb418d8a4a200a0c1c0d5000e00144dc880303061f820c5c185000e14dc3ea418581aa001c7ce805914560dcc75f85930f9a00641018caf0f8a0dcc81d8c8d041233620c1c42d15c50606462879d035220620bfc1e917d61094645417982fe2222069c48b01a505d64718cad1305035606a837301aa17547628c1f00b6120c30184d082db1ac40fe810f17ee2fcc5f88b5315662fd20a8cbcf04162eac20f81c081ab17540a8812501a905460a884830f661cac04f80a307f6390a0a8c0d50baa054426c83fb10ea05963958c4a82a3175406a88750f66312a077c205015e3f2a06ac007137d02f63bd8151086621f2028cbd518460474635400780be1754003848900a239f43d68f370b52096407685d51596136410a84a905ce0f6c0084051800a001c05e805101de1a9c24780d4822f041c3d486b481df0dcc00385d50912307c26c40d590321e746c388ae80a3001c244805101a70aec53640bd800e0236244808d0179001e2ea800701a6035407781f481ab17540698007022e049406a8004824b14dc56840d3800e045c0ba80050baa164c515903b01be04945cf86b101a60cfc0fe8c8b02ca31d2092c77b175e08244528baa81bf022c06ac8190f3a0494462400782ea035400382b90baa37fc3d98a2b042605b429b81790b51001e06a8e7d0572045c0ba80050baa37fc04d8033046e08e47f380cd0d86312c00380df06f61ea4002849f132a2e0206fc6c30b52164406f83a71bc5037e24f809b1bfe0ecc166899519661ac45c040078dea037c2d48591000d053e219843913b5035673e82b90baa3cdc71380a90b52053c6ff80d51255053e6fc8dff14e23cfa08bc17501da17542c682bb091a392408b814f15fa39f404282f11a9630c466f414f822e1754002858d1c92053c595879c82ff0f7c4a285350d9505d681f8107091a05be0838dff0db22d720a7c8c5111a3edc457413b824a32b44ed4133826630f208bc2bb0baa06e409d816e819307141024005800a17542c885a90a6a14c408888b8800b05d44d680c90baa14dc2d4857909e6001406481070a6e05d40bf8aa1022e1e643d9887f135e204c07b814e82ff1ecc06485d50a6e16a4002810702f30ae42bc809b1a86084c03682fd0a7e2a8c7cb4175819217540ba80ef8a6e03bc2d4417582ea07d415c803b1d5e350a0bac8b901da03246ff82b91cfa1fb411c82f11b76017c4f989c90f9627aa026c04d1ff105ce098820917162e7c0908b7881931fc44c580c902e607f47ce805b172a026c1b980a1019608146578123023e2f8a0b9c0c913163e7402d8e3706e6028410281fd17522eac1b18ba482230ae401940c9800a175447f87ef10c63784329862501ee262c4e5844901d604a44f68373034606a44d7848509b227d2028c1bf1b75001602880050192044400285d50b1a16a42bb85911aea26ba088c0050baa04442d48591117504460288005019314dc29a89f880a30aec0b98f5d022203b42ea858d082639a40648e3700b20b9c260801717bd0016028800502230aec0194051800a1754088857b0b5201442458a5a80a304442c082bb0baa001427d857b0b5214ec0dc898b0f320ff445b87a303fa113c0284111800a03b402f8799057604444c5852709f6163445581fd089203ec0b78bd71756167c0f04111800a38da028ccb508520322002c00500a214dc45c40519bfe00142ea85a90af201440dd87b30d8613d445c4051800a014470f8a49019e1b44170807d1bc901462ea85a90af2001402f8f9502ea033402886d100fa04420bac09b0e561b0c27a87ed139203ec0a7c52517ae2e0c0908b96800b13ec15d80ed1bfe026c0bc814f1f2a05f40bf82f1019a084c6c5817502d61b0c24f811b000e14942a28004800f001c132417f89f637fc07186d10f6615242928545197a32441048ce082fb0aec17382e502ea05ac551900a829f026c27d8dff01c6053c70f86d91492028c05980cf1caa0b8465b8f311fc20d4c06b8cb30a4a244c5768545045e30a20bcc4fb1bfe038c2ea853707120dec26981791c3e292446e82bf1a5105e602f8a711bfe26840fe817901f61f520bccba9001a2e9c5a08ba482ef37fc395823882e70aec0b7c5b914d905b611c803b0a51059e705861e81db03b463480430406081400c8fe482cb0d3c1a880251a4d03b62ea8d890b5a15e4634816702ca05b429b80ed02de032c0668d5d118d05be11084f681db05bc2ea8d8918d203b40b2816d0a6e16b42bc857d131605dc15f82c502e624b20bbcae1130505be634816f13fd05ce1598b1d05f20bec068822709ed05be1f585d51b12059c0b6853702de10d436a82bf0a86343417f8a8282df10d4739416d80be059c0768c691e06277a0b2c1650baa3624634816d0a6e232a0b6c16502ce31a44638c6902ca22840b2831b18d222ec1f584411161059615c85d502ca36220b3c05f01da31a42ea8d890b5a16340b3816d137a26bc4538537057225d450a842f01d626ca0b6c05f18d217542d687ad117632b43cf416793461eb445840ed80be03b42ea85ad0aee31a42c686b102ce35d4468416781da31a44d180fb0fad059654084cd060103b607685d518d2053c021815d05721dea076c0ed0baa31a40b2804302ba0ae440841658baa)))) (q (q (ReplayFast.packedGroup 6 0x2eec5cc820b1fce0002040c04b100e21246b687a90a562eea006cdff00ce09bc029803900321b0c032804b01022eec5cc8bb3001a2edc50f820b09f6000459b8bb50a22156c5de40819bfe019c137805300ca044404280810f51021602588491381019e15c823880cb09bc10986c309f1012e15c85d51c2a38842bc804b00ca0c0476f826f0002026c109805309e600e4105818d18722f9c08e8b9880cb012c71085d5057217940ae87b300ca0bac000820b0e91019606582b902ed018e0318e9519a5018e2ad8b448097004c00280630bd633e406582b90baa1794607804b1c4205743d986d91bfe016c539800119062eec58f8b7306f234440e880d91a0629dc1828a6880c70ae42ea85e5181e0b641808c5b04de05ec6ff805316e600a401c8bbb023a18fa030c4850b91012668d85011a01004e0098db70eea012402f86e30c6a018c03080650ec21cb2032c0550eb5012603180130dc61adc32f863500ce018439e8065008e1cbc39a82a3155a2a94398871700921ce2032c6e30c9e07ac775872e802703e4009872f021a004c03180610e0e069c07b81590c7219bc711401381ce004c086808513b61dac031806700c22a9435d863b155a017a009c0850026018c033876d08e21da2009c7750d7619943bc85d30026053c047806300ca1d54566874d056a2cfc3ad410d80261cb2073c0850026023c086871b01ce1c92086c08500c6019c0868aab0c66373423687450ebe03f47ad410d810a023c031806700c21cfc3a9846d0d7618ec5568750810b023c042801300c60184032872d0e9a1d5456686630c721d8402f4085810a1d6a07cc08f0ea9021604787550ef21214009814f056a3cb4042872d0ee206ac55586330c7618e46b386cf0cde173417184b8810b12143bc8013029e0ad47968771092a1da2009c779011e004c04240e78586018c033846d1cc63e7a042c08500fa0214073806300ca1ccc150873081cf021439d84950e6d02163ad80550ee9004e07c8c6f00ce018403285b50b661ddc0098a3101ce28e2009c777025e16cc2da80851c4a04340098225002202bc1cf410d8eee07e4033806514ca2b4c3668a2f15b103e62e9806700c2019407c87771c8e28c45698e251bf628bc71840f99eba0adc39a872f0e0e03ec0928730811f023c3bc800508b2034c07c40e79e66039a07cc08f0ef203e402f814f021a04c408b410d80c6018438b8707021a1cda0a7c14b0eed04c62448f36822f018c030871f0e161d5c086cd41155903e603180610e821c340af8720811f03e4086808f0e2a043407c808f0ede1d1c3b180fb088a2af2047c11702621c340988067011e1d72099c45d000904c602f806700c62a9435d86650d721a7c002842b157a17542c68a9f01fa0a8c38487051c921c2a08bc1170ec9049633082a2822f1c443a28cad0ebd043607c87730ed61d9c002842b00c61264698871281f31de407c871301f217542c6810d08261c12086c05f0e1a018c03080fd155a18dc34f8ae90e1d03e62ea858d021a104c08b80f90e321a9439140f980c601840d480f902b618dc34f8ae902c21d0a08bc06300c2017c0af8726821b276c2ea858d00c21d040b084130e4104165298a4b0abe2962076c05f1cb21eda06fc1dd0461035673b8238817b0a1c02f4077804e3e048094051916627743d040419ca201f2004ca4d149e1722003c1d70081001602880d50baa00240828dff00b2016c60f8017013e001415d8d8b00662f7a002c5d50012001404d805101aa022c00387d500ee037c05e40778baa0024082811080a3175400481051c6d0026076800501aa00240a7809b1bfe04941788e19149201dc6c58133093e01440fe87f280ef03b409280cd00a6006c00280d50012053c0c181650d860b945248e1904260bc404d8dff000e1754086805100ee0dd412c81170f52054203bc5d501da001400380d51bfe026c004814f024a0b9470c8a49019a1b0c0c1816500a6006c086802905e20d540988fdb158a1ea40068bd314c201da098c5d501da001400380d51bfe026c004814f024a0b9470c8a49019a1b0c0c1816500a6006c08682f1030904360bc8c1d15de05b45ec800d16fe2f4c5e48bcb178a093c0864125800a0354004814f013637fc00385d5024a387c02986c30e56006400d8203026205e460e817d04fa05b40b98baa82fb035409885d5093e16342094131800a001c06a8009029e060c09280530032080c39581e902ca12544dc412581da001406a8009029e060c6ff85d50142028c06780cb196e3954102812502fe05f4098800501aa00240a7809b1bfe001c6fc833906a606160b68a61137105f604f80a111ba05f403e82d682ff3f8461881318a6e2bb2092c0a1040a03540028cb70012053c0c185d503d204c40838fe11dca04944ca4131800a0354004814f1caa033c0988a7115d904c60508205000a0354004814f196e395406580cf030604c41bd8aec8263312c00280d50012053c0f4809b1bfe001c0bf8131041226e461e84b11969060e04d8dff1f3a016471b805b145640ec1b98c1f1d7e006465b813100a2080c0bf82091a3e0702004c007031e062c00380d503060f9c0c2800902ca1f52004c0a1019632dc72a820500121ffc0fe85451979059636181648307062c0c280050136035400385d50306063c0c88d571842) (q (ReplayFast.packedGroup 6 0x21ac0428015012601c44b340af802a259a038c279002a06ac1618f191eb610347b181a50dbe0a0c079866b0cda19a424b81eb0cb6359c5648e970a8e15642ab812f0166030403880af056a08dc11c821904e902be45e8fe9117d024e00a88db11fa3cba042c01505ba284a040c003167501ce0a3893a80cf03dc07d8850802b019c00a8a0f002a019c461801500ce26dc00a8067121a21b403681391412275c7a989f080db03f44eb406780be019c295807280cf01b40338139012501ce42481eb170e239a036c881115a27743cd40678a56241c13c80d8802b017c4f7801513a232b43fb40158006005402f806710a21f7413c8de10c9a194405f899f126a12243564067802a017c0398139195a1e6a00ac133000a1164042805f0102019c00a80050856102420e869d0d8e1a6c6b384951e823caa033c00508b2017c0408085085627a442e87e9035200d603380dc802b32b43fa400f803636ca004c4dd0069000e6ff85c3015e17140b7806d0772002400185bd002a163c2c68e0108a2032c0828177001e372c0df878e80db026c03680150012170c2c785c50b7a16341c483751eae287c58a8a7514320732057c06d0012000c2c7858d070a0dc41bf8f57143e02ba036c0d10cb2163c2c68a97133603447d28061002a170c2c785c50b7a163458681cd06b201b458a89c11cd214b2068c061002a163c2c6816701a22a5c4cd8b0d06c62c8a0b3c00900c200542c7858d152e3d5c4cb8b1506ba2c8a00ac58f0b1a00542a080150b1a0e2c14b8af8802b00240018175002a05a45944015870e00240b3800906f200520bac58d08c2163c2c6899b164d05a6573855d164d059e00180af965a2bac2af8b22801302bc004406d887620a202bc9db0f0e017a004c00315ba015c0b3816915f600241c3806c8013002457c41698b1a0e2c2288af882cf015c0b38afb0b4205a409a8af282d32bd4030816906ae2bc20b4c5c30b1e00f41998337061a39a41da416780ae1634030816915e60d840b3416980ae163403080d115e20d9c0b3c45b15f103462c786e680af163c02b8af501a201840b3836506be2bc43738af282cf03442c7858d0b2d034602b8af50a86170c2de858d01a22bec1bd838b070a2bcc57c84cf15e2123c3728807156637fc51a40d180062b7402b806d8aca2bd202bc58f0ae615bc2c6805707120dd457d819100ae0e2457d800315ba1b5c1078aa680af163c2c68864803f0d8c03040158b1e15cc2b7858d0a26287a001c01f0006044c00185730ade00540368f730036360a00ac0570006163c2c68b250a7a2c547348605151e005202bc00300c2163c2c680d10a7a265c066903d1cd2181402b8b0d00360d3c58a801506b229cc59340d180da000c2b9856f0a2a3d5c066805700360d2a036c003152d007e001858f0b1a266a00ac0610b86163c5918357161a0ccc7178825007a3712001c003002a01b400f8069152a35ca004c58f0b1a10c46f789fc8007002400180d105e2059a068c0d114c5000e00480030b8616341098a811d820dec1c48dff077205a40ba82f11d122be20bac58d05320a5448889d915f105a62c68849100d00262e185c5001237fc5ae4009820e170c2e285bd0b1a05a414b800882d3163c3d44003800602bc0c74003800629ec0b482f1036e059a0b4c00314f605d400680af8b1a0a5a001c58d019a163c4678003016209d40578297001902be2c688070b86163c2b9856f0b8a16f41788afb143e24544f1834901f6146400481690131000e2b9856f015e09b400181848323146450f418f8a562bea0b3c5c30b1e17142de810702cd06162ba85c50b1a0954128825705561bbc4e38b0882eb163c2c688ce82cf1ea400440bf858a3742054c2c304f21024142864d0ca60a34350841c80c301840ba8185017e2662030c977030a26640c8805f02ce210c002842b031e0ae42ea858d015204e40308993131e261424980fd15be3a2a0b3c167032334a4161895282cf06142c685d5031e059c6ba897682c713ec0b1418f966621ec44887cd113e0614002858d1316117477089890d46221c32a85b509aa20320c5c1fd0086169c5d641899dd209343804175931605d43e64185933a0614451899912ee04e416e4185914626644ce899312ee0154421817d1309060e15d81b882ff3da4439417d9e9a017a0bcc05f1c9624ca0b9c8c9088622ca0b6c81b00bd059615d8b3917b505862cd805e82bf107c613415b866227fc0ad8c16825f0624097415b995232aa0acc5310b2238220a8c4ab106623643dc813b12b5053e4a789cc827312240548eb6809b28ac7ce84f68027004c026413180260a3a097c013160d049612f825305ed045e691862e821b14dc19584f10af216ba07cd03b0272335a073c1a710b90216042882a81b3274443380fd1bb1024e503886b1e9a2752047ca0b1b8e280a042c7a701022174656878481031f74428813b138901ce4d487d1195a267a033c0fb0a9d013e18783170a3900b675f805b0196316c0668cd1019e34440598e6916e6340c02783bf00b238dc7ce8029177633e47038c050f9a00b41348072801b012c15c800d1826084c36b85d70002117c2288df31a79019606a8244801b0ae46ff806704de014c01c86c300ca09b40258237001a29cc0408085011e245407d8092811f316c0918d16810b) (ReplayFast.packedGroup 6 0x2453980048097002402580b9000a06ec73d404b8012003c15d804b02161234454416180f239b206cc009185e3852036c5511a5e01e4036850e8173002405c82bb1ade175417d830104aa085c06c40b9801202e4025415f8716012a06ccec320d1034e00480d3020e001422e80f11f3a2ecc75f8a73176a01845db40d380120014069845c811700242ea80d90115052e292818a825f34bc0af40b9801200142ea8ec11ab901f605c805e80231264249885e801f00240b9814b0aee38542dc8107000a058422c857f070e0e0c6ff84f1077205d4512800f1bd6384440c400f801201f42dd85d500220bf4007812e82eb1b046d4850c82e716e42dd8dff1c16363c5ae41618b7616d400485d502c1039600485910d06138474e836d0a32039478a4171800234dc7488421169904ae24c812a82db124421689e51a3905a621189fe82cf002400282cf123e31744f9412b89261faa081ce6d025503460048005038e04fc5b140bd81562492058c7ab1a1d02ae0558dd680f706f403d407f8ac2075c6a3407580e20ad411c807500fe034405e80b1020604120aacb71186e05545db4021804209fc0ed81d9032e3fea0b2c2b71dc60aba0afc15f1a0d03c6078865c82c3307c81d868500b503c60789026823b302408e8c5482bf343c2328c368213118408485aa82a30d541f6406186ae01820a7c35d00c1051e1b4806082870d84030414187d6018209ec35900c104e619f8060826710d4030413188c6105a097c4630741005623e8014820b120400a4103872e005207fc141002903e623c801481eb11cc00a40f387320052073c475002903460a18014817b105400a40b7890e005204ac483002901f62d9801480cb160c04a405d80ca01f402e8b1280fb13f4274406582be2c4c2108d5080bb070421084ff1a9d01561c68b5f00c10026004805f04f228044f38cdb100d01467728014809f151450e40479cd2181403240419b26218201fc26b1135002601f8009008214cc0284041887e07ac0b0400980122344004804f008200fc02a805d10f205f450d4009809e011c020803f00fa015402e805f13ba00246e180b680fb370c447404f808e00fc29585990dc6193c0274047807e14ac03e80bd00aa011c0f58b8700bd02f629580410b321b8c32780bd00be27740bf80098a56166437086511ace110c7a48f4d01fe03d443c85450b3607f413c81e703da0024098407d808201f4295817302d902f6459803f00ba01544d2405d8a9227942ca8107052e19745de404f808e07ac0bc404185ba013c020852b00ba223c02f87c31e510176027803f0b6a0acc5ab88a8809f010429585990dc6193c01f82dd0272011c0f589a5017a017c07e884c8083034416e403f807e14ac2cc86e310ee278402f869d171227ea01fc2dd01a2233429585990dc6285c020801513c200fc4df404185ba285c073894d009e0afc7d780410b1228746168ac0809f35a44fd4041827a01747d78d59008240bc2c4857d0b0e1bd40ff8ac1068e013c24d8d7d18d9039e29585990dc2359c47589fa81bf2d94053403f888600fa06ec47b0029036606c8883057616d46ff8dfd1aed036610985b90b6616dc2da82bb0f660bf46ff816481a337fc6cb8fe11f29030622c8004817f10bc03040838912020a059ccf719e6119461a40af857a3e3a001c00301bd02560018a2c8127000c724408f80062aba045c0031ae9021600186568107000c6d5408180060792039c0030b91019e001858a80a3019c023807300aa014402f407380ce01842ca851b06360b74023852b00be01cc42c88b3027211344ed8147029d01ce29585990dd21a2416e8047088e253c40d813910e60fac1b54071890a0052036c9af021e1f5a033c5950a8201842978595052e00b201ac1711899005650688c1002a01544da4015806a1e143d387dd002a1ef402f80a90fd100d643580351e3202ba01ac0af006a208447881a708962aa201ac03500c201b400a806708b201cc03889650a6e0fd444940718102069c01a806100da019c6e38f19058601c2040c81500e700d4030806d00ce00540818867002a01b401a80611b8e01cc46d8909034e0b0c36f4073802a01b401a80610206174c255808f12ca06244a180811361019e00a886d12d23c64486403580ce01cc00a803511b624340d38453155100d603387a700e60d5400a808512d2020c4eb81a700690216229863100cf01cc410886d08a6019c78e885080e701cc0458869002a20dc042835500da217421e8c5f067e33fc291826b01f1022e039808500da174c045886680e7041c039808500da174c1aa8015012611244ae89f7126a267c04088ac812739a402c805b183e3b1453e8017013e4032042c07300da174c00a8085012602540d3895d1312248444b808112a902564338847011a01b2049c01501ce257a042c015020e01cc03380850b4e0d5460f83731d7e2e5c04a8b92810b0d545c681c3099617ac6d38ebd1d1901ce47d801511b620840d388f100e63f4c709407391e21e9c224812880e31b7c484406d940e01c400a806d11b620dc490815101fa3edc4af406d940e01c4036882111a6031c47d406d80e2281c43581ab010a01b4039894880db0b0457f809305be01b2049c52b142502160d589470ad609ec160818915fe0a0c07e81eb13d63fa44e94071940e))) (q (q (ReplayFast.packedGroup 6 0x396a069c0051239032600285a2818f16c400440c18d06002205dc459001102e66c48008816f174c00440b18b3a002204ac5910011024e002895c812300144ab408f800a0b3a046c00504e9022e00281c6810f00143df40858a6a0022041c00504e101be29b800880d716ac00440658b5e0022030c5ad0011012e002813e80830af4039403d801229e4050803d062608142988e80806729e40518a3e80630014148402f800a045a014c00512c1009604a84ce802f002401280170a6a00a200bcd11000a005c63f820f0416332c4a58000802f0024012802f0a6a1a0c1bc86d70012009429a80e51bf230c42c8801700d62bdc28c8585010900be0178009004a00a4688402f800a005c55a8b67000208346658a7b0065005e0048025005e010400b80298a6e001401481451006332c2a284c91a25005e00b802f0062344402582b50562081c000820d0416332c76a8c7e806334446cd8029004a161c018853f031900be00480250b22371c29a85ab005e16fc0308589002a02ac6fa806480c300242c880250a6a16ac2df8dc7005e00a4018804b1cf20ac403085851fce04da030c015020a0f6c3174017800a012c1408017005200c473c8e5b00a5012e00280290c162aea023c04703e900960128d0d009601bc67e404b972a002402580250b2216b42df85c114d9012e0048005004a012c62a80610b2217442d685d3027d0186002804b18aa0094686802900be0184083812d176e3bb43c3406f827a3e7467a4061800a00940148c5f19fa041c0438bb68097001400480251a1a071c0e185d30b5a16441a88cfd027a01bc67a402588ba00a40124041805200c2017c029025602c2014c02f18aa00a46868121024630240a48bb680530104014802f107a012c08e8bb700723f84798810700a6038405183f7196e04bc028404b800a00a46ff802f18aa052455a8bb702d6055403e81ad01210106017804080530024017802908b2010671b805900b62edc00b809f022a0472017c009000a032c36c8571183e1ecc0298bb7181231fc00c811f1a1a11641c58f071a2207fc1058000805334340148bb70292302409086d918a900a6091811f18aa15c46044025800a00242e98031005e2edc01485ad0b6216440208ccb004a14dc0a24041800a29ec76f8119006729ac71c4031800a1e4c528402f820e122c15e816e8053002422c8025895639a460f805900b62dc462a80170052027c0ab880b022a05ec604400f804a3e0410d86f6801b00144ae800d001e10344ed400f801200144ae82c3001e23cc0ac8d2911e9003e007800512ba3c643f0400f800a00240ac800512ba09ac4f28f6e801b00144ae826b11de152c3ed4005801200bc002800d0b4e003c018804b0baa0aec0dc89a480630024020800508ba0024017805f00c200cc07b88450082012c018807104f2276c00680050b4e318404580ba8067002402f8279001a0184025802f0082276c00285a70106211401885c700e220440198c61109e022e26d814c81070024030802f0082276c002805f085606a46f086530c4a04a2030c02f0fc9012e01787e10012012c017804113b6017c2ea89c904ce04ec49b809310a9012e01789a08083010401787cf00120304088800901e20014017805f0856372432988ab0c4a302a020c009011a0024002800d0b4e003c041802f115d00c60048005001a169c0078030805f0104017805f01f61f62020c02f00be03ec020808b0be101060048005001a169c00785d50ef6060c3ce402f805e0024002800d0b4e003c02f842b01d622a403880319216042a017c009000a00342d3800f00be10ac79b80eb00e21f64004800d000a169c0078f370856017c07580b7020e01c465689ad1f2600bc101814b138500be0048031001200bc002400d8082012c00686b101e20324021400d811e00240258107018e2ed40028041003603040308425177232dc13e8b8d07160e0c395800d01b20602047c009000a02e40478061081210ac20e86a30c4e049a064c0410096032409240c780120014020804b020e0de400d40b98012018404784090082012c02f80050856175420e86a30caa03b4159815d00023da43c5408f8012012c0838041000a023c060801a811f023c0258061020e276c24a8bb9015601043f182050085023e00480610096041c0208005003603044ed808f092a2ee2047c009000a01040258107003603044ed80ab04fa08145c681a90171018603082b9011d018603088aa8177017c3ed80f7109d0186025805f02a6002402080d313fe012c08380610a6e14945dd40618012034c002815f1171006e7ce8a7300b601645d98bb70146006c030834d176902e6020804b0086215a047c009008217540b189fe808300241e7808f0172383c025805f0082031c05d8141142e040449889ad13121f5205dc0091c42012c002842b020e02ea063c93710aa268408089db018e2722020c00900be023c707804b01e2010406d80fd13b6031c49b40db8012012c7078876811f0024707804b00be208c0048e0f079e036c0478111115d023e004805f1c1e16d4002842b0baa372407586530d4210742048173118a023c4dc41738012025479b88b881b7036c363864f1b92017a06dc0091c1e0f3c0a08005085612d4004849301b601c44df408f80e2023a020c04100bd049609282048173) (ReplayFast.packedGroup 6 0x1bc0018dff16da377411984d9042a133c0658b21002600442b880988023005c0268007000200544928b4702a2004434940158432042a009c1210bd100461638012800b37fc026800b00de00141bd80bd071e00840238389002e000c6ee801502922ad406d816b020a248c3d5886f0022031200ac033001e15240238b4b084626b2002c04d00160e141c48003000a37741dc4005809a002c01080470712005c1c2837b00de000c05380070002003c01b804500aa08b402e804f0432019c00a806900be0014081817113e501a6256816d1d2227fa00ac5b500e200541d8807301fe03cc03a40678f5600bc03883b1094a03cc3e4404f808e023c027405d801e152202ac047001e08c415a8549011e003c027c04f01c5011601b8021008e01340058389002e0e141bd806f0006001c0a4874b156a01142be80b100aa0ac40478dcf023e04cc06940558af215dc55a80a7001e08b403983ad00e20c643d580b30a921eac2be8ab5008e01740cd82ad00a901763d5857d008e044406480559dfe059c20c816d13b50116053800f00c216dc2df8d470762020437a804509d6019a022c04701d223dc013811501e606747c38eff0832276c0b689c88043000c2bd80610b820292005c003000e400a001c04d001e001c00180b900ca031c2df85c10af615f42bc8055059a196443881d901aa0114714833b07de00840058549011e052c06e816119d500860ec86f7004200bc06e4055801e000c05c85c11bce00345e680c7008e01942be803b009a001c768809b1bfe1ecc72a80d9196e056c06a807900ba025c7a281f713fe0b2c21c8124808b003c003854900f2270a006c0650af202e42df800f00aa13c47ed83b1137d000e01d804d001e01bc1bd8389070a037c6fc8c3103ee076403485b70b7e170405b80b10006035402380c300fe0ec42698045026203e407a80770a92023c0068f8680ff005c003800f017a02240988549013a334c0468d1d00fe02ac073814080d300ec0348052813333a46728b6f19c62d44601400d9dfe1064069800c80ff023c086890e80d301341c2803b00de30c41c4837b013e028c06180cb022a14a405784d9094e0342026c00f00d200b405b80c700c214ec2bc804c80d303dc302903d00c202e42bc84f70a75003e04a80c1010a018407b811c800f01fc7f38099001e02540948061000e351a007c07f01323f9c034820308522d9c0778fd91fc600646a3800f0172038c02780cf19d1038e67280cf821601bc734404f819e013c73440cf99de033c6084099825604b437d407f9fce038c04a812900c2170404c807e826712cc62784191719047604a80c1010a018407ec0b70059033e211811c817f02fc02380b900ca16fc2bd800b07be3f34067409d800200b405f8047013a0dbc0198503019f27fc50d842d13c902762af8cbf198a02740ea40bd81fa02f460e8403147a033c68440bd808e00b405f803301fa04cc00b8143028e000411f8155196e054c68580bd07b604d42538187033a30420aac5491a39051e0a380ab04c234720a3c0bf0409050e00b8047005a02fc01980fd0abe04ca09ec0ab04be33aa09acc5918a602ac1ed862f094e31340ce8be5040a0a2400041339992333c1ed8cb7183a02f40a9862f094e005c61f8cd319860674127818717f103f6019802d017e011c20f89ff011a024400b8403150a354a048c4ad135502360198047083e0232019c02d198e00cc0488016819f033c70e4091812202fe04280c08123100c5428d05071215746814033998e00b42b2855f1a0634140428548805b011c05f83fd002e051c0a7802d01fa13340198133198e12cc135809081fb011c05f83fd002e051c016814f003e33c466281350abe055205fce69008e3e7409e80bf029e03f417f8016827b181c6ed40fd9cd2053c09e8143002e33e467b8cc5019e180420f8405027e0f446ee83b6817f011c66380bf011b09ac0144047811a025406080610b7e011c07e8b4911f2005a07ec08d0182021404a806101ef04b406686051cd204da023c047019a03da023c08d0182142c000809500c217040428129199a011c1048c80811b03f468a8cb70156054c04681571cd5013e037804e82af32dc055903314de38f40ce82050d9103f60ab8549091e03f412a8a8282af055c2a4815d040e333401f86d70466351c01b81590171057666680011002083401d8d1702b320c473541578a921e22092cc0d18b234042118124827304e467f41559a32007c67d40c58966316204bc2bf0b82025c06282ab040e01e20a9c0ab0a99053668285cb19c9052e05c8097023a0404069842d1a3233fc27e8d1680bb023c02e4093983e1342006c093001a3a0c42b413398ae053c62840bf817e04cc4ed405d82b6040408e805d196505162df85c102dd0016002896a828300140b240df800a037a01fc005007d0436002891a815b00140564009821a002209fc0051129025e04b8008818b0014062413b800a29aa09bc00517f904be00281ca825b00146f4412b800a29ea094c5d10011049e0028e9a824b00143dd41238b4a0022053c005014d04860028d22823f00143c8411d800a247a08cc0050ef9045e00287ae8223001444e410b800a2022080c0050f2d03f60028eda81ef001477840f1800a2262076c005099103ae0028fd481b700147f640d9800a)) (q (ReplayFast.packedGroup 5 0x46c0204009800e000c53980171bfe20f4000800500120e2c00d8c1b00be1f1407d84ed00f900260048019040600ec8014009800629cc00b800500b2014c1c583790142027c0518205094e154403c89ff116a018c1974007800629cc00b8dff107a00040028e3700721b641c5837900a63f842838f310142028c65b80d701c201441018e3500d90006002800b001201bc045810701ca00045dd8b8d0a4a02b2000c08b0d62015c0fe8001085208140038c4d01d604f2005c005020e1ea4045804b1719002622e8002800b02dc00481230016001402f80870fda02a43f04005800a041c0058b7b001a043c1618028801b002c0018009017602dc0848005020e2ec406c8e7a8017002405b8123000a1ea2004c003000a002435880bb008639a410386d7022608cc3bd40098006001408380bb0035001e161811900bd00162458003017629cc60f8e6900b620f45368e371836036403d82b7021a00d43ca4003809a0014063806f00062332002c04d000a0e24023804d001e001405c80650b8215f4004800d067a107c0088001000e0f540178a6f02a620e40ce800a800f001c0078003009200fc66740118012011c006841f0846003c1028fe301563032006c0650afa02e42e0800f001a0814101842901de3f6459a80ab185605340858d2a801b00340008011041a340a008c00f059a0012006c007001e00340024009800e003c002800313fe04fc6688009001b0b346634009800e003c28084fd00023f6466940078006020a002c003000a0254060808500c2020c07e4005800a000c00380830059001e0028003000e2e3c3758aa10076207c0134007800a000c0418007199a200409f803f01de04e2003c017000a001c0a7801f001233c449780928013031c002802316c200f400040079902053c00f8c7d1ba631ea002c005018e01bc00480070021002600188b8800f02dc24784990049001600b800d0006020c023800700de002403280bd006615e4193838f000a1b5c000854900f200fc66780bf19a5001e003801180063cbc078400d8006020c077800d06a61bac1bd9002801b0f7c090800d00de01942bc8bcd09e10036023800301e2231416184ad19d5001e0018047095a2312002c41f0121000e026800f000e000c095812d01da033409d8ed71bfe0014006800b0dee15f413f806100ca04dc0378244801b000c026812d001e0fcc1bd82cd0019002e000800b020201e4037810a8017300c7d88ce502d233a2002cdff00060334096812b1dae04ec003800102922ad42b8811502d6248c00e8117198231345d88b6f016a00ac2fe4003800a02dc255804d00160e2400b838506f6) (ReplayFast.packedGroup 1 0x18809b0006001422e80050002001c04a808500d637fc0a28126800f00040028dff000e049c00482131b6604bc066812d0256020c705816b1dae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24377 : (runProg 6 (evenMask 217) (s24377,get4 s24377 0) p24377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h46 h54 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s24377 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4887 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5812 u53 53) u107 107) u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z2079 u120 120),Z7244,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3382⟩,⟨⟨Z291,(R (R Z5200 u22 22) u90 90),Z291,Z291⟩,⟨(R u121 Z1280 121),Z6252,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2346,(R Z7527 u28 28),Z2346,Z2346⟩,Z3644⟩,⟨⟨Z462,(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),Z462,Z462⟩,⟨Z1658,Z6580,Z1658,Z1658⟩,⟨Z2623,(R Z7751 u28 28),Z2623,Z2623⟩,Z3886⟩,⟨⟨(R u7 Z716 7),(R (R Z5666 u50 50) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1858,Z7050,Z1858,Z1858⟩,(R u121 Z2959 121),(R (R Z4741 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4944 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1073 u117 117),(R (R (R Z5858 u50 50) u53 53) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2196,Z7285,Z2196,Z2196⟩,Z3430⟩,⟨⟨(R u71 Z321 71),(R Z5253 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6340,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),(R Z7593 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3713⟩,⟨⟨Z553,Z5513,Z553,Z553⟩,⟨(R Z1736 u50 50),Z6680,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u56 Z2671 56),Z7769,(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R Z4083 u106 106)⟩,⟨⟨Z754,(R (R (R Z5711 u38 38) u50 50) u106 106),Z754,Z754⟩,⟨(R Z1922 u117 117),(R Z7097 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3114,(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4992 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),Z6108,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2253,Z7436,Z2253,Z2253⟩,Z3471⟩,⟨⟨(R Z360 u4 4),(R (R (R Z5288 u22 22) u53 53) u117 117),(R Z360 u4 4),(R Z360 u4 4)⟩,⟨(R u63 Z1557 63),Z6428,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2487,(R Z7643 u28 28),Z2487,Z2487⟩,Z3754⟩,⟨⟨Z641,Z5559,Z641,Z641⟩,⟨Z1787,Z6892,Z1787,Z1787⟩,⟨(R (R Z2718 u84 84) u120 120),Z7801,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨Z804,(R (R Z5741 u38 38) u50 50),Z804,Z804⟩,⟨(R u7 Z1986 7),Z7138,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3203 126),(R Z4833 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5023 u50 50) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),Z6180,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z7458,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3593⟩,⟨⟨(R u65 Z418 65),(R (R Z5353 u90 90) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6508,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z7732,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3858⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5621 u53 53) u107 107) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1826,Z6935,Z1826,Z1826⟩,⟨(R u56 (R u54 Z2890 54) 56),Z7852,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R (R (R Z4575 u53 53) u106 106) u117 117)⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2022 71),(R Z7178 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3320,(R (R (R Z4862 u50 50) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4921 u22 22) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z971 20),Z5821,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u57 Z2086 57),(R Z7252 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3388⟩,⟨⟨Z295,(R (R Z5224 u22 22) u38 38),Z295,Z295⟩,⟨(R u27 Z1358 27),Z6272,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u126 Z2388 126),Z7534,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3656⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z5392 u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u1 Z1672 1),Z6598,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,(R Z7756 u28 28),Z2645,Z2645⟩,(R Z3995 u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z5673 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u68 Z1863 68),Z7064,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2963 121),(R (R Z4745 u50 50) u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4950 u90 90),Z35,Z35⟩,⟨Z1105,Z6040,Z1105,Z1105⟩,⟨(R Z2212 u59 59),Z7292,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3441⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1490,Z6368,Z1490,Z1490⟩,⟨(R (R Z2453 u107 107) u127 127),Z7598,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3719⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z5517 u53 53) u117 117),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1744,Z6698,Z1744,Z1744⟩,⟨(R u56 Z2683 56),Z7778,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z4099 u50 50)⟩,⟨⟨Z771,(R (R Z5717 u38 38) u107 107),Z771,Z771⟩,⟨Z1954,Z7102,Z1954,Z1954⟩,Z3118,(R (R (R Z4793 u50 50) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5006 u38 38) u50 50),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),Z6124,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2257,Z7442,Z2257,Z2257⟩,Z3524⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1581,Z6444,Z1581,Z1581⟩,⟨Z2495,(R Z7691 u28 28),Z2495,Z2495⟩,Z3760⟩,⟨⟨Z649,Z5564,Z649,Z649⟩,⟨Z1797,Z6896,Z1797,Z1797⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7822,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4393⟩,⟨⟨Z808,(R (R (R Z5755 u50 50) u106 106) u107 107),Z808,Z808⟩,⟨(R u7 Z1993 7),Z7148,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R Z3210 u118 118) 126),(R (R Z4840 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5031,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z6196 u28 28),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7482,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3614⟩,⟨⟨(R u65 Z427 65),(R (R Z5368 u38 38) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1639,Z6524,Z1639,Z1639⟩,⟨(R u121 Z2548 121),(R Z7737 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3862⟩,⟨⟨Z689,Z5630,Z689,Z689⟩,⟨Z1835,Z6950,Z1835,Z1835⟩,(R u57 Z2946 57),(R (R (R Z4607 u53 53) u107 107) u117 117)⟩,⟨⟨Z859,(R Z5789 u107 107),Z859,Z859⟩,⟨(R u56 Z2038 56),Z7206,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3328,(R (R Z4868 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4927 u22 22) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R (R Z5828 u53 53) u117 117),Z1023,Z1023⟩,⟨(R u57 Z2102 57),(R Z7256 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3413⟩,⟨⟨(R u7 Z305 7),(R Z5235 u22 22),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z6300,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2402,Z7566,Z2402,Z2402⟩,Z3670⟩,⟨⟨Z515,(R Z5401 u90 90),Z515,Z515⟩,⟨(R u65 Z1700 65),Z6636,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R Z7761 u28 28),Z2658,Z2658⟩,(R Z4019 u76 76)⟩,⟨⟨(R u71 Z739 71),Z5685,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1893 u38 38),Z7075,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z3046 121),(R (R (R Z4768 u22 22) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4975 u53 53) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1124 u118 118),Z6056,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2245,Z7303,Z2245,Z2245⟩,Z3449⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5272 u22 22) u106 106),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1498,Z6400,Z1498,Z1498⟩,⟨Z2463,Z7614,Z2463,Z2463⟩,Z3727⟩,⟨⟨Z620,(R (R Z5536 u38 38) u50 50),Z620,Z620⟩,⟨Z1757,Z6884,Z1757,Z1757⟩,⟨Z2694,Z7787,Z2694,Z2694⟩,(R Z4199 u22 22)⟩,⟨⟨Z780,(R (R Z5726 u38 38) u50 50),Z780,Z780⟩,⟨(R Z1971 u118 118),(R Z7128 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3123,(R Z4813 u76 76)⟩⟩,⟨⟨⟨(R u68 Z180 68),(R Z5013 u106 106),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u71 Z1158 71),Z6136,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2261,(R Z7446 u28 28),Z2261,Z2261⟩,Z3566⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6468,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2502,(R Z7695 u28 28),Z2502,Z2502⟩,Z3784⟩,⟨⟨Z653,(R Z5588 u106 106),Z653,Z653⟩,⟨(R (R Z1816 u67 67) u107 107),Z6900,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7829,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4431 u106 106)⟩,⟨⟨(R u1 Z814 1),(R (R Z5762 u50 50) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2007 71),Z7159,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R Z4851 u38 38) u76 76)⟩⟩,⟨⟨⟨Z247,Z5037,Z247,Z247⟩,⟨(R (R Z1230 u84 84) u120 120),Z6216,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2321 u61 61),Z7488,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3619⟩,⟨⟨Z440,(R (R Z5374 u90 90) u106 106),Z440,Z440⟩,⟨Z1649,(R Z6538 u28 28),Z1649,Z1649⟩,⟨(R Z2607 u118 118),(R Z7741 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3868⟩,⟨⟨Z702,(R (R Z5643 u53 53) u117 117),Z702,Z702⟩,⟨(R u68 Z1848 68),(R Z6996 u28 28),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2950 121),(R (R Z4659 u53 53) u117 117)⟩,⟨⟨Z909,(R Z5794 u107 107),Z909,Z909⟩,⟨Z2058,Z7219,Z2058,Z2058⟩,Z3337,(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4931 u22 22) u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1051,(R Z5841 u50 50),Z1051,Z1051⟩,⟨Z2151,Z7263,Z2151,Z2151⟩,Z3422⟩,⟨⟨(R u7 Z316 7),(R (R Z5241 u22 22) u50 50),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6316,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u63 Z2413 63),(R Z7589 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3696⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R Z5413 u53 53) u90 90) u117 117),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨Z1706,Z6652,Z1706,Z1706⟩,⟨Z2663,(R Z7765 u28 28),Z2663,Z2663⟩,(R Z4059 u90 90)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5694 u50 50) u53 53) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1902,(R Z7085 u28 28),Z1902,Z1902⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R Z4775 u22 22) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4985 u50 50),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1128 u118 118),Z6080,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2249,(R Z7401 u28 28),Z2249,Z2249⟩,Z3456⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1541 126),(R Z6412 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7630,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3737⟩,⟨⟨Z631,(R (R (R Z5547 u53 53) u106 106) u117 117),Z631,Z631⟩,⟨(R Z1763 u106 106),Z6888,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7792,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4223 u22 22)⟩,⟨⟨Z788,(R (R Z5732 u38 38) u50 50),Z788,Z788⟩,⟨(R Z1976 u118 118),(R Z7134 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 Z3198 126),(R (R Z4828 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R Z5017 u53 53) u106 106) u117 117),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1167 71),Z6166,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2285,(R Z7450 u28 28),Z2285,Z2285⟩,Z3574⟩,⟨⟨(R u1 Z389 1),(R (R Z5342 u90 90) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1606,Z6484,Z1606,Z1606⟩,⟨Z2506,Z7723,Z2506,Z2506⟩,Z3830⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5604 u38 38) u53 53) u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1820,Z6919,Z1820,Z1820⟩,⟨(R u56 (R u54 Z2882 54) 56),Z7845,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R Z4524 u38 38)⟩,⟨⟨(R u65 Z843 65),(R (R Z5768 u50 50) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2016 71),Z7169,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3315 u120 120) u127 127),(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5047 u53 53) u117 117),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6232,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2339,(R Z7522 u28 28),Z2339,Z2339⟩,Z3635⟩,⟨⟨Z453,(R (R Z5380 u90 90) u106 106),Z453,Z453⟩,⟨Z1654,(R Z6554 u28 28),Z1654,Z1654⟩,⟨(R Z2612 u118 118),(R Z7746 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3882⟩,⟨⟨(R u7 Z707 7),(R Z5661 u38 38),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u68 Z1853 68),Z7039,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2955 121),(R (R Z4715 u53 53) u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5802 u50 50) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2071,(R Z7238 u28 28),Z2071,Z2071⟩,Z3375,(R (R (R Z4879 u53 53) u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4889 u50 50) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5817 u50 50),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R Z2080 u120 120),(R Z7248 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3384⟩,⟨⟨Z292,(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),Z292,Z292⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6256 u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2377 126),(R Z7529 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3645⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5388 u90 90) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1659,Z6584,Z1659,Z1659⟩,⟨Z2632,(R Z7752 u28 28),Z2632,Z2632⟩,Z3898⟩,⟨⟨(R u7 Z719 7),(R Z5667 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u68 Z1859 68),Z7051,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2960 121),(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4946 u50 50) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1074 u117 117),(R (R Z5864 u53 53) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2198,Z7287,Z2198,Z2198⟩,Z3433⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6348,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7594 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3715⟩,⟨⟨Z559,Z5514,Z559,Z559⟩,⟨(R (R Z1737 u38 38) u50 50),Z6682,(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨(R u56 Z2672 56),Z7771,(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R Z4087 u107 107)⟩,⟨⟨Z758,(R (R Z5712 u38 38) u106 106),Z758,Z758⟩,⟨(R Z1923 u117 117),Z7098,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3115,(R (R Z4787 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4998 u53 53) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),Z6112,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2254,Z7437,Z2254,Z2254⟩,Z3472⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z5290 u22 22),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z6432,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2488,(R Z7688 u28 28),Z2488,Z2488⟩,Z3756⟩,⟨⟨Z644,(R Z5560 u50 50),Z644,Z644⟩,⟨Z1788,Z6893,Z1788,Z1788⟩,⟨Z2825,Z7808,Z2825,Z2825⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5743 u38 38) u53 53) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1987 7),Z7140,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3205 126),(R (R (R Z4834 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5024 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),Z6184,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,Z7459,Z2295,Z2295⟩,Z3595⟩,⟨⟨(R u65 Z421 65),(R Z5358 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6512,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z7733 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3859⟩,⟨⟨Z680,Z5625,Z680,Z680⟩,⟨Z1829,(R Z6936 u28 28),Z1829,Z1829⟩,(R u56 (R u54 Z2894 54) 56),(R Z4583 u106 106)⟩,⟨⟨(R u65 Z853 65),(R (R Z5777 u50 50) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2023 71),Z7189,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3321,(R (R Z4863 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4924 u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z974 20),(R Z5823 u50 50),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u57 Z2089 57),(R Z7253 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3390⟩,⟨⟨Z296,(R Z5227 u22 22),Z296,Z296⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z6284,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R u126 Z2390 126),Z7548,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3661⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z5393 u53 53) u90 90) u117 117),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u65 Z1689 65),Z6600,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,(R Z7758 u28 28),Z2646,Z2646⟩,(R (R Z4007 u38 38) u76 76)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5676 u53 53) u107 107) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u68 Z1864 68),Z7068,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2964 121),(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4966,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,Z6044,Z1108,Z1108⟩,⟨Z2242,Z7294,Z2242,Z2242⟩,Z3443⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5268 u22 22) u106 106) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1495,Z6380,Z1495,Z1495⟩,⟨Z2454,Z7603,Z2454,Z2454⟩,Z3722⟩,⟨⟨Z599,Z5519,Z599,Z599⟩,⟨Z1750,Z6708,Z1750,Z1750⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7779,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,(R (R Z4105 u53 53) u117 117)⟩,⟨⟨Z774,(R (R Z5718 u38 38) u107 107),Z774,Z774⟩,⟨Z1957,Z7103,Z1957,Z1957⟩,Z3119,(R (R Z4794 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5007 u38 38),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),Z6126,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2258,Z7443,Z2258,Z2258⟩,Z3525⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z5298 u22 22) u50 50),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1582,Z6448,Z1582,Z1582⟩,⟨Z2498,(R Z7692 u28 28),Z2498,Z2498⟩,Z3762⟩,⟨⟨Z650,(R (R Z5568 u53 53) u117 117),Z650,Z650⟩,⟨(R (R Z1813 u67 67) u107 107),Z6897,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7823,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R Z4405 u53 53) u117 117)⟩,⟨⟨(R Z809 u76 76),(R (R Z5756 u106 106) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1995 7),Z7154,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 Z3231 63),(R Z4842 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5032 u53 53) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6200,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7483,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3616⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1640,Z6526,Z1640,Z1640⟩,⟨(R Z2556 u117 117),(R Z7738 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3863⟩,⟨⟨Z699,(R Z5632 u50 50),Z699,Z699⟩,⟨(R Z1844 u4 4),(R Z6961 u28 28),(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R u57 Z2947 57),Z4623⟩,⟨⟨Z864,(R (R Z5790 u50 50) u107 107),Z864,Z864⟩,⟨(R u56 Z2047 56),Z7211,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3331,(R (R Z4869 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4928 u22 22) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1044 u22 22),(R (R Z5833 u53 53) u117 117),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u121 Z2126 121),Z7258,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3415⟩,⟨⟨(R u7 Z306 7),(R (R Z5236 u22 22) u38 38),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6304,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u63 Z2404 63),(R Z7568 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3689⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R u65 Z1701 65),Z6644,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2660,(R Z7762 u28 28),Z2660,Z2660⟩,(R Z4023 u76 76)⟩,⟨⟨(R u71 Z740 71),(R (R Z5689 u53 53) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1894 u38 38) u53 53),Z7077,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R Z4771 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4981 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1125 u118 118),Z6060,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2246,(R Z7322 u28 28),Z2246,Z2246⟩,Z3451⟩,⟨⟨Z334,(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),Z334,Z334⟩,⟨(R u126 Z1530 126),Z6404,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2472,Z7615,Z2472,Z2472⟩,Z3729⟩,⟨⟨Z621,(R (R (R Z5538 u38 38) u53 53) u117 117),Z621,Z621⟩,⟨(R Z1759 u106 106),Z6885,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2695,Z7788,Z2695,Z2695⟩,(R Z4203 u22 22)⟩,⟨⟨Z782,(R Z5727 u38 38),Z782,Z782⟩,⟨(R Z1973 u118 118),(R Z7129 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4818 u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R Z5014 u106 106),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1161 71),Z6150,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2262,(R Z7447 u28 28),Z2262,Z2262⟩,Z3569⟩,⟨⟨(R u71 Z369 71),(R Z5332 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1603 u127 127),Z6472,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2503,(R Z7696 u28 28),Z2503,Z2503⟩,Z3787⟩,⟨⟨Z654,(R (R Z5594 u53 53) u117 117),Z654,Z654⟩,⟨(R (R Z1817 u67 67) u107 107),Z6904,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7830,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4439⟩,⟨⟨(R u1 Z817 1),(R Z5763 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2010 71),Z7163,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3302 126),(R (R Z4852 u38 38) u76 76)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z5038 u53 53) u117 117),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6224,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2332,(R Z7491 u28 28),Z2332,Z2332⟩,Z3620⟩,⟨⟨Z446,(R (R (R Z5376 u50 50) u90 90) u106 106),Z446,Z446⟩,⟨Z1651,(R Z6542 u28 28),Z1651,Z1651⟩,⟨(R Z2608 u118 118),(R Z7742 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3875⟩,⟨⟨Z703,(R (R Z5653 u38 38) u106 106),Z703,Z703⟩,⟨Z1849,(R Z6999 u28 28),Z1849,Z1849⟩,(R u121 Z2951 121),Z4667⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5796 u50 50) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2061,Z7220,Z2061,Z2061⟩,Z3341,(R (R Z4874 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1054,(R (R Z5843 u53 53) u117 117),Z1054,Z1054⟩,⟨(R (R Z2157 u46 46) u58 58),Z7276,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3424⟩,⟨⟨(R u7 Z317 7),(R Z5242 u22 22),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1447,Z6324,Z1447,Z1447⟩,⟨(R u63 Z2415 63),(R Z7590 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3707⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z5510 u38 38),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨Z1712,Z6656,Z1712,Z1712⟩,⟨Z2664,(R Z7766 u28 28),Z2664,Z2664⟩,Z4071⟩,⟨⟨(R u71 Z748 71),(R Z5696 u50 50),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1919,Z7086,Z1919,Z1919⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R Z4776 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4986,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1129,Z6092,Z1129,Z1129⟩,⟨Z2250,(R Z7413 u28 28),Z2250,Z2250⟩,Z3458⟩,⟨⟨(R u7 Z342 7),(R (R Z5280 u22 22) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1542 126),Z6416,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2481,Z7631,Z2481,Z2481⟩,Z3741⟩,⟨⟨Z632,(R Z5551 u107 107),Z632,Z632⟩,⟨(R Z1764 u106 106),Z6889,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7796,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4227 u22 22)⟩,⟨⟨Z798,(R Z5736 u38 38),Z798,Z798⟩,⟨Z1977,(R Z7135 u28 28),Z1977,Z1977⟩,(R u126 Z3199 126),(R (R Z4829 u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R Z5019 u106 106),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1169 71),Z6168,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z7451 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3575⟩,⟨⟨(R u1 Z392 1),(R Z5344 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1614,Z6492,Z1614,Z1614⟩,⟨Z2507,Z7727,Z2507,Z2507⟩,Z3835⟩,⟨⟨(R Z674 u46 46),(R (R Z5608 u106 106) u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1821,(R Z6922 u28 28),Z1821,Z1821⟩,⟨(R u56 Z2884 56),Z7846,(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R (R (R Z4539 u38 38) u53 53) u117 117)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5770 u53 53) u106 106) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2018 71),Z7170,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3317,(R (R (R Z4859 u76 76) u106 106) u107 107)⟩⟩,⟨⟨⟨Z287,(R (R Z5196 u22 22) u90 90),Z287,Z287⟩,⟨(R u57 Z1242 57),Z6236,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2342,(R Z7523 u28 28),Z2342,Z2342⟩,Z3637⟩,⟨⟨Z456,(R (R Z5382 u90 90) u107 107),Z456,Z456⟩,⟨Z1655,(R Z6562 u28 28),Z1655,Z1655⟩,⟨Z2613,(R Z7747 u28 28),Z2613,Z2613⟩,Z3883⟩,⟨⟨(R u7 Z710 7),(R (R Z5663 u106 106) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u68 Z1854 68),(R Z7043 u28 28),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2956 121),(R (R Z4734 u22 22) u76 76)⟩,⟨⟨(R u27 (R u20 Z919 20) 27),(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨Z2074,Z7240,Z2074,Z2074⟩,Z3376,(R Z4881 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4894 u53 53) u76 76) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z5818,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R Z2081 u120 120),(R Z7250 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3385⟩,⟨⟨Z293,(R Z5222 u22 22),Z293,Z293⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6260,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2382 126),Z7531,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3647⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5390 u90 90),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u1 Z1663 1),Z6592,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u59 59),(R Z7753 u28 28),(R Z2635 u59 59),(R Z2635 u59 59)⟩,(R Z3975 u76 76)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5668 u53 53) u106 106) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u68 Z1860 68),(R Z7058 u28 28),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2961 121),(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4947 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1075 u117 117),Z6032,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2207,Z7288,Z2207,Z2207⟩,Z3437⟩,⟨⟨(R u71 Z324 71),(R (R Z5261 u22 22) u38 38),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1485,Z6352,Z1485,Z1485⟩,⟨(R Z2451 u127 127),(R Z7595 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3716⟩,⟨⟨(R Z569 u28 28),(R Z5515 u50 50),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1738 u38 38) u50 50),Z6688,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7774,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z4091⟩,⟨⟨Z765,(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),Z765,Z765⟩,⟨Z1951,Z7099,Z1951,Z1951⟩,Z3116,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5002 u38 38) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),Z6116,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2255,Z7439,Z2255,Z2255⟩,Z3475⟩,⟨⟨(R u71 Z362 71),(R (R Z5292 u22 22) u50 50),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6436,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2489,(R Z7689 u28 28),Z2489,Z2489⟩,Z3757⟩,⟨⟨Z646,Z5561,Z646,Z646⟩,⟨Z1790,Z6894,Z1790,Z1790⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7810,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R Z4283 u90 90)⟩,⟨⟨(R Z806 u76 76),(R (R Z5753 u106 106) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1990 7),Z7141,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3206 126),(R (R Z4838 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5027 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1177,Z6188,Z1177,Z1177⟩,⟨Z2310,Z7475,Z2310,Z2310⟩,Z3596⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5359 u53 53) u90 90) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1637,Z6516,Z1637,Z1637⟩,⟨(R u121 Z2542 121),(R Z7734 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3860⟩,⟨⟨Z682,(R Z5626 u50 50),Z682,Z682⟩,⟨Z1830,Z6937,Z1830,Z1830⟩,(R u56 Z2897 56),(R Z4591 u107 107)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5779 u53 53) u106 106) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2024,(R Z7192 u28 28),Z2024,Z2024⟩,Z3322,(R (R (R (R Z4864 u53 53) u76 76) u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4925 u22 22),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z977 20),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u57 Z2095 57),(R Z7254 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3395⟩,⟨⟨(R u7 Z302 7),(R (R Z5229 u22 22) u50 50),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z6292,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R u126 Z2394 126),Z7557,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3663⟩,⟨⟨Z500,(R Z5395 u90 90),Z500,Z500⟩,⟨(R u65 Z1692 65),Z6622,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,(R Z7759 u28 28),Z2647,Z2647⟩,(R (R Z4011 u76 76) u106 106)⟩,⟨⟨(R u71 Z733 71),(R Z5678 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1865,(R Z7072 u28 28),Z1865,Z1865⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4747 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4968 u38 38),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1110,Z6048,Z1110,Z1110⟩,⟨Z2243,(R Z7297 u28 28),Z2243,Z2243⟩,Z3445⟩,⟨⟨(R u71 Z331 71),(R (R Z5269 u22 22) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1496,Z6384,Z1496,Z1496⟩,⟨Z2459,Z7604,Z2459,Z2459⟩,Z3725⟩,⟨⟨Z609,Z5527,Z609,Z609⟩,⟨Z1751,Z6710,Z1751,Z1751⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7780,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨Z777,(R (R (R Z5719 u38 38) u50 50) u107 107),Z777,Z777⟩,⟨Z1959,Z7105,Z1959,Z1959⟩,Z3120,(R (R (R (R Z4795 u53 53) u76 76) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z6130 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2259,(R Z7444 u28 28),Z2259,Z2259⟩,Z3563⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1600 u91 91),Z6452,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2500,(R Z7693 u28 28),Z2500,Z2500⟩,Z3763⟩,⟨⟨Z651,(R (R (R Z5573 u50 50) u53 53) u117 117),Z651,Z651⟩,⟨(R Z1814 u67 67),Z6898,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7825,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R (R Z4407 u53 53) u117 117)⟩,⟨⟨(R Z810 u76 76),(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1996 7),Z7155,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R (R Z4845 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5034,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,Z6208,Z1210,Z1210⟩,⟨(R (R Z2319 u46 46) u61 61),Z7484,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3617⟩,⟨⟨(R u65 Z430 65),(R (R Z5371 u38 38) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1642,Z6532,Z1642,Z1642⟩,⟨Z2589,(R Z7739 u28 28),Z2589,Z2589⟩,Z3864⟩,⟨⟨Z700,Z5633,Z700,Z700⟩,⟨Z1846,(R Z6982 u28 28),Z1846,Z1846⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R Z4635 u53 53) u117 117)⟩,⟨⟨(R u20 Z866 20),(R Z5791 u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z2052 u38 38),(R Z7217 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3333,(R (R (R Z4870 u50 50) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4929 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5838 u50 50),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u121 Z2128 121),Z7261,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3417⟩,⟨⟨(R u7 Z312 7),(R (R Z5238 u22 22) u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z6308,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u63 Z2407 63),(R Z7578 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3690⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z5406 u50 50) u90 90),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1703 65),Z6646,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,(R Z7763 u28 28),Z2661,Z2661⟩,(R Z4043 u76 76)⟩,⟨⟨(R u71 Z742 71),Z5691,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1898,Z7078,Z1898,Z1898⟩,Z3071,(R (R (R Z4773 u22 22) u38 38) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4982 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1126 u118 118),(R Z6062 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2247,(R Z7354 u28 28),Z2247,Z2247⟩,Z3452⟩,⟨⟨(R u7 Z336 7),(R (R Z5277 u22 22) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1535 126),Z6408,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7623,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3733⟩,⟨⟨Z625,(R Z5543 u106 106),Z625,Z625⟩,⟨(R Z1760 u106 106),Z6886,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2700,Z7789,Z2700,Z2700⟩,(R (R Z4215 u22 22) u106 106)⟩,⟨⟨Z783,(R (R (R Z5728 u38 38) u53 53) u117 117),Z783,Z783⟩,⟨(R Z1974 u118 118),(R Z7130 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4819 u76 76)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R Z5015 u50 50) u106 106),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u71 Z1163 71),Z6162,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2264,(R Z7448 u28 28),Z2264,Z2264⟩,Z3570⟩,⟨⟨(R u71 Z370 71),(R Z5333 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6476,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2504,Z7714,Z2504,Z2504⟩,Z3823⟩,⟨⟨Z657,(R Z5600 u38 38),Z657,Z657⟩,⟨Z1818,Z6906,Z1818,Z1818⟩,⟨(R u56 (R u54 Z2879 54) 56),Z7831,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R (R Z4455 u53 53) u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5764 u53 53) u106 106) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2012 71),Z7167,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3303 126),(R (R (R Z4853 u38 38) u50 50) u76 76)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5040,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6226,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2334,Z7497,Z2334,Z2334⟩,Z3632⟩,⟨⟨Z450,(R (R Z5377 u90 90) u106 106),Z450,Z450⟩,⟨Z1652,(R Z6550 u28 28),Z1652,Z1652⟩,⟨Z2610,(R Z7743 u28 28),Z2610,Z2610⟩,Z3880⟩,⟨⟨Z704,(R Z5658 u38 38),Z704,Z704⟩,⟨(R u68 Z1851 68),Z7007,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2953 121),(R (R (R Z4679 u50 50) u53 53) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5797 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2067,Z7222,Z2067,Z2067⟩,Z3372,(R Z4876 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4939 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1060,(R (R (R Z5853 u50 50) u53 53) u117 117),Z1060,Z1060⟩,⟨(R (R Z2159 u46 46) u58 58),Z7277,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3425⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1461,Z6328,Z1461,Z1461⟩,⟨Z2423,(R Z7591 u28 28),Z2423,Z2423⟩,Z3708⟩,⟨⟨Z547,(R Z5511 u106 106),Z547,Z547⟩,⟨(R Z1734 u38 38),Z6664,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2665,(R Z7767 u28 28),Z2665,Z2665⟩,Z4075⟩,⟨⟨(R u71 Z749 71),(R (R Z5703 u53 53) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1920 u117 117),Z7088,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3102,(R (R (R Z4778 u22 22) u50 50) u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4987 u53 53) u117 117),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u7 Z1132 7),Z6100,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2251,Z7419,Z2251,Z2251⟩,Z3469⟩,⟨⟨(R u7 Z343 7),(R (R Z5286 u22 22) u50 50),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1546 126),Z6420,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2482,Z7632,Z2482,Z2482⟩,Z3752⟩,⟨⟨Z635,(R Z5552 u107 107),Z635,Z635⟩,⟨Z1765,Z6890,Z1765,Z1765⟩,⟨(R Z2716 u84 84),Z7798,(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R (R Z4231 u22 22) u50 50)⟩,⟨⟨Z799,(R (R Z5738 u38 38) u50 50),Z799,Z799⟩,⟨(R u7 Z1981 7),(R Z7136 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3200 126),(R Z4830 u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R Z5021 u107 107),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R u71 Z1171 71),Z6172,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z7456,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3589⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5348 u53 53) u90 90) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6494 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z7728,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3840⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5613 u53 53) u106 106) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1823,Z6923,Z1823,Z1823⟩,⟨(R u56 Z2885 56),Z7849,(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R Z4555 u106 106) u107 107)⟩,⟨⟨(R u65 Z847 65),(R Z5772 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2019 71),Z7172,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3318,(R (R Z4860 u76 76) u106 106)⟩⟩,⟨⟨⟨Z288,(R (R (R Z5198 u22 22) u90 90) u106 106),Z288,Z288⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6244,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2344,(R Z7524 u28 28),Z2344,Z2344⟩,Z3641⟩,⟨⟨Z459,(R (R Z5383 u90 90) u107 107),Z459,Z459⟩,⟨Z1656,(R Z6568 u28 28),Z1656,Z1656⟩,⟨Z2619,(R Z7749 u28 28),Z2619,Z2619⟩,Z3884⟩,⟨⟨(R u7 Z713 7),(R Z5664 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1855,Z7044,Z1855,Z1855⟩,(R u121 Z2957 121),(R Z4738 u76 76)⟩,⟨⟨(R u27 (R u20 Z926 20) 27),(R (R Z5805 u50 50) u107 107),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R Z2077 u120 120),Z7241,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3378,(R (R Z4883 u50 50) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4899 u53 53) u76 76) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z969 u67 67) u91 91),(R (R Z5819 u53 53) u117 117),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R Z2082 u120 120),(R Z7251 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3386⟩,⟨⟨Z294,(R Z5223 u22 22),Z294,Z294⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6268,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2384 126),Z7532,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3651⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z5391 u50 50) u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u1 Z1666 1),Z6596,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2644,(R Z7754 u28 28),Z2644,Z2644⟩,(R (R Z3983 u22 22) u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5670 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u68 Z1862 68),Z7059,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2962 121),(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4948 u53 53) u90 90) u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1103,Z6036,Z1103,Z1103⟩,⟨(R Z2210 u59 59),Z7289,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3439⟩,⟨⟨(R u71 Z325 71),(R (R Z5263 u22 22) u38 38),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1487,(R Z6362 u28 28),Z1487,Z1487⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7596 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3718⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z5516,(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1741,Z6694,Z1741,Z1741⟩,⟨(R u20 Z2676 20),Z7777,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z4095⟩,⟨⟨Z770,(R (R Z5715 u38 38) u106 106),Z770,Z770⟩,⟨Z1952,Z7100,Z1952,Z1952⟩,Z3117,(R (R Z4791 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5004 u38 38),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),Z6120,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2256,Z7440,Z2256,Z2256⟩,Z3519⟩,⟨⟨(R u71 Z363 71),(R Z5293 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u63 (R u27 Z1572 27) 63),Z6440,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨Z2490,(R Z7690 u28 28),Z2490,Z2490⟩,Z3759⟩,⟨⟨Z647,(R (R Z5562 u53 53) u117 117),Z647,Z647⟩,⟨Z1791,Z6895,Z1791,Z1791⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7813,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R Z4307 u90 90)⟩,⟨⟨(R Z807 u76 76),(R (R Z5754 u106 106) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1992 7),Z7143,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3209 126),(R (R Z4839 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5030 u50 50),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,Z6192,Z1182,Z1182⟩,⟨Z2313,Z7481,Z2313,Z2313⟩,Z3613⟩,⟨⟨(R u65 Z424 65),(R (R Z5365 u38 38) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1638,Z6518,Z1638,Z1638⟩,⟨(R u121 Z2547 121),(R Z7736 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3861⟩,⟨⟨Z687,(R (R Z5628 u53 53) u117 117),Z687,Z687⟩,⟨Z1832,Z6942,Z1832,Z1832⟩,(R (R u56 Z2903 56) u64 64),(R Z4595 u107 107)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5784 u53 53) u106 106) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2030,(R Z7205 u28 28),Z2030,Z2030⟩,Z3323,(R (R Z4866 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4926 u22 22) u38 38),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z983 20),(R Z5826 u50 50),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u57 Z2100 57),(R Z7255 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3412⟩,⟨⟨(R u7 Z303 7),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z6296,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨Z2401,Z7561,Z2401,Z2401⟩,Z3665⟩,⟨⟨(R u27 Z503 27),(R (R (R Z5399 u53 53) u90 90) u117 117),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u65 Z1698 65),Z6632,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R Z7760 u28 28),Z2649,Z2649⟩,(R (R Z4015 u76 76) u107 107)⟩,⟨⟨(R u71 Z736 71),(R (R Z5683 u53 53) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1871,Z7073,Z1871,Z1871⟩,(R u126 (R u121 Z2996 121) 126),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4971,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,Z6052,Z1114,Z1114⟩,⟨Z2244,Z7298,Z2244,Z2244⟩,Z3446⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5271 u22 22) u50 50) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1497,Z6392,Z1497,Z1497⟩,⟨Z2461,Z7608,Z2461,Z2461⟩,Z3726⟩,⟨⟨Z615,(R Z5534 u38 38),Z615,Z615⟩,⟨Z1754,Z6712,Z1754,Z1754⟩,⟨(R u20 Z2686 20),Z7781,(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R (R Z4191 u22 22) u90 90)⟩,⟨⟨Z779,(R (R Z5720 u38 38) u107 107),Z779,Z779⟩,⟨Z1963,Z7124,Z1963,Z1963⟩,Z3121,(R (R Z4797 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5012 u106 106) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R Z6132 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2260,(R Z7445 u28 28),Z2260,Z2260⟩,Z3564⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z5301 u22 22) u50 50),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R (R Z1601 u91 91) u127 127),Z6460,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2501,(R Z7694 u28 28),Z2501,Z2501⟩,Z3764⟩,⟨⟨Z652,(R (R Z5577 u53 53) u117 117),Z652,Z652⟩,⟨(R (R Z1815 u67 67) u107 107),Z6899,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7828,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R Z4408 u53 53) u117 117)⟩,⟨⟨Z811,(R (R Z5759 u106 106) u107 107),Z811,Z811⟩,⟨(R u7 Z1997 7),Z7156,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R (R Z4849 u38 38) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5036 u50 50),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,Z6212,Z1222,Z1222⟩,⟨(R (R Z2320 u46 46) u61 61),Z7486,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3618⟩,⟨⟨Z436,(R (R (R Z5373 u90 90) u106 106) u107 107),Z436,Z436⟩,⟨Z1646,(R Z6536 u28 28),Z1646,Z1646⟩,⟨Z2602,(R Z7740 u28 28),Z2602,Z2602⟩,Z3866⟩,⟨⟨Z701,(R (R (R Z5639 u50 50) u53 53) u117 117),Z701,Z701⟩,⟨Z1847,(R Z6992 u28 28),Z1847,Z1847⟩,(R u121 Z2949 121),Z4643⟩,⟨⟨Z897,(R (R (R Z5792 u53 53) u107 107) u117 117),Z897,Z897⟩,⟨Z2057,Z7218,Z2057,Z2057⟩,Z3335,(R (R Z4871 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4930 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1049 u53 53),(R (R (R Z5839 u50 50) u53 53) u117 117),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z2131 u106 106) u107 107),Z7262,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3420⟩,⟨⟨(R u7 Z315 7),(R Z5239 u22 22),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z6310 u28 28),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u63 Z2409 63),(R Z7588 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3691⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R Z5408 u53 53) u90 90) u117 117),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1704 65),Z6648,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2662,(R Z7764 u28 28),Z2662,Z2662⟩,(R Z4055 u22 22)⟩,⟨⟨(R u71 Z745 71),(R Z5693 u50 50),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1899,Z7080,Z1899,Z1899⟩,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z4774 u22 22) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4983,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1127 u118 118),Z6068,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2248,(R Z7357 u28 28),Z2248,Z2248⟩,Z3454⟩,⟨⟨(R u7 Z337 7),(R (R Z5278 u22 22) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1536 126),(R Z6410 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7627,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3735⟩,⟨⟨Z628,(R (R Z5545 u50 50) u106 106),Z628,Z628⟩,⟨(R Z1762 u106 106),Z6887,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2706,Z7791,Z2706,Z2706⟩,(R (R Z4219 u22 22) u107 107)⟩,⟨⟨Z787,(R Z5730 u38 38),Z787,Z787⟩,⟨(R Z1975 u118 118),(R Z7132 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3195 126),(R (R (R Z4822 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z5016 u106 106),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u71 Z1165 71),Z6164,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2268,(R Z7449 u28 28),Z2268,Z2268⟩,Z3572⟩,⟨⟨Z387,(R (R (R Z5336 u53 53) u90 90) u117 117),Z387,Z387⟩,⟨(R (R Z1605 u91 91) u127 127),Z6480,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2505,Z7716,Z2505,Z2505⟩,Z3829⟩,⟨⟨Z663,(R Z5601 u38 38),Z663,Z663⟩,⟨Z1819,(R Z6907 u28 28),Z1819,Z1819⟩,⟨(R u56 (R u54 Z2881 54) 56),Z7844,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,(R (R Z4519 u38 38) u107 107)⟩,⟨⟨(R u65 Z840 65),(R Z5766 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2013 71),Z7168,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3306 126),(R (R Z4854 u38 38) u76 76)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z5043 u50 50) u53 53) u117 117),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6228,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2336,(R Z7512 u28 28),Z2336,Z2336⟩,Z3633⟩,⟨⟨Z452,(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),Z452,Z452⟩,⟨Z1653,(R Z6552 u28 28),Z1653,Z1653⟩,⟨(R Z2611 u118 118),(R Z7745 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3881⟩,⟨⟨Z705,(R (R (R Z5659 u38 38) u53 53) u117 117),Z705,Z705⟩,⟨Z1852,Z7036,Z1852,Z1852⟩,(R u121 Z2954 121),(R (R Z4695 u53 53) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5800 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2069,Z7223,Z2069,Z2069⟩,Z3373,(R (R Z4877 u50 50) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4940 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u117 117),(R Z5855 u50 50),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2194,Z7279,Z2194,Z2194⟩,Z3427⟩,⟨⟨(R u71 Z320 71),(R (R Z5248 u22 22) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6332,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7592 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3710⟩,⟨⟨Z550,(R Z5512 u107 107),Z550,Z550⟩,⟨(R (R Z1735 u38 38) u50 50),Z6672,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2666,(R Z7768 u28 28),Z2666,Z2666⟩,(R Z4079 u38 38)⟩,⟨⟨(R u71 Z751 71),(R (R Z5709 u38 38) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1921 u117 117),Z7091,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3106,(R (R Z4779 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4991 u38 38),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),Z6104,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2252,(R Z7434 u28 28),Z2252,Z2252⟩,Z3470⟩,⟨⟨(R u7 Z344 7),(R Z5287 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1553,Z6424,Z1553,Z1553⟩,⟨Z2485,(R Z7633 u28 28),Z2485,Z2485⟩,Z3753⟩,⟨⟨Z637,(R (R (R Z5555 u53 53) u107 107) u117 117),Z637,Z637⟩,⟨Z1773,(R Z6891 u28 28),Z1773,Z1773⟩,⟨(R (R Z2717 u84 84) u120 120),Z7799,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4263 u90 90)⟩,⟨⟨Z800,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z800,Z800⟩,⟨(R u7 Z1984 7),Z7137,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3202 126),(R (R Z4832 u50 50) u76 76)⟩⟩,⟨⟨⟨Z194,(R Z5022 u107 107),Z194,Z194⟩,⟨(R u71 Z1172 71),Z6176,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z7457,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3591⟩,⟨⟨(R u65 Z415 65),(R (R Z5352 u38 38) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6500,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),Z7729,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3854⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5617 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1824,Z6928,Z1824,Z1824⟩,⟨(R u56 Z2888 56),Z7851,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4559 u106 106)⟩,⟨⟨(R u65 Z849 65),(R (R Z5774 u50 50) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2021 71),Z7175,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3319,(R (R Z4861 u76 76) u106 106)⟩⟩,⟨⟨⟨Z289,(R (R (R Z5199 u22 22) u90 90) u107 107),Z289,Z289⟩,⟨(R u121 Z1279 121),Z6248,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2345,(R Z7526 u28 28),Z2345,Z2345⟩,Z3642⟩,⟨⟨Z460,(R (R Z5385 u90 90) u107 107),Z460,Z460⟩,⟨Z1657,Z6576,Z1657,Z1657⟩,⟨Z2620,(R Z7750 u28 28),Z2620,Z2620⟩,Z3885⟩,⟨⟨(R u7 Z714 7),(R Z5665 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u68 Z1857 68),Z7049,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2958 121),(R Z4739 u76 76)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z5807 u53 53) u107 107) u117 117),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z2078,Z7243,Z2078,Z2078⟩,Z3380,(R Z4884 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24377 ok24377)
