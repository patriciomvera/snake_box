import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s26298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102263909990454) (lf 57349) (lf 57349)) (node (lf 8338730055520019054755) (lf 109956934729780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504387) (lf 6124985639985762959368) (lf 14698504387) (lf 14698504387)) (lf 16040845503)) (node (node (lf 900803498022609030) (lf 126452897726548) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8707709974640019669132) (lf 9150485882748046737466) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8120967255) (lf 6051225687487578062860) (lf 8120967255) (lf 8120967255)) (lf 3457321)) (node (node (lf 10134659219) (lf 8043681219631762702360) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115739) (lf 1035951066443415636) (lf 34638576115739) (lf 34638576115739)) (node (lf 1859683) (lf 828753600833699860) (lf 1859683) (lf 1859683)) (lf 3178841)) (node (node (lf 120407060603027) (lf 94561624293420) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 16443572256) (lf 15235326147) (lf 15235326147)) (node (lf 24696963120) (lf 6494001601647080685604) (lf 24696963120) (lf 24696963120)) (lf 900803497418096664))) (node (node (node (lf 1597573) (lf 126452897726518) (lf 1597573) (lf 1597573)) (node (lf 95668720124038) (lf 123151745466420) (lf 95668720124038) (lf 95668720124038)) (node (lf 130305886822541) (lf 6125057697579801018376) (lf 130305886822541) (lf 130305886822541)) (lf 3350935)) (node (node (lf 95117487743109) (lf 1117012563684425818) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468655) (lf 8043681241621995257920) (lf 16040468655) (lf 16040468655)) (node (lf 12691900407449786056728) (lf 891789696731185164) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3506485)) (node (node (lf 46732801122309) (lf 774704903452196892) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559227) (lf 1103473177297993736) (lf 12953559227) (lf 12953559227)) (node (lf 13208400238163494748198) (lf 828753600967917590) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408225)) (node (node (lf 1279039888305586188) (lf 837764094328520748) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 112163609419970) (lf 134705745018918) (lf 112163609419970) (lf 112163609419970)) (node (lf 2007251) (lf 7305793448880598712356) (lf 2007251) (lf 2007251)) (lf 864776894657298443))) (node (node (node (lf 2483134469) (lf 105562176651328) (lf 2483134469) (lf 2483134469)) (node (lf 102816082665643) (lf 981890277923356726) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 1044931879700398088) (lf 7449731143) (lf 7449731143)) (lf 3244303)) (node (node (lf 81605370723245044590002182) (lf 774702702281457688) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 9150503904843137646664) (lf 106114751783085) (lf 106114751783085)) (node (lf 999920078253801626) (lf 8781559983183671934988) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408193)) (node (node (lf 711652314142883974) (lf 85767544553500) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953575611) (lf 76974068989964) (lf 12953575611) (lf 12953575611)) (node (lf 9076870067985174806694) (lf 84667764310042) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342703)) (node (node (lf 6375612447) (lf 1008900880974118956) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177349128326) (lf 134703463465030) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986667575) (lf 891803991053746214) (lf 7986667575) (lf 7986667575)) (lf 918828887084204043))) (node (node (node (lf 188423) (lf 981894675969933323) (lf 188423) (lf 188423)) (node (lf 11068262641749675245580) (lf 136347495612470) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107603027) (lf 7010429357724455305228) (lf 6107603027) (lf 6107603027)) (lf 3277083)) (node (node (lf 1140957193) (lf 1116976278525083672) (lf 1140957193) (lf 1140957193)) (node (lf 102266595197074) (lf 112155958083660) (lf 102266595197074) (lf 102266595197074)) (node (lf 15101321375) (lf 747678904554356756) (lf 15101321375) (lf 15101321375)) (lf 3342663)) (node (node (lf 84122774184073) (lf 8043681221830785957916) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115557171377) (lf 1103490770423824406) (lf 106115557171377) (lf 106115557171377)) (node (lf 130857723052202) (lf 8191120065332397817882) (lf 130857723052202) (lf 130857723052202)) (lf 3187075)) (node (node (lf 87046200935750735069642768) (lf 136347495350324) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127556839325892) (lf 134705073340496) (lf 127556839325892) (lf 127556839325892)) (node (lf 2105581) (lf 1044942878440718398) (lf 2105581) (lf 2105581)) (lf 9060384820)))) (node (node (node (node (lf 155655) (lf 112159514787894) (lf 155655) (lf 155655)) (node (lf 434213) (lf 1117002666804314164) (lf 434213) (lf 434213)) (node (lf 44535388921869) (lf 6051207670890045292552) (lf 44535388921869) (lf 44535388921869)) (lf 140753462083774)) (node (node (lf 352267) (lf 136348770959444) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 981886979388637242) (lf 3288719399) (lf 3288719399)) (node (lf 8120885273) (lf 828747003226963980) (lf 8120885273) (lf 8120885273)) (lf 3260715)) (node (node (lf 10403111059) (lf 1008889885857841176) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909018) (lf 1117012562409111638) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892579) (lf 693636808134836246) (lf 1892579) (lf 1892579)) (lf 3342681)) (node (node (lf 6862900449933387776138) (lf 918828887084269612) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161633475) (lf 134702523777060) (lf 14161633475) (lf 14161633475)) (node (lf 1007735) (lf 1044926384021225508) (lf 1007735) (lf 1007735)) (lf 83572212547608))) (node (node (node (lf 1204363) (lf 864793387331960843) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 1035947767908483124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970472097464460) (lf 7305649318299359805448) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3211529)) (node (node (lf 112711552835717) (lf 1117015860944044043) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 1116998268757901376) (lf 12819226791) (lf 12819226791)) (node (lf 12765696389844703002698) (lf 7010501415318493364236) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3473719)) (node (node (lf 702645114753925252) (lf 85765531271196) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953559197) (lf 1103490769484300296) (lf 12953559197) (lf 12953559197)) (node (lf 135805726957799) (lf 6494019608349008805910) (lf 135805726957799) (lf 135805726957799)) (lf 3424613)) (node (node (lf 103914386137229) (lf 864785692227010604) (lf 103914386137229) (lf 103914386137229)) (node (lf 112163609419908) (lf 101166479269930) (lf 112163609419908) (lf 112163609419908)) (node (lf 2023603) (lf 828755801064947750) (lf 2023603) (lf 2023603)) (lf 85767678558219))) (node (node (node (lf 9463472261) (lf 981890280943468608) (lf 9463472261) (lf 9463472261)) (node (lf 12550774955) (lf 109956934729782) (lf 12550774955) (lf 12550774955)) (node (lf 16040714443) (lf 1044942874816839688) (lf 16040714443) (lf 16040714443)) (lf 3195157)) (node (node (lf 1433745) (lf 8264916047727113371672) (lf 1433745) (lf 1433745)) (node (lf 97318457409680) (lf 1035937872303784008) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832853149) (lf 6124994653782087483412) (lf 14832853149) (lf 14832853149)) (lf 3522881)) (node (node (lf 86871553228934) (lf 1116978477548355612) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819325087) (lf 1103475377126588436) (lf 12819325087) (lf 12819325087)) (node (lf 15638249672) (lf 828752501724708890) (lf 15638249672) (lf 15638249672)) (lf 3457393)) (node (node (lf 4228112407) (lf 1116987273641639980) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 134706147819630) (lf 40136939708425) (lf 40136939708425)) (node (lf 2039929) (lf 909820588586516522) (lf 2039929) (lf 2039929)) (lf 981879282806915083))) (node (node (node (lf 1237127) (lf 981896874993221643) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 1117015860944044086) (lf 97318390292645) (lf 97318390292645)) (node (lf 119860928987282) (lf 666609716033650700) (lf 119860928987282) (lf 119860928987282)) (lf 3440925)) (node (node (lf 3288473609) (lf 1008889885857595416) (lf 3288473609) (lf 3288473609)) (node (lf 169328347742228) (lf 1035940071327055948) (lf 169328347742228) (lf 169328347742228)) (node (lf 1843297) (lf 855765297221861396) (lf 1843297) (lf 1843297)) (lf 3391821)) (node (node (lf 84122707067016) (lf 85767679016988) (lf 84122707067016) (lf 84122707067016)) (node (lf 1153027620231151792) (lf 765696607303057434) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1941677) (lf 747687700647411744) (lf 1941677) (lf 1941677)) (lf 3416479)) (node (node (lf 2885984291) (lf 981886979388424244) (lf 2885984291) (lf 2885984291)) (node (lf 127556839325832) (lf 134706148212846) (lf 127556839325832) (lf 127556839325832)) (node (lf 2007261) (lf 1044946177378304068) (lf 2007261) (lf 2007261)) (lf 5771788299)))) (node (node (node (node (lf 548875) (lf 9060401206) (lf 548875) (lf 548875)) (node (lf 94569074278532) (lf 1035940071326974004) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920104460) (lf 7231799291609604079624) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2105537)) (node (node (lf 1400971) (lf 126452897726550) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 1116994970223034426) (lf 4228243499) (lf 4228243499)) (node (lf 8120868937) (lf 7453178237092054122508) (lf 8120868937) (lf 8120868937)) (lf 3440941)) (node (node (lf 14161240211) (lf 1035911484024733720) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276715) (lf 9150593986731289870426) (lf 105015911276715) (lf 105015911276715)) (node (lf 23891558468) (lf 6125057705276382412822) (lf 23891558468) (lf 23891558468)) (lf 3473755)) (node (node (lf 1286173) (lf 1008900880973856812) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 127554355683364) (lf 46734412161093) (lf 46734412161093)) (node (lf 1007699) (lf 7010555471708161441828) (lf 1007699) (lf 1007699)) (lf 1008889888743620632))) (node (node (node (lf 1597587) (lf 102263910219834) (lf 1597587) (lf 1597587)) (node (lf 3288637449) (lf 1117019159478976564) (lf 3288637449) (lf 3288637449)) (node (lf 5436465227) (lf 6494001586253917896712) (lf 5436465227) (lf 5436465227)) (lf 3178765)) (node (node (lf 7527046280383705464964) (lf 1117019160754192486) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477615) (lf 9150566950839874437184) (lf 4362477615) (lf 4362477615)) (node (lf 104576584825607806998102042) (lf 7453232280287582666764) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3506491)) (node (node (lf 85772108734596) (lf 85767544537116) (lf 85772108734596) (lf 85772108734596)) (node (lf 35738356211759) (lf 1103512759717183496) (lf 35738356211759) (lf 35738356211759)) (node (lf 135805324288167) (lf 738675003700281370) (lf 135805324288167) (lf 135805324288167)) (lf 3359079)) (node (node (lf 990895282651873428) (lf 900814489111822380) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98531217821735768226848774) (lf 1103489672657010736) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108019663920054450) (lf 855785095410728998) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1035913683047514123))) (node (node (node (lf 10000375941) (lf 1035933476472012864) (lf 10000375941) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 1117004865827602486) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223439) (lf 5534689831825006821388) (lf 6510223439) (lf 6510223439)) (lf 3211543)) (node (node (lf 1695883) (lf 837753097467363352) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 1035937872303800392) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 6125012668180596998164) (lf 1826911) (lf 1826911)) (lf 3227973)) (node (node (lf 1677910037) (lf 8264979100320919928860) (lf 1677910037) (lf 1677910037)) (node (lf 175926223028272) (lf 134705744871444) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040960203) (lf 828753601236353050) (lf 16040960203) (lf 16040960203)) (lf 3424627)) (node (node (lf 12819095707) (lf 102258474139700) (lf 12819095707) (lf 12819095707)) (node (lf 5436416069) (lf 134705745264708) (lf 5436416069) (lf 5436416069)) (node (lf 1153058410315284712) (lf 8191246178216592326704) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 1116987274916986924))) (node (node (node (lf 4899151881) (lf 1117004867103031372) (lf 4899151881) (lf 4899151881)) (node (lf 97318390243469) (lf 8265006138411358617658) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376054807) (lf 5682272791614206427148) (lf 6376054807) (lf 6376054807)) (lf 3178785)) (node (node (lf 9731940489) (lf 837753099346460696) (lf 9731940489) (lf 9731940489)) (node (lf 11437512780695877238806) (lf 9150593979034708475980) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510223393) (lf 6125057704176870785044) (lf 6510223393) (lf 6510223393)) (lf 3539277)) (node (node (lf 1269787) (lf 1116978477548601372) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 134701180551200) (lf 4765294659) (lf 4765294659)) (node (lf 7449927727) (lf 127554354970656) (lf 7449927727) (lf 7449927727)) (lf 3539325)) (node (node (lf 11476967587) (lf 918839882200645684) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 630578716770140168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1810621) (lf 127556637032518) (lf 1810621) (lf 1810621)) (lf 119856096297012)))) (node (node (node (node (lf 1106053) (lf 119856096297014) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 123151745450036) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 747672307484590088) (lf 112713566560397) (lf 112713566560397)) (lf 3195139)) (node (node (lf 80999653353768227677749252) (lf 136348770959446) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 9150593969139103825978) (lf 7449600047) (lf 7449600047)) (node (lf 6510157849) (lf 765688905285763084) (lf 6510157849) (lf 6510157849)) (lf 3375413)) (node (node (lf 46731190542357) (lf 9150593950447406153752) (lf 46731190542357) (lf 46731190542357)) (node (lf 855787295844221082) (lf 1103458883646619656) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1892455) (lf 7231862349700968775702) (lf 1892455) (lf 1892455)) (lf 3244383)) (node (node (lf 18143888187405) (lf 94563771793452) (lf 18143888187405) (lf 18143888187405)) (node (lf 5704818693) (lf 1103489671985922086) (lf 5704818693) (lf 5704818693)) (node (lf 679987) (lf 8191147092427720228900) (lf 679987) (lf 679987)) (lf 85765396856843))) (node (node (node (lf 1409359877) (lf 1116994970222805003) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1008908577555300406) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 6494019600652427411464) (lf 5302214727) (lf 5302214727)) (lf 3293453)) (node (node (lf 385035) (lf 702645110390882328) (lf 385035) (lf 385035)) (node (lf 401453) (lf 918844280918343752) (lf 401453) (lf 401453)) (node (lf 122610245066907) (lf 127555697999884) (lf 122610245066907) (lf 122610245066907)) (lf 3277119)) (node (node (lf 84022336846697872777953286) (lf 1035913683047710748) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732417495893667069982) (lf 1103473177566429196) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 131407143297191) (lf 855768595756744730) (lf 131407143297191) (lf 131407143297191)) (lf 3162479)) (node (node (lf 1302559) (lf 918828887755554860) (lf 1302559) (lf 1302559)) (node (lf 927851487757353094) (lf 134705745100848) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8121147479) (lf 101166210482214) (lf 8121147479) (lf 8121147479)) (lf 94567328563244))) (node (node (node (lf 13221666949) (lf 918844280247222279) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 126450682986550) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223377) (lf 6124985642184786214924) (lf 6510223377) (lf 6510223377)) (lf 3326231)) (node (node (lf 1695903) (lf 83568655499288) (lf 1695903) (lf 1695903)) (node (lf 3691405347) (lf 9150566955237920948296) (lf 3691405347) (lf 3691405347)) (node (lf 12913153249393756454942) (lf 7231817312605183361044) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211591)) (node (node (lf 18143619751945) (lf 9150449837458353291292) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691421881) (lf 134702523662358) (lf 106115691421881) (lf 106115691421881)) (node (lf 16040878251) (lf 7010528444612839030810) (lf 16040878251) (lf 16040878251)) (lf 3424633)) (node (node (lf 14966841503) (lf 5637586996) (lf 14966841503) (lf 14966841503)) (node (lf 128106595147973) (lf 134705745281094) (lf 128106595147973) (lf 128106595147973)) (node (lf 1007707) (lf 127556637884486) (lf 1007707) (lf 1007707)) (lf 105557411659787))) (node (node (node (lf 684626317392527492) (lf 9328836692) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6936768500368374268044) (lf 900822185827434554) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167561) (lf 6272568601973985820684) (lf 5839167561) (lf 5839167561)) (lf 3326241)) (node (node (lf 1204243) (lf 9150422813661565763608) (lf 1204243) (lf 1204243)) (node (lf 16644513944) (lf 126450683002964) (lf 16644513944) (lf 16644513944)) (node (lf 140752589668572) (lf 7305649324896429572116) (lf 140752589668572) (lf 140752589668572)) (lf 3260753)) (node (node (lf 85232590957989897410068490) (lf 1116978477548617756) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6644392003) (lf 134703328296992) (lf 6644392003) (lf 6644392003)) (node (lf 1958063) (lf 15570763808) (lf 1958063) (lf 1958063)) (lf 83572212269080)) (node (node (lf 12013854883) (lf 1008911876090232884) (lf 12013854883) (lf 12013854883)) (node (lf 13758980291) (lf 5534689829625983565832) (lf 13758980291) (lf 13758980291)) (lf 17248805055) (lf 126450682724363))))) (node (node (node (node (node (lf 90117) (lf 105562176487478) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 981894675969933364) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 6493920521460625080328) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 140753999085790)) (node (node (lf 1138699) (lf 126450682986507) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 8043699252721969889338) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510272537) (lf 6125012663782550487052) (lf 6510272537) (lf 6510272537)) (lf 3522857)) (node (node (lf 10403094675) (lf 8265042148516679974936) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 1117015860944044116) (lf 34638576050203) (lf 34638576050203)) (node (lf 843875) (lf 828759098391920660) (lf 843875) (lf 843875)) (lf 3211609)) (node (node (lf 120409073885339) (lf 837764092583641132) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624729795) (lf 1103473179177041956) (lf 13624729795) (lf 13624729795)) (node (lf 202317522141232) (lf 828753601907441700) (lf 202317522141232) (lf 202317522141232)) (lf 83571944095768))) (node (node (node (lf 1204359) (lf 126453166161974) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 126450683002932) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970472097464516) (lf 6272631650169745866760) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3449251)) (node (node (lf 95118293082253) (lf 1035951068658057312) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 8265042170506912530496) (lf 11745452199) (lf 11745452199)) (node (lf 12691900407449651839000) (lf 76971182915596) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 3522869)) (node (node (lf 83418980732527781374738436) (lf 8043555121041219354652) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685107373) (lf 1103478674856214536) (lf 12685107373) (lf 12685107373)) (node (lf 131407277777123) (lf 7231871356900223533078) (lf 131407277777123) (lf 131407277777123)) (lf 3514795)) (node (node (lf 86322065875085) (lf 9150422824656682041388) (lf 86322065875085) (lf 86322065875085)) (node (lf 918844288368394372) (lf 127554489901094) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2007219) (lf 882795692287361060) (lf 2007219) (lf 2007219)) (lf 918820090991050763))) (node (node (node (lf 4630618117) (lf 105558753935371) (lf 4630618117) (lf 4630618117)) (node (lf 11745468587) (lf 1116998268757737526) (lf 11745468587) (lf 11745468587)) (node (lf 7449862223) (lf 127555697967112) (lf 7449862223) (lf 7449862223)) (lf 3260687)) (node (node (lf 1187979) (lf 774702702415675416) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 109956934828104) (lf 106114751766673) (lf 106114751766673)) (node (lf 990912328639266970) (lf 5682272796012252938260) (lf 990912328639266970) (lf 990912328639266970)) (lf 3440961)) (node (node (lf 711652314142883974) (lf 85767678771228) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953575599) (lf 1103512759985618956) (lf 12953575599) (lf 12953575599)) (node (lf 136904835915977) (lf 6125057707475405668378) (lf 136904835915977) (lf 136904835915977)) (lf 3375473)) (node (node (lf 2080595991) (lf 1035922479140995116) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 16443179088) (lf 1646665) (lf 1646665)) (node (lf 2040055) (lf 828759099868315690) (lf 2040055) (lf 2040055)) (lf 94563637493771))) (node (node (node (lf 319495) (lf 981894679258415176) (lf 319495) (lf 319495)) (node (lf 1351106279510458380) (lf 1008926169741606966) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6107619411) (lf 7231790286609372577804) (lf 6107619411) (lf 6107619411)) (lf 3326235)) (node (node (lf 2214731789) (lf 837753097467379736) (lf 2214731789) (lf 2214731789)) (node (lf 169328347856932) (lf 1008918473160163404) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967070927) (lf 765693303332274196) (lf 14967070927) (lf 14967070927)) (lf 3162443)) (node (node (lf 101715094462613) (lf 8265042150715703230492) (lf 101715094462613) (lf 101715094462613)) (node (lf 141300197695665) (lf 134700241387542) (lf 141300197695665) (lf 141300197695665)) (node (lf 129757540335786) (lf 8781415875692177211418) (lf 129757540335786) (lf 129757540335786)) (lf 3219847)) (node (node (lf 87046201075363972919820304) (lf 900822184887795764) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 110514207752328) (lf 16443572304) (lf 110514207752328) (lf 110514207752328)) (node (lf 2105565) (lf 891817185193279550) (lf 2105565) (lf 2105565)) (lf 5637570571)))) (node (node (node (node (lf 548871) (lf 9060384822) (lf 548871) (lf 548871)) (node (lf 3557138469) (lf 112155823800372) (lf 3557138469) (lf 3557138469)) (node (lf 42336231399437) (lf 6124994647185017716744) (lf 42336231399437) (lf 42336231399437)) (lf 135255903944894)) (node (node (lf 614411) (lf 119856096297046) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 1008908577555513402) (lf 4228259887) (lf 4228259887)) (node (lf 6510256201) (lf 7010456379322219577356) (lf 6510256201) (lf 6510256201)) (lf 3309867)) (node (node (lf 12013723795) (lf 1035911484024717336) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957843482) (lf 1035951066443415638) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15504007331) (lf 6051225692985136201750) (lf 15504007331) (lf 15504007331)) (lf 3359067)) (node (node (lf 8043492070650799079562) (lf 94563637559340) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 1103490771363348516) (lf 15235375299) (lf 15235375299)) (node (lf 974947) (lf 828755800930730020) (lf 974947) (lf 974947)) (lf 981868290710913048))) (node (node (node (lf 1335435) (lf 918836583665713163) (lf 1335435) (lf 1335435)) (node (lf 3288653861) (lf 1117012562409111604) (lf 3288653861) (lf 3288653861)) (node (lf 8707854107422429315212) (lf 738665111048454152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3227913)) (node (node (lf 112711552966797) (lf 1117015862219309152) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 1008911876090413120) (lf 16040452263) (lf 16040452263)) (node (lf 12765696389844703002650) (lf 7453223273088327909388) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3359035)) (node (node (lf 85772108734610) (lf 864776894657495068) (lf 85772108734610) (lf 85772108734610)) (node (lf 12684992669) (lf 1103492968507588616) (lf 12684992669) (lf 12684992669)) (node (lf 131407277777095) (lf 828759098526138390) (lf 131407277777095) (lf 131407277777095)) (lf 3457381)) (node (node (lf 121506572181645) (lf 8043645201829859950636) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 909820591472197674) (lf 1630279) (lf 1630279)) (node (lf 1859795) (lf 828759099599880230) (lf 1859795) (lf 1859795)) (lf 85771235803164))) (node (node (node (lf 10000343173) (lf 981890277923356683) (lf 10000343173) (lf 10000343173)) (node (lf 11745452195) (lf 981894675969933366) (lf 11745452195) (lf 11745452195)) (node (lf 14966972615) (lf 891787498379329544) (lf 14966972615) (lf 14966972615)) (lf 3227925)) (node (node (lf 1695889) (lf 8486276976612030644248) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 1117002666804412488) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101305037) (lf 6272568606372032331796) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 1253401) (lf 7379535384781250838556) (lf 1253401) (lf 1253401)) (node (lf 864796144299262110) (lf 1103478675661520916) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 136355080093896) (lf 7453223280784909303834) (lf 136355080093896) (lf 136355080093896)) (lf 3482023)) (node (node (lf 6375596055) (lf 9150566939844758159404) (lf 6375596055) (lf 6375596055)) (node (lf 5436416071) (lf 134705745215550) (lf 5436416071) (lf 5436416071)) (node (lf 25233924214) (lf 855785096081817648) (lf 25233924214) (lf 25233924214)) (lf 1008900880973791243))) (node (node (node (lf 1368199) (lf 1035940073541779532) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 1117019159478976566) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704818709) (lf 8191020978444014092300) (lf 5704818709) (lf 5704818709)) (lf 3473693)) (node (node (lf 5435957257) (lf 1035911484024471576) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 1117004865827684428) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338129) (lf 882786895388737556) (lf 6510338129) (lf 6510338129)) (lf 3440973)) (node (node (lf 101165338640532) (lf 981870486714220572) (lf 101165338640532) (lf 101165338640532)) (node (lf 1153027620231119024) (lf 101165405528090) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906480301) (lf 765702099425329184) (lf 15906480301) (lf 15906480301)) (lf 3441021)) (node (node (lf 6644080675) (lf 1008908577555300404) (lf 6644080675) (lf 6644080675)) (node (lf 127556839309448) (lf 130857453969518) (lf 127556839309448) (lf 127556839309448)) (node (lf 2007229) (lf 127556502814788) (lf 2007229) (lf 2007229)) (lf 9328836660)))) (node (node (node (node (lf 286739) (lf 5771804683) (lf 286739) (lf 286739)) (node (lf 11074289796) (lf 1117004865827602484) (lf 11074289796) (lf 11074289796)) (node (lf 1495237412451287052) (lf 7305586267904576503816) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 17249018081)) (node (node (lf 1663115) (lf 126450683002891) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 8265123232001670463546) (lf 7449468971) (lf 7449468971)) (node (lf 5704851481) (lf 693631313797922828) (lf 5704851481) (lf 5704851481)) (lf 3457325)) (node (node (lf 7748434236364146507923) (lf 1116976278525362200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 9150621008329054142554) (lf 105015911276699) (lf 105015911276699)) (node (lf 23891558436) (lf 6272631657866327261206) (lf 23891558436) (lf 23891558436)) (lf 3490139)) (node (node (lf 18143888236565) (lf 1035922479140732972) (lf 18143888236565) (lf 18143888236565)) (node (lf 5167980613) (lf 1103512761596231716) (lf 5167980613) (lf 5167980613)) (node (lf 1007667) (lf 7231916400593078714404) (lf 1007667) (lf 1007667)) (lf 1035911486239457304))) (node (node (node (lf 1597603) (lf 981886979388424203) (lf 1597603) (lf 1597603)) (node (lf 162730942447652) (lf 900822184887795766) (lf 162730942447652) (lf 162730942447652)) (node (lf 5436465223) (lf 828753600028393480) (lf 5436465223) (lf 5436465223)) (lf 3195149)) (node (node (lf 7527046286980976582794) (lf 6346382606463792283672) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 401455) (lf 9150593972437638709312) (lf 401455) (lf 401455)) (node (lf 122610379350219) (lf 828755799320117260) (lf 122610379350219) (lf 122610379350219)) (lf 3522875)) (node (node (lf 1237015) (lf 85767678754844) (lf 1237015) (lf 1237015)) (node (lf 35738356211743) (lf 1103463281961631756) (lf 35738356211743) (lf 35738356211743)) (node (lf 128108608413863) (lf 747682203089240090) (lf 128108608413863) (lf 128108608413863)) (lf 3408231)) (node (node (lf 990895282651873420) (lf 900814489246040108) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 113812943986883) (lf 1103490772168654896) (lf 113812943986883) (lf 113812943986883)) (node (lf 2040053) (lf 882806693175001126) (lf 2040053) (lf 2040053)) (lf 1116978477548142603))) (node (node (node (lf 11074117765) (lf 1035933474257109003) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 5772050486) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 5682263784414951669772) (lf 5436448841) (lf 5436448841)) (lf 3227927)) (node (node (lf 1433735) (lf 900803493190074392) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 1117002666804428872) (lf 3691421747) (lf 3691421747)) (node (lf 53332690034775) (lf 6272586620770541846548) (lf 53332690034775) (lf 53332690034775)) (lf 3260741)) (node (node (lf 18143619768329) (lf 9150422815860589019164) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926223028256) (lf 134700240994326) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040960171) (lf 7453232287984164061210) (lf 16040960171) (lf 16040960171)) (lf 3252619)) (node (node (lf 14966579355) (lf 105557411676212) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 1103512763743715396) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445854497302812360888) (lf 8781541988576371720240) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 9060139060))) (node (node (node (lf 79791760533807327459983364) (lf 5772050439) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304007577765) (lf 9150449853951027707962) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839052823) (lf 675616912067182604) (lf 5839052823) (lf 5839052823)) (lf 3211553)) (node (node (lf 11879456909) (lf 8043618169236979400728) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184537) (lf 9150621000632472748108) (lf 136902151184537) (lf 136902151184537)) (node (lf 1585320401457250336) (lf 6493992585651732906004) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178833)) (node (node (lf 50031738724379) (lf 981870486714236956) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 134701583253536) (lf 5033730115) (lf 5033730115)) (node (lf 1648378493358686254) (lf 792724797103849504) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3383707)) (node (node (lf 12013838499) (lf 105558753935412) (lf 12013838499) (lf 12013838499)) (node (lf 12175202411205714526218) (lf 6051162634893771505672) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1153055660864929980) (lf 123154362794036)))) (node (node (node (node (lf 1138821) (lf 123154362794038) (lf 1138821) (lf 1138821)) (node (lf 6912598055) (lf 126450682986548) (lf 6912598055) (lf 6912598055)) (node (lf 121509793849485) (lf 792708304429383688) (lf 121509793849485) (lf 121509793849485)) (lf 3260675)) (node (node (lf 81000833945388945089052676) (lf 1008926169741606923) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 9150620990736868098106) (lf 11879702699) (lf 11879702699)) (node (lf 8120967193) (lf 101164465258508) (lf 8120967193) (lf 8120967193)) (lf 3391797)) (node (node (lf 46732801155093) (lf 774704901304713244) (lf 46732801155093) (lf 46732801155093)) (node (lf 855787295844155546) (lf 666607519896076296) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 65428391780423) (lf 738672807629848598) (lf 65428391780423) (lf 65428391780423)) (lf 3277151)) (node (node (lf 1279039888305635348) (lf 981879282806997036) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97926090784102505085681668) (lf 1103490771497566246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13651140118577370775602) (lf 1044931881579446308) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 85771235524636))) (node (node (node (lf 2483101701) (lf 1116994971498381370) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 1116994970222805046) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 828759097586614280) (lf 6375989323) (lf 6375989323)) (lf 3326221)) (node (node (lf 385055) (lf 702645110525100056) (lf 385055) (lf 385055)) (node (lf 4362477613) (lf 8043699260418551283784) (lf 4362477613) (lf 4362477613)) (node (lf 122610245001371) (lf 7453376395475658784780) (lf 122610245001371) (lf 122610245001371)) (lf 3309887)) (node (node (lf 84023517438318590189256710) (lf 1116978477548339228) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732412989545260630046) (lf 1103475376589717516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9076870068535266394310) (lf 882790193923620890) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211631)) (node (node (lf 2214846491) (lf 9150503889449974857772) (lf 2214846491) (lf 2214846491)) (node (lf 8486430125394151096454) (lf 127555160989744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121147447) (lf 999900283486847014) (lf 8121147447) (lf 8121147447)) (lf 837764092583575563))) (node (node (node (lf 13221798021) (lf 109960223162440) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 136347495596086) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 6272559594774731063308) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162395)) (node (node (lf 1695919) (lf 981868287690702872) (lf 1695919) (lf 1695919)) (node (lf 3691405331) (lf 8486511190180933402696) (lf 3691405331) (lf 3691405331)) (node (lf 12913153249393488019486) (lf 7305604288900155785236) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227975)) (node (node (lf 2214797333) (lf 7527172387765978988572) (lf 2214797333) (lf 2214797333)) (node (lf 106115691421873) (lf 101165137092630) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040681643) (lf 7305676349792728727578) (lf 16040681643) (lf 16040681643)) (lf 3449251)) (node (node (lf 53328528777241) (lf 5771804724) (lf 53328528777241) (lf 53328528777241)) (node (lf 110514274869385) (lf 127556637384774) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007675) (lf 15570763856) (lf 1007675) (lf 1007675)) (lf 109955995041799))) (node (node (node (lf 7379382255801213173892) (lf 119852807913483) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488486564) (lf 8043681238323460374586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8120885333) (lf 6493929530858903093260) (lf 8120885333) (lf 8120885333)) (lf 3227943)) (node (node (lf 1543675923) (lf 8043645190834743672856) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261784) (lf 136347495612500) (lf 136352328261784) (lf 136352328261784)) (node (lf 140752589668572) (lf 738671708118220820) (lf 140752589668572) (lf 140752589668572)) (lf 3342673)) (node (node (lf 102815008792731) (lf 9150566931048665137180) (lf 102815008792731) (lf 102815008792731)) (node (lf 13356277955) (lf 134703462531104) (lf 13356277955) (lf 13356277955)) (node (lf 16040911055) (lf 891820483057057824) (lf 16040911055) (lf 16040911055)) (lf 83571943850008)) (node (node (lf 15235080355) (lf 1116998268757737524) (lf 15235080355) (lf 15235080355)) (node (lf 14698520779) (lf 5682263782215928414216) (lf 14698520779) (lf 14698520779)) (lf 16577847519) (lf 136347495333895))))) (node (node (node (node (node (lf 155653) (lf 105557411676171) (lf 155653) (lf 155653)) (node (lf 3557138469) (lf 1008916274136809524) (lf 3557138469) (lf 3557138469)) (node (lf 1679437) (lf 7305577260705321746440) (lf 1679437) (lf 1679437)) (lf 140753999085758)) (node (node (lf 106507) (lf 136348502523988) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 9150503897146556252218) (lf 1433647) (lf 1433647)) (node (lf 8120885321) (lf 6272586616372495335436) (lf 8120885321) (lf 8120885321)) (lf 3162411)) (node (node (lf 12013707411) (lf 918817892505059352) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 1117019159478976596) (lf 32439015923739) (lf 32439015923739)) (node (lf 811075) (lf 127555698065428) (lf 811075) (lf 811075)) (lf 3227993)) (node (node (lf 120409073901723) (lf 864785690750517292) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161600707) (lf 1103478676735262756) (lf 14161600707) (lf 14161600707)) (node (lf 202317522141232) (lf 7305658340891777351716) (lf 202317522141232) (lf 202317522141232)) (lf 83572212531224))) (node (node (node (lf 1335431) (lf 136347495350283) (lf 1335431) (lf 1335431)) (node (lf 126455045701766) (lf 136347495612468) (lf 126455045701766) (lf 126455045701766)) (node (lf 990904631520952460) (lf 6493992579054663139336) (lf 990904631520952460) (lf 990904631520952460)) (lf 3482023)) (node (node (lf 112711552868493) (lf 1035951066443415563) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 105558888316992) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 6272631652368769122316) (lf 1794139) (lf 1794139)) (lf 3359031)) (node (node (lf 83418980840614172431630340) (lf 8486276978811053899804) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685107357) (lf 134702523547656) (lf 12685107357) (lf 12685107357)) (node (lf 128108608643271) (lf 7305658333195195957270) (lf 128108608643271) (lf 128108608643271)) (lf 3375461)) (node (node (lf 103914386186381) (lf 7379562415175108132908) (lf 103914386186381) (lf 103914386186381)) (node (lf 109964384813188) (lf 1103512761730449446) (lf 109964384813188) (lf 109964384813188)) (node (lf 2023651) (lf 891802891542118436) (lf 2023651) (lf 2023651)) (lf 85767544340491))) (node (node (node (lf 2483200005) (lf 105562176667712) (lf 2483200005) (lf 2483200005)) (node (lf 102815948431523) (lf 918844280247222326) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 7305793433487435923464) (lf 13893198023) (lf 13893198023)) (lf 3293455)) (node (node (lf 1187975) (lf 7379472332187444281368) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 981894675970031688) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101305051) (lf 675621310113693716) (lf 15101305051) (lf 15101305051)) (lf 3473729)) (node (node (lf 83573018345606) (lf 981870486713974812) (lf 83573018345606) (lf 83573018345606)) (node (lf 12953575583) (lf 1103472078591655956) (lf 12953575583) (lf 12953575583)) (node (lf 136355080093896) (lf 6272631660065350516762) (lf 136355080093896) (lf 136355080093896)) (lf 3408241)) (node (node (lf 4228112411) (lf 1116987273641623596) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 16443572408) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712130791) (lf 127555698245674) (lf 16712130791) (lf 16712130791)) (lf 94567328809004))) (node (node (node (lf 581639) (lf 1008916276754251848) (lf 581639) (lf 581639)) (node (lf 1351104630041640972) (lf 1117012562409111606) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698569923) (lf 7305577262904345001996) (lf 14698569923) (lf 14698569923)) (lf 3375389)) (node (node (lf 5435957261) (lf 83568521297944) (lf 5435957261) (lf 5435957261)) (node (lf 169328347856916) (lf 1117004865827668044) (lf 169328347856916) (lf 169328347856916)) (node (lf 14967070879) (lf 792714901499150356) (lf 14967070879) (lf 14967070879)) (lf 3195211)) (node (node (lf 101715094462601) (lf 8486403079600620503068) (lf 101715094462601) (lf 101715094462601)) (node (lf 869299194305118384) (lf 1103503964563554326) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130857051963562) (lf 7453277323980437848090) (lf 130857051963562) (lf 130857051963562)) (lf 3375485)) (node (node (lf 87046201075363972919787536) (lf 918836583665713204) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1044945627757707400) (lf 134706147213392) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2105533) (lf 891820483728162884) (lf 2105533) (lf 2105533)) (lf 9328820276)))) (node (node (node (node (lf 155659) (lf 5637586955) (lf 155659) (lf 155659)) (node (lf 94569074278532) (lf 981896874993221684) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388872717) (lf 6493929528659879837704) (lf 44535388872717) (lf 44535388872717)) (lf 2105593)) (node (node (lf 1155211) (lf 123154362794070) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 1116994970223018042) (lf 7449485359) (lf 7449485359)) (node (lf 8120967253) (lf 7231817308207136849932) (lf 8120967253) (lf 8120967253)) (lf 3375405)) (node (node (lf 14161207443) (lf 1116976278525345816) (lf 14161207443) (lf 14161207443)) (node (lf 11585104749883086422042) (lf 1117015860944044118) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859779) (lf 747680004065984534) (lf 1859779) (lf 1859779)) (lf 3391835)) (node (node (lf 8043618172539944263818) (lf 94563771777068) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1613893) (lf 134701180911652) (lf 1613893) (lf 1613893)) (node (lf 974899) (lf 7010528450110397169700) (lf 974899) (lf 974899)) (lf 981868290979348504))) (node (node (node (lf 1597579) (lf 102260219002891) (lf 1597579) (lf 1597579)) (node (lf 2617548809) (lf 1035951066443415604) (lf 2617548809) (lf 2617548809)) (node (lf 1062970472097415308) (lf 8191093033839028895752) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3260681)) (node (node (lf 6346382602072256233604) (lf 1117019159478976519) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 1035933474257289280) (lf 16040583343) (lf 16040583343)) (node (lf 12765696389844702937114) (lf 1044925282898968588) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3391803)) (node (node (lf 83572884127876) (lf 900805692213329948) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 134699301863432) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 8191147084731138834454) (lf 131407277777063) (lf 131407277777063)) (lf 3506533)) (node (node (lf 846763051944411276) (lf 9150449846254446313516) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98530627489893313900199942) (lf 134702523875376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859763) (lf 7305703377987562766374) (lf 1859763) (lf 1859763)) (lf 981870486713761803))) (node (node (node (lf 11074084997) (lf 1008911878707740736) (lf 11074084997) (lf 11074084997)) (node (lf 12550791339) (lf 1008916274136809526) (lf 12550791339) (lf 12550791339)) (node (lf 16040714439) (lf 1044943974328483848) (lf 16040714439) (lf 16040714439)) (lf 3277077)) (node (node (lf 1302667) (lf 9150359763266782461976) (lf 1302667) (lf 1302667)) (node (lf 105564995960976) (lf 981894675970048072) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101304989) (lf 7305586274501646270484) (lf 15101304989) (lf 15101304989)) (lf 3178821)) (node (node (lf 18143619768341) (lf 837755298369716252) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581121) (lf 134702523645972) (lf 1581121) (lf 1581121)) (node (lf 136355080093896) (lf 1044925283838492698) (lf 136355080093896) (lf 136355080093896)) (lf 3539313)) (node (node (lf 6375858207) (lf 9150593961442522431532) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453641) (lf 134703328395332) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905775456441) (lf 127555698294832) (lf 136905775456441) (lf 136905775456441)) (lf 1035922479140667403))) (node (node (node (lf 1630343) (lf 1035940071326973963) (lf 1630343) (lf 1630343)) (node (lf 130304007577771) (lf 864793388674187322) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531270608053633044) (lf 1044916486805815308) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3490077)) (node (node (lf 3288604689) (lf 7379535382582227583000) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 9150566957436944203852) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338081) (lf 891794094777696276) (lf 6510338081) (lf 6510338081)) (lf 3457357)) (node (node (lf 101165338640520) (lf 1008892084881096732) (lf 101165338640520) (lf 101165338640520)) (node (lf 1153027620096901296) (lf 909811795379175450) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1957999) (lf 792723697592205344) (lf 1957999) (lf 1957999)) (lf 3473789)) (node (node (lf 2886000675) (lf 1116994970222805044) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 5460866824533992112136) (lf 1663051) (lf 1663051)) (node (lf 1941725) (lf 1044957172494745668) (lf 1941725) (lf 1941725)) (lf 119852807651335)))) (node (node (node (node (lf 548883) (lf 9328836662) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 5772050484) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920055308) (lf 693629111553441800) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 17249018049)) (node (node (lf 1155085) (lf 136348502523990) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 9150566947541339553850) (lf 4228243495) (lf 4228243495)) (node (lf 8120868889) (lf 738667307118886924) (lf 8120868889) (lf 8120868889)) (lf 3506477)) (node (node (lf 1220629) (lf 9150566928849641881624) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 9150621011627589025888) (lf 105015911211163) (lf 105015911211163)) (node (lf 195719646969892) (lf 6493992586751244533782) (lf 195719646969892) (lf 195719646969892)) (lf 3539291)) (node (node (lf 18143888236557) (lf 1116987273641361452) (lf 18143888236557) (lf 18143888236557)) (node (lf 5704851525) (lf 1103478676869480486) (lf 5704851525) (lf 5704851525)) (node (lf 811091) (lf 7305703376888051138596) (lf 811091) (lf 811091)) (lf 1116976279532273688))) (node (node (node (lf 7158066364012550996100) (lf 1008908580441292858) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 162730271342600) (lf 102260219002934) (lf 162730271342600) (lf 162730271342600)) (node (lf 6376005711) (lf 7305658325498614562824) (lf 6376005711) (lf 6376005711)) (lf 3244301)) (node (node (lf 7527046286980775231620) (lf 702645108377616408) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362477615) (lf 9150620994035402981440) (lf 4362477615) (lf 4362477615)) (node (lf 122610379350171) (lf 7453250294686092181516) (lf 122610379350171) (lf 122610379350171)) (lf 3162431)) (node (node (lf 47832447000599) (lf 981870486713958428) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576148527) (lf 666609718919331852) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407143526599) (lf 765696601867157530) (lf 131407143526599) (lf 131407143526599)) (lf 3424615)) (node (node (lf 8117414155484147122316) (lf 8043681230626878980140) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127007083520195) (lf 1103492971191943216) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023543) (lf 891813892429758502) (lf 2023543) (lf 2023543)) (lf 1116978478823964700))) (node (node (node (lf 13221601413) (lf 1116998269764829248) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 119852807913526) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223437) (lf 666609712812425228) (lf 6510223437) (lf 6510223437)) (lf 3277079)) (node (node (lf 1695879) (lf 918817891967991832) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 8265123239698251857992) (lf 3959857203) (lf 3959857203)) (node (lf 12913153249393756520526) (lf 828747003763834900) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3342661)) (node (node (lf 2214797335) (lf 7379562406379015110684) (lf 2214797335) (lf 2214797335)) (node (lf 1441187619047604256) (lf 1103472078725873686) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15906463915) (lf 6494019610548032061466) (lf 15906463915) (lf 15906463915)) (lf 3375481)) (node (node (lf 12819095703) (lf 109955995058228) (lf 12819095703) (lf 12819095703)) (node (lf 4899512329) (lf 134703462613062) (lf 4899512329) (lf 4899512329)) (node (lf 1153058410315284664) (lf 107764488208452) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 102263909990452))) (node (node (node (lf 110511187370117) (lf 9060401236) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915728511117) (lf 7527172404258653405242) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232641372183) (lf 6051207673089068548108) (lf 52232641372183) (lf 52232641372183)) (lf 3244321)) (node (node (lf 11879456905) (lf 8264979098121896673304) (lf 11879456905) (lf 11879456905)) (node (lf 12886417560) (lf 119852807929940) (lf 12886417560) (lf 12886417560)) (node (lf 140752589668572) (lf 828752501322055700) (lf 140752589668572) (lf 140752589668572)) (lf 3211601)) (node (node (lf 85231410240267290920763402) (lf 1008892084881113116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 134701985955872) (lf 5033746499) (lf 5033746499)) (node (lf 1958119) (lf 101166210138144) (lf 1958119) (lf 1958119)) (lf 702645114081869848)) (node (node (lf 15235063971) (lf 105558888153140) (lf 15235063971) (lf 15235063971)) (node (lf 12175256455500754599946) (lf 6272523563778688778248) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 17248936159) (lf 123154631229492)))) (node (node (node (node (lf 1204357) (lf 123151745204235) (lf 1204357) (lf 1204357)) (node (lf 6912663591) (lf 136347495596084) (lf 6912663591) (lf 6912663591)) (node (lf 130305886871693) (lf 101164196823048) (lf 130305886871693) (lf 130305886871693)) (lf 3293443)) (node (node (lf 81000834017446539126980612) (lf 1035947767908483083) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 900825484228100160) (lf 11879702695) (lf 11879702695)) (node (lf 12691792315561036808216) (lf 855760899175350284) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3424565)) (node (node (lf 46731190509573) (lf 774704901438930972) (lf 46731190509573) (lf 46731190509573)) (node (lf 846779546229620890) (lf 134699301470216) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 61029808136231) (lf 1044925283570057238) (lf 61029808136231) (lf 61029808136231)) (lf 3318163)) (node (node (lf 1279039888305635340) (lf 1116987273641377836) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 112713432342723) (lf 1103492970520854566) (lf 112713432342723) (lf 112713432342723)) (node (lf 2023669) (lf 8781442902787499622436) (lf 2023669) (lf 2023669)) (lf 85771235541020))) (node (node (node (lf 4630585349) (lf 900825487650652224) (lf 4630585349) (lf 4630585349)) (node (lf 10994466657705893576714) (lf 900825483422728246) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731147) (lf 7305703361494888349704) (lf 7449731147) (lf 7449731147)) (lf 3162383)) (node (node (lf 647199) (lf 8486204919017992585240) (lf 647199) (lf 647199)) (node (lf 532529) (lf 8265060189303468556360) (lf 532529) (lf 532529)) (node (lf 999920078253867210) (lf 891789697402585100) (lf 999920078253867210) (lf 999920078253867210)) (lf 3350935)) (node (node (lf 84023517546408279848181766) (lf 837755296490635292) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115691405487) (lf 1103478675124649996) (lf 106115691405487) (lf 106115691405487)) (node (lf 9076870068535266394278) (lf 891797393312579610) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3285391)) (node (node (lf 2214846487) (lf 94563772039212) (lf 2214846487) (lf 2214846487)) (node (lf 1035937878814244998) (lf 1103512762401538096) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798679) (lf 127555698212902) (lf 7986798679) (lf 7986798679)) (lf 837764098019508268))) (node (node (node (lf 7231862348606289805445) (lf 109960223178824) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068262641749675245580) (lf 123151745466422) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728595) (lf 6493920523659648335884) (lf 1728595) (lf 1728595)) (lf 3195163)) (node (node (lf 7600842271574581133446) (lf 1008889885857579032) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 9150593976835685220424) (lf 12550824099) (lf 12550824099)) (node (lf 15101321435) (lf 693635711844433940) (lf 15101321435) (lf 15101321435)) (lf 3260743)) (node (node (lf 1677893641) (lf 900805693018800156) (lf 1677893641) (lf 1677893641)) (node (lf 106115691389105) (lf 1103489670912180246) (lf 106115691389105) (lf 106115691389105)) (node (lf 130857723248842) (lf 7453250302382673575962) (lf 130857723248842) (lf 130857723248842)) (lf 3473785)) (node (node (lf 53330676293661) (lf 119852807667764) (lf 53330676293661) (lf 53330676293661)) (node (lf 128106595147913) (lf 1103512763877933126) (lf 128106595147913) (lf 128106595147913)) (node (lf 3113082) (lf 127558248497246) (lf 3113082) (lf 3113082)) (lf 109960223064116))) (node (node (node (lf 900799099506311300) (lf 123154362794068) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 8265042167208377647162) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167513) (lf 7453160222693544607756) (lf 5839167513) (lf 5839167513)) (lf 3260711)) (node (node (lf 1812111379) (lf 900803493995544600) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261784) (lf 1008926169741606996) (lf 136352328261784) (lf 136352328261784)) (node (lf 17181712606) (lf 1044925283435839508) (lf 17181712606) (lf 17181712606)) (lf 3424597)) (node (node (lf 120407194837147) (lf 9150593952646429409308) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624713411) (lf 16442327072) (lf 13624713411) (lf 13624713411)) (node (lf 7449747505) (lf 108857020432416) (lf 7449747505) (lf 7449747505)) (lf 83572212285464)) (node (node (lf 12013887651) (lf 918844280247222324) (lf 12013887651) (lf 12013887651)) (node (lf 13893198019) (lf 666607513789169672) (lf 13893198019) (lf 13893198019)) (lf 16577847487) (lf 136347495333899))))) (node (node (node (node (node (lf 548869) (lf 109960223064118) (lf 548869) (lf 548869)) (node (lf 368677) (lf 1035937872303685684) (lf 368677) (lf 368677)) (node (lf 44535388921925) (lf 675614713043927048) (lf 44535388921925) (lf 44535388921925)) (lf 140753998954686)) (node (node (lf 221195) (lf 136347495596043) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 102260353433658) (lf 3288719403) (lf 3288719403)) (node (lf 5839069209) (lf 6493947545257412608012) (lf 5839069209) (lf 5839069209)) (lf 3195179)) (node (node (lf 14161191059) (lf 83568655761432) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909034) (lf 1035947767908483158) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 811043) (lf 909808493958610964) (lf 811043) (lf 811043)) (lf 3277145)) (node (node (lf 120409073868947) (lf 900814488306352172) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235342531) (lf 792723702625468452) (lf 15235342531) (lf 15235342531)) (node (lf 24696717360) (lf 8191102056431446442020) (lf 24696717360) (lf 24696717360)) (lf 83571944112152))) (node (node (node (lf 1597575) (lf 136348770959414) (lf 1597575) (lf 1597575)) (node (lf 126455515504774) (lf 1008926169741606964) (lf 126455515504774) (lf 126455515504774)) (node (lf 1062962225558880396) (lf 828752500516749320) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3178761)) (node (node (lf 95118293049477) (lf 1117015861950873696) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 1008911876090396736) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 828752500785184780) (lf 52232909840411) (lf 52232909840411)) (lf 3424567)) (node (node (lf 702645114753925252) (lf 9150359765465805717532) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953559213) (lf 1103489669972656136) (lf 12953559213) (lf 12953559213)) (node (lf 128108608643239) (lf 747680006884605974) (lf 128108608643239) (lf 128108608643239)) (lf 3391845)) (node (node (lf 121506572230797) (lf 864785692092792876) (lf 121506572230797) (lf 121506572230797)) (node (lf 112163408068740) (lf 1103478677137915946) (lf 112163408068740) (lf 112163408068740)) (node (lf 2023635) (lf 1044957170347261988) (lf 2023635) (lf 2023635)) (lf 85771235786780))) (node (node (node (lf 4630683653) (lf 105558888153099) (lf 4630683653) (lf 4630683653)) (node (lf 11611234467) (lf 109956800512054) (lf 11611234467) (lf 11611234467)) (node (lf 14966972619) (lf 882780299124572168) (lf 14966972619) (lf 14966972619)) (lf 3326223)) (node (node (lf 1302673) (lf 774702704428941336) (lf 1302673) (lf 1302673)) (node (lf 105564995961004) (lf 1008916274136907848) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832853197) (lf 6051207677487115059220) (lf 14832853197) (lf 14832853197)) (lf 3506497)) (node (node (lf 86871620378758) (lf 1035913683047727132) (lf 86871620378758) (lf 86871620378758)) (node (lf 12819325103) (lf 1103473178103300116) (lf 12819325103) (lf 12819325103)) (node (lf 16644907238) (lf 6493992588950267789338) (lf 16644907238) (lf 16644907238)) (lf 3441009)) (node (node (lf 6375596059) (lf 1035922479141011500) (lf 6375596059) (lf 6375596059)) (node (lf 4899528773) (lf 15570763899) (lf 4899528773) (lf 4899528773)) (node (lf 2023655) (lf 1044942877098541098) (lf 2023655) (lf 2023655)) (lf 94567328825388))) (node (node (node (lf 1122439) (lf 112155823800331) (lf 1122439) (lf 1122439)) (node (lf 1351106279510409228) (lf 1035951066443415606) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698569875) (lf 7453151215494289850380) (lf 14698569875) (lf 14698569875)) (lf 3391773)) (node (node (lf 2214731785) (lf 83568655515672) (lf 2214731785) (lf 2214731785)) (node (lf 1387137825643986964) (lf 1008918473160179788) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008928926708908190) (lf 101165002129428) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342667)) (node (node (lf 101715094446217) (lf 9150503880653881835548) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027620231151800) (lf 134705744887830) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1941709) (lf 1044942876024799258) (lf 1941709) (lf 1941709)) (lf 3391869)) (node (node (lf 1335331) (lf 102260219002932) (lf 1335331) (lf 1335331)) (node (lf 1044945627757707400) (lf 134705745477726) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007277) (lf 1044943978355015748) (lf 2007277) (lf 2007277)) (lf 9060401204)))) (node (node (node (node (lf 286731) (lf 9328820278) (lf 286731) (lf 286731)) (node (lf 11544076450) (lf 1008918473160097844) (lf 11544076450) (lf 11544076450)) (node (lf 1495239061920104516) (lf 828744803935240200) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2105569)) (node (node (lf 1269899) (lf 123154631229526) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1008908577555529786) (lf 3154468903) (lf 3154468903)) (node (lf 6510256153) (lf 7305604284502109274124) (lf 6510256153) (lf 6510256153)) (lf 3391789)) (node (node (lf 12013756563) (lf 1008889885857857560) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559979) (lf 1117019159478976598) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859747) (lf 101165136347158) (lf 1859747) (lf 1859747)) (lf 3440987)) (node (node (lf 8043618172539877081226) (lf 981879282806980652) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5704818755) (lf 134705745002532) (lf 5704818755) (lf 5704818755)) (node (lf 1007715) (lf 828759099465662500) (lf 1007715) (lf 1007715)) (lf 1008889888475185176))) (node (node (node (lf 1335443) (lf 102263910203450) (lf 1335443) (lf 1335443)) (node (lf 3288653833) (lf 1117015860944044084) (lf 3288653833) (lf 3288653833)) (node (lf 1695823) (lf 1044925282630533128) (lf 1695823) (lf 1695823)) (lf 3326217)) (node (node (lf 7526974222789667537028) (lf 1117019159478976523) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 8486484164185122619456) (lf 1450033) (lf 1450033)) (node (lf 12765696388194831515674) (lf 828753600296828940) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3440955)) (node (node (lf 85771907383428) (lf 918820090991247388) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356244535) (lf 134705744773128) (lf 35738356244535) (lf 35738356244535)) (node (lf 135805324288199) (lf 891795194960723990) (lf 135805324288199) (lf 135805324288199)) (lf 3539301)) (node (node (lf 990878240020267148) (lf 7527172396562072010796) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217785703672605851654) (lf 101166881923120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1728691) (lf 1044931881713664038) (lf 1728691) (lf 1728691)) (lf 1008892084880637963))) (node (node (node (lf 13221568645) (lf 1008911876090232843) (lf 13221568645) (lf 13221568645)) (node (lf 12550758563) (lf 1008918473160097846) (lf 12550758563) (lf 12550758563)) (node (lf 16040845519) (lf 127552476282888) (lf 16040845519) (lf 16040845519)) (lf 3162391)) (node (node (lf 1433739) (lf 83566508015640) (lf 1433739) (lf 1433739)) (node (lf 105564995944592) (lf 1008916274136924232) (lf 105564995944592) (lf 105564995944592)) (node (lf 14832738461) (lf 6051225691885624573972) (lf 14832738461) (lf 14832738461)) (lf 3195205)) (node (node (lf 13745439023113) (lf 8043618171436002656284) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356162593) (lf 1103490770289606676) (lf 35738356162593) (lf 35738356162593)) (node (lf 16644907208) (lf 6272640667264605274138) (lf 16644907208) (lf 16644907208)) (lf 3359091)) (node (node (lf 10671579287) (lf 9150620983040286703660) (lf 10671579287) (lf 10671579287)) (node (lf 4899528713) (lf 107760394567748) (lf 4899528713) (lf 4899528713)) (node (lf 141303956185273) (lf 891809488611885104) (lf 141303956185273) (lf 141303956185273)) (lf 1116987273641295883))) (node (node (node (lf 1122313) (lf 1117004865827602443) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 8043645209526441345082) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376054855) (lf 8781316788803793485836) (lf 6376054855) (lf 6376054855)) (lf 3522845)) (node (node (lf 5436088337) (lf 837753099212242968) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578646) (lf 8486511192379956658252) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332689952801) (lf 81369229426708) (lf 53332689952801) (lf 53332689952801)) (lf 3490125)) (node (node (lf 101165338624136) (lf 1035913683047972892) (lf 101165338624136) (lf 101165338624136)) (node (lf 1597507) (lf 134705744920602) (lf 1597507) (lf 1597507)) (node (lf 7449927759) (lf 101166075904032) (lf 7449927759) (lf 7449927759)) (lf 3506557)) (node (node (lf 11208532131) (lf 900825483422728244) (lf 11208532131) (lf 11208532131)) (node (lf 50033081294923) (lf 5682227753418909384712) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941693) (lf 1071984267817238596) (lf 1941693) (lf 1941693)) (lf 119852807651339)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807667723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11544076420) (lf 119852807913524) (lf 11544076420) (lf 11544076420)) (node (lf 121509793849541) (lf 738665108095631368) (lf 121509793849541) (lf 121509793849541)) (lf 17248821441)) (node (node (lf 42334217805837) (lf 136347495612427) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 8486511182484352008250) (lf 7449468967) (lf 7449468967)) (node (lf 8120967241) (lf 747674506507845644) (lf 8120967241) (lf 8120967241)) (lf 3522861)) (node (node (lf 29139004497941) (lf 8486511163792654336024) (lf 29139004497941) (lf 29139004497941)) (node (lf 855787295844221098) (lf 16443572347) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 23891312676) (lf 828752501456273430) (lf 23891312676) (lf 23891312676)) (lf 3162463)) (node (node (lf 15944730714125) (lf 94563637575724) (lf 15944730714125) (lf 15944730714125)) (node (lf 5704884293) (lf 134702523793446) (lf 5704884293) (lf 5704884293)) (node (lf 811059) (lf 792723699739787300) (lf 811059) (lf 811059)) (lf 774704900767711243))) (node (node (node (lf 872488965) (lf 1035930175722176523) (lf 872488965) (lf 872488965)) (node (lf 162730942431240) (lf 102260353220662) (lf 162730942431240) (lf 162730942431240)) (node (lf 7449747535) (lf 1044926382142177288) (lf 7449747535) (lf 7449747535)) (lf 3260685)) (node (node (lf 647185) (lf 7379400274593406222360) (lf 647185) (lf 647185)) (node (lf 4362477613) (lf 918844280784126024) (lf 4362477613) (lf 4362477613)) (node (lf 122610245066955) (lf 7453277316283856453644) (lf 122610245066955) (lf 122610245066955)) (lf 3244351)) (node (node (lf 47832447049751) (lf 1008892084880834588) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576148511) (lf 1103472078054785036) (lf 34638576148511) (lf 34638576148511)) (node (lf 135805726941383) (lf 101165404782618) (lf 135805726941383) (lf 135805726941383)) (lf 3457383)) (node (node (lf 990895282651824268) (lf 8486403088396713525292) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 127007486189767) (lf 134701986218032) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121147495) (lf 909828290939273254) (lf 8121147495) (lf 8121147495)) (lf 94561490010123))) (node (node (node (lf 11074183301) (lf 1116998268757737483) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 123151745450038) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223433) (lf 6051198665889813790732) (lf 6510223433) (lf 6510223433)) (lf 3293463)) (node (node (lf 1433759) (lf 83568521281560) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 8486484168583169130568) (lf 3959873587) (lf 3959873587)) (node (lf 105784551419033653416149022) (lf 7010456383720266088468) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162439)) (node (node (lf 1677910025) (lf 7527136358968959959068) (lf 1677910025) (lf 1677910025)) (node (lf 175926222913568) (lf 1103478675795738646) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040878283) (lf 828755800259641370) (lf 16040878283) (lf 16040878283)) (lf 3408249)) (node (node (lf 14966579351) (lf 112155286749236) (lf 14966579351) (lf 14966579351)) (node (lf 5436416009) (lf 1103503967784779846) (lf 5436416009) (lf 5436416009)) (node (lf 1121531563521933496) (lf 108863999836230) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 105562176487476))) (node (node (node (lf 110511187435657) (lf 5772050443) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739076749) (lf 900822185693216826) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510272597) (lf 6124994649384040972300) (lf 6510272597) (lf 6510272597)) (lf 3277089)) (node (node (lf 96766755176584) (lf 8486340027006813945880) (lf 96766755176584) (lf 96766755176584)) (node (lf 16644571321) (lf 123151745466452) (lf 16644571321) (lf 16644571321)) (node (lf 15101313244) (lf 7231862348601457147924) (lf 15101313244) (lf 15101313244)) (lf 3244369)) (node (node (lf 85232590831888008332066826) (lf 1035913683047989276) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5570617411) (lf 16443179040) (lf 5570617411) (lf 5570617411)) (node (lf 1958095) (lf 91264834125856) (lf 1958095) (lf 1958095)) (lf 83571943833624)) (node (node (lf 11476983971) (lf 981890277923356724) (lf 11476983971) (lf 11476983971)) (node (lf 13893214411) (lf 6493884492663606050824) (lf 13893214411) (lf 13893214411)) (lf 17248936127) (lf 126452897726516)))) (node (node (node (node (lf 1335429) (lf 123154631229494) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 119852807929908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793800333) (lf 891787497707929608) (lf 121509793800333) (lf 121509793800333)) (lf 3326211)) (node (node (lf 86321394720901) (lf 1117012562409111563) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819243183) (lf 900825484362317888) (lf 12819243183) (lf 12819243183)) (node (lf 12691900401952093700120) (lf 882782497342226444) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3473717)) (node (node (lf 46732801187861) (lf 7527046286976412385308) (lf 46732801187861) (lf 46732801187861)) (node (lf 855786745484361882) (lf 1103472077786349576) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13208400242012121219110) (lf 6494001593950499291158) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342687)) (node (node (lf 1279038238836817932) (lf 7379535393577343860780) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 112713432342661) (lf 134701315129382) (lf 112713432342661) (lf 112713432342661)) (node (lf 2007267) (lf 127555698196516) (lf 2007267) (lf 2007267)) (lf 837755301926486044))) (node (node (node (lf 1409392645) (lf 900825487919087680) (lf 1409392645) (lf 1409392645)) (node (lf 10994520702000933650442) (lf 918839882200645686) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989319) (lf 792708306576998408) (lf 6375989319) (lf 6375989319)) (lf 3211535)) (node (node (lf 647215) (lf 9150287705672744402968) (lf 647215) (lf 647215)) (node (lf 401425) (lf 8486421118188385828936) (lf 401425) (lf 401425)) (node (lf 999920078253867162) (lf 8191264172823892541452) (lf 999920078253867162) (lf 999920078253867162)) (lf 3375425)) (node (node (lf 84023517546408279781031942) (lf 900805692213346332) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405471) (lf 909804098797781004) (lf 106115691405471) (lf 106115691405471)) (node (lf 9076843046387410583718) (lf 909811792090497050) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309935)) (node (node (lf 4228128799) (lf 981879282807242796) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177416278150) (lf 134703329247300) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7986798647) (lf 1071957877524906022) (lf 7986798647) (lf 7986798647)) (lf 864785690750451723))) (node (node (node (lf 73735) (lf 981894675969933319) (lf 73735) (lf 73735)) (node (lf 1351106279510458404) (lf 126450683002934) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5839167571) (lf 828743704692031500) (lf 5839167571) (lf 5839167571)) (lf 3244315)) (node (node (lf 1187857) (lf 1035911484024455192) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 9150620998433449492552) (lf 12550824083) (lf 12550824083)) (node (lf 15101321423) (lf 738671705165398036) (lf 15101321423) (lf 15101321423)) (lf 3293511)) (node (node (lf 2214797321) (lf 900805693153017884) (lf 2214797321) (lf 2214797321)) (node (lf 141300197744817) (lf 882787998591647766) (lf 141300197744817) (lf 141300197744817)) (node (lf 130857723248810) (lf 765696604417376282) (lf 130857723248810) (lf 130857723248810)) (lf 3539321)) (node (node (lf 87045020344130017658339344) (lf 123151745204276) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 128106595131529) (lf 134705745313866) (lf 128106595131529) (lf 128106595131529)) (node (lf 2105589) (lf 130857454469230) (lf 2105589) (lf 2105589)) (lf 112155286732811))) (node (node (node (lf 900803497552822404) (lf 123151745449995) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488486540) (lf 8486403096093294919738) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510272585) (lf 693631310576697356) (lf 6510272585) (lf 6510272585)) (lf 3408169)) (node (node (lf 1812127763) (lf 900803494129762328) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 1117012562409111636) (lf 1531963) (lf 1531963)) (node (lf 17181712604) (lf 6494001592850987663380) (lf 17181712604) (lf 17181712604)) (lf 3490133)) (node (node (lf 102814874558611) (lf 9150620974244193681436) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161584323) (lf 134705073340448) (lf 14161584323) (lf 14161584323)) (node (lf 24696963152) (lf 6272640672762163413028) (lf 24696963152) (lf 24696963152)) (lf 837753102903230488)) (node (node (lf 15235113123) (lf 109956800512052) (lf 15235113123) (lf 15235113123)) (node (lf 14698537163) (lf 6051198663690790535176) (lf 14698537163) (lf 14698537163)) (lf 16577716415) (lf 136348770959412))))))
set_option maxRecDepth 524288 in
private def p26298 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c6e39e871a8e0f1cf438346778e7a19da30cc7630c311b3e3b186ce8bbb1dc42ee476b8ede17723b3c7670bb91d3e3b685dc8c3f1dac2ee459b8e9e166a00bc61f002d187630e80168c37186c00b46198c32005a73fc0ff00c239fa78fc0f1009239f2757c06b1d5d3b062ec8ec09ca3024472845d78b66175a201c093080502d604680b481630234058422580d60892111c06b0445094604882509c0b024470245d18b6617421ddc06d07750526034814880f7019c03d408180ce0202057c08d015d02b604680ac81670234059414380d2050a03ec06700f9174e2d985d28bab16cc2ea4dfb811e37ea0c5c08f031506260478188877b01b41de43bf80da0efa769c1631da538b61c18e2c9e3b013470f422980d608a278dc60f0be53aa60b18ea89e33057c0f04f1782963aa278ac50d00693c4e34f86938e961a4a0d7c56b064e09ea0a3c069028d06b60d785f103593a7602480691d393c462b584229d87071403182eb1d85198604386609db73b6c19d46bb80a2049a1e0c06d078119860bc8661047d1a26191831a8cc31a24330436b8e3a1aea1b2c36b0bca0d92373c6bd0dcd39260268e4880f3012c03c465b8ec2196a110c06b005e0882787c2811e1b03cc1664f0b80620e9a739c06b1ce53c2601983a68d0f07bc10946438d0e08fa060c64301813a760b28e9c9e0f0f7403e407982c201e2782c2a10599193639e864c9e070d3c0ef4f0181123a5a77fc6d70c4d3bf602f808b0c423b923a6c74d0d961b241ab4efb9d72079277cc37507e91b963b186e49def024414d80dc9d130304744813a9deb01ac14e80dc9de70f4c22d4ef19d320792775c1c5010e3baa777c0cb1ddb036c1644eeb81fe0bac74b422780d6089a774c03701393b96218805f06ea3b92773c05f1dcb0f341d746478c8e0302771c05f02a604ea770c0c701ae0b22180c3011c0d3b7e31586f69d77054c75d463d8c7a030276dcedb01813b761a682cc9db7190c35cc73d0d710b1612982c49cf7005c0608e7b0c311a2e38e868a9db3040476bc06903ae050a368c7530da13b560f8827e9da704040a0414580d20512370c6bd0dc13b461ae82cc9d9f052c17c4ecd80a609be1378ecb83e2083231fc63f01813b2607982c49d8f017c070809900e63b1631586349d8703fc09c423b860608ea760c46309a612aa753c06b1d4d3ade06b8eb69d7f022411d4ebd856e0d5a356c7690d593aee02f80e7037a077c09c8eb98ca619d2344c73d0d113ade06382cc9d6b015c09646398d161c7431c4eb3853a0b32747c08d01e609c47474eb18eb21b0a757c29d04413ab62e585dd0eae1da43b34eab8d3e1a063a586809d5301a408081449d4f0a74739470d8ed21c32752c2bd06a11d663ad87588c8b19140604ea385aa0b92750c2d505c5192632487630c513a2e0788e8a828301a40ea81409d2b0b5474a4e9f847a1a1e0608e7b0d0d1a163b086849d3b03c403c4e9b83da147410f467b8ea619ea74cc6750c571d4c3154e9780c20304744813e9d2b0b8c73283088d571dcc3554e9385c63a4673485ca8c671d8c3194e078b361774703874e842f166c10b87249d1f014c0564e8d8ec61a1a745c08d009202b2310c6e10182188432346418c82030236dc7530db53a1e74380c08ca71d4c3294e898ca61d4c3204e878c8638e409c464f8ec2193a73ac0c11cea189a742c2a91d0701ac1104e818e7a198273fc1c3027139f603380788cbb1d8c32e46d78ec21b5a73dc7630c7d19f633881e0831b023c0c646558caa1cf433e4e798ce639de3b18648842f1dcc3a7420f841e007c10b418f811e04240c74e758ec218f2739c1ef044101fe033807e8e931604312c6250e9139c6036837b07791d963b285dc9cdf03d41644e6d811e063a732ce650d5507ee0fc81fb0b6139ae0b9819a9cd31d5c34dc7690d35188e3ac86230d860d42390c2af06a113ce2ee84f30e421d9a35fc6bf0d4b1dcc3524e67857a3852390c7690e4139963b986989c630b9434ec5dd1c621a72731c13505dd1d463a8859a8dfb1d6c37e470b8e161dcc3324e618b86181272fc7130e461ac272ec7730e15396e38587730ea93966255859b0e1e1d6c3a84e578cd239563ad869c9c1f167c7074e53865217ca728c2a504a1393e2b384c707f6108a726c01d00620e8a0f9c1f303e20c72725c3410631392603380f500f1385e1c18e169c8f049c01782129c8b0c8c18e4e43818e032c27346b58ec21ad2720c6111c7f0c9c2f94e3d879631321dcc06d077100060038005000210cc1e58473075a04ec71dc6dd1c731cf432a4e37877614be292852f0b6103560eb814881a3034406a80349c6b145c719c5dd0e5238c63ad876a9c5f07cc0fa85b09c5b01b422283b89c5701b42e885c5078138a622780dc9c4f132c21445d78b8a175a712c031025d1c5e3b087169c47132c2164e218b66170c2ea4e1f80ce03d403e4e1d80ce0f7c03e4e1b88b61b5c3b086f29c33170c2e385449c2f024c22284029c2b17741a887670ed21b02709c56b0b423846267832b0be5383e1948e0d899e17ca705c4a91c1317743858e078ee61d92702c1f704a1380e2e585131c031d5c393c7690e4d37fe12f8dfd8bba1a4c3a5876c9bf704440c54df98576161a6fbc5db05ae0cbc183422983ee0a8c1144df58576097a6f9c21d0465) (q (ReplayFast.packedGroup 6 0xaec70a4fdf8b023f76312875c9eff3dfc1d64fdb82ae31427ecc5650ace100a7ebc2f50ba93f5601b840901353f4e25383f09fa314e41114f23808e3c8a7e7c091054a03727e6c5670abd19261ea846b0c9201ca7e5c0fb01fe314a324c64902453f260878e6c9d1301847444fc780b6084a7e2c60f0c053f0e16183270ad6029413f4fc181b6032c111801f00f93efe0e78fbd821205227ddc1d1062a0a941a542cf81e602c2163c2cf01920b1a7dcce550d853ede26780ab036d3ed628185129f671cc43924fb18a06166a7d7c4cd09f104c630a85f2825704c400e812a9f5b1774359830a9f57021404482bb1bfa098a7d4c6151f4f0bcc2ea43a98ad217ca1d0c3a100420ea27d2c74f0c4a161a7d1c37d07453e7e16986a305c53e4e37f876a9c8b0e5c20948a5810a0224429489d84923912436c4c710d9220e2648882912719b43b54883830612fa41bc6cf0de91c46388860f114a224c23b88828e231c444528837113a13147c94f978bb2382241bc5d91c1220da7cac3230be53ac6758835290a70aec13148378e22229441b8853113a3e4e26e871109ea2292457c11f033d21b61fd84bc89f7137427d4853810e022c4364837810e022c262886d11391fe635586648f9b09242af47119f2e1c447ca88531f3e20dc457808501123e4c191866b0f9a1fe43498fa1840a09927cfc5db010e02247cf4f95810e02247ca88370bb63e7e3fc8f9d8eca0b54355830c9f2b3e5c3888321115f17cc2d98883091a22ba436cf9111051ec612483168e2321b438887b090db21b4429819d0cd619bc3768f9d113a17642ee486d9f2a021c0458f9f106e0d0430384d11f42227426384b5096621b45b68e3d1f313e86043808b0bb238242564711810e022c26484cf110622744368f911f321bb43884f9f8bb63e54043808b01123ca4185832d0c0e1d3c3b284d10dda3974256889d1f3b3e64263886c9f370b541864f979f2e3e642b3886c9f33022c04284109f2f1bc434b8085011215a43e6820704c9104622a8410833b021c042819c9f2b224c2e18481115d3e4e0438085064a1ec40cec1dd03393e4623084ae9f1f022c21e863c9f1b00741064f47898e130a0efc1df1e8e02627c5c055015d3e2602b82129f0f18cc36c4f858a1215727c1c4cd036d3e0601e83c9075e3dfe77f80729983330428e8cba9efb1314265818b003a02ba7bdc049015d3de604784df09ba0374011818a9bf7073c084818889fb12e46fd44f789fa178c27b4e1d81ea013c70e409d81ca010c206809c9e2b06240c68111097914de028812c8a6b143c78a41078062041408383c10a6a14dc2d8427584ea17ca1c3c387070a16c2321c08905220c0c3214f7786fe0e8a7bac46109513dce1ec83ba9ee310d431e4f6f8d3a0b9a7b6c3610be53dae0398f699d8a026a7b3c5670ac51afe35f83509ecb15dc3014f2181ea3c820a0c16502823d8e00e8e7c9ec30cac0da4f2180963c827afc271041d3d7615082c89eb707641a54f5986060a4432d86851eb2004c11f4f59860607140ba4f5786ba0a7c166433f867e03727aac1d91c513d4e28485629ea313c422d4f4f86e20eb27a6c56905013d2e08081489e9300c41dc4f478c6619ca7a2c44b078138a61568e289e87112c1df4f418c9618d279fc5090a7d3cf674c81e09e770dec79cc44b077118e601b80e10c710c1e16a83069e6f103404d4f3585c61a6c36083509e6713c40f04f3187b20ee2797c52b07813cb671c861a9e570b5c1848f298d561d92793c37b077107d62b381f49d7313b423881e11d7204ea792c475027d19f631e867c9e4711ac09141f383e60832790c1671cf93c1e0ec84e69dfb0dec1e04ef98a320f0213ec371075d09e613e85ef04f107d610681f50ac53bce1bd83d907493bae379845a9dd3159c2f94ee783aa051a771c37b07493b1e2b4827e8c73026431c823c87031774364835286ff0e041bf85b084ef014c13b842101613a6e0e3863c9d2b18347104e47809639f271ec6ef0ed538de08081429c4b00847124e2b80da38da3b9c4391df908ee044823a8ee303ac779476f81163be23b6c2951dd51da60328e9a8ecf021476347638b6638aa3b0c0571c8d1d6e0368f068ea706f4771475188663b9a3a5c0851dd11d062ed8e948e7f0f5c71e40d580d20352039c05f00e512c62ec84b0895b176425644a98bb212a20bac08702e90276042809c847b022411e4177810e05da0bcc08702f10ebe03283ae8133021404c43f381160fca1d6c06507590ec603283b0843f018c10f413f80c204fa09dc061027504f6030813c8273018409c43f181160fc204dc08501351cf622a840e847f022411f43f581160fd2183c5db060d12be2ec84ae89571764255430d8bb60c32185c5db06150c262ed830880f301a403c47398eb61d4239ac75b0e691a9e3ad86a68e531d6c39447238ed21d9a374c7690dd11a3e3b4868e8ccf1da433347058ea61c12325c7530c9518f63b0863c8dc71d8439c46cb8ec21b8a364c6cb0d911ace36586b28d471b2c35146978d961a5a341c6cb0d0519be365866e8e271c8c38946ff8e461bfa377c7230ddd19b6391866c8e6f1d2c39b46ed8e961bb2395c74b0e55166e3b9859a8e631dcc39846bd8d7a1d0238fc6bd0e3d1c2635e87088df71af437d46d58d7a1b5238ec71d0e7d) (ReplayFast.packedGroup 6 0x1b741e683ad000e01ca100c5ab0b5e08025d4c4c9036d2dae1b883c707592d6e02480f100f522ae22683ba914314242b248998832223e1be8402897312e4736488b83f63a0a43cc3251c1921c6253817890770e2c2d84835851e087a418c10d029120be078807c904f01a40338168904733e42398cc6903f1d5c39385109033176416b81731cb120562e386029013185c71f4801809601fa3e8c59705cd1ef63de872b0a26162c2cb85cb1cd20b9a3dec69f0eba0b9c2c685ca8f570fec21547a78dde1cb23cec74f0dda105239ece3d0e791e6e00e8f0a8eab081c15b82668cc3015405a45d3812602447a9445d8e521d1a0fac5c50c2a174a067c0cd064e02340488ffd1e9903360fa879d1076083440085bb019a033c19685cb0b76024404787570eaa1a9439185d90b262ea45ad8b6b05da0a3c0f681c301fe1982067c1f5041a20043de80cd019e030c01582b91d060b246958dab05d6372a0fac20d03ea185c71081f50f361e9c10687d10f6a1dd4046808f10e2025c3d5845d11411eae26287aa88bb05cc64441f58f4e1e740fa82d70bb62224404845d012602442b385630a02142470385bf11611176049808f08ba11847a388a0901f096c6594809841a1e9c3ce88ab10e22224016801b08aa0e9c1cb8dd48fe3081c28b47d588a615fa3e3c5031c0d1f16147863c8f7300ac741479d8c2a083471041f583ea207c4078477102907d63d38827041a1f143cd879d02e607d43dc47c58c2a0834049808f1032131426185a70ba91e9e3f2880f08f620523bac4cb0ee907d6049808d003602440478d571912025c12c880903ea35223bac093011a159c2144741872e14421b0cce719aa065462f420d8eea1d0410683610f4e1f1423d87c68f4f1e7c157836306ba176c75687230b6a1d142c0856d0c091e7e04680911ffa09e23c8c5130eff1cac34f4361841a1ef43d380cd0eea1d04400877f0f3e0c9c2dd80cf011a0244015808f1d06172c3ae86810faa080c2b4827f055e0d741198c9d06c20bac3c88193032e31ca3eac327011a02447a647a78eea1d043bf8ec48f1b0b4c172477f8f361e3441a420d8eea1d04106877f10011e6e19490048f1b1204418477f8b761f54102877d85a63a4a3bcc71d0c891a7666f819518ad0d86046808f1a123272106c20d0eea1d042f68093012215842ba87890b7616dc41142118d3a3a82106c0cd0eea1d043bf820d0422094c06780c305920d843c485bb0ef21e721b0c0930122023c26184c10b561594308860106d108360468091011e0d84106877d1a860234047825904aa321a3bec35906c21df4762879b0f4d08361ac83610efa094c00d802b041a342c3c68ec50f370c0c64e477d84a6006c015820d019e3a0c04680910f3a1e6c1028d0b0efa0c0c65482571b21084612980cf0186006c01582110592081c68547eb8eb2172a3f2c5bb0f111eae049808f09ba13023d3c09119a61e9c0ca819719c51e9e669808d0122316c0c98c988f1b02340488ca5032a35aa3c4c5db1d591dfe194808d011e40140d681150efe1e1675186a30bb617723bfc7f5091a1f923bac2f31a8a1dd23becd8d1a260bac6bf477982e620623bac2f30eea1dfc3be880f08fa20523bac7750f121de408f87848f13046408b87e48eeb1dd43cd811b0f4d1dfe3bf802905e6006c09380cd0122023c3c2882f0fca0b5c17286990d4a21e42e081350fe20bba3bfc02905e6006c09380cf00563a0c0618e7d019a1dfc3ba878902be2fe409a87aa8f1333845fe8cc505d608bc674835d19c91dfe01482f30036049c06687890efe02340478791026a20c23c4c02905e6006c09380cf00563a0c06687890f191e466618c51032a33123c6c78d05ae024404787eb05ca1a643c887f1026a0bac445817319a11fc6665830319851fae04787f10fd605cc09a8cc28f230b5c35286ab061205cc44585c11cc51e3616b808f0ef21e3417281730d32330c66886ab05d60c223c4c2f30126023c3c884c109ba1e223c8c4c50f131e243c8847d111d1e2623b848f0f111d06066883b0e82351c3da81731142404426288ab111211dc44c5011907603343a08d470f6a05cc4508093011e130444c888908ee13744554d47904e0b5c2ed808d011e06b408a8e310ffd351604680290036023c09681ac9a87321412d8d549a170234048808f1902351412b8d468e83209c067801b00561d0474187ff0426023c1048d4305d6342a684d01105d6330c684819918e11d063ff82090e81033606680290291148e29185b0a02302340478d3319a20664641500f8e9e18942bf500d864e023400d80910056402e10982808e931d243a750098e9e1cac2884cd3811a02440478c851a6a06646694ffd803600ac1094d398bb61c8a64ec08d011e322e6458ffd19d2065c64e4c8b991634e2803c2d51c613b16014801b025d1d2e01b80731d8a1d2a802c08d011e13340d94c938332064c6495003819e030c16450018c4a1d3a7ffc5f106d9335e39387230b1e144a645ccd70332322a7fec193032a31827fdc1fd03fe16c27fcc089050e19127b9c37b1ee53fde28e83b09feb03fc7444ff3811610ec31e4ff1852a07343204fef89d6136a7f6c0f304d602c27f5c44d077d3fa614d82c89fcf11842554e018a2e38042e54fe59f9e0374047831c9fc710242038c629fc3))) (q (q (ReplayFast.packedGroup 6 0xabc1b4487f9fb2022c04280890ad21f2c10582650d2a1bbc209839710fd401626e87c89feb16d42e185cb0f9d3f667fa85691fb13fd60448085041609943488e550d2e0b8c2c985dc9fb3159c3e04fbd8412144a130c2610ad20ae43db42618ad2159c13087b70fbe1a4410387291f7a145a130c085011209827dec3970fc509862b487b7040e09827dbc3410c093e1e1038fb49f030a741134f7b840e3db611a8fb50e4e19fa092c46b02493d4e017801d04253d060f782249e7f3f642af4f358c4e01ca785c1471e9605ba41ac1ed10693b2e30786069d8b015c0974c05879a301269ec0f505991cfe69e873f189d34f61e78d3c9d772c141cb8af29d27145c22e85808973044425c4e2980ce03c47144e7b81e23dea094c04b02020584094491f923e0e5c4904e6984d23b2a6ebc373080e0fc2455c52b115533e60e88fbc985333e41178c289b9714b41134dc1840e082448d4ab39b822a9c23d8ab29b8311dc2408aa89b1b092413d4d7d865235ee3088366906f09ac02a80ac8d9f0f44206804301ca10cc1b8883716d61b6436d86cf0dee0e6c247845a906f0f44206804301ca11f4241839b106e116a685c08701fe070c73d4c1388fa120c2448b028c43021c032846f038e18845b5488d809e0f7c03d481f8b6e140c40f85ca90fb223443e848110e92236246847b111930461698e06804f009c60983cf00d2019c1e183c71a1630426a2c4cf036d350e1158c0a9a5f0af40f24cbd8976062a0efc0e303bd310630984fe804f009c609815108e6045403480671b1930fe0e58c1f88ea04ea609cc13183e01b41e18d0b1af60f4c6be4c1f983e304c0368c3e983f307c6208c13004e01b403580691bae370469780fb19960d341ae8d451d753106609802700da01ac0c88199183e370465e8d431d1e31026a1c06d00d6372c6e04c1f87ae304a04cc6330131304e0138c13183d33360cc8ccc8c3302240f68618999b038c04d4c1f90ea01b4033846b199a3112609c02700ce01b40348c13183e053408a81691a85328601f80e31941398e37283f29cb308bc62e4e3f845e08c46784e0d845a33ca1b1c3631ed9378e192818a9b9f1a8c1744c3f987e0f5c6e5c22f1b9d36462e58e6905c936360b48786980b0f546f34027804e0f3c6024d7f8efe145a602cc05004e01b40128c3f07ae3e24620c22d1b4930a61168d94804f310460283c300da019c0128d7f187e312c1e88c451f1230a40138617199630f2013c02709fd35fe03383c307960f1c6858c46804f009c00c84cb074530f61158c3c9ad7170c2e84d5782aa06f40f24d49985211cc6044c419882127c453849110f9351e2c682e49a8b0bac6f14c3f80da01ac61f8dc09a7b0f5c6f84ccd8786342a602c06700da34f46028069199a05a40ab87871a8711e43c14d3d879e209c033806917f22ff40aa84730f0d343e36e86db1c721904006813a988313a46874c37988230da695c5030a21343e24f8d0e9a17009c00c83a4994306646854c8f991e34f40cb8ca0991f06640c98c8e84eb107c13a4d1187f61572687c49708fe2252686c37507e130560e18ff497f71a6c1714bf184123a825f7cbef17fa2fb40ca8bfa97df2fbc5f8819718292fbe0cc819317dd342e04d8f410245339e7c3809a99a701ac034815702be343224fc78f093d21961798e94893f01b40338019004a127c43283e90a86084c6698ce70412031406982cd00da01a46ca8d1508e62242615c2d31e69219624f8c2b01a60314036806700320094109886507960f5c614822b059a30f2432c83d0fba219440384f11a130b4c10482e30d361b04426c2bd06ad127e426849e996711cc6884c3186e23e0260ec2090fad127e61585c901a60314035806900ce00640128213059a32cc17a814b1a12127c6058c3108e6307224fcd09086630fc035806901d6342c6888473093e1c1c6394d0b80d601a4118803b1a3e01cc239862d0e0e127a684c06d00d6019c61a8cf99b0a08c46d64c3f80da01ac03383cb07ae30d2615c78f185630fc00c80250426034c062806b059a21043f082bd19d308246c04c3f9856213606980c5059a30fc15e884d08ee211261fc019004a084c036806b00d236b468f8d8108e608243f34c2b8032009410980d3018a0b34615822d045e365a615c0c501a60b340338019004a084c61f8c2a99cf339410e82bd10a1339615e8802987f019c1158c3e99a71f4c10e87f691473ed43f9c77f05c51e3e74a82f30f1e1fca40dc06b00d2019c40d8c0b02ba332240dc06b00ce055c0a88c008fe701b403580690032009410988a30fe61ddc1048d1108e636123f9c019004a084c03580690906206c3f981351843082468848a380320094109806b00d2019c3c387e7041230840ab8d108f1f18542e185d11d2a0bcc3c78543114622423c7c78f19a6223424c885c99a7120c24388648f1f1e3c3c0847f0f0d2206440821d1015228e3bd848310360874451477b99a61dea60ec2bd10892246448821d1021303e0348c0f02ae057c6874c0f983a01a40338155181d30760338c1c827f087c32a813e99c701b403585c51e7d31061158c4099ab0cac7db4cd3843a1e4a665c0d3018a0b32661c4c90be532ce0358067186636ac1188d82995308bc1168d8e994b00640128212993b17ac8054c999cfa007c7414c738c5a) (ReplayFast.packedGroup 6 0x421c18b47f38fe6144a86ac481091a26f217dc14b05f5434e72e8fe6a1a3125423d890ea19f0e5c1ca8abc9be71cbc3418df2a19b1cbc39386c90e8a0d448578580a19718347cc90b909cd43263948fb4a18f150c378473985a6170439c50c582e206c2861c63f0dca2db23a6c74d0b0d430622e8586a17f0aec7f090598e460cb43a290590dd53dee10e8f7aa17b0a9c37550bb843a147a85cc60d0dd6113c7cc416382c606c285bc44709cd1e463c882e2a16b082416988a29faf170c7eb50b3870e0f02853d0290a2d161615c8584881f114c2074537836214dc0d9449989322b0c24188fc9207429c567847d120542c62e38604a15f15b419686ea9fbb3f742c350ad85721602855ce770db142a672e84aaa14f11e4249890e893311fc24c8906a14b1344196903288d300bc01984688e871cc43a150a3856e1602850c2d31c612b9e23d8ae68c3703f430d509f85360da230dc1751d02186a704ce091fcd42762c982e2a1370aec31150978b7616dc52c501d8572097a75cc2b706a12b7656e8a09212e28ba56ecadd1d72125c4ff4add940a124450c4781804e1e02569cadd15a6407484d5051a11a0c5a56ed09d20a22b7284ecaf7160612145634add95ba11e4586509b95f611fc565509988aa115c4fe509788fe289284ac4470892413a849c5bb0b72276a848c31906360244846508f811e024418d508d85ba0b7c01a508b86820d9a7ebc60d1fad42262ec8e14a10f0a9c30250858bc21812841c317210315642d8507f824639e40f0507d8c220d04303507b840a0b8a29fc53f0a7a41e622683b8a0ef1cac7de5075865a182282cc56d0b01413e306904e9f3b0c847ce861120b141ce15d820b185541c670187570b2e2fea3f9c58d0fe541be02880aca0db19a43378e550bba164c172506b8efe3ed2834c20b1f3d142e28585b0a0cf16b418b506588c626f2311c6230b95418e2318afaa0c31cac7c3505f88be2c2236fc71d0dbd41761cb8f92a0b716742cf853a9b9703d46e550598682404a82bc01f1d5d166e16985bf0b351c861968720a0ab1dfc174505383ba0d5a828c47b09222b3a824c32503064122827c5c30c054136105904b85a60b8a256c4c9064a12b241dc3891075373e6e785dca09312fc823c5a10be53e7e7cf85dca08312044b44ae189022b82396c72d0e5e1a8c37f904105cd4116157827a95672acc555504388f62882820c59908d940fe1048fb48b231a8435186ff0bba16442365013a026181a81ec4631c0d40ee23d8974a07338cc28950378b8a150272dce5b095d40d61938130a06718347cc483d804e20f27cdc1711f3540c616982e6a05f16cc30985f2a05b18443014e659cca0c1a815c46d20531bfc39650279c123e42812c5c70a81408e0e7810903153e761a08f9c9a8f1c8c30f87571caa351c2e541a183ba0682810c50320113e4e7c9846ca03f1a6417148ff891e23fa80ec481092e2b0a80dce550e1d40560108212a02316742f947bd84121ef2785cf0b02d9401616182829f3b18447ce41318b6604c27fbcf9b1cca3a827fac5410a7a150c1dc4fb18b7a3ec27f8ce550f191f7601387dc9fdf0af47d24fd988ee225254fc477153d3e762ad86089f33170c3034ad38916123423b8ad291ff122c23b88fe9efb12044834f7983e2084a5bfc4eb09e22dfa79bc5db1f393c66246847714493ae6245848d141139a602d83a69cc3070475c4643838a190a092c0470249188621f8620993b179c64e4c7381d631ca725c0631fe138f60738f189c5310d47f74e0583a63de2083c44d020d1dce07587729baf02347144d8d8ad2363230cc0630c31372e14e8c9890e3071c43847ab898e1eaa6e4c4411fed35ae0728f36999b13347be423b852208ea3b4c2930ed11d9e01b876689eb132427a4bab80b639a25b6c4311bad2da614e8dca967f074c65e483781e620da452c03f199921fe1558fd0828303d40a0475b81ea1d6a417c3211c9512e60e984b88de318346b546ef809220ba27ec1d309f91bae3068e608d2f0a8c70244f583061302256c183097e16bc18e4413810e02247cd4265889e0a9c06e426184c23f640458085011215a445285d9095a1f2443d820b072e099434b8412895b098427a88a516d215a42568fd9080a17bc2f0808b010a022425d887f17562cfc37780b30dd603cc18a83688d2f1a5c378487f9fb2060c26e86eb1f3221fa452ce3d0ddf17842f682611fb23e6427f887e895b3f6404580851b9215a425685dd0e9e1a5c37688a51fe912b67ec8dc9095a15a4377887f011602142ec900516da104a802c6f10d2e229480246ef9f321bc43378697033a22943cb44ad8ad237247ec808b010a12b445286ef0e9e1bb47fac413072e1f0a377c5d90bb62da43e48183202112b62688fd9010e022c042868d0d2a397437784ad1f32104c43f8b6d89ba0e5c43d4b69810e022c0448b6d0aaa2da26e4c4d11fb2021c04585691b921a3434a8e5d0dde12b47cc884b09ba21fa27ac4f504c11bae37886ed0d2e405227ac5ed0bc213d43754dc9810a02247d087be8dd715a47ec85e1010a022443f84551f321bac37887590d2e37247fa86029b93154c6e450198bb21d3a6e4c08b011215446e44ff59f423fd280ac5692029405e2ed874ea02b1d3c2ed9010a02716a418b5011810a02247d087baa017)) (q (ReplayFast.packedGroup 6 0x21cc0b28bbf17862f042788433093a2dac36b870090e721cc43b8af709e22f345ea8b63008e0dc407d8f2d1b99005e2d98b7717022dc40b2820f009a2d4c5be821300c203ec0f381f116e602248ed8b7b15a60f7c5bc804722c20dc400b51db8bd6179c1ee875b0dde09fa8ebc5b323ae056c17c8b76a3b3082450c51d78b66475c489509d8a2e1cbc351909d1c69475e8d488d8a3ab44e41b44eff9dfe457a10bc2170a21474e31988a497c32b1c08f896296ff2dfc5f08b7ca3a31b5c3664be189da13c45f051cf88320e9a8e6c11f1425339e072915f0812339a8e5cb2f07b22c9a8e4c0eb1efd471e2d98a250b662bec08f89789d6316ec75851c5809e3b8a8e1c971023624ea8abc5e90bbe13fa32bc04722ad0dae32b82eb06d60ce28e0c975237f288408f8af697af11cc2388bd6a37b15a4284855ea17716fc85d51bb9d5644428dcc509236f15d42af51b582062cfa822c32f1bee0d4411c9044a3670cbc2ed8e14a363082c3f951ada35a24228d7c88b0a8146b648190d1218e246229dc5750a7546ae02880b491170aa444551a984121fca8d3c5d90c3d46962ba904ea183430428b51a387f613d28a0c44f088e3e126d7c5c70aea14f26c4c21d228130de6c48c37185d36266c4822f045a366a6c4cd89046236ba6e9c433086e374a8d0c05f01d20a1c060519f8bda17bc0d9507f81f606f483f519d898a13340c5513d8bda17c413f512d809244b269bc56904920c6c18b85ad021e2cfc2b14c89a27a34dc644519b8bd617a40d8513d83323222641c1990326320a6e6c473227534ee0df80ef0c8d33b62df821d227933ae6cf8dcd045636f266dc6112262181a64fc3930a21323664681970326327a646cc8d033234ea668ccd118c9326e64d8c5899b333640ca8cea99a333b40ca8cda993733440ca8ce09913326c0c98c88a33300c40a44d37832e34da8cbc209040e26023dcc7b901b9465601d8072a327057c0aa8c0c9813057c0aa8c08a32300bc093518f81fe04ea8c6c0ff02ed462e19481b2a3133fec1285187888e12ec4474f1583a20c5478a5185888e223a8c1c1f70a5a088a8c0cffb1ca145fe1ba8439075d45f601b80729063075c418430985ae0c228bdc1d7028d45e6044808719094436019803122193bee0de8efb027145de0a68c5ea2eb010404d46d58daa18ea8b9c04d0425442e195856922153cce0778f32a2e307dc1518e82a2df012c096516d888a0e0c1e04f5187963d42221c4430ae541c615582268fe741c42c587f2a0e341c42e54f0980b63c2410a516b888e100a8b4d1691192123446348cd938a273424788cca2d3126c24a89c08263159c09851678c26174272fce5f0955376628e8dd890f3159c43c40178dc2005a8b2c5331ee544ae01c80fd0326039c0bb912b00e5446e0e584712235458e21f8b6aa2c310cc2398b6aa2bf10e41ba83aca2bb03f40dd81769ed70f542058f6aa2b709440ff855c9c7b13b40e08e3ca2b3042459f464980721922792c1cb1e49455e1b883c722ab11ac1cd5153914e454c3c3849f093622528a9c49f114e12042418794a2a30824451514f8a121f328a6c5af0631452e0c18325063145261f6855c9e8f0fec7a3514782e63b028a2c11f0f193e767ce84bca2870b54184514185ae0bb21e4c3c91bd544fe1018fb4a27b0b5c19782ec8f630c8c3d850678f9a092483347cd8ad21f32453c49f10fa229a639c43318e544ee0a6913aa117184484550ed899631027ccc4c921d9375e0ec8dd69b1b0c8c6c647ab8ace1eaa743c60d1f31060626481809a1f0184743442780c2343a212c4270bda109289dc1bd22353dfe1e9803d00e51d4e0a98c73079a38e43a98015000a3dfa89cc2c30582037227dc60f098a13ea7ccc5c30c060ab47cc51378c8e1af42b94fdd9fba172a89ac11f1d4538863078e20a26701641d14e579cae3a8a843c605054e421c18d810f03153ac675885caa2630d141a180dca1170c84845500581464012897c04f00fd44b607880b0a25719743144f8386523e0a894c46108d9449e0db81b302063ad2892c03502fe424288ec4d109f1370e11c83069b17023c048831c901f370c4078d8aa207024c88e41818302440a891c29b0542157a6b5c0431ad544860e781090285447e0e88e6c9f1b00bc7c6511d86fa00d288dc0fb02750e261c48402a2330aa4111511788960eea60ac4751829417e831905f15fd12fe0be84be995300e40394c3b840a3fda613cc3b184e32a46c15111840a08ca61dd111187544566d684751a3d444e1558222a22308c41158c32a21f310c6e688ff845e36f224cc8ff093130ee6d58ca918754436170837ea2171334817510985aa0b4c51c510783da190a882c21d1629440e23384bea203115c22a8abaa1ff0af44fd50fd8d0a19c219fc33d067d43ee0bd831aa1f315a42668808a1ef0cac05182c304fd43d622583e8a1e743cc248847b136543ce4de848513612bd657a849108f62b3257acaf5090a2b12878c47909262362877cd7f05c543b60c184c2a1d7273c1058a30a1d313447d750db872e436a441c4dd1105439e1058790a1cb081c4c550a9a1521d92871c5c50c2643862a185d09f4f184c7d350df842e3ed286ec325069205ec18c50db872a2b0286cc3950fe1435e1cb8395157541962309064a0c711848315087868e) (ReplayFast.packedGroup 6 0x318414a80c10e36075c635846f1c511d2662a847318d20f2c21983bb18b2018c0dc8b3501de307c32c86530dc20eb46e480110c820a243a44c1f82aa0eec62c813d183e484290ec14b0101486e2388c6aa4230bac6304c9981da315260fc1b903aa07440ec8c511f96307c63543bb818e035c1dd8c5119324844741801f2433331473e4c99818e035c0a5921519322fb21ddc0c701ae3a0c00f83bb029639f490a8bec8777035c7418033242248641dd8c6ca433035c11392190a5a31b290ccc6501ae3a0c00f80c7242201f48b88c5b011206e4637844105260f0c62a8c6908e603bc8ee521197da031c06b8e8303de315c1188c5d059a2fb462f823118ba0d749088c548c43031c06b814b242a2fb473e801f0c42485e7418c588c4331540aa8c51039e314c06382950c4231b2446c46f22c6136c38d86dc8c43057c5f6814b111a318c04083dd18ca31a40778620a42b057c62a521388ea0ec2908cc6d17da039c63081b901ae017c7399171044e315c62d85330a5a3194637844123d218ac8ca83cd18d1483e13482c8a41b14cc636520b88e63142904c1d50291481e2238c6aa40b10c41b983f29ff3003409c42a38a320a8c62d829d18ba0aac6378061050a3fe438e8572827f072403082eb001e190474b867b0026087a007c00d001e04fa901cc6722da3192900c14b02a6050c62851ff886e31a27e0c3dd18d90eee1ee85331f820eea061c01b0126030c6338c6d00fa31a41ee918318c947f603380f501b947ee13482c6a3f306fc145863ca3d302241488640a3070f2c07780650862022c8f48c5d1e9a460c32081bf03823184635857d0c0231ba8f4d1e923f2052c70e8fe301ea03bc0328431011613c47a886f30df218f433b82851dbb3b740f251f9a3f231ac70e8fe318c603d407784311cfa00747a886f70db6458476b8c50a3f338747f180ef086213bc22d86f70db611bc8af5183a30606f40dd8c5118a6331489051839e9a0194045843101de18f437983750db60ebc28c915f01de10c47a884731fc631441ef912f0a9a059474a4f4d850a0a1c144828d18b631648c18c6e9a0f072c0e38d0683ef07dc0f783231e9947de1ae8c5ea3eb06f48f9c14918a147c621b8c6ea3df0ee4065807ca0af415c03e51ed87b638428f5cc5b1f76314a8f4c1bd0376341e6838c50a3cf15f46345169886631a2848c23118ad3ee60b283cf17d93ae662a81bb1a0f3efc629414198da341c1ee814118c9341e07a8cc50101050670e8c6301ea022414b80630a3a11041b88c5518be05040b28c6101020f0c1d7909118d133160b28c5e8a530c3c1958e508a4714a42914c8987b222aa63dc32b014606da63aceb91f7241ea1b0cc8906c12aa60ab815d02be3312490c92104b2095463d492198ea095c68a491b9552256408f89fa919b45a446648b39166341c490811b1235341e08b8119131522ce46388b3023e230225fc4c9097d2e2e5c58d07081631a25c5c40d080e319a5aacb551716479c5a2487f889a21fc29c8033078104f60de84730279479e23980168e9703843a551e180a204ba8e7c055239d398e73186f4a3b3016409751cf86fa473a5ebc5b304122f5c23b848114392f5e10485b323c247625b2c47308de2d925b0c471002d2d3e5b08b4f17ae005a8f2c44d0781478e2d982f71649478623d8a2ea3bf16cc17b8bc49dc7015477151dd9d12109c8edc0150759475e6cf8dbd045a310a8eac38908060b842d8496f917a25bc08d8938a38f22e423c88baa3830f341e28c48a37f03d4708c04f00f9105e20b84b3230934c600f80330749334608f8e30999f133478d45d38ad2174a64bc56b1c21325601683c09143024c04888a08d3b1a746674c25992a34c40cb8cde97ef065c64b4bf5991e33425f9cbf5184a2fcc12a8bf6984b095c12c8c24a33706540f0513b8db60eba848c6e11a7530e6048808f18451a26048808f0d11308e190831a97eb2fd4611825b187114ee2e385090a750b86019803105c1142e2e3850a9e5b0c8c135829f063a074406e4e0186564752122c3231c0209148284e01806a061c8484dcd81e602ba6c5cbb11de62eca5c0cb2f16f32de45f14b7396e628725bec8cf11ca047c45a4b7b87ee1572066c5a30bd6179c048808d1b1609fc0664b79879a2f625b9c39714252d8e07580e9176d2d76223844f0ab91df62dd877c8ca3081c4ca4163840e264200bc5e90bbe13fc8eb8115002e05a45ae81630ca247042d98f1882c7475c08a801702d2058c5aecfbf2335058e0b1865108d6471c2dd82091c01058e328811f23ae045400b816902de17a42f58fbf02c6250a384c59705c519463288a150b661fcc57d4017a3ae052c2f485df002e11ac3848b5d178a05945b384ff17c644ec0de84f10ca619d48df8f3296bb475c00b846b0e12052c2f485df10e60f7c5df8bcd09fe05942788b5d227606f45108653023e19d479948738b66153a384c5e90bbe16cc5c08b7907be13fc5694017802e19461048a14802f455c8eb814b002e21cc5c4816516aa03ec89d86510cb239dc3848b630dde2cdc01f819902452d8e1e1849d09e22e32439d1d702962d4c1e18873178a05945b3913b0cb21c2424e84f117c521ce5a9804d042607c40f3820f23b621ca5a9c04d042607c410785eb0bce1bbc78e827e90e7475c0a583c307be)))) (q (q (ReplayFast.packedGroup 6 0x31ba0e3c29d0441071633d8ef91069050600e81c50192050463782a118ba0aac62c822f24322fb20a0c1c7038a04246298087021a042c32f8b3323ce317414d829d18b631641fa85fb02822fb463685230a5e3192291cc5900c61104291863e8bf70fd40e291e718ba0a7462c80630212314c14d8c5b038e021c32f92030c7e05045f6852381ce31521fac10918a607148f38c5d053e318414d8c5b06060a7462c81ed0cbe3a3411f41c78212314c0dd8c54838b00a401180b90bf6037406f81c518c2088462c80630212314c043810d0216197c0188b3318da071c6328e2b07860f641ee8c6318d22fb401e8c5503763cc4731862718d618f430091f0838f00a401180b90bf6037406f822118b2018c0848c53010e197c0e38c6f0a3a110462a81bb226d071e0188109021604342fd8029004602e406e8b330442316463685232446037c0e28c6100c6314c043865f0bfa16c43008c6b038e191c37383f50aae319a2fdcfb91d7210bc06581c518c2088462c80630212314c043865f0c8e1b9c2fd8c6f23ce31748fb82cc8bf710bc226844f089231946358c6707eb129c3b741c5983e04340858b33038a148c63641c58062307c0e28fb90212314c1108c59021604349118063166617ec2d88559220d071660f8fb90212314c043865f038a088462c80630062042c08692230c8e1b9c635922918ce129c1fa8375244d48a662980630ab6441e8838c5aa447488c635843f244f479463252239666479463292230872319a912c22f17d9488e2ab85fb0b61307e60f8fb98e9231a260fcc6f2446042462980870cbe07141108c5900c6480c32386e70c8a1c740188c1f18d63ee428e8c6518da45b41de8c6707b231a42538b6d18c53ee632f8442983f480c0188f4518ca317c1108c590a3a018c0848c53010e197c0e286410c561b6c8bd814b02ca3ee460f8beca407110421e9202a447171c086810b166614242d8465f850a00bc741865e90e308b462b465f98b20a54630829718de197c331c60118d5197e62c828f18b60a5c637855b18ce0a546309225062a314c17f828918ba02e40148285244647f45f68c55017e03e401884a710e2197c331862b0dce0fd4003837518ca41e41e18f30a44b31641448c5d017200a41429223052a318401180dd051e316c0178e5105860d2a911cc59052e15dc63750818bfa4202910c6030b4a1572731c05f086a1d2405c86410c563dfc0a581471fb52e2e21b8c67171647d41b98e629fc700cc1e0916d077a319c2258c6b085e31b41ee83d917da318c7f184eb06e6398c3b8437f8e922ccc7bf8c6306fe01cc1e183cd18ca31b429983bca277018c62d80890c4e18f4446cc61037e3152321c4ef03823194219888c8c33318c63283710866019404983c30e9202e4223861918de3154321806701ea47f477a8ef7053e316462d8c610a3a06fc89d91e88c87024c30c8c6f18aa31946318bed24421464321522188661d24910461998ca318c62a80b9088e0a848fe8bed08661d2430c8519244330c40a5815322f6314230cc03d06e210cc03287490ab6180462d8c61011206fc14886410c7e18ac7bf814b02a631447c08ed718b203e430c4b6b8dc2318c278874924423194032843322c22dac2be8c5108de31bc635855b0c02316c6308089037e0d3c8fc867103ca052c8bd52218afa31b463792158a5645b28fac74918ce2e2c218845a8eb7113405c82a123fa006c3ad8c6c9da30ab407a8ed09ff33cc462a4fcba3ce3172798c0e71df7057c03946b99a0e110414980891df61ae4321c51d0c851ae60448293088201943a486470dc218f431383cd01721ae277dc0650e92191c370863d0c4e0f3405c85190d731d44909800718a201cc0a581468d6f0a4c11e43398a320ce4321cf8118b10ce677d8bed08661d2403280b90a3a31bc22782a10c02318419c8ef701ba316c04781ed0c86314a19cc29500d231440e482eb199631541a6815306721adc35c86531ff2030277dc0b918aa030c8c18c67088e3bd48fe8c59054214746374e29884e0eb242ccf3918da1886010875b18ba3d3462a80ed0706319c045837b18c600c405c8c69084a2e2c21884f107a2116c42c86f323ea18f21ddc0b9050a0a348fe8c5c81730eec5f680b9078631a40638e1107a2318a1ddc0b907ae31a210dcf7f18c502e61dd8c5918d202e421a8c6b03b231840eb8c5105d631540e98fcb0e9213c40aa92151df502e663481b918aa02e463081d503a207646288fcb18d60554238813b0cb21c7c71440b998d21d2410d80b918aa0eec62c806303720a5406086771e6231440eb8c6b09de485431081e4a43f008403d5215818e035c1a6834f059a3172310c1d70c4231aa798c3bb18b2018c6348749017206e414a86410cf60bac10f801302aa343a05ccc690e920eec62c80870172314c0e781d103a631446308c6b08e204fa6e4c37b1e611d260778c54843714643a48c6518d2086c5f68c551b920f6c63184f10e9231948b68c6918ce2e2c1b992119cc6116a6e4c74918ca03641df421b9b920eec10d8c589b9314643a48c6501b237246318f7318d9372690a8c690776316403181b91efe189c10e864f0c7a021c0068c530272073c6284c1f80e6001c1d74b35878a3d3a3a4cc6908661d2462881cf18a6021c0dc83bb18b2018c62a80ef03aa) (q (ReplayFast.packedGroup 6 0x3441668eed085e01740618bed03ee316462a80e718d208ec637844f0892086c6358c670db6022c725826da3ee318211dc0c317da0a5c1168c5718be09a41ae8c5b111a1ae43b9827c8437030c5f6844907ea31a20fbceed0be217b40e6d1711d4e0a02068c0db059210bc06d80c317da017c00780b904a603442f782cd04da09cc62d8c57011207a41168c5918be0d7462a81b718c2039c0df82910c8a3abc34581f70476086a068c0db059a2ccc1b18c5e80bb31b402e8f0518de0eec62c851d18ca14642a483c318da01747828c6f07b2318c28c916d18d22e2c2788c5480bb0eec62c851918da030c5f6805d1eba0b2463780db050a0a7c14d851d18ca3dcc631803d0a92030c5f683c318d21d2421b913b1ff101761dd8c590a3231b405c82c118d214940e68c6500da017462d8089051e0344635844b192a0372068c3d918c6030c5f68d071cc5017663683d900da030c00780b904d23bdc02e83b31fc603420e6c3bb18b231a41298c6d01862fb42198339039a316c1348870839b31ac3a480c317da017c044828f03da47dc63081cd1d3d149628c854918d90eee28c8f808187030c636437198ba315c17dc29b241d0a8e16482530d6d09f69038c66844307bc8b940c384fa31bc0618c6507ba188445540c3818631747a68c690e9231541108c51038f10cc0de8155079611cc0e3801123b909f60618fca838f05541e581c681873154061827d054631ba13ecc6918aa02e43ad827d18ca460c63342a398aa030c1518e1d18c631a462a83dd18ca190c8c18c6b0c32319a151ce1d18c603d41108c51243a0a8c239847118ca216463542a398d20f4462a84f1086e1d241108c51037a2b3c27b885918ca460c1b88e2918ce111c1dd427d88920a848fe4221801e02e466281428437062462941c7837a11cc71441c588660f1413e413f837e04fa0bcc37b191105060e08ff2827f0d3c0f240299ce64242007c1c518ca45a462a800f18de14947dc81c70282314432f80f9037a149a007c00f18d604fc7dc81c7038a31940a08c510cbe03e400e80290172479c62e8c6918aa06f43a98bed23fa03d42238e7d18ce052c0458e88827f071c0bc8c59038a31940a08c510cbe3ee410d8c6f0a3a04fc630829f1f95086e0e3817918b20504628865f01f20ab41538c6118b607241758f00838f07146328141241505e6110821b053a317464c814118a20aa463081c90545003e0078c59038e317464c814118a2072c017822505463a0a007c14118a2003c175817918c1003e0e28c650cc631bc28e814118a2072c23a865f01f23ee40078e9682f3315432a8c5d038a31943318c6f0a3a17ec268817918a60504628865f01f2317c1ae8fbb18b6413c04482fb01ce34f45f642fb839611d417d8e888bf70714632814118a203e414d829f18b6318417585fb1e49198e2928c550caa31747dc814118a2072c0e28c6508ea197c07c8e891d2e054c8bb82eb17da3b446304655828231440e581c518ca11d432f80f9193231548f38c6f0a4a149e0aa8e888a4b0224045866318b505e6293852518de05e462c814118a2070c04381c518ca197c07c802901720a847dc865523fa2fb462a8c6902a610cc60a8d0f18d60bac3008c608cab1494637814118a2070c04381c518ca018432f842f0892113c3238c6718d631a4370837508ea0f2c1d6452798ba32640a08c510386197c04380610caa191c38f817918b2149c1758c610a4a31bc3008c6b038a31940a08c5108ea070c26d8c5509de31a2331c55b18cd19560a08c5102f2316429382eb18c2149463781c518ca10fc3314527838a31948b48c5d0a4e318464c852518de050462881c3010e0714632865f01f23a5c23a86628a4f32640bc8c59028231440e28c650a4e11cc3b64527838a45a463245259f720504628817918b2071463284410386197c04380610c8a1c7428e857287eb3b94633417982f2086e017822482f300bc7428c6118da14b429381c518ca31bc220814118a2070c04380610cbe03e4018802f038e317464c8e8322e218fc06d8c5b0cba0c0c0bc84a51e7d07160a08c510dce050462881c50ede316462f82eb18c219545f683f504361464030865f00620074011802901722ccc5b58c1f18ba0d74634834b0e92171c8468c6d0a4a14ac2d88c6f0222314c0439136983f19549124b6b853e39623b7d20d043519567e08031003a47ba291c0cb07710fd610d8c6d0a5647fc637421b80620f040a08c510cbe03e4217844b088a31ac6338c690396022c3a4821b1d12148c628421b82823144225921a838b0504628865f01f20714217844b088a31ac6338c690396022c3a484711d2d071601883b90282195471c862d0ede2fb410d8c59038a31746348fdb19323dfc631916518d9071601781c5053a0fd210dc76f17da195471c862d045e086c62e80b703891dbe32a86590df60f0c1ed8c5518d2318c27891f516d631740e2875b23e1086e0a08c6d07b23f6c10d8c688cab050462886550dcf06f462a46558282314407c81390a47055462a41c582823144030865f0062148c14e829f053631646308c5b039202240e28fb90c8117ee32a88348a470504628865f01f200c4011802901722ccc06e91fd01be2fb462a8153037a04e46878e39010e000c3168c5300e6043c08883c31c5631b21fad1ff1fa2) (ReplayFast.packedGroup 6 0x13fa4dec4c92091269e71684289343083c10981f1227909b625d826c92df038c8cd49218386463a1afc4cb09fe1784211435b86b60d7c2f9491982aa3982489c913079e0f2c1e38c469227244c1ea83d11895244e6f283d718890aa6154822692070ad42b88580919716fc6c448c587d63bf41f441f58a8607d2461c6170e1122ae2658f1a912705cc854488d9fbe172a438c1152189216628190ba8baf150c2eb419b823e066a3bfc5130efe1d2241ac80f01ba139466d480f89c615dc81647d1812e37f413347b98aea3e142b285690d2d126624c8903158e24242438af68bf717ec4908c788ee70b841c3476f8b8a17423b6c3410ed315d4375474985aa0b9a384c4cd09fd1c0682a8fb48dcf082482a8fbc8bab35d4690815318650d56281874085471b9c380874906aa11dc24782a30c2a1da42ea898d13321714384821d138d0a8e23b82c7054626323b4c2f31186231446085430e12087446543558e921c0437389b10a86270c281876d0ada1bac19687690b0e13c44c58fbd0e5e1cac364901706aa26841a089a68edb140c2c087698e8a1c9c7de898a8e9343543a4475b8b763ab23a9c4551f491d360ee874c854708241518751841e2e1a3a4c74913890a8e104874f0c3e38d43958e5508d60a8a384c20905a62fec33f82328e031b9c3808709091a1d2623b89c88e3b08243314709891e11dc38482bd10ca26a2384c8c50a86232c46190b511811c0637389b1057a269c38085431386265c28185bf043a2194463898b04123ef416987250e5e1a9435182f102a20b9a380d0d513891b9e245847f13791b56021839b0daa026a331c74f0bba1cac35186628d73082c33dc7270d36198e38485128cbf10cc3a94655837a0782322c15b1e45190e0ac912a8c430b5487746198b8e137c2bd86028bf702544908d1304b634a212bc09504ae203a2bfc387077114c600f91908a4f0aa47ad449d93fa0e5c4ff40bd92de02f408c811f11bd02f64858117143502de24e87010e0a1b5c33a83ad017a02dc0f0452587aa38f474c8f308a23056c7998e791e45136e21d8fd280a306cc02881b08937187c1fac58f0a210eee2b490348767224c73543af8206062a1bfc051015d0dc61c383bc86c7159c688433986720d8c60d822d1ae50d8e118822b18310ce66b68c17045e35a217dc315097101fe026807e859315a4124832305010b1622a857e85471f44289429b931e3e1c51442898b1e380a13ecde3062d049e0188021024d09ce6098273092a126c57b427398262c34609848f15f508ee11d8919121a11dc489426d83a642da11dc23b21a2242211dc48d1ef9062619483210311087e28485448437097478982e283f3297423d8a5683ef15a4124856282730fec7b340c38bb2382205fc32906d100ee0778f70805303cc1358fe8801f05a417a4005800a030c5f6800f18b20a2414a828f045a31746308c5b18ae317c1ae91fa801f001405f800e800b00148b48c650052032c8ff8c6918de10c463383831e5e31b2002c00518b2003e0078c510052037c06480c317da089c636853318d23154632920b0ea5001601d800f18a200a406f80cb01862fb402f822f18ba31b462f835d18d231540a981bd03ee18f432086270db63dfc09c8c63000e0014687821d0ea2372463241f78112021c8f541398052037c0618bed07ae01ca01dc00f18a200a406f80cb01862fb402f8c61039207dc62e8c6918aa054c01d8c5905d608b4636813918ad00ee0fb8c5d18c2030c5f68ea718ae00ec0148f81001e314462a815318d2072406f805f1d5e45c463681f918b614c48f4862b06fd07de0618bed046208bc0fb8c5703de31620fbc0290192030c5f6822f242d04e609c863d0c82343c313867b000a004c7bf8073043e318c1e685191ee6319209cc02918d2003c62880df01862fb4044800d18b604e45d58e3918c618b47bf40d189de136a05cc481091a2a9202ec3c31c59003e00780b9029100a602e802918b2030c912402980ba00a415591e718dd00a602e80c300522fb202ecc5d18da034402e8c590a663e0202ecc6918ba034403680b90436017421b843118de319c150809301b9017610d8c5f18ba034403680b900ba31bc1508f0501ba08341ae8c3880bb317402e81f718b60a3c634874901862fb402f823b011244da11dcc5f18ba3d5c446421b83ee316c0f6828f01862fb4634874918ba034402f80db085e112c2268c6b18de341c04486450d160a8a0fbc0c317da08b41b840d181a2319402e80b918d207dc633821b18b6024477b8ef518b208ec0348c5101862fb43738773052a09b210dcc6500ba030c5f68c6903ee319c139827d18b20a3c10d87731d72314213ec0d1017201ac14e87b884e707dc6338c6518d209cc7598c5884e701740618bed1dca1b6474681ed051e1dcc7828c6f111a1adc14f82c483ef3194634843301862fb43a480d100be003c05c80931dea31640fb823b18b60b34782829f18de318444691e90cf61da417591f2847702e46658ef683ef034405c80931dea3164632805d03ee31bc15080dd00d2314410d855b18b5086e21980c317da1d2402f8c5f06ba318444682eb23d219ec41a41f78866030c5f683cd0e92017402f800f01720a5c1168c5718be0d7462a8c61037e0bec62d913b23d21b6c1d78007240201ca068cc6501b6))) (q (q (ReplayFast.packedGroup 6 0x18140ec832d01ba0d4415782bb136a15a41248d6d0f9a1584052850d22d5202e2c485d90a9a2a8415e888c8a9b1ddc2c485d90c220c841a0880b102213744138ad90a9a18142b6900b11191536405881109ba209c2ec87770b52171c69b8a4b15ae08a42a6821d1745209e2ec877706821db4375881b95ae41c4525821d0a922e8a408c77721162b4c179849890171ddc405834120662b4a405c777068240cc2ec878f100f2bd456c478fa0fa169c2628f9c8f0f15d440a47819f5223b23bbc5db0eee29dc53e847714f11dee23d8a788eef17642ed84fb14f5034e28485750abe178440a406d837e22347ee8299086e03bc76d406b8a921bc2034c5d91c15019e18a818c804f14242e285b3234a18047c28dfd004b38b48d740238a1215a42b28697206d00663c78ca501a60094035806910820bcc00c87770f0e1e04871877b004611cc6104023994a01b403582091b0900664038841004e009406982f300460064096881b101611f4033854310b5202e3c780d310ba438c4484807804a034c42082f30c2a008c00c85d10b8a04b4033847d1122206a3c7c0250f1e034a3eec4d10ada40b23ebc22b1641034e3eb888501a63f6445347d781a621f23cac5d91d591e4e67f8e0d180509ce12482730f0716b40fb40d381a60be40128617104e00640118709025d034e3ca8845107a1e1c23d878280cf220443a880b00d601a4033813519a6302a062c11903b608746704025818a01a403380250f263e2463080d28f27332c062806b00d2019c3c5c3392326057c0aa8d43181117ee1168d1e893f2fcc0ab85fa818b204424f87dd22ce0314420878110221e2c19687d70b9e150c3c982bd0a0618142b685810e8a1c9c7de87768f1703148a980c50f0220443c387d700da01ac03490e30f16332c15e877b22291f762e188108f1703143c387d700da01a466582bd0f163744696478b818a1f5c15e84dd21121e2a3e9c43307590bae252840281a701a40338aa9180e05445fe40c58fa6009c40387dd0032009410987d701a6031416682bd041201ac0348d1518560bac6c047d3994a1f4a3fbc2d318d51f8616987908fa7215460787d301a6031403587e1110a1fdc166888119d11fde2a18ce28fcf17742c785148fa7303c3f387d31082034c062806d00d601a403382cd05ee214487190ed02d2045460e87f710d61e341cb85908fcf215406980c5112a0b3437887e700d6006401285431122084c6744c1d843a347c2398dac981f0af43eb4a358c1e42c2410c12f02d11f4e3e9881185ee21023e9c81121c620843e987d719ca08242818513a19a144a42aca3510812046405881110a311dc4534841981e21044228782909307040f04841981e2104422847b0f0d2116034806702d9210674a8795981e01a4033816d0f2920f624a848910e91f5e3eb884110a9200e1c68e4e8faf211441e8e61093e438c42880d3018a0b3460e84dd1092176423187d70a063ef4392859b100530760358067003200941098c1d1b3230b41178d869cc33984428850309a2210442a904f0ada1f5c7de87250e6242ec4014e61907a210486388549cbf142472cc57520492106422847b1081395e2d784671c97093c18e4e3b8ad2092444e831b0b4616b42f985f70f9930168988d7a8793301462783c91be131362ae8563054e4622602cc0523823132715c2d705aa277a714d0af06a133be2c882e50b2616647c947438e861602651c48d13153096025807c82c708240b1469d984a1a720cbcca3032e06546774ca3800a064c6514c8182e63cda612cc250332064c6404e1d8bbe17ac1b64e09a3de007c74180db0771148e1bd83db0a4500468ee80111c51380e042808b192137f625b8447071105062778140876311041d8427386460c5a11dc2730475374623984711ba1378e6f184e688cf119c23280349bcb15ac7114de38c1e18126e4c5d9204136be20f8f8a9b2307dc22487cc9b13014c1094d738ad2143c123855e9adb0c8c1248ec6863f047c6e7427d84fa0c7a132c09104c935a60438e9a828310c407781411dd534de1a08d2986420c5a689c20b0421344602783a69a1f143420085649a1b06b40db84c9223d342e71d89209a0f0224143864099db16441724cc59d5608da64cd06b17e13256195832312a6176c38e893a991308243104c798a06327a0cdc173033644d427690d30d3131be2ec85db13d11afe19786bf19d931b60e9818c916f123c24588b698d716ec6c84c6988aa161a633c3ed18cb15d47c24c6385ee05aa630caa902b62fe60aa8bf898bf023413c419b82e6047c0cd4c5d82e6118462e4c5998b219d262ece5f061128d62e482f6927b274449e811f1469316e02d8ef298b3194c490490d9c9a476245fc8bf2386046408b8a1c917f243445f811f11c1315e0ee85db065e0e0262ac32f0611314e08f90068337395c0cd4c519fe219a2625c295052236a2622c10b241125be0dd896e8f7314243dc46438376190a292c03d0a4930e621f9212838f03bc0e3413d82aa04f260fc3231a6d306e04491a0982f0ca48024c1588723432609c40724092cd62198b3497f703d482b4bed8a1236ba5d5c0e122f92e2e0a8911a970f11bc8b14b6b8326457230cc60f0c312cce0429178831f073c0c74af7868e421a567c32522492a962e28ff494bb018468549c38996) (ReplayFast.packedGroup 6 0x17b412383050a12319470b838a893b009438e89fc860b01ac123c2170bd2178c2f682470b8e14242ba8c650c0a385c8d74247804a0c0410b854d0a8a0e8401283971ace0c141cb852902e6206c1234305a0422b5a123c965099a2b6c22a8dea842f085c12385c3212a0c121c5c5b30b8615d481b888b0dd50c16201838b0b664752123c49d042e385c123854f0a75091e10b80250b22009436f846107da00941cb873d10362b6c307911d00d1085e1238217060601aa10bc2470606009418083030742009410b8590860714242ba8564842f00942a286df004a11841cb8dc70a6a359c6f483ef0a520c0c1828de10c0215946f785010a1a0a4c10b91171bce146c285917e8a531dec5404301958214a455f42478472091c3bb83010b6618342e186eb20663fec2bc85530ab2134412885f30b620cac16886c5157629d44fe8c8112b51b16012859110161b142308397103600944498a7e90370094810480b804a257c4ae89650eca117c7d84301860212765608ab708f62ae2180c247060212743bbc5c70aea4214632449d804a127436fcacb159214a62db8eac893b0e5c24e450b8dbe15ca24ec025204238d44db820b140d0c0611c83010eee0c042b48c65004a164411c8528860315a46328545004a127455d8ac114ea2adc4ad8abf08c20cac2db85030a162dbc1808bca8a173c6c2468abc893b15a463280250b2215a4632849d0a8a0e84285449d992a0cac24e450b8ad23194012850b0a9b2b2c56485b7004a3ab2285c569072e2f4429a85f30bea15742808e330e81091e11c832d048e142c2d985c3230215a4632854d0eef2aec53a8c8113f915363bb854d15891dde2a686c594ee32044ff454d872e00943b290210d5629fc1838a068a17091c152832d047200942a6877704a207f4285880b0d89142e28585e718c9202e15282510a1e07f41d080250a8a202c2ae85e7231216d42ff8535072e291c53b8ac915860b5c281903c901718048408b6f17be129c5f34777865a1534012856918ca14a4362cac515ae1af61cb90208a5314a435e8c8114ed1af60128461023e41722a6c025157629d40b98fac848f0a9412385e70ad246242e385c31c3217fc012854d135e27f48348a448a9b00942a68591958a2b5c86b90208a9b0e8401285290a6a0e5c4d89069148d14d66f68de9094e359a294c41b1411091e15283a1048e09448ad81fd0c0215d484085b30a99091e1968239004a091c29a85b30c1a17cc294894b125a3ca41834535874214d42cf855d0c0215d42a6c54517be2dbc5f38bd1094e435c5624535848e0cb411c85350c1e009456e87650d560c1c53b8a7d091a2a0229ac5f30a52325424ec95d08f6257a09bc3231c75027e8918ec880db01b418a8f4680db159c1fd86010ac1009e43691a30b5604e2012c01900da13ec29a85c30c1a17443bb87430b66164c2c7858709c613942a485751142453c375813701ba1274012854d004e11dc87389b0804f164c2c790e71365009600c85750dd616cc3068137004e17bc2f688a10a12170c0c181b3013e395c0128f988b0f18342e185d1234a15222a6c54d158d15563a290a28a9b258c52690cf17c216448a2449d8742281424e9099179d04e626383fb02723c54260453580da13ec56944f5a1b62b2a256c4c509ba16ac2d284bd0aae098a22cc4f5137a15542564451803214d220dca0108f627fa187c575229d09f61638bae84c713747e2421f898e3ba209bc4c707f6159c2b0830f0be501b635e85d90a9a2a842c9858900da16cc306904f0dd60cb4525821f026e2fac13e835115ae3d0c3618bdb0d4e147417641378bb2153455086bd00da16cc306904f026e087e2ec8777055e0aec4da856904921f347ca8d6d0ac2143420d916a826f01b42ec813715aa153455086bd0dd60cb41a886c50c4a161c880821f0a12152210fc06d026e1af482787770ace1bac1a4855d212a139a036c6bd0bb204dc56a854d1542218442f87770b122b6440585cb0eae1d743af868f0c4a1b24036821f0f9a26d415d8df91d7a0d4422a910108a211640df81dd0532159c31f855f0c6608e46fa917504c501b62c485cb0ebe1b242ec854d1542218442f85db04fa2b5c15e835106ae2eec036821d1f022e8a13ec6bd0bb215345508777229e26d415d82c7177504de2ec81370b862b6413e856d101509f609b85a50b521ddc40d80d701b60d1c1268f3f006209f240dc0190bb21ddc09b85a50f9a26d42a68aa10b862b6452585c715ae2b3430784e910c2217c4318589107a209c30484e101ba037c15d881b1016172c7ee8299066615bc3ab875f0c8e18f434786c90df619c41ab845b108221162f684fe908310142ae855f111e100c11c803104c6052404b840d16be04d40f048278bb21ddc09b85a50f9a26d42a68aa10b86209c56c483d8bb21ddc09b85a50f9a26d42a68aa10b862b6430784df0c12209e196881b8b12426a09bc60f0eee1d0c09b881189be3d923a1c3470af2181209bc1370d7b17642ba881a85df163c15e8743217504de00c85d910222b64431904f0dd6138406e80df0bb2292c1968acd0a9a2a8415e85d90a9a2a84430885f0b2616241a886c30d8a1a9c31282ef05da16042c38137052e10dc32386bd043a15ca408c60f003217642a68aa110c61ddc2c485cb0ebe1b24405856d0c06)) (q (ReplayFast.packedGroup 6 0x29dc6f583cb1bcd29de1e883c71be129d61c9839515c929761e083e2949717642ed8a9487f30fe47b34a49876e142479f4a4787260e545714a4587420f2251ec09704cd28ce4fe8bee94132ffc1158c00940f281c1ea83d1189d281e62483d71bd5280e01883a49403113481649fd8d3a08b445049ef986636d41e68db8854f0a9c12849e38abe1584049845087930f2401149d59d5e3a141b442599b0632bc12c8da8914f229c1b349bd81ce07924dbcf431fd6413a4dac67f046d0aae15586049367172c24dc7570eb21c9c24d49b18dde0a0a2cac59508d926be048808d050126a63778c328837106c2488485142926965708ae2916f22dc50a84811431267e1978c5503263ac24c3c2092095261615c89a892db2d6c40081b692cb169c76549638412081c4c24961a362265a4afc0a301b9209e077882692b715b426e9074927f038449f42898b120a22068c43501a11da607787688cbf039c32f406783a2019a4aac0871c051b7e04686de9297035c57b493f80863daa12bc2af04ad218e07691f88077070401d40d1838203423b4c4331ea119260ae86488423176c10842458d120912331d08f0cc51256431848d20811226244847b092a23c2244c8ef09122a1a2bdc57b0ed124b627f823a89c70d241a384e282fb031c0be42cf84e20b3a453c16d114e4822480c61709fd23f630b89c283f307e4246848114a523b64ef848d13b122de2469042914f05bc080816c83ab075c0ea86069143326c6418bf71a65224e2db8892912b0e5c67648938b7216ec52f44fd83a613f2448c12b0009222e2dc85b7144522168f28f450c0522060558f6090fb133430b8e5288cf119c25e48758bc22112435c48d15cd21965438481151502e605c8aab08f62a9a431d03b12d9217e8b6842490bb13142f9417d865213240be80510162462a42dd15b0ac121561948ba890a312f42f485b090830dec83c483f84f6362413f483d889e1b1241ac32320cd209e0a6907e90370cac05584cf0365202e30b80be8fe3178438447db9be63e1a3c7c17b0b351e0628186e68aff181415083688a6b1e3408a8cd4860b0cac18243899e1e09ea123c2e10afd008e0118247068214d41c4477b8e3a280227ec4fd03160b7c841477789ba1e3a132c4cd00d502ce07980b280330064132476980323012233c01908cd1ce600c88348dbf006479646c580323802122c01904891a6600c8cda8cc70064828459b803244e22c8c0192261161e00c8ace8a170064881433f80320cfa283c0192119141600c8fce89c700647f2443d80323d5206ec01901b900d600c8034848f142c2718247153e2a8a123c01909c620fc12385c30c1a008c4f7854d12aa047c71086f1147a152410486e7228a18642ca85050a0e1a7c34c8743061e46942ba84fb0e561a4c72e89a5041e0b1c26884e10dd62a843f882b9203a33cc25580dd1da612a41cc8d151b3a0a4c06f843d14b915362668c408a8b077475e452783ba2132271c2470de21524271832d0ed1138e0128e6688b3137422c431f88a21f3212fc20b063d076e26e886c80d7183c27f402384be008c0ed83fb0ace319403543b38a0616f486f41db8766097c0ed849d8b863ea424c43b3804600941d984dd0e461d142a2825f00460ecc3788549093a009430f872909ca138c3a085010aea1bac1a58527054a343c5524545956e2a741c08ac68767161c12f4381857a31a21acc56b1c81097e56981db89f6008a0a0c56b206904c6104850305a6166c80f4023804600941c485c3028204c45628a7703b623f47d38ac3158e118c26988930a5225720edc9ff158a00940ed8d131361076e30685b3004a0c9c2b58c9711562574563811703b60eca098c141071221941c080230712050412f8131140626d448082d50236082c173869f0e561a4c7da8ad71f7a407428082390617159c8db413187123a54011838902820e0412f85290616132c09883590a6b1bac2ba806a8a530ca4267813084bf170c4cf89e30ace1e0408d820b0dce0ba438085010d3e29fc15c86930aea097c11c855e870305041c4860d0b66008c0128c970a520e0430685b3192e15ac19388ab08c215141798535004a24b44b1895f1af6134c19687650c3e01a449f86ab0e720fb4183850104723d9a2a2c60d0b66325c2b5832711560c2e2a28461004a0c2c4ea819b1499151645b89628a6b00941858893149a134c52445298b66183464b80251296278c66882d3146505060a0850b871627fa0a0c3890046142c0a08529004a26944f7820b0cc514a601285dd0d4614a45f889868a53009485f41418b6618340128c9702820e065018c5312c10c2e0b9876511261aac29441418c1a101429a817308c200943a787651126189472e86ab09a23e4482790330ada0cb4807858122860c2c14389ef0fb605041c045358b66325c012871d125914a685283088a17009438e89e287130e24123c24714120e2e012871c848f00943ad824687132b2c8d489fe860b15ac0558280848f11ec5244217812a06b2011c023048e01ac2e185b3234a142425c81d31f9216c2011c2170b42169c2d585af048e18341828389234a15d463287b900460e1c2258aa4871301ac123c2470a9e0c0629d8bed1c2e1ee2123c0250602091c2a643058b4e0e246fe8f64848f0e5c012902115be11ec5684217842e) (ReplayFast.packedGroup 6 0x4022089c75d0c4a27cc4c58a170c1e2a1c4ad90a281af39ec7c583e281a7171c06940cf8a1a297205fc50d07f102662ec90a880db1cbc3f3402780da009a020c0f30dbd00a601480bf0682026402082c3068a033c55c4099817e010412680290f3e0d0404c81ab068a2ae204cc34301ad010601480bf022618440208345102a15a42e991410b350106308824d005202fc1a0817d02260d741a281910b92151c15480cf1b3e36f46bc859b085e377c14b82530ad2076c223844b0ac2376c6ec826b01de15cc65c873b008202620edc42f1bbe0a5c0318ddd2442070470b8dd91bb61c442b980ef0ef1044e05f824d005205f42e4879f068206ac2c8811303b629242a341ab8652305c05185ed233e06dc081911e82270ca42e4879f0c2215a460b82830b22029c1608447089615742d585ad0b3e14342288e41074e069c0d5836d02260be40b283c88583029c2b48d73065217243cf8611205a48842d385a90b3a0ff47208035074e069c0d5836d157a044c0b282f883b743e426f859d205905f605f83430052093406bc4c90ad2305c720900d0b3a1ce205fc0290b92093430880bf05820b0c57080d70aea033c55c889302fa076c2568eac83b712fc2d3873882fb13847d740d78ad2184405f832917521814304859d0b4a171c3ea855d0abe151c70b826d230a09ac0d683671e420f945224029805215d406b91a911162bd206bc24d005217242ba857901ae215417c854713c60d7442a40d78aea17242a385790aee05f430880bf200647f427d88c515a500a6014824d0c22172453a83430682099406b82f903b60c041db854e83b7172442a40d78b9209340148a750f0e17fc1328341068a18442738eef088e112c1f080d703b50f86308832906da0d042a382a9186e44b40b38d0d158a1e6c1f04787849a00a453a86110f0e40b42da891915b52156154854710aa39bc6754adb8b92151c17c8bc71d59246615485c90a8e0934194834103222bd41048da71b3e35c41ae8c371b3644b40b2816701da347468680f9123129d630880bf0c123b8477788c309cd076e63283030bce076a42ac54715b500a627d8029068246a484985cb0eae34e426e41b19f7e05a2014c5c9049a13ec30880bf0c2218142e385470b4a18246be80291e4229d47a18ac4805313241948855036200a41368564849b46a41264b1784121df2126cba3049a424c2e58acf8eae2b3c2468a0f072e126a4bec5bb11d909368d4824c84c734e44f2424d8b92098c5d1824d064e18442b485750a8e424c4be4263849a2e8c5d483270c2215a46b98e85162e171c7c285091cb2098c70b4b17a12617242a3897d9d5a25f458b885c9753033c5d44ba3849a0c9c5d14ba9864e184430484df09c2166c1b44ba38c222d7e1a08b218492307c809424d849a2bde8d48983911a1f966518990849b46a412687e5111b081c14447e593021f944c1424d8b9228d41a0877711260abc126856d111909361a087770a8e093257ac2891d5a081c2ec898e95cf0ae43e84a3586820c8430883688eef15d451a424d8eee0d0419086110c12181427085a91a5220bc126818b1c0a00c43cd836901ea3d141e44ae18ad236341648c17011a029c3c7833f1b2216b4228817f113921960fb8d9108051e3e1248273184620d4224878e85130a244328eac95bf0ae46344add8572099a56dc2a923ad278e4f18ceb186e44b40b3885493c745c411290710552007c01780bf0bc2278a07bc07701ed2b66170883a8fab0ca466144678a16119a207c7d5081e15b48a44ad79bfa157256ad0931d592b4608f8d46959f34e44f34acd942e11ec50f4acb81ea0a0a4a7c5db129d2b262f882828fd716243f5430b95ca025c4e240d38a120c2c06941fb88d207ea125cf1f0849034e28480d30b61035e2d585750602034c2a7869701ae0edc812824b0bc2385c8ad4ac58742152c53b802281a7034c6fe830295873c7c724827e958310342038caa957f30a461e8c34954b0af45524abd9c2e0f2255dca99151a11dc5484ab98af215dc06e42cf80a60b3a1dbc5c70aea1e1c30283b71e0d2a9615c89ac92e7171c2b4857512e63192524c6110b8e15a42ba8c650f0e1814223834509cd25ce5528e4092d725cc4b4846312d51ee64e289c908ee27322e0c5c110310ede2ba8509076e111c3dc9024876b0ed4524474d857a1d32541ca8314b517d61fd84c71e8e13042d585f506c52a0e5418a6092e7118422f8972956f0cbc73345bd956e29842de8a6a956f16fc2e08b0e950711dc534497d8b963ab43ab85d90b1e176c3938a890e822a0a4bcc97d12e211dc4bc4aa5896640b2551cb03072e2bc2305c60f0aea46f43c38a350486182a479c5d90bb623ca550d0c90c3d29d687a88c489eb29d427a4a6f8bb2176c5374a9f961e2c1423b8b149527323466c80048557088c88c82aa8c1713841a54251a2d6180a06bc2511ca2035c06d85791bc6182a0edc55303b51396773917b0c0d12fe27284be94bb0ff44b2c5770ab90f9e1bf80cb14b90f261f383c890cb162c81c44dd90ca11ec2468a8e895b17642ed8a89091a2a4a0edd1810c0904e626e84ad03b604e44b24a9d8ace22aa543d09b0b123f82540c7230bba1b04359904494ff0e5c815874094fb0c5c0e8831c94f711e44b845e58be2179427f4a7991ce239423b88e894ef))))) (q (q (q (ReplayFast.packedGroup 6 0xb9c19388b1022a0da463d85908b2b29ac16b85db0a6a38c2173ca9f05ce2a6c1fec5db21d629ac51882d3107614d47b742e790760b9c1fe8af285cf43ac5358a3105a620ec2028b050a6a3aec173872d0d42145437f8594907b4134102869f0d262b7241dc9cf146220ec53590eb1d7635fc826483b939e29ac51890eb209a08443518a9b0bba10bc2ec8b128baf0bcc2eb483788a222fa3bec77d1291207e25d916a900711f423b88dc8ff327e415d89908a1b14344ca47f7841e19445c747ed9dc20da2328c2090ca11fae3fc88ae8fcf3994751477b857208748dd904c804b00943bd47e586ce21922aac6b90aa91f56104901d0d223954394907b0b2e3ef224ac49512f11f1631a86db038a14642a341b3836e06cc081916e8f7b0f7c89747ab828e05140638f628f3f3ed475d85168b0f2c4c10e8a6488db0c8c308834108da2c821e4c587079237fa3c1c7831139116630784588f1f08141084787823e05cc3a4901b1f21091e12383b88efb047c52d45218a061482134c269041d1de62068e1b03891dd62958fea8ebf10c420387708ebb0c4c7e4473b81121f1221fc64f0dae11d421f91db187d1ce601e80732392039c6bb446988d238ba2fdc5fb0e7235241158abf08e6302a39ccc29046208bc65946039552180c0a8815b180d180e5548bf917f90e1e1c388848bf7180c2398d150bf63032390c2bd13091b7e8b88f8104f11b0e00e8a028c1720ec20140819e3e2b2c0404371940e244c2e683708c130a7c3754603957e3652154c2a920e21baa2ffc21d026a33221e6cbef032e0f345fa43bf877e0ef4065921e8beb3d0c7f586028bdf178c7ff45d39b6a10fc6dd45b789ce180a0cbc1971a82065c6498cdc8b4f446488986ea8b1b2a4c1e38bf481af113406b4141898e05022c5c5b30c1a325a2b9ce8b0ae512de25b84e68b0f4004856450b8a1610a22b9d1ab02dd15162a38d9a8a6b2c1408f897e8a1b271408f89268a0f082487244e38412081c4c744ad840e0824460436d8bc217bc1b6449b945e3c6450e448d90d62692242c09118bd1146228860f138511460548af7090a11442e544858b7607e2228c7570d3622dc29a81f8885f159c2678325085e411c228442f830617d21a8c0a906a210bc1b1c4cf0ad64034194861120220d642d1848d1c1e384c0558cd52316040c242911f06c61804436448d8c220d0486e907d107a1812217c42f15ed1216808860703a639b425d842888db1e3c6b6445187f63e62217c8c301510d461a8802887ef1fcc45b43e184ca02a21b3c03320290d5e87b833e861b2ae441a424f9d4621c48a141f7849e161a0d5c20f005104e62b38ab916f502fe1058dfe81530d9c05480bf027206ac2dd85cb0efa080c05281f70fee047c8d884510eb506ae2dd85cb23621df43ab82030e4e02940d58795124506ae2b383fb1c9e31941c68d2b124904e60d580bf01520f841b38139061a1fdc2dd85cb0eae1ab44cf811f0eb61764544430d8b760f845378eac827316ec2e587570d5a1fdc08f8139061a267c26e430d9a7229b20d5c0a90b760d9c0d583f91d5906ae09c875b0bb62544240894c817f02a42dd83e10b960d9c05f81ab03ee16ec2e5875f0d921d743128757080a0a2439182030bb202944fb87ef0fda263c84d90a31bf23af4198843701de077469d86fb08b6121450f41f7885e393a0d5c0bf015216ec1f085cb0ebe1b241b3892b035624d42ec81f68357159c09c83fb004e31940d58803103d02fe05483670b7602fc6378eac817f16ec2e58757027234e44f5848d13cd02a618691b106ce0d5c23687f30406126c052899b0bb22b444b040a58ace0c8c12482c90152029405f808d0a0e198c53e84e315720fdc2b0449b86ce46c43de811f004e265a236c367123a0c3c0138947128a16dc3ca435788da0c341ab83670ace1ef408f893d14aa176c0b98ead1e6e126c84b446d86ce159c1fd8c651126172c3ab830d1a7224f43de43578f7a05f42358940861b0f841b389d3061a27441ab8981061e009c445879513b90d5e15d835713ba176456a4357925204e44ef81dd04c60d5a186c9290ace176c23689dd1d5a1d940b9858d11161aac186849b847246e2236c13911d911462ec89be849f093c33143e1a3520f82217c38d09350fe62ec894e87c30fe4193861116be0f841b3817d071a10bc637897d1d5910be30883270ad60fec10f87ab201a16742cf80a50ac6090c39c43e186ce15ac26587751012168c2cf83e106ce04e46378ad4868714041a143f9a3520fe44c143fd8c2e0c842658ee90b3a168c2b383411a6e18142ad8e27084620dc1b443f991fa0d9a0fbc75b1251009e1fd81f704e616ac01343e184921ec46c88fc3067d0f262b682391f990ede018818a86cf044c1a8c20305110d164b98a4886870fb411c856286030e5c23642638d821b0c3f5872283b71ec43908d8c835724e44c985451459044e0d5811300520c042dd85cb0eae1d7c34d86c9130e098c1a182c91b1a03cc1578f0503b60d421a1c88d13110c068d489d68583129470b41ab822600a451f85bb13e23a444c3411382fa0e5c8d480290b920bdc4ec85bb0eb6172c2ec8bc70a8e06ac089824d861e182a0edc32d106906ae01485bb0b961d7c36489f3159e286449881dd06ae0abc6c68ebd0fc905f64d9858b0b12) (q (ReplayFast.packedGroup 6 0x461440f84a51aa206540dd81e316d605dc68080f901fe34840b08ed683c710cc03284f11d02196c0608671056a078a05dcdb9086635d40788caf001616bc06387690dee1bd436d86e50c66229468080bb000e0eb42398d2102c238da05dc0f1195e35d44528d0101be031c04d80bb03220a2e0ca84a5075e3542021cd7501e232bc6dc80df081a010c3b486f70dea1b6c368863322c2195c04d8d211a02064409442879aa2063e8c38db68177037c06388a5013630542c140679aea03cc6d580f1186636e46da843300ca16bc06f803d00e6189c31586cb0afa36fc3008db1037e47a460983791b51002e6dc8dbb09d636ec0058db500ce32bc6ba808500ca36e421a85af01be070405d803b0c821bcc1a1845b18661014204840d1b6e36cc0278dbd07be3e8a05dc0bb1b7210d42d78363186603d46d5828b050e36c46d484590dee1bd436d86e50ab636dc1ba840922be136c1f884751aa212946908315031d11662d78db901be116c20483798ab636da1b1c1c11b7210d42d780df01960d0c37b871908b61014204840d1b6e36cc253888e868701bc2d780c706f102ee6dc84350b5e037c05d8db706ea102490840bb9b7e02ec6d580f500ca0d8c1a143798c560de21b1c0bb1b5635d40e080f5186636e421a85af01be032c2b887791b660d8c37b871908b6136420284a5111d0d8e2d780c70db618ac61c8bab1a42052c1b143439aea02146dc85af018e00ec3138458817715f46dc4067801636d46dd8067017509be2be8dbe817736dc0788c331b7236ec13780bb1b6509be3af86f50dca304a05dcdb706ea35d40e080f31b5601946dc84350b5e037c05d8da91a0e1b6c23783ac8177015407980f104de309a033cd75038203cc6d580651b7210d406f80670c56341c2be834280cf35d40e080f31b5601946dc843501be019c2be8dbf0ab636a468384ab0db602ea255cd7501e230cc2d780071e6102ee2d78db901e636ac2be8dbf086a037c22d84051aea07040788c330196031c1d684751a42156c6d48c1b0e36136425291990805019e6ba80f1186601946dc84350b5e037c379864701e612aa005cdbb0016019c6db80bb195e03cc26b8daa817736ec00580671b6e02ec61980f5095736ac1468287068712ac6df40bb817616bc06f8d75068634040ac81991e7a2eaa1a1c0671b6e02ec6dc84350b5e037c1a186270c5e1c5c37d845b080a385c253c4a509b10d0e03785af018e129c5d540679b7210d42d780c70b7a1bdc37a862b0dca18cc0338dab01e603d46578d751866102445283431755129e0a58e370ba9019e6dc828b051a0a1c6d88dbf1b521b1465780671b6605e447f85231865019e5b68d6b094a129c0c880671aa11b1615780f1221e36fc6dc8179182636ca2dec5af1b72037c22d8409080e32bc6d980f31b560a342de400b9b7236ec0058caf01e203cc6198dab0d8a15f426b8dbf1b7a36dc0bc875f1b651b16619805f1aea36e421a85af01be1bcc323c61b1ad2052c2ea91211aa1186e02f86f70de618ac01d800300e5135e6dc857d1b7e48546de400b9b7236ec21a85af01be02140058d2100c2072c31e86470de61c7c22d8405081236dc70b84a508e2135a005c00b1ae916f66df81791b79002e0428db91b7610d42de86cb0076002c30d8db708120fca30dc05f186638b403b87aa8b7b16bc6dc80df0c4e1bcc22d840d081236cc6db8e2d07b630cc01b8efa8b5f36e406583c307a20f2c6d98f271b69160e68084f389e636da29ac57d1b5513ce0c881951aa2040c65e44ab8ab636a222ccc331aea0de65d5814b06f10d0e0a583430ba90ff67df8d2086f317541b1c159068738dc68043338c1a170c8278f5b0c0903a633880e909e234ba173cb510be5093e2d9860d10f107ae15c82070fb5067e0da82391f3504de0c18136817f0e3474940698a0a00646f14045808a25fc5828069049e2a6c54f8a310a6a41b4677838d1d76132c6f28095033e05c409b4069808a25fc4e78b05146214d412f82e7156a01144bf85d90b262c4c172869b0d8201a40ee84fb162901a61738ebd156901165828045162a11dc587404594620d0c1b18b13065a093c54d8325008a0c5c03489cf047217641738ab5057602fa034c24f04922a6a022c34305ce2ad45358333065a16f41b18b13161e118c307824f032222b438885a90c0e134416985d9182217743b28e3100d20de43518e5d05c612ac0f580450c350d8e196824f1536452c2d7888286870d0c589824f08b22a6a1a1c5d905ce399c55a424f87fa0d0c19582e7156a29ac51885db049e17b410882031501093e1738ab514620ff41a18a6b065e0cac2ed87650bba1aac127434385ce2ad4535832f146225fc1b18b1503ba0d4c360869b06850d8e4bf82e7156a29ac1b18c5502e613ec58944bf865a181c30284d10ada13cc1a7858286c728c43578e55068714d4751424f8d46093a173c4bf06c60d0c54d82e70b2b0c9c3088b20897f0d8c1a18a9b05ce12fc0bd8249184512fe1b1834315360b9c45886110d8a032c186436386860d0454d434394620d0c53583630e5e1a8c4c3434392fe28c429a84bf16262c14173856902e608243bf878706863fda25fca3105ce15a41938a6b1162165426486111c8240442d0880f097e166c37f878d0d3e1cac1b1c2e706c608243cf46ff8c22) (ReplayFast.packedGroup 6 0xdfc20c84051b7236dc218813b186603ac1eb82770dee1bd431586e5000e01ca09dc05900060f6c03e40f986f603a400180f90202040c6908d51038606a4657818f079e04ec32c86fb04ee38446194277806e36e4001837f000213a407583d701e106a61bd818f020234840818d51038603e400084e901d20f3c09d86530cea135a0d1c037000213a407484ab23923b7c3b84037800200dc65782b301d206a46d98db91aea068c6a881bb09d2064407781e10cea18ac8e48c330cf21bec36d867107a213dc1af82771b6a0d0c59a427784ee385c22d84071b6d0d7e07481a91b6636e401b8caf1aea068c6a881bb000213a40c880ef03c219d431591c9186619cc32e8003094a46342794277886e10c46df82771b6d0ace07481a91b6636e401b8caf1aea068c6a881bb000213a40c880ef03c219d431591c9186619e437d8671080a13dc1af83d108b610dc6df82779bae156c6d88f591b5106a601b8caf1aea068c6a881bb010e064400084e901d236e407781e10cea19e431586fb035236d403284330cfa09dc61989ef232a03c41598d83059e36aa13bcdb9035236d42198d75000213a4074819101de000c1e585228353000c0d491ed186506a601b8caf1aea068c6a881bb000213a407481911b7203bc0f086790df619d431581a9099a000c03783fd232a360c13b902f01e20b3c88783d90a9d03c6202841901e2116a1fec3d71b7100de00084cd032213a404a83fd1b6611c46198d751b7200dc1e1870913de17841bd89a7226500de07080e9175600dc3168dbb0cee2122238cd751b7200041fe8db308e2000c0c884e901d213dc24d8db5079610cc291c4a709e701e469044a7837a195423980670ce1126e1ed8f3a87fb11c4001849b1a420ff425384db9aa2000427480e907aa2eac316867709af25bc6ba44a780f230ca1fec3fd0937064424d86371ad636e224dc191000213a407486770caa35d2238c0e31ae910fe5d580e11ed1109645b849a87e704048f0426f850a0372000cdb904de0002068c409195d00060688db3084a03fc00042879a7a36aa033c6d70c9e0eb400a813a801703bc001837f080a10646db843108b61bdc37a862b0dca3cc4003c00707e500066198db91aea00046dd80d11b6603a40058d2102da019c6da91ad06f63d1201bc0ef01d200dc5d586290c5a18cc33b809b1faa25bc20282868017040400080d51b7500060688db31b7210941e180e9000613ac21a800b032200046908079186603ac6ba8e3d087e19d433c846f0c561bec6da8bab232a116c1ec8caf1b061014167910e887f03a471e867718e6072a000cdb901a236cc212843f000230ca21fc00b032236e40688db3084a0f0c07483db1b6a135c6ba400b801635d2000c3c301d200040e5c18f1b69000607581cb000210fc79a400b9b7213ac0688db3084a03a40058d2108e2243c0b680ff87be36f2005c1c11b7203bc21a84eb01a236cc21283c301d2000c03c8c3300be03fc22d84051f1632bc04280371756002c313834d094e00ea07fc1c101de03a437b86f90c3618ac33b8bab232a26f465782b11b063a3c6d540d19b7210941e180e9000603fc6dd84eb086a35d40688d2100f230cc8e485250c5e064437d84ab0ee1034621a84eb08e2034407780e90e361c7c37c867908b6136c32a40ff9aea03fc69081d71e9503fe6dc80ff095610942798c330b061bdc3b485228b0736e42798c33084a1b6c8b085239b6a05d61ee8dbc81ff06f46dc84f101d2064479986750ce61b6c329865d0c6645846b58db5195e112c0d18d5101fe39fc0ba918d1d2a129427381d91b6235f41978ab289e706f46dc84f101de10941e180e9000600f48e4800b0c5a18bc1a686770df619540c884ab0ee210dc15e8dbf1e0a36aa26dc191095513666858b3489af03bc277843f0ce21952255c003080a10341bf8cae82ef36d47168176894f0a1415a82cd1b5511666128c32884b3a5456943cf88e23ce46dd414d81d2472431786fb0ebe05321bcc00307a20f5c6d98c3300b201f21a1c473068605846904363884a3c44745434388de11cc6dd8ed91a4109be2788d74829b38b46db413f879e3bfc5d540e99aea052c00180e9186604fc690814d1c8e34020afc40d0da904fe09f815b1a0104fe0748c33000601e2074c06f02b2340478b85d481bf01946da40bb809604ba033c4730cbd010e3218d50801713c40af8ef11e61000e05d8caf1b7203cc6d5826f1b72019c6da8433017632bc0218c331aea03cc6d5800b0b5e037c798800301d218046d840e982be017c0df886301d1037e6dc80bb195e010c6198d7502be13c40798dab0016037c31686770c0204fc6d8406780ce36cc065837b03c70ee40c7c3d91b79019e0218c33017632bc6ba815f1b7213c40798dab001616bc1c680670e7218bc37d857d0ebe36fc6db83831c5a3d1429583ea82ef304c6db40f1886236da05dcd75008630cc01b800b0b5e36e42788f3102be18a4316862f0c6619dc37d896f1aa202ec6d980f1080a10240c740f18b5e36e406f80c7114a026c22d8d01086213ca05dc043186600dc2d78f310c5e1bec31486331b7213c400580c7081a35ac3af88a50b05010e6dc80431b6a03d46d5857d1b7e36f41ee8774808703c465780851aea03d46d5800b1b72037c0218db3017610142048db706fa))) (q (q (ReplayFast.packedGroup 6 0x492047c0011a02023c6d98447001a35440058caf017600840248403186612941ea86431ae902ee0478db3001632bc00180af016f06446ba80011a0200346a880fd037614446dc408f801632bc02a837d074d00360058caf0126000c0068dbb088e12ec0e980dd011e064459f818d005e007408780af015a1ec420e824106460a7c41f408f9b72002c657800d1b76111c25d88991b660004680846b008e023c6908d7509e2209a047c00d1b76042406a403b8da21bdc3b4400d9b72002c65783ed0002340407484eb002a03846ba81c1016e03bc0f086750ce2194c3828b8b1a42073c084800d1b66106402e803b088a037c05d403b8126000c04780dc801b03bc27580e90382078433a87050c9619c404983ed0002340400183d10c8a002400680bb04de00ea070c00b195e0fb46dc801509d610d40008d0101d2064473d8405083236cc23583d101c2116c37b87050152128a070cdb901de35d200acc3301d60052047c285009244b401a82530486079c6b98da9047a43f404740b789da000468080e906de0df41c18db31b6a11ac1e3846f016d002e0008d01001635d2021c0011a02002e0cc800a802b36dc04980011a0230cc01c805f01d2000c6dc83d709d610d403986270c5a18bc36b864f0dc61c1c37d8b8b08b6348420280bb008636cc5c38db51c2e05348b684a507d6146429580151b7e0374142844281771c5c36b843509d636dc0748445089236d46df846f0762146c3e984a10ae2172c26a83771ad2396a021cdb909d630cc1eb843501d20004680803900e618bc37d845b080a223c25283a1186636e41eb80011a0203a401c80730c4e1c5c2758435031e36d423784d4802b000468081cf008635d2005c0011a02005407d8d2101fa002a00ac0011a0200fc0748db9002a02ec02e80e118661d9c129843f080a3c2412980950006309c7f4825881c3005400191ed01c2101400a80bb06fa3442070cdb91b6a03940008d01007e026c31d86fb01a31da46ba405d879601746da40bb802a36e407280011a0200fc07480031b6e102404d86350c96048c05d8c3301a20f0c70840d1802a03a40008d01007e36e46db8409017630cc072809b0c761bec218800308b611dc67391ed1b6902ee1eb843e802b36e46d98d6b0c621b2c00a83c3078a05da00acdb91b6603a40008d011ad618d432580e508d63c8c00a815e811f03a415082ad1b5636c403dc0ed1e0501e65c390ab1e45001e003837b031e0ee422584f680d7000468080e903ae074c6908d751aa2064c32a4037a3923b7c3af4007800234046d98db90006001c69080fb1aea13dc0de85110332064c6578d5103a63334035400784ca13dc6ba8db31b720f440008d0108d6001c0b7803700cf05d44ae403783ae000468080030332064c6578d51009202bc666915906c5001e0008d0101d2448445c81931aa1000601b80071b66000469081011b7212ac0948c3301c201e2005cfbf1aa100066dc80011866019c0058db5000e36cc5cb81a3086e041c6df400180ce002c6da8175001636d400084f708963d22033c0071b66000c03383c307aa1162033c133006e019c6a8807b017630ca03dcd75000e36cc01b800109d203a4037805902da18b433b896f0d7632ba03cd1e1195d019e03384f70001019e0478061001636d40038db3006e000c22581d3167e0ebc06e8db7094a0a140458d75037a36e421880ef2185016601e8f30801700dc0058caf00b20fcc690405980b2000c01b800b195e41bc2b580010996001c6d980e908e636e421184d91aa2040c59f84f68017002c6dc4059800e36cc1e3803701d2000c1bf8caf00b236dc20580671a4204a4619893f175604fc313846f0d9636ec60a8d7503ae0a2a033c0591b6e10e401b80071b660f1c00084e901d211cc7a786dd0e0e02a42504059800600dc1bf8caf0756000427480e900ce348423980590ba635d403c91b51aa101e662c896e80cf001c6d983c7006e03a40948c331756189c36b8b871b76456426d4059806e001c6d983c7000213a407484731e9e1b7471c8707124212846a8811302063b12005c0071b660f1c01b800109d2000c21984ab01ca068c22d8c330dee01e436d91611a41001e000800b000e36d403380591b6e105c27b4067800e36d41e58db880b300dc001800b1b5e32bc00084c509d203a421c837500b230cc03c8d2108e635d41d681bd01c6129c36e8427032a38e433b8d51027a355c1d7833103a236c202cc439006e000c0058daf195e03a45d5862f0df601ec6dc400b9b72001c6da803701d2000c21983cb00b21bdc379862b001636dc0688caf175630cc03c8d211aea11cc0de806681a310641bf4059800e36d406883cb0866016400084e901f230cc075845b080a0e9a07cc0071b6a0f2c219800109d203a400180791a4224046ba8473038e06f4077828500ce19c46ab82b5050d03461e58433006e000c1be8db700161bdc03d8c331c220e746ba8f8b01a21da203dc00109d203ac13b80d108b5002e1e58037000213a407486db0c56457c1a18c33175635d40058cae800f0164001837b000e30cc1ed807b02c234841e78db906f20092003cdb9000e32bc07c837b01c210246db844503c5038607483d7175618bc37d862d0cee038401b800109d2116c21a84311b7636dc59f84d71aa1001e01b80e90006) (ReplayFast.packedGroup 6 0xc72035c8bf1121019e08c811713b1019689681b280bf2364469847911ad017640188d880b3133c19580ab033e0c12025c02b0122006c04982150ad2158a024c4cb205d006652b8a1905a600648a88b00806f01fc0404019806e012400c89c10096050457e85d90e3a2862025c04b158e012401b8a1915c6114c1d08a47041237546d182f3121201fc0388c468097012401b85430c2a1dba024caa7006e2864023c2bd0e3a43342c78fbc80870f541eb90c0807737cc7da40398ad2259201bcb032352286200cca57143241a450c8a5700322a9c2ed8a8b006e2c0c3b6877b160100de00c8351154d006615b8019069a295c1298a1905ee09f483440198032164c52b80370dd60cb463a8a18806f15b42ba82ef1601006652b90691431005626481368027082438e859311450036219877880170034144800a801b004c104800c8027002c240800b07c2058a006c2071319002e1638aa5041e194417b8d8e8013479417090b2800f18447db40038096059c09640019aea010c657800d0002017c4d44001801236e427780ef000e36dc21d81c10116000468080e9002a190431f867d0ca63a340c881931aa2002c0098db300120004680837b00062e2c69040038006010c65780131b6601540568253011a04248118dfb006a091417f831503ce3afc6d44015802636cc00680151a42006400588411b7e0a3401b8daa801736e46da83cb000e36dc1ba86db1b72002c3e94019808632bc0098db300aa02340048db909de03bc0e084d1000e000468080e9000619d40f081e50322064c15a80ad1b5e35446d5826b04e204248118467040212f200ac285001236e427780ef038203a400180151b5600dc6df80190ca619d476e40198002340407d80131b66003400480e9003100de1428043195e004c6d9805500062e5c14c82931b6236a47f6826b0842107c1ad82ca802b36e42be80151b7d006661f88411b6900560008d0101f6004c6d980091b7213bc07781c101d20ad46de81e502f219d46da8653187d004e0068043195e00246dc84ef000e36dc0748037135100360048db909de03bc0038db70876000468083c3001a36cc0238373080e116c37b86d122a900360e583c3008632bc0048db909de03bc0e080071b6e03a40018375001a36cc23787d30dba1b6c33b86f7002a3cca006c0071b6e0dd40048db909de03bc21d840708b61bdc00586db0fa5002e2378009800e36dc00484311b7100266dd800d002636fc0058db1037e36ec0038db7011600046808003001230cc01c80e71e6201243168c4b0cee0064033806a801300046808dbb002636fc001800b1b6200ec0048059189600640e98d51032603f40eb8d21037e03a46dc84f10a22129c6d9849b1b6900266dd80071b6e00046808061001201946908db51b72126c6d9846b080e017202ccdbb002636fc227800b1b6206fc0038db70116000468080e9000618f43388043195e023402c81931aa2074c06e82a11b560d3c0f2806789e236e202cc1bf000e36dc045863d0ce203a47998db88027004c0218cae8093017c02440139b76004c006c00d1b71004e0058db1053206fc0038db70116000468080131866017c01c80e7009339d47984013802636cc0058db1053236ec24d8db500ca36e40df80071b6e022c074800301de13c469d867d0df600560c880f11f15004e0058db1053206fc0038db70116000468080e908d60054619801300c200246908059195e012402e84071b7101760038db706e60004680804701d20e6c36686d30d9619341f88123094a06440c990231aa101662058ca08027001c6db808b001636c40df8299002a30cc0008d010026012465780e30816474c31f404987861bba009c00b1b62004c01dc0ef1b71004e0038db7011606fc14c801518660dcc0008d0108d6011c07486410c7e3e3c32586d11d1a19c41cd8405081632bc0248e7b225a0644129807b1e4636ac0098fed0d6e36a200ac05f07aa039c73a8058801736ec0038db70002340407480031b72010c07784f1195e023421e8dbf001630cc01c803707ae3cc46d986270c5e15f402a86850df636ac07880b11fda0b3c1298da91b0607a435b400b808632bc6dc8dbb000e36dc0008d01002a36d40058db3080e00ec02e400b9b7a0f7c005405d880e195a005c04300150056001808d087a36fc0ec844b01ba0a7c29a400d87860f441e58db31e7636d2005c6ef195d001e0058caf002a012402e80071b6610641ed8fa2800f02dc02e800b195e005402480671b7600346a880011a0203a400180af083236e46d983d109d611ac03c84a30b92001c06a849480f3000468080fd01d21c0c73b80d51e4501760058caf002a01240338dbb000234040018db508de01740578405083236e46d98b3523a2195a02ec0671b7636d42378015000234040068d5101fa03a40c880791b6636e402e80ff004900560338dbb07da00546dc4067800234040068d5101fa002c657808f083236e46d98067186603ac06a864880cf023c0058caf083236cc6dc8405000234040338db50cae1b4437b80d080cf023c0058caf017602ac0008d01083236cc2358db907a200346a880670002340406ac1931ae902ee000800b195e023c20c8db3000634040068d5101fa36e405d80b7015902ee0008d0101d201240298c331b0647243148e770412)) (q (ReplayFast.packedGroup 6 0x288a008ce9505e6040c0f48055018a02bc301806f0022276c49980bb043a04f450a81190251004674a82f3020607a406280af078603240088234825333840aa8cc8818b0f0c11e40af85e63b9c8bd9032815b07a41e181031d2a0bcc0568761041e3d4c193856b028a08f4301804d1ef22b0a056ce9505e6040c09581e9015a3a54057806f0176082417987ab0786040c0fa8911017a08da05dc9db14463dec4c640ad9d2a0bcc05787ab03d2015405683c302060c9c2b5823d05063c8487680bb024e276c5118a15018a010a093c1170193082411b40bb92ea123c4b440af9d2a0bcc0f48055015a040c05d83270ad60504141835d015e3efc754813714660c64499894312ee25ac1fc813081773a5417981e900aa02b405d8129024d02ee74a82f303d2015405683c3047a02bc75481a8815f3a540f482f300aa049c056c3c3045208947a082271f0204f400f802f019208f40a28e7d093e271c0e4898c80ab040c02a8229044a3d041138f81003e032405781af0159015674a82f31e3e07a41e1810300aa1d847a981450485015674a82f31e3e07a408180550176049e0818e9505e604ac301805d11ce22ec4888907043a082408f8cf081773a541798f1f0c2a16cc0a28147003a00c406380d9015a0f04193856b017609d41f1405582063a54179861500aa0514120801d064e02d202ace9505e63c7c0f483c30206049c02a8dcd0f1608f2093ce9505e63c7c0f48103024e0f0c121c603047909060a280bb003a373211ec05d11ce00444884127824e0f9a033cb7d00ce250408d8928835306a419c423799be0554663415b82b6306211ac9db022e250a10ace9502060bcc095420d892625a20d4c15b03510806284852b1c2e1572081c1030c2a0804106816d144508361008103041a1bc42a18e9505e624448858af9091e2c2a106c6f10402040c2a1820914be271c826869f0e5614a428b8ae9072e2be2084c2d302110806461849c8207146408181e9804a152474a82f303d244bc1df8a7683d31cfc7388a06820707a41e1810303eb07243bd87d522a208e416882d51a6e28da0e4c0111331053e847820c82070f0c0f48e9505e615a40818011843a0b4c2df850304123ef4392872f0d4a1cc434186a305da0bc428f8521046608d481881c9053215bc15f814f0021040e19486150b66239c1048ccf0206123c52941eb850601344d041e99d2a0bcc02e82650086123c50a41e788be29fa0f2cf531d69078e67b83d119f507861cb90a70601063e0c7805c8397120c00c41c384122a820e0c43d06d106ee17c88371a0906a63c98e3f1411068e2958f39209d067e15086088077080c01d4195823633ba081c103149e00641cb909c820716cc43c80f9032a299c2e285d10a8629340818620832b326407c418f8906010a0bac4550e9e385431284be82db1714870416391e2058c0ba80f882c7058c0b688e321c623dc85a805c82db05b40a641778e3a01720bac47711dd05be19583a882db23c423c88ee82c7122447c415f872a02c20a6c38b00b904fe70a82110bba0abc10186b31b8609ea031c0630e7504f67a086de82771ef4125413782160512099c1d10eb904b627e8c6c8247176c55b4113a20a29a2021c113008604b451681230b660d12096c1230226010c1dd812d0d521fd44ef85c3026603e409b832d119504de3fa80430226048c1dd89df0b8604cc07c85bf025a38ac10e86a9064e35ec17982f100ba04d45104133864e092483e834108da307c0d3831a825b048c021811313be170c09680190282289c2308529126e1cdc3958a49145a140c7da8203014a03e42df88590fba2062096ca0f00861cac2b4812d140a04cc3a080188267044c2818a2d0bae28844018018825b1894376872b193e0e4c280840e822727e40898a2d008615a409680f90bb646e411c85dd0d6637dc4ef412d822628b41878042824b15d48dc830f04860cca089c113024722dc517411393f2277c15e811300860af48668fb5040600641aa80a5141d044e08989f88087010c516899103d6277a021c125145e048c021812d1409010e09187f902c6010c099412d8a861fe41638163041e366a091c12d024a28bc0fa8123140904ce4c88163046e19fc39390d9003104b60928a2f05e6017430a85c5144217442a18487140904a67708146824b410c00c4123944211e400c41138d7e03e2087ccc51d41042615c8205198a41ea078c10901e22a6207cc01909ba2a6407c88f508fa2a3a084ca39162e27aa083c6e70b1e1c72081c395003103fe10482b70d7226d207ec393041203ee6bf898681f303e454b89eb2212454207cc5c51f5203c6538804713d503be05488be81db114c63c83930f4e1052074cab9063d0386103899c81a30c9c1d4405f8896280202ec0d111c201740688fd711c1017602f88df00ba2354070856d119e216439987370e4e3e1c46081412032236a070c05f11be1bac46783410b7e23442ed82d711b2235c22f87c680bf017c86388d280bf0f0c02f40d5a2463c3202ec0e111ae170c02f80d511be438c02e40e186a2238206fc8591f6634aa06ac5030c221d04392872b0e62405c46883410c0a15b442c88ce81a3236423d88d681773b9c1b440b78616025c8e640b1823e33ba047c77d13c102062f8831706360b7c8ce407b8ca2367a03cc5eb0b46) (ReplayFast.packedGroup 6 0x74c0ec8955190a156c37540db822e04b404190b70b8616cc4aa8e6d1f9212e401785b109ce021404580db089e112c28481290e2104b61278117010616cc09685c3212a182c124813506262cca09ac2c9106a155c3f2412d810602140458089049232d2094ccc1044632c208bc32b015f16cc30680ae81070cac2d9860d015e020c0438089022e049c4198f370fdd049e043808b0bb2409a08bc087011220b479b87e28107045c05180a70656020c08dc89d04920b7c18d834901d1046641484130fb1045e30681a70b6605ba084c2610be502e6349885280f3002403c80b90f9d037e7c8870b115d02e604280890ffa221c08486951f4101e606f87b30172185c0428089064e15a444381090d62031441c8249022e217403c8b3b0ffa061c8f0811f1691045e3d980870116021444f8f910e2a19bc07e410981be1ecc04380850cda03f645787fc81bf02e404180870112037c07e87fd21f2167c0848f37107104266c8856904920d5a07ec7cf01121f543fe40df8ffa02e406f883901fa43e42d187b081fb037c41c80b910160abc30b80870116021404487cf040a097410d868d0b320b4472e914b113e43a425840df8112021c79b40c99f22221a062c4130ff902f62318896817302e4004889708ee221a05cc009115102be1308cc2815b09242b482730bee1582035c351017202a403580af02fa0a2413183970406006406280bd21aa162405640bd82fa0e5c8d480bc818b1d6c0fc40bda1261e244f340af88a21232056c2490ad20c946c682c903b626bc15780f3014e0b7c31180e9065a43ea035d1b1116d019e1078cfc80cb131c1ac40538cc60edc18d403f9daa0a0a01bc065007e014c0048f1f006e1ef46a281ba806f00dc78f8dcb0bde0db421640659b9608848b88f1f04f2002401b8029007e014c2f78065120203bc0358d0319ea096c466405f969a17ca01fc32706421a5c1948e8b00a6372c01b8221069a017c00f802f1cfa031c0c4814306c237046c78cf5194e345c6b7825702a200fc0de81de80bf372c01b8e8506c9014e6e5803706ca014c19485311d09014e6e580370bde01c201bc00905f100963e2809c802307bc6c440099d2a0bcc0128615001205b424c4009804a00440628e9505e601740128009002200dc23b890b216a29e201bc0430032117c01b8aef122e082408d81e0806f40fc39786a308fa261c53c402d815e3ce2012ce9505e600440048025005a00dc1c5847d13fd00de2438010805b01740a6847911ca03f448240258012004474a82f321c6014c266802500de3c7c3d5802d0de20aa41ee87bd006e04ac104805d00be019c23e8a1a80cf140c2ff89d703ce276202fc067017a087409a8d251a4631dc3678d26806f04ac01b402d804a014c2f680c9041d009687180090c2a170c01283671cd222141f140258c2a3a5417985c309ca438c1548053099a04ac26285f10b66180c02e8025110a0e1c02f802d00621dcc168907d12960d0427080dd06d246740798a3322a222f2012ce9505e6002430a80110b86139402984cd0256438c1548603098a17c42d985fb06ba053c81986eb217213842b683e30b360e343308025025a27f445a80df1179009601b84ad04120092029c61509fd00de4118067017a08747b640098c2a270c004402588fa4392004c0111d2a0bcc0c780090c2a270a004c615093a05b400485291d2a0bcc0088209018a0094033803711d10096012904b08ee1a7c46390611215002624e856b0776002406481411d2a16cc05685cd0a8611a41098fc700a6217c1f140ad815a15ac1dd800901920c9c74a82f306ce0fac7fe8f53071a107c1cf8145006a26840f8835d0cc6180c644816281930c9c74a82f31e3e39240f540098ad60c9c74a82f300123c7c140828306ba1bc4375855b02750026193856b135e050474a82f30c2a16cc064917b0b86390c08481170012126208bc0110c2a0da42fd805f0b2100260088141015a14a41dd80c90de2150c2d986151d2a0c9c2e182f31c8604248bd860306ba432c37590b903a6307c0b188f300120b5408b8a33041225ac1d988bc822f36bc1f1410983f62752081d1711f0209ea064c0111d2a0bcc30a85b30b86139483e90331492413c1ae82a90aee00242fd40c588fa072a05dc5b30b860e1a057c44b1e8a150c3b140ad9d2a0bcc294812a80e304ac02acf1f036500de241870111d5009648b877b1191004600886150b8a17442a18e9505e6009402a8209006e01c447382d305c61a7c3958517072a241a01bc0550412085400886150b8a17442a1802502063a541798037041e02ec89781e3015e02b205dc20917fe019c057c109116500de30a85b3006e0342056c23511cd00de74a82f3002218542e285d10a860c9c2f68037042a01540128103015a083445d40ad804a02b40af8906815b082408b8b1b1b9d015600886150b8a17442a180251d2a0bcc8788a14802302b474a82f30206004410180bb043a01540578f41019203140ae815a818b3a5417980c503d103260568e9505e6040c0088203017608740f483c300aa02bc7a981451e821d846008cc902ae08f205dc9db11ce08d438040af841e013472489a1077502b674a810305e602b44bb8a231222297c574811705a6225457c40119d2a040c179812b1d2a0bcc08181e9018a02bc0088977024e)))) (q (q (q (ReplayFast.packedGroup 6 0x4c38e8045061e292a08bc1110092045c0248806822f045c4e582b90faa08e435c867f222208642c38575076a397a08bc4e30fe504460248acd1455012601181110092037e00489f68093285c30685c3069a0af42e889dd0a8628a406f85030092010c8d989e9022e28341aa845d0701045e05282030a2501262b482bd142e048c86689e90e820c8c0248a0c8223011c00480230c1a05b455782090a061f8452040fd85720af44d540df853643344fb40db8e3a03162c7859304121e4204fc5370255019601f9172805301942e385c3008a00a406f80fd08c6170c2e3804501be176404f81311339027e2e185c7008a04242ce809f14d20ae41028a9d14a228f43488e550189027e2e185c7013d01962e385c3008a00a403280db021325243bd892681b7170c2e380450052019407e80df01b6451c3878e550ca23a8207eca610ef6272206dc5c30052171c022806501be16a406d40df94ca1dec4e540db8bb21dac3898ec102e20c64064c9a30ef628ea032c5950b8613a424a85c320be292c2e3804500ca04c452d406588ee2a440cd8b0880530194104802880cb170c27d84248053170c01484fb1506171c2e18029008a184410e904b0d3e1a04805823280531674064806509f600a410183f681930324308859d043e06aa064c5c30b8e011410786510a8e2e4455040c5811e0ba205eca17017329544c3871d0d3e163c83b40af8bb61c72029c18d03160074029409f8ef60112045c341065218442368249202620d4051831b03a62ae2044c089122a17640bb408989f608ea02cc11500b1021e15c83c8810b1d141c04083942624ec04b899480f3020c3ab80788107020c03cc09f00f1020e0418089015e219a041c089010601e4228808b010e1c347c886ad0cce021443487df082622bc41580150f4502be228807881071a3c0418085015e1d543e140af8d1e020c04287550f821edc04580870e1a3e443e486ad0cce021420988af0f7610bc3cb40898eb21ba403c808900d613ec8d3887a813f172c03c85bb0b72204a044c08b010a3912041c08306a201e2041c7d9100a022403c88050b76021c04580a90b961d5c356870d0232005442584af08c6211a03cc08300f21f64402809f01131efc042883c8107027c04487b70106027c04480af0f96067433686c70a4d02be0448083013e13ec05787c28113081c05c8083056e0214044825d0d2a19b40ce868d1cba021c045804309f61fbc7c887e281730aec04280890179020e04f808300f2021404487970f421e6405c8205017b086c2c98faa8173020c03c87a1013e0adc3cb40af810e021445780af0cd2205c72a9144815f021c045808501bd027e043808b017219a43328e551cba02bc04f80830f5a1fbc43d811f0f1a205a05cc09f0106021c04280b90f5a1fbc457887a8173021c0458f97015f3e44257846310ed027e04f84fb018a010a04fc079010e021405e80c9013e210c457811f18a1027e05e80af04c2027c30680c9017216cc043808b033a0774334866d1caa1b1c8a28353065a40cc4168f95096a12cc69f40af89f6032405e8087010a036c350866d015d036e27d91450031032627d881d101a11dc40940bd810613ec3d780bd0f4902e604180b909f61ebc3d28083017b11dc3d440b98172021c04284fb008602f400c40b98172067433286ab082603163f184770fd102e60418079010e021405c87a0817b1fac20940b98fb2104c358866d115e210a057c8af0031027e057807910ae020c3d980850112027c3e788530d2a19b40ce84fb1151027e057808b010a027c33586650dda1aac0628839004e13ec43784111151027e04187b3010e021404f40af913e221c04187b3010e021407e80870116199472e80c8813f03f444340838106209404187fd0106027c3e78083015e20e41698015113e176418787110b7e02f43e340af810601e442b80870bb60cbc795409f810601e442b80850112413405c869e810701e42a68083013e1834057889b0f92205c3f7887b091621840b6877b0e2102be043808b0bb2036c05790271019036e2ec80870116409c3f140af8106176409390690f85027e04f8325015d027e04180870112036c0848111209e155c2ad8d611a6a2ccc04380890aa2027c6af8d5509de213c15d87ca8223042406d80830222045c3758089010e356459985510aae027c69a8d55069e1efc4148c3b0fb1045e06d8083021204443008089010e358c08b82610abd045e04380890a12143c388916d1ab6147488c8d4e822342542e185b30ab61bac0ec84b72301042606d826d20663a1c0e8834a81b7183404185b301b604240888083010e022c0448d5d054a045c130885a822f022c04380891aba020c0888e5103e2352c0ff86971aa6036c2a9809f022d044604180db010e022c04486eb0222357434b82a70aa615646a981f1013e352c08bc22b1ac9044604180db0c1a16cc084c1a5034e042206dc5c30b66022c0428089196a255406d90330dd612e42a985591899036e30685c3010a022c0448cb512aa16cc728918103fa0bec65f91a5070e33e465d82c718fa11d43908cb6810716cc04580850112020c08b812d01b604a465a89552066413c88f813302224202094d09501b6045c04185b302522ccc2e1858b206604cc305412981b6156c82740db8106021c042808901b6) (ReplayFast.packedGroup 6 0x6c01c820f03e23b34129821300b6015c02a8bb716462cf45d880911695015601c81f10426015c02d820f04a63b340088055045e2e7c59c8b99168e024620683d302ba1d2a02ac0391d9a07c4109805b041e094c01285b3165a2c6402a8b2680fb2ca42be852b166101562be809d165e2cc43e2852b165100e6008802b805600e403e8b1e807308c43eb402b80362c8c0488b84804b004400d85b30a8e00ac5974011803616cc008854704522cbc5dc8055003617ac2f381ef0071004601280bf02020044012820f01d614b402a40eb841e03aa080c0250a6614e45f1857d17d100460128011017f2cbc596852d0afa2cc2008c02500222f545ec852d0afa2f72008c025002214b45c0802307ca02fc02a401184a6009428c8101021e04cc5e981c50db218cc04e8231168600445c941338afa0092087c01b16c616cc5f28bcd088230c40a582f91785040605f80eb81d608c45c640eb8afa08c45c94025803614645918bb90a662ecc2968bb7004a2cf46e9859f0bce2eb40758bb1239e1572075c0eb0b66037e7678c30804b006c5dc8bb7004a2e142f585b30bce025414180d382821942012c01b0b6602fc008820f17622cf41298024817f016c343409f88d61e12048c22d172901f61178b8280ab08c45c74039907e083a015cbb9045e2e8200dc01b0b66153c00d802b00aa2fec597402b80aa006c2cf859d005600e429f8b2f0042387a015c07d00aa006c2d98feb0a962f6459786ef005501f602a801b004616cc048854b165e03d48df807d17a200841de83c717b1024601c80550036167c2ce853d20b62cbc07a807d0042382202ac01b012238b42f485e7013e01544d3409f8072006c03780230742281a048c01b004621cc5bc40559dc6108a01cc01b10e500ae01185e90bce2f8c59783c517a20e843618d31009e142a00dc03900360244015808d193a400a01cc03900aa167c2f3917116d2157a02ac055013e037c01c4055813e00e42cf859d0bd602fc02a80f507ba15ec2a0405580aa02fc2f5809f0bbe229a05fc09f0bd2240404f835d007216742ef80bf0a56181205fc59f0b3a15042b680d3055e017405f83e281a7027c1ae80550b460594790805d01a62d541348d2881a701bc15785b300ba109409d810f1575027e04f829d0b6617ac2f3800b1e1a073204fc09f0072034c69e85b305ee478c000822d1711034e2d985a304d2034c2a3409f854216742cf8eb700aa00e42d985470a820f7417b8f0a80bb16cc104842480ab17a42f5810100aa040409985b305f2027c02e8209171104ce2f485eb1ebe449a04fc09f0265040609585e90bd6177c2d985e702020be402f41018b6603ba04fcb2516ee17a42f585df0bce05540ac81cf00be040404f4039978a00e42d982f882672ddc0a98b24807304cc09b817702f604cc0a585e90b3e16742ef85e702ae058c06c815f02b6240409c803882c7055c2cf85e72246166c0dc834d0b3a177c2c8853b0c0e2f2c11381d303ae058a0bbc59f0bce05da0bdd15700d505de89182cc826f03d41f44133a3be17a4480806b02ae0b0c0a585e90b3a17ac2ef8bc506ba04dc09981b9069a16742ef85910d3218145e581d703a621fc0b1cb6716de2e84761829506d5057e2cf85e716b9056e2cf859d0b4616841ff885082ab05545ac41538bd217ac2ef85e702b2054c02f8e3716b1055e2d987f682ab2c940a98b7682a319445a2414f84062a820a6d0591c29051608f8106824b413472a91a68237002417a40e98ad20492053c2dd1c95028e192808d0146029c08d817f02f603a20a0c3e100d504f6021830701f104460a2814f0b8604f427d8a2b0bb2044450985c7008a1af40a64111829e053409e84fb0b86114482f85c30b8e011428184fb145617644f087fb0ace16d447e89fb0e461d3c70390210e8a1a4c16d82d705b20e341cc838f120604444f68e230d16050404a823f10a626520a7c15108a2053a0a8c14f029a04f427d85c7092211ec02480470bb205448d886bd137105460a7813d0c1e16740a380a8829f170c2e38013008905362e185c7028a011450e90b514b5051e266816e828b04f4307859d015213340b7814521e646c420d4145827a13ec2da83c30f2a01220a1c6a7119505062d285a90f6217f43e6413d8b8e170c212806b008a42d454140cf83f60aaa03dc20f00f500e62bb80cf04a200e209dc2af0b9201bc212810f09b904e63088ab9027216da09bc607089e181209ac59b0586138434c41338c2215a480690111572164430240f180863a84078412d843a2782089c0450226087452181dd129104a624b848b15fd011e0948aad144604b40358047008904b627d8b070bb21c74511412980120d440224127864a07da060c0db13e501e633b80790181046603c8640822301e430e4103872e082444a85970b321454814830081fb3d0408140d3a372179c06940df8012151a05ec4e109ed02e605e80b9008e02e4024848b0086037c1a683c30de209342a440df81be0d3407e8049072a4334271851681bf285c08889be8173046406f80490172002424988fa823304642e18049142e27dc2458fa70085046602480b904120e5428b872f0d46261c52085c30092122c7d38a6282230aec35c85550d8238a2024c0492352044208bc3410d12022e1a0808b0b29012602481170222)) (q (ReplayFast.packedGroup 6 0x7c8968e95001201bc026805f0175000e004801f09ee137c2688c41099a184c4e1912d1d2a02f4037804d09f6005c2e1919d0292000c0068033000a25ac6e08063004605b407a80bb123e0fb406884a905a21c3c72a872905c63e1c49c40058c26013400f84e90b1a065c549869d17ea008c0b685a70009003674a8c41000613dc00480bd02924674266801f0c26270c896806f009a13ec2e184e922d602ac1e1816d0176065c549869d17ea0044002d19711420034002846b0a0d0036072821d001902ee1638dc101ea02ec6cb8da50196346a07ac2c71b26368468c80cb88e61c8205dcdc1123e2b044ab80ff125d02ae620861313863a5405e919d099a007c896804d0046016c2c68dc100c7018c6d183c71b49018e1e583d11b41016e0b38800809b083c00fc04d00c61bc41b3802d003e413a016c6130059013602680a100c6016c10984fb0b8602aa050c91307c6008a026c06309f6170c02680ab0425018e03180a101e603d416180cb018e170c3098e9504ca270c05d816d020a221408041059d2a00c47128132817721d430989c3017226dc79381368173008c62086131386244c726890d233a05241e681690c06471a050c063033e0024166406380c604bc6204063988217b42f8827b090a02f4031813b09be13da031cc41017a17b426585f104f6133473d81390b86028403180b90dd602ec0a4810b021a156401f40bb988217b426584cd1cf604e40048e950142018c00740b99d2a002405c800e80c713dc74a80bd1cf6170c8f08e25020a3d1403140b99d2a02f42e18613188a02ec031c1010046018c05c413b81ba141485e4139a1c60e8409bd0e300461bc427d8201122504ce0a4800e825f17b4564412b8c26270c1d04129936e38940d1410f83b213ec0c683471c09040600483e30f3605248ec800e818b27d4062871d13e901667508ea304060162067c4fb002d004600880ce81d700440a340df80222b62068c0110c15033600880d0817f00440b740b980220dc2055c01108d102a60088246813b00447744091802221f203fc011115501f6008835880e300448d7406b80224432031c0111eed01760088f9480af0044404405580223902024c0110be500fe00885b0807b010c49d89ed228e289201cc4c7002d00de0088e2d1e720e142978311060500ae00890f8802f02e4008802b00d6005c01b832b0ad2333a01bc00b06a200ae515820900562bb40248393213a28aa015c049005604a4588402b94ca0044307802b152a005c64b89cb145600dc5588329153900de19790728057004443c8016804b114c0114017815202e400b401b841219ea00bc97b1456051457f4011802217a42ef85b31259004601b8025002e00442f4859f0b3a177c2d9801b02ce13fc01583dd0a8e150402e822116a9006e00b801b17922eb42be8bc2806f009400885e90bbe00f401b816509fe00e201bc0110b3e005c012803d07ba16742d9801b0bce151c2a082210bd63c7c1418037001500f600887ab002205945e24025804600f4012887317a20f445f1403d804621cc5ec83cb17c500ae00b801b17d22ee42be8be2802f00ac00885e70bd6005c107804d042607c45618167003600fc74e8055007a015c1ee8b4f0bbe17a427c81410b662dfc5b28b0c80af0154008802b0bce17ac00b820f009a084c0f88ac302ce006c01f8e9d0bd2177c1738b6716c22f9a02ac0110056179c2f58017041e013410981f11586059c02a803c802f015c01e8141002216cc00b83dd07b62e3c5e8846b0412287200bc057022a050401585b3002e22fc11d80110b663c7c7c182fc802f015c00b8115005600442f485df02ca2d5427f8bd680bf05943d54057828200ac008805702ce455c02e8b4480af004400d85e90bd616cc2f38f1f00e20a0c0a8403d8022006c2f585e700ae26c401e405796a6004201ec0110dde0044015803d02ce008c0a085e90bd616cc0db805700be018c5b88b37033229ec00b4063828216cc328405f80362d145a5825b0009015e01185b3138a11e44e4403d828200ac008801b0bd217ac2d985e700fe2d6c4b68283117e00f40a84055802201dc0158165003617ac2ef85b318c603340e0403d8022059c095402ba2ae00ac5e280398b6608ec00883df177e0f745e08bc300362eb42f485eb0bbe179c5bb8e1d09e20064235805f02c22d640e3847305622aaa015cbc500561dd45e0402b9786008c01583c5177d00ae00885e90bce013c1d083a506fa1bbc2144025a38a004200fc44d1e5d004601c80250a32004400d85eb0b66179c015820f04fe00f400f8b2d165e153c02a807d071a0eac1f1405587860d9c59391cb239e39a45948b2b080a45fc36d86f70ed22c7200fc5e7003617ac107883f003e09fc1b38f530b662d8c1178b9f1742153c02a814b03ca05745a3405587862e8428c80551732472431386d7038a2e6c295857d1749015662d91cf1cd22e6c5ce80ab1dca04bc3708057168d00f601c85e7003617ac008802b041e20fc00f827f06ce3d4c01285190b662edc5918ba7172a2eb45b18bb90a9e0f0c01e8bb11b16473c7348bb501560154772812f0dc22d2c02bc62f195100f628c801b0b6600f402b8bb30866037a02bc3c31ea6006c2958bbd086e0154039862700c606e40a48b57037a2dd202ac01b029605740f28b4a8073) (ReplayFast.packedGroup 6 0x1ac268811b0be2230c047805702a200fc0a3815b0a02170201fc6170222137c09a803f188a0da2035c01d001203d430b89c30266230c02b802d019a05da020c01d0012054406c80c709c20102017cf13147900764618009011e025c0bb801d00be413472a8901234e046a00ec0210012230c077801d023e055c27b806b03ae00bc48084df00ee0202035c8c30042025c00480ef003a047c27b815700d60c8408a816900ee01d448084df0102074c0f980d30d39020606e83210c2e0cf484f8080805f025c00e806b0c2e0c8408a81d702923efc0178f8d13aa28ca039c1d71f7e0524085882e80d7185c4e188c3016628d200ec8c30012185c07789c3012e04540358e8b016602d40b485e506d20074904406b9186008404b800901de05dc07d811f0c2e270c047810901fe02dc08a806b00e605a2084c109030a033a084c61703a613e42f8810e80e704542358a9309fe0f6c08d8c8f09ee065c0b984d118e231fc62e8335038d01ae4618021001203bc04b8617138603ec084808f023e03fc0aa812902ee02dc08e814b022a05946fd8bef08d62a4c067811102e601ac15c8c7f190e039c777835d00e60bac645862b19220cd419b83ef02310426461811502d615cc6fd836081f7230c0048189012f0024461803d012e002402288c3019e17642308131011d025e00488c3001a047c0a980cf0222022c43a818a805b025c41e808e8043230c004802100ae017c08484cb021a00b407d8c8900d103ee46180090042054c0458109023617644618009004203ea084c8c30012008402f818d031e04240198044831f185c066418d8c2e033401088c30012062603485db01f7017c047906902ed008646180090042034c104803c8043230c004854f011e0624107800d007a008407d4189831204546b881930332353465686ef03610626461800901dd00960128128828703d410280d0808316440888eca807b017c00a80ff007a040469c86c10286176c3b286ab019e05cc02041438a4e010a01ec03d019e109201ec6110096005407f805f02e600f40c485ed0222062c022881102ae03dc00a80ff02220c9c308813506d20cb418481430d5d062e30c8c6501bf037c17541898c22033201ec01501fe176c3b28e5d0079012e00a80ff0bb6017c3b28e5d0096184403e803901ea04440b98fe709a2181c07b832d004d012e00a80ff0096017c69c86c10086149c080404b802a03fc2ed805f019e00340b9810100961772039c3c300e5008e22b8022830f11fc0114185894a063200bc4c1002d060e261801683030fec00b417f8802005a0bec183002d05be2328016829f132400b411b898a005a05bc253016d043e0e887ec81e71a2418640278bb63caa00ac0f3002a005c1878027008903ce00a80170bb203b61878045029e0292013c16f1b91005627d80270029035e78c80f480971acc020cc5501ed00de22a8128806715d42e38006802b012c1648569064626bc00a8d8d049201046c880370065010608780f3012a09242b485ad0a121ec4022804101da0ffc01180d70ac1012e101830f008a3ed439587270e8a046c02587cd011615b408782c50b020af4559411b861e09242d68d370e9e0bdc2a38bc6821f04cc27d810f08ee046a0bdc5ab15ad0506069903880ff15ac03f4031828200c201ec1410079044e0a08112825b0504096417982821ee203dc14100f503260a080c8810705040414029828200a2084c1410211023e0a0808e8113050404440e18282038205bc141016d05de0a0850c808b0504022416f82822dca0b1c141157505860a08aa282bf0504552415d8282246a0adc14120c505660a090fe82af05043ff415582821fea0a9c1410f6905460a08888828f050457d41458282298209dc141152104e60a08a24826f0504539413382822b92097c14114a104ae0a089ba82530504509411b82822baa087c14115e104360a08966820b05044934101828227ea07fc14113d903de0a089e081eb050450e40e58282290a06ac14114b503460a089c4819705044e640bd828226b205dc14114d102e60a08a84815705044d140a9828228ea050c141151902660a0899c80df05044ac40698282254a032c1411391018e0a0899480bf050449d405b8282252202bc14112e1014e25f8ea4809f060400b404d8dde3c74032403786460b0c2cd833f030a0c6a019c56904f603541404031841224ea016c391004500860a084f4803f0d3400540118c22133c194809c801f028c164400d8ad6132c02b4005851a0a5c1194003800a00c474a8009000602f40a4854d0de2476400783df025500160028003003e184c006854d017a270c1d18661009e02e2006c0bd00061bc42a683df000a3a548768100800b000c378817906f600b482740039d2a046c002800d0a9a170c309816d110a008405e800300620524410400d80060282002c0030de202f427b854d014200b40188129029205a2001c6f10b86184c00183dd0eea17d4375904f0c3200dc0544003809a002400f82c700060044031802280073a5400f800912c6310430989c3099a13dc268800309f600c48b5800d005e44b400b85d9058e004402d800502e242fc832809880233a5400482f50c26270c62085f1099a13dc00184fb006245ac006802f09be007c8968e95017a170c0b380f7000a01a40878052801b))) (q (q (ReplayFast.packedGroup 6 0x1468480c08007000c00040078002001c0018018800f0014060874d0002008c3788543142a004c02340058012000600380050016000401a80ff004a1092003c0050016000403e84cf0095001600280af001a001c0168048800f002c08b8007001a05e2003c0af000a002c129801100ae02840a18321057200542ec80070266184401c809c802b004483480d4802302bc00a813b002a002c0088144802b0034057800b08ee03e405d801180661dec022400d801623f40004005800a002e0058011001a005403780c1017a031412f85d9019e11dc5594011801a0054005815d01ca42842b485d90bb604dc0008181007202b402e400b802a002c00885d9019e1252008c015001600340008405003617743648011020a0aec7f08ebd040a17743518ea11f3e005a008c00101da002c00a800d0bba1a8c01880108017003400d811f016241b43c2838d0e3a047c00085670bb2033c0c080390856025445781a102e203e43c1800a8037006c00e8203000202940a1401d857a003400a805701aa3e7c82585d90d36033c36090530031006e05082bd23660352006c015007a003200bc1bf0e9e1a4c6e78dff04ce048414880e301360cec35a8630802b006c00a8001003a176c3b285dd0d561a8c00b801f00b202f200fc01d0f1e005200bc01d002a176c2ee86a30e9e1a4c00080170246007c11c8f3702e2008407085db0bba1a8c3b286ab00b20002010c7491bea04544408098803f00041088203060a00fa00ec015003a02ac00080a90ace007c63281250301007e0648044803b0004195807f02c5005600a801b01fd005608080f7065e009c0b880151036000200ac10101ee176c1978fe100c50046750802d05d10016008800180020012007c4770189001606b8004801b007c0804005800a010c000c0af0001001600285690c1e033c00685c70aea1ddc284881518ca05ec1608070801b183c00280eb007a000416a915100890016005800f001a0004002801d019e0bfc2e385750c321ddc284832d0fce08e406f8564801f184400082ff0086033c00285c7108a062a006c0cb040a084400040078b2600bc171400180020034003812b0252003c2c7859321cd003e0038129025641a409740078016006c00a8021001e163c2c98033000e01142b685810e8a1d1c34d873505ca42ec047400f8056003c014402b840a1f44834805a80533e7c04c400f807e0814169800f020a33440684021801628d4031802b003600dc059805f01062d041038ae6802b0abc51a815e800f0c841a08029000d003600080b901fe02ac102909d072e0282000c0010bb2003400a830f03860112006c0b901fe00048d386fd0142118400680f90c1e03ac0168300801b028400080b90ad217641cb80210e7a319c0224001819e15a4026800d06460c3c07e8547022e0bdc00081131af1013606780b901fe03e40268055029e00b4083404d81fe082409b8cd7010901263c28162808300e40c08422807f081404c4035801610942ed80050a12018c0698086805b01a408f80a0802f13340a785d90bba1b243a786250bc6044400b802d0182014c00c402d8bc613340a785d9006a00fc00b802d003601047f78ab28083030c0b885d90e9e18940208381026d01063c2809f022a085c3ce403f8222010c080815902e9005e01a84cd029e17643b28e5d005a133c01f8f75080e00dc00b81950111005e266814f0bb21d9472e802d006a00fc7ba83ed0016101c02085790aee187c37e9129022a030c0b881110bc606b400b81d518c500de01b8042808317b42ae8501201100fe22a8018806b053c2ec85dd0d46006c267812917e202e2016c5e309a20444303832d099a053c2ec85ed003617c4016803509a62acc07c813f008500d60a785d90bda006c2f88139027604fc062402d8bb2177435187650d5600b42698ab3027a03c406582551c2900b60628fe100c900861cb8dc88037006c2b3800c8037003c016802100360c9441e8107024a025408a817d029e06d200dc03500361d12010c0210176003c016820b20960084007820b0d460584036403595be04ba016c42500431fc4010402b801600960198004801f003c005800f004a00740488567025603440818062804b003c0bc4021812200aa006c325004a05f40a780a7009200b4006809300a20082006c14f02fa0c9400681830bf24532016c16f02fe060a012c5d9001e00940228503028100ae007800a804b003c019800a8043049c01a85f9009d005e046895e801f094c19281910ad20c3c0078249014603f42a38ffd1ada022c75b82f70002371465c828f03da18e4621804d1a7a392403b834701e500360be814f002d0016002800d008a00743c0804501a6018c7da82b90e5e1a0c0968232800b0014022801d0f020082002c547008a00740168005003a01140698fb50a8e01ec3938745041e00b43808063057216142a280251e4200aa002c0d3041e0d342748d7101a63ed43978683041e001403d8ea905f215bc68e814b02ce01840de8c2f137a039c03c402d8a8e034c033402b9dde2312010c02b00790076461800901de04540108009003a0544020802d02d201dc27b803f0642185c08884df0b2215fc06e403f8012007405085db0e3a03d2016c4f700e6230c004801d01ea185c4e1813300ae00fc01680d0807f002400e80a11062) (ReplayFast.packedGroup 3 0x282c15e80190ea5005e89f800a800b00440028548801f000c021800f002d00662ec80208003000415d8750801300640044021829e02fa000d0bf0001007e0a68000800b000400280e8803b162c000401ba19a000200cc5cf0001005e00280c0802b150c0004013800a0b1a008c6f10001003e002800e800f001c498400d8ace0102004ce950001001e003800900022764378854300262962004c0050002000c003860d018200640ee800902da286c15e884d0e9a1afc360845513ce282c66b8203014a141a004c0050011002e0008005064618342e182490ad21d0c1c44007800e000c0c3801880130304001801903ba)) (q (ReplayFast.packedGroup 2 0x140098011001e000c02182a3040e0002002c005001e0af400d83f5003d00161c68011000a00540048007072e002c00782bd003e1764006400b8006010c007892f13ae284462b82bd13ca006c00b40098022001400a800f003a00241cb89d714220af435f89e50076002a004c01d0006010c0088009001e) (ReplayFast.packedGroup 0 0x1b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26298 : (runProg 6 (evenMask 217) (s26298,get4 s26298 0) p26298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h50 h56 h64 h80 h84 h90 h91 h104 h106 h107 h114 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u52 := (R u56 (R u50 (R u20 Z2679 20) 50) 56)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u54 := (R u62 (R u56 (R u50 Z2783 50) 56) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4316 u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z859,(R (R Z5354 u90 90) u107 107),Z859,Z859⟩,⟨(R u117 Z1914 117),Z6735,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z192 u84 84),(R Z4570 u106 106),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1127,Z5530,Z1127,Z1127⟩,⟨(R u44 Z2248 44),Z6918,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3512⟩,⟨⟨(R u65 Z415 65),Z4841,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1459,(R Z5769 u106 106),Z1459,Z1459⟩,⟨Z2507,(R Z7097 u28 28),Z2507,Z2507⟩,Z3725⟩,⟨⟨Z632,(R (R Z5193 u90 90) u91 91),Z632,Z632⟩,⟨(R u65 Z1695 65),(R (R Z6342 u52 52) u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7490,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4350 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5383 u90 90) u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1969,Z6793,Z1969,Z1969⟩,Z3328⟩,⟨⟨Z285,Z4644,Z285,Z285⟩,⟨(R u71 Z1165 71),Z5590,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2267 44),(R Z6939 u80 80),(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3569⟩,⟨⟨Z460,(R Z4927 u106 106),Z460,Z460⟩,⟨(R u126 Z1530 126),Z5978,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2637 u52 52),(R Z7217 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3759⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5225 u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z6442 u52 52),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u121 Z2952 121),Z7539,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4430 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1051,(R Z5435 u91 91),Z1051,Z1051⟩,⟨(R u7 Z1996 7),(R Z6837 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3385⟩,⟨⟨(R u7 Z317 7),(R Z4768 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,Z5661,Z1210,Z1210⟩,⟨(R Z2345 u125 125),Z7026,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3615⟩,⟨⟨(R Z540 u91 91),(R (R Z4956 u91 91) u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u127 Z1583 127),(R Z6083 u104 104),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2665,(R (R Z7302 u80 80) u104 104),Z2665,Z2665⟩,Z3825⟩,⟨⟨(R u7 Z714 7),(R Z5270 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1817 u107 107),(R Z6542 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3034 57),(R Z7613 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4211⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4483,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1099 u54 54),(R (R Z5479 u91 91) u107 107),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2089 57),Z6892,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3446⟩,⟨⟨(R u7 Z335 7),(R Z4797 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5708 u106 106) u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u127 Z2437 127),(R Z7069 u80 80),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3651⟩,⟨⟨Z574,Z4994,Z574,Z574⟩,⟨Z1643,Z6206,Z1643,Z1643⟩,⟨(R (R u117 Z2769 117) u125 125),Z7340,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3866⟩,⟨⟨Z780,(R (R Z5325 u90 90) u91 91),Z780,Z780⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6678 u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u126 Z3201 126),(R Z7774 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4274 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4328 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u50 (R u20 Z879 20) 50),(R Z5361 u90 90),(R u50 (R u20 Z879 20) 50),(R u50 (R u20 Z879 20) 50)⟩,⟨Z1928,Z6750,Z1928,Z1928⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4584 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5543 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2252 44),(R Z6922 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3522⟩,⟨⟨(R u65 Z424 65),(R Z4861 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1470 u30 30),(R Z5794 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7173 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3732⟩,⟨⟨Z646,(R Z5197 u90 90),Z646,Z646⟩,⟨(R u65 Z1703 65),(R Z6362 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2938 57),(R Z7499 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4016 u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4371,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R Z5392 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1974 u104 104),Z6799,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3352⟩,⟨⟨Z292,Z4667,Z292,Z292⟩,⟨(R u71 Z1172 71),(R Z5615 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2316 u46 46),Z6950,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3577⟩,⟨⟨(R Z488 u106 106),(R (R Z4937 u90 90) u91 91),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u126 Z1542 126),Z6002,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2644,Z7227,Z2644,Z2644⟩,Z3778⟩,⟨⟨Z695,(R Z5238 u107 107),Z695,Z695⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z6455 u28 28),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u121 Z2957 121),(R Z7568 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4438,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1058 117),(R (R Z5445 u91 91) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2019 71),(R Z6861 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3413⟩,⟨⟨(R u71 Z321 71),Z4777,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5667 u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 Z2384 126),Z7040,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3619⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4964 u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u127 Z1595 127),Z6122,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z7310 u28 28),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3829⟩,⟨⟨(R u7 Z722 7),(R Z5283 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,(R Z6566 u28 28),Z1822,Z1822⟩,⟨Z3071,(R Z7673 u104 104),Z3071,Z3071⟩,Z4223⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4523,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R Z5492 u91 91),Z1103,Z1103⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6896 u104 104),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3454⟩,⟨⟨(R u7 Z340 7),(R Z4806 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5720 u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2454,(R Z7073 u80 80),Z2454,Z2454⟩,Z3672⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z5012 u106 106) u107 107),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R Z1656 u80 80),Z6247,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7398 u80 80),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3875⟩,⟨⟨(R u1 Z817 1),(R Z5332 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6710 u52 52),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u126 Z3205 126),(R Z7806 u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4334 u91 91) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5368 u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6756,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4602 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5557 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2256 44),Z6926,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3530⟩,⟨⟨(R u65 Z431 65),(R Z4871 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1484,Z5821,Z1484,Z1484⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),Z7202,(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩,Z3738⟩,⟨⟨Z652,(R Z5201 u90 90),Z652,Z652⟩,⟨Z1723,(R Z6395 u52 52),Z1723,Z1723⟩,⟨(R u57 Z2943 57),Z7513,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4388 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z982 20),(R Z5410 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1981 7),Z6807,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3372⟩,⟨⟨Z296,Z4704,Z296,Z296⟩,⟨(R u20 Z1187 20),Z5630,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2321,Z6965,Z2321,Z2321⟩,Z3595⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z4942 u90 90) u106 106),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1558,Z6026,Z1558,Z1558⟩,⟨Z2648,(R Z7293 u80 80),Z2648,Z2648⟩,Z3784⟩,⟨⟨(R Z701 u80 80),(R Z5248 u106 106),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1790,Z6502,Z1790,Z1790⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7588 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4450,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1070,(R Z5462 u91 91),Z1070,Z1070⟩,⟨(R u56 Z2038 56),Z6884,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3424⟩,⟨⟨(R u71 Z326 71),(R Z4785 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R Z5675 u107 107),Z1235,Z1235⟩,⟨Z2401,Z7055,Z2401,Z2401⟩,Z3635⟩,⟨⟨(R u44 Z550 44),Z4972,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6162 u52 52),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2748 117),(R Z7322 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3837⟩,⟨⟨(R u71 Z745 71),(R (R Z5313 u90 90) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 Z1829 44),(R Z6622 u52 52),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z3118 u108 108),Z7715,(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4248⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4548,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1114,Z5514,Z1114,Z1114⟩,⟨(R u44 Z2196 44),Z6901,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3469⟩,⟨⟨(R u71 Z361 71),(R Z4817 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1365 u28 28),Z5736,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2472 44),Z7082,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3679⟩,⟨⟨Z599,(R Z5019 u106 106),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z6294 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2832 56),(R (R Z7409 u52 52) u80 80),(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3879⟩,⟨⟨(R u65 Z843 65),(R Z5341 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,(R Z6716 u80 80),Z1893,Z1893⟩,⟨(R u126 Z3209 126),(R (R Z7825 u52 52) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4340 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R (R Z5375 u90 90) u106 106),Z917,Z917⟩,⟨Z1957,(R Z6780 u80 80),Z1957,Z1957⟩,Z3319⟩,⟨⟨Z268,(R Z4616 u107 107),Z268,Z268⟩,⟨(R u7 Z1149 7),Z5570,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2260 44),(R Z6934 u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3563⟩,⟨⟨Z453,Z4887,Z453,Z453⟩,⟨(R Z1496 u125 125),Z5954,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2613,Z7207,Z2613,Z2613⟩,Z3753⟩,⟨⟨Z663,(R (R Z5213 u91 91) u107 107),Z663,Z663⟩,⟨(R u50 Z1732 50),Z6418,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u57 Z2947 57),Z7519,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4415,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z5424 u91 91),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z6818,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3378⟩,⟨⟨(R u7 Z309 7),(R Z4741 u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5654 u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2334,(R (R Z6999 u28 28) u52 52),Z2334,Z2334⟩,Z3610⟩,⟨⟨Z514,(R Z4947 u90 90),Z514,Z514⟩,⟨(R Z1578 u63 63),Z6050,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2658,(R Z7298 u80 80),Z2658,Z2658⟩,Z3818⟩,⟨⟨Z705,(R Z5259 u107 107),Z705,Z705⟩,⟨(R Z1813 u107 107),(R Z6526 u52 52),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z3021 57),(R (R Z7592 u28 28) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4469,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R (R Z5468 u91 91) u106 106),Z1082,Z1082⟩,⟨(R u56 Z2050 56),Z6888,(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3430⟩,⟨⟨(R u71 Z331 71),(R (R Z4790 u90 90) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1250 57),Z5685,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2425 u63 63),Z7060,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3644⟩,⟨⟨Z557,Z4989,Z557,Z557⟩,⟨Z1633,(R Z6194 u28 28),Z1633,Z1633⟩,⟨(R u117 Z2758 117),Z7334,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3860⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1847,(R Z6646 u52 52),Z1847,Z1847⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7752 u28 28) u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4556 u106 106) u107 107),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1123,(R Z5523 u107 107),Z1123,Z1123⟩,⟨(R u44 Z2244 44),Z6905,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3475⟩,⟨⟨Z387,Z4824,Z387,Z387⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5756 u106 106) u107 107),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2503 u80 80) u108 108),Z7088,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3692⟩,⟨⟨Z625,(R Z5027 u107 107),Z625,Z625⟩,⟨(R u1 Z1678 1),(R Z6318 u80 80),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u127 (R u117 Z2866 117) 127),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u127 (R u117 Z2866 117) 127),(R u127 (R u117 Z2866 117) 127)⟩,(R Z3988 u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z5345 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1903 117),Z6731,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u127 Z3247 127),(R Z4295 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4318 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R Z5355 u90 90),Z864,Z864⟩,⟨Z1919,Z6737,Z1919,Z1919⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z194,(R Z4571 u106 106),Z194,Z194⟩,⟨Z1128,Z5534,Z1128,Z1128⟩,⟨(R u44 Z2249 44),Z6919,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3515⟩,⟨⟨(R u65 Z418 65),Z4842,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R Z5772 u106 106),Z1461,Z1461⟩,⟨(R u57 (R u50 Z2509 50) 57),(R Z7118 u28 28),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3726⟩,⟨⟨Z635,(R Z5194 u90 90),Z635,Z635⟩,⟨(R u65 Z1698 65),Z6350,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7491 u28 28),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,(R Z4010 u106 106)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4352 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R Z5385 u90 90) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1971 u104 104),Z6794,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3333⟩,⟨⟨Z287,Z4654,Z287,Z287⟩,⟨(R u71 Z1167 71),Z5591,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2268 44),(R (R Z6941 u80 80) u104 104),(R u44 Z2268 44),(R u44 Z2268 44)⟩,Z3570⟩,⟨⟨Z462,Z4929,Z462,Z462⟩,⟨(R u126 Z1535 126),Z5986,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2640,Z7219,Z2640,Z2640⟩,Z3763⟩,⟨⟨Z683,Z5233,Z683,Z683⟩,⟨(R Z1760 u106 106),(R Z6443 u52 52),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2953 121),(R Z7541 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4079⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4431 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1053 117),(R Z5441 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1997 7),(R (R Z6846 u28 28) u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3386⟩,⟨⟨(R u71 Z318 71),(R Z4769 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,(R (R Z5663 u106 106) u107 107),Z1222,Z1222⟩,⟨(R Z2346 u125 125),Z7037,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3616⟩,⟨⟨(R Z541 u107 107),(R (R Z4957 u91 91) u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u127 Z1588 127),Z6098,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2700,Z7307,Z2700,Z2700⟩,Z3826⟩,⟨⟨(R u7 Z716 7),(R Z5272 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,(R (R Z6550 u28 28) u104 104),Z1818,Z1818⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7633 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4484,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5481 u91 91),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),Z6893,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3449⟩,⟨⟨(R u7 Z336 7),(R Z4799 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5710 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2441 127),(R Z7070 u80 80),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3661⟩,⟨⟨Z575,Z4995,Z575,Z575⟩,⟨Z1650,(R Z6214 u104 104),Z1650,Z1650⟩,⟨(R (R u117 Z2770 117) u125 125),Z7342,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3868⟩,⟨⟨Z782,(R Z5328 u90 90),Z782,Z782⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6682 u52 52) u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u126 Z3202 126),(R Z7777 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4275 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4330 u91 91) u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u50 Z882 50),(R (R Z5363 u90 90) u106 106),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1931,Z6751,Z1931,Z1931⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4592 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5544 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2253 44),Z6923,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3524⟩,⟨⟨(R u65 Z427 65),(R Z4863 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1471 u30 30),(R Z5797 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2548 121),Z7174,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩,⟨⟨Z647,(R (R Z5198 u90 90) u106 106),Z647,Z647⟩,⟨(R u65 Z1704 65),Z6374,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2939 57),(R Z7502 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4379,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z971 20),(R Z5395 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1975,(R Z6801 u104 104),Z1975,Z1975⟩,Z3353⟩,⟨⟨Z293,Z4668,Z293,Z293⟩,⟨(R u71 Z1174 71),(R Z5618 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2318 u46 46),Z6953,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3589⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4939 u90 90),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u126 Z1546 126),Z6006,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2645,(R Z7238 u28 28),Z2645,Z2645⟩,Z3780⟩,⟨⟨Z696,Z5239,Z696,Z696⟩,⟨Z1765,Z6471,Z1765,Z1765⟩,⟨(R u121 Z2961 121),(R Z7578 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4439,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1062 117),(R Z5446 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2021 71),(R Z6864 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3415⟩,⟨⟨(R u71 Z322 71),Z4779,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1232 u120 120),(R Z5670 u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u126 Z2388 126),Z7041,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3620⟩,⟨⟨Z546,Z4967,Z546,Z546⟩,⟨(R Z1600 u91 91),Z6126,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2716 u84 84) u114 114),Z7314,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3830⟩,⟨⟨(R u7 Z723 7),Z5290,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u44 Z1823 44),(R Z6594 u52 52),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7688 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4227⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4534,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z5501 u91 91),Z1105,Z1105⟩,⟨(R u44 Z2151 44),Z6898,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3455⟩,⟨⟨(R u7 Z341 7),(R Z4808 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R Z5723 u107 107),Z1358,Z1358⟩,⟨(R u44 Z2459 44),(R Z7074 u80 80),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3674⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5013 u106 106),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1657 u80 80),(R Z6255 u28 28),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u126 Z2818 126),(R Z7399 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3876⟩,⟨⟨(R u1 Z821 1),(R Z5333 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6711 u52 52),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u126 Z3206 126),(R (R Z7810 u52 52) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4280 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4335 u91 91) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5371 u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6757,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4603 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z5559,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2257 44),(R Z6927 u104 104),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3531⟩,⟨⟨Z436,(R Z4874 u107 107),Z436,Z436⟩,⟨Z1485,Z5830,Z1485,Z1485⟩,⟨(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),Z7203,(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58)⟩,Z3739⟩,⟨⟨Z653,(R Z5203 u90 90),Z653,Z653⟩,⟨(R u50 Z1724 50),Z6398,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u57 Z2944 57),Z7514,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4391,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5419 u91 91),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R Z6808 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3373⟩,⟨⟨Z297,Z4734,Z297,Z297⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5636,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2323,(R Z6972 u28 28),Z2323,Z2323⟩,Z3596⟩,⟨⟨Z493,(R (R Z4943 u90 90) u107 107),Z493,Z493⟩,⟨Z1559,Z6030,Z1559,Z1559⟩,⟨Z2649,(R Z7294 u80 80),Z2649,Z2649⟩,Z3786⟩,⟨⟨(R Z702 u80 80),(R Z5249 u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1792,Z6506,Z1792,Z1792⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7589 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4451,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1076,Z1076⟩,⟨(R u56 Z2042 56),Z6885,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3425⟩,⟨⟨(R u71 Z328 71),(R Z4787 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R Z5678 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2402,Z7056,Z2402,Z2402⟩,Z3637⟩,⟨⟨Z551,Z4977,Z551,Z551⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6174 u80 80),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2749 117),Z7326,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3854⟩,⟨⟨(R u71 Z746 71),(R (R Z5314 u90 90) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,Z6626,Z1831,Z1831⟩,⟨Z3119,Z7717,Z3119,Z3119⟩,(R (R Z4254 u90 90) u91 91)⟩⟩,⟨⟨⟨Z163,(R (R Z4553 u106 106) u107 107),Z163,Z163⟩,⟨Z1115,Z5519,Z1115,Z1115⟩,⟨(R u44 Z2198 44),(R Z6902 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3470⟩,⟨⟨(R u71 Z363 71),Z4818,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1439,Z5745,Z1439,Z1439⟩,⟨(R (R Z2478 u46 46) u64 64),Z7084,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3689⟩,⟨⟨Z609,(R Z5021 u107 107),Z609,Z609⟩,⟨(R u1 Z1666 1),(R Z6302 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z7412 u80 80),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,Z3881⟩,⟨⟨(R u65 Z845 65),(R (R Z5342 u90 90) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1894 u53 53),Z6717,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u126 (R Z3210 u125 125) 126),(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4342 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z924 20),(R (R Z5377 u90 90) u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1959,(R Z6782 u80 80),Z1959,Z1959⟩,Z3323⟩,⟨⟨Z269,Z4623,Z269,Z269⟩,⟨(R u71 Z1158 71),Z5579,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2261 44),(R (R Z6936 u28 28) u80 80),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3564⟩,⟨⟨Z456,(R Z4921 u90 90),Z456,Z456⟩,⟨(R Z1497 u125 125),Z5959,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2630,(R Z7210 u104 104),Z2630,Z2630⟩,Z3754⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5214 u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1734,Z6422,Z1734,Z1734⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7520 u52 52),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4416,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R Z5429 u91 91),Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z6829 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3380⟩,⟨⟨(R u7 Z314 7),(R Z4742 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u56 Z1197 56),Z5655,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2336,Z7016,Z2336,Z2336⟩,Z3611⟩,⟨⟨Z515,(R Z4950 u90 90),Z515,Z515⟩,⟨(R Z1579 u63 63),Z6054,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2660,(R Z7299 u80 80),Z2660,Z2660⟩,Z3820⟩,⟨⟨(R u7 Z707 7),Z5266,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1814,(R Z6527 u52 52),Z1814,Z1814⟩,⟨(R u57 Z3022 57),(R Z7594 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4474 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R (R Z5471 u91 91) u106 106),Z1088,Z1088⟩,⟨Z2052,Z6889,Z2052,Z2052⟩,Z3441⟩,⟨⟨(R u71 Z332 71),(R Z4791 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1251 57),Z5688,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2426 u63 63),Z7061,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3645⟩,⟨⟨(R u44 Z559 44),Z4991,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1634,(R Z6195 u28 28),Z1634,Z1634⟩,⟨(R u117 Z2761 117),Z7336,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3861⟩,⟨⟨Z771,(R (R (R Z5318 u90 90) u91 91) u107 107),Z771,Z771⟩,⟨Z1848,(R Z6647 u52 52),Z1848,Z1848⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R (R Z7761 u28 28) u52 52) u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4265 u90 90)⟩⟩,⟨⟨⟨Z189,(R Z4559 u106 106),Z189,Z189⟩,⟨Z1124,Z5524,Z1124,Z1124⟩,⟨(R u44 Z2245 44),Z6906,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3501⟩,⟨⟨(R u1 Z389 1),Z4830,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5759 u106 106) u107 107),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z7090 u104 104),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3696⟩,⟨⟨Z628,Z5034,Z628,Z628⟩,⟨(R u65 Z1689 65),(R Z6322 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2868 127),(R Z7461 u80 80),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z3990 u91 91)⟩,⟨⟨(R u65 Z853 65),(R Z5350 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1905 117),Z6732,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u127 Z3254 127),(R Z4305 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4319 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z875 20),(R Z5356 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1924,Z6741,Z1924,Z1924⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4582 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z5540,Z1129,Z1129⟩,⟨(R u44 Z2250 44),Z6920,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3517⟩,⟨⟨(R u65 Z421 65),(R Z4849 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1464,(R Z5781 u106 106),Z1464,Z1464⟩,⟨(R u57 (R u50 Z2515 50) 57),(R (R Z7135 u28 28) u52 52),(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,Z3727⟩,⟨⟨Z641,(R Z5195 u90 90),Z641,Z641⟩,⟨(R u65 Z1700 65),Z6358,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7494,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,(R Z4012 u106 106)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4363 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5388 u90 90) u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1972 u104 104),Z6795,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3335⟩,⟨⟨Z289,Z4655,Z289,Z289⟩,⟨(R u71 Z1169 71),(R (R Z5608 u106 106) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,Z6947,Z2295,Z2295⟩,Z3572⟩,⟨⟨Z464,Z4932,Z464,Z464⟩,⟨(R u126 Z1536 126),(R Z5990 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2642,Z7220,Z2642,Z2642⟩,Z3775⟩,⟨⟨Z686,Z5235,Z686,Z686⟩,⟨(R (R Z1762 u106 106) u114 114),Z6446,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u121 Z2955 121),(R Z7547 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4434 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1054,(R Z5443 u91 91),Z1054,Z1054⟩,⟨(R u71 Z2016 71),Z6856,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3388⟩,⟨⟨(R u71 Z319 71),Z4772,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1229 u84 84),(R Z5664 u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2377 126),(R Z7038 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3617⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4958 u91 91),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R u127 Z1589 127),Z6114,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2713 u114 114) u120 120),Z7308,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3827⟩,⟨⟨(R u7 Z719 7),(R Z5275 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,(R (R Z6562 u28 28) u52 52),Z1819,Z1819⟩,⟨(R u121 Z3046 121),(R (R Z7650 u28 28) u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4486,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5486 u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),Z6894,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3451⟩,⟨⟨(R u7 Z338 7),(R (R Z4803 u91 91) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5715 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2443 127),(R Z7071 u80 80),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3663⟩,⟨⟨Z580,Z4997,Z580,Z580⟩,⟨(R Z1653 u80 80),Z6222,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7347,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3873⟩,⟨⟨Z783,(R Z5329 u90 90),Z783,Z783⟩,⟨(R Z1867 u104 104),(R Z6686 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u126 Z3203 126),(R Z7798 u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4276 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4331 u91 91) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5365 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1937,Z6753,Z1937,Z1937⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5549 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2254 44),Z6924,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3527⟩,⟨⟨(R u65 Z428 65),(R Z4866 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1472 u30 30),(R Z5800 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7189 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3735⟩,⟨⟨Z649,(R (R Z5199 u90 90) u107 107),Z649,Z649⟩,⟨Z1712,(R Z6382 u104 104),Z1712,Z1712⟩,⟨(R u57 Z2941 57),Z7503,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4383 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z973 20),(R Z5398 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1976 u104 104),Z6803,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3355⟩,⟨⟨Z294,Z4701,Z294,Z294⟩,⟨(R u71 Z1175 71),(R Z5620 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2319 u46 46),(R Z6957 u52 52),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3591⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4940 u90 90),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1553,(R Z6010 u104 104),Z1553,Z1553⟩,⟨Z2646,Z7245,Z2646,Z2646⟩,Z3782⟩,⟨⟨(R Z699 u80 80),Z5245,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1787,(R Z6494 u28 28),Z1787,Z1787⟩,⟨(R u121 Z2962 121),Z7581,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4091⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4442,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1064 117),(R Z5447 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2022 71),(R Z6867 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3417⟩,⟨⟨(R u71 Z324 71),Z4782,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5672 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u126 Z2390 126),Z7046,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3632⟩,⟨⟨Z547,(R Z4970 u107 107),Z547,Z547⟩,⟨Z1606,(R Z6130 u28 28),Z1606,Z1606⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7318 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3832⟩,⟨⟨(R u7 Z725 7),Z5296,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1825,(R Z6610 u104 104),Z1825,Z1825⟩,⟨Z3106,(R (R Z7695 u28 28) u52 52),Z3106,Z3106⟩,Z4235⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4535,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1106,(R Z5511 u106 106),Z1106,Z1106⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6899 u52 52),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3456⟩,⟨⟨(R u7 Z342 7),Z4814,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),Z5730,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2461 44),(R Z7075 u80 80),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3675⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z5014 u106 106),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1658 u80 80),Z6271,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2825,(R Z7400 u80 80),Z2825,Z2825⟩,Z3877⟩,⟨⟨(R u1 Z823 1),(R Z5338 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6713,Z1871,Z1871⟩,⟨(R u126 Z3207 126),(R Z7815 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4281 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4336 u91 91) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6764 u80 80),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u126 Z3303 126)⟩,⟨⟨Z247,(R Z4614 u107 107),Z247,Z247⟩,⟨(R u7 Z1146 7),Z5564,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2258 44),(R Z6932 u80 80),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3533⟩,⟨⟨Z440,Z4881,Z440,Z440⟩,⟨Z1487,Z5845,Z1487,Z1487⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z7204,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,Z3741⟩,⟨⟨Z654,(R Z5206 u90 90),Z654,Z654⟩,⟨(R u50 Z1726 50),Z6406,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u57 Z2945 57),Z7515,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4396,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z5421 u91 91) u106 106),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u7 Z1986 7),Z6811,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3375⟩,⟨⟨Z298,(R Z4736 u91 91),Z298,Z298⟩,⟨(R u56 Z1191 56),Z5645,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2325,Z6976,Z2325,Z2325⟩,Z3606⟩,⟨⟨Z503,(R Z4944 u90 90),Z503,Z503⟩,⟨Z1564,Z6031,Z1564,Z1564⟩,⟨Z2651,(R Z7295 u80 80),Z2651,Z2651⟩,Z3787⟩,⟨⟨Z703,Z5250,Z703,Z703⟩,⟨Z1794,Z6510,Z1794,Z1794⟩,⟨Z3018,(R Z7590 u28 28),Z3018,Z3018⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4462,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R (R Z5465 u91 91) u106 106),Z1077,Z1077⟩,⟨(R u56 Z2044 56),(R Z6886 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3427⟩,⟨⟨(R u71 Z329 71),(R Z4788 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),Z5680,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2422 u63 63),(R Z7058 u28 28),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3641⟩,⟨⟨(R u44 Z553 44),Z4979,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6178,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u117 Z2755 117),Z7332,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3858⟩,⟨⟨(R u71 Z748 71),(R (R Z5315 u90 90) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u44 Z1833 44),(R Z6634 u104 104),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z3120 u108 108),(R (R Z7743 u28 28) u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨Z182,(R (R Z4554 u106 106) u107 107),Z182,Z182⟩,⟨Z1116,Z5521,Z1116,Z1116⟩,⟨Z2207,Z6903,Z2207,Z2207⟩,Z3471⟩,⟨⟨(R u71 Z366 71),Z4819,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5753 u106 106) u107 107),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7085 u28 28),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3690⟩,⟨⟨Z620,(R Z5022 u107 107),Z620,Z620⟩,⟨(R u1 Z1672 1),(R Z6306 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 (R u117 Z2862 117) 127),(R (R Z7413 u28 28) u80 80),(R u127 (R u117 Z2862 117) 127),(R u127 (R u117 Z2862 117) 127)⟩,Z3976⟩,⟨⟨(R u65 Z847 65),(R (R Z5343 u90 90) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1897 u53 53),Z6719,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u127 Z3245 127),(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4343 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z926 20),(R (R Z5380 u90 90) u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1960,(R (R Z6783 u28 28) u80 80),Z1960,Z1960⟩,Z3325⟩,⟨⟨Z270,Z4631,Z270,Z270⟩,⟨(R u71 Z1161 71),(R Z5588 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2264 44),(R Z6937 u80 80),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3566⟩,⟨⟨Z458,(R Z4922 u91 91),Z458,Z458⟩,⟨(R Z1498 u125 125),(R Z5970 u80 80),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2632,(R Z7213 u52 52),Z2632,Z2632⟩,Z3756⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5220 u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1739,Z6426,Z1739,Z1739⟩,⟨(R u121 Z2949 121),Z7521,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4422,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u53 53),(R Z5431 u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1993 7),Z6832,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3382⟩,⟨⟨(R u7 Z315 7),Z4746,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5656,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2342 u125 125),(R Z7017 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3613⟩,⟨⟨Z518,(R Z4952 u91 91),Z518,Z518⟩,⟨Z1581,Z6058,Z1581,Z1581⟩,⟨Z2661,(R Z7300 u80 80),Z2661,Z2661⟩,Z3823⟩,⟨⟨(R u7 Z710 7),(R (R Z5268 u106 106) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1815 u107 107),Z6530,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z3032 57),(R (R Z7595 u28 28) u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4200⟩⟩,⟨⟨⟨Z87,(R Z4478 u107 107),Z87,Z87⟩,⟨(R Z1097 u30 30),(R (R Z5474 u91 91) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2083,Z6890,Z2083,Z2083⟩,Z3443⟩,⟨⟨(R u71 Z333 71),(R Z4792 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),Z5691,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u127 Z2430 127),(R Z7063 u104 104),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3647⟩,⟨⟨(R u44 Z561 44),(R Z4992 u106 106),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1637,Z6202,Z1637,Z1637⟩,⟨(R (R u117 Z2766 117) u125 125),Z7337,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3862⟩,⟨⟨Z774,(R (R Z5319 u90 90) u91 91),Z774,Z774⟩,⟨Z1854,Z6650,Z1854,Z1854⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R Z7766 u28 28) u52 52),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4562 u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1125,Z5525,Z1125,Z1125⟩,⟨(R u44 Z2246 44),Z6911,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3503⟩,⟨⟨(R u1 Z392 1),(R Z4839 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5761 u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),(R Z7093 u52 52),(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,Z3710⟩,⟨⟨Z629,Z5040,Z629,Z629⟩,⟨(R u65 Z1692 65),(R (R Z6330 u80 80) u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2888 56),(R (R Z7469 u80 80) u104 104),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z3992 u91 91)⟩,⟨⟨(R u65 Z854 65),(R Z5352 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1909 117),(R Z6733 u80 80),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u127 Z3255 127),(R Z4307 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4322 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u50 (R u20 Z877 20) 50),(R Z5358 u90 90),(R u50 (R u20 Z877 20) 50),(R u50 (R u20 Z877 20) 50)⟩,⟨Z1925,(R Z6749 u80 80),Z1925,Z1925⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4583 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5542 u106 106) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z2251 44),Z6921,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3519⟩,⟨⟨(R u65 Z422 65),(R (R Z4859 u106 106) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1469 u30 30),(R Z5791 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u50 Z2516 50) 57),(R Z7158 u104 104),(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,Z3729⟩,⟨⟨Z644,(R Z5196 u90 90),Z644,Z644⟩,⟨(R u65 Z1701 65),Z6359,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z7498,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R Z4014 u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4364 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5390 u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1973 u104 104),(R Z6796 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3351⟩,⟨⟨Z290,Z4666,Z290,Z290⟩,⟨(R u71 Z1171 71),(R Z5610 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,(R Z6949 u28 28),Z2310,Z2310⟩,Z3575⟩,⟨⟨(R Z487 u90 90),Z4935,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u126 Z1541 126),Z5998,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2643,(R Z7222 u104 104),Z2643,Z2643⟩,Z3776⟩,⟨⟨Z687,(R Z5237 u106 106),Z687,Z687⟩,⟨(R (R Z1763 u106 106) u114 114),Z6450,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u121 Z2956 121),(R Z7564 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4435 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1056 117),(R (R Z5444 u91 91) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2018 71),(R Z6858 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3390⟩,⟨⟨(R u71 Z320 71),(R Z4774 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5665 u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2382 126),Z7039,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3618⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4961 u91 91),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R u127 Z1594 127),Z6118,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7309,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3828⟩,⟨⟨(R u7 Z720 7),(R Z5280 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u44 Z1820 44),(R (R Z6563 u28 28) u52 52),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7665 u52 52),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4515 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5489 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),Z6895,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3452⟩,⟨⟨(R u7 Z339 7),(R (R Z4804 u91 91) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5718 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2449 u107 107),(R (R Z7072 u28 28) u80 80),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3670⟩,⟨⟨Z586,Z5010,Z586,Z586⟩,⟨(R Z1655 u80 80),(R Z6226 u52 52),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7375 u52 52),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3874⟩,⟨⟨Z811,(R (R Z5330 u90 90) u106 106),Z811,Z811⟩,⟨(R Z1868 u108 108),(R Z6702 u52 52),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 Z3204 126),(R Z7801 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4332 u91 91) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5366 u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6754 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4596 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5552 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2255 44),Z6925,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3528⟩,⟨⟨(R u65 Z430 65),(R Z4869 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1475,(R Z5809 u107 107),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7192 u28 28) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3737⟩,⟨⟨Z651,(R Z5200 u90 90),Z651,Z651⟩,⟨(R u50 Z1720 50),(R Z6394 u52 52),(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨(R u57 Z2942 57),(R Z7512 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4384 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z976 20),(R Z5401 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1977,(R Z6804 u52 52),Z1977,Z1977⟩,Z3359⟩,⟨⟨Z295,Z4703,Z295,Z295⟩,⟨Z1182,Z5627,Z1182,Z1182⟩,⟨(R Z2320 u46 46),(R Z6961 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3593⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4941 u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1554,(R Z6022 u52 52),Z1554,Z1554⟩,⟨Z2647,(R Z7273 u104 104),Z2647,Z2647⟩,Z3783⟩,⟨⟨(R Z700 u80 80),Z5247,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1788,(R Z6495 u28 28),Z1788,Z1788⟩,⟨(R u121 Z2963 121),(R Z7586 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4443,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1067 117),(R Z5457 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2023 71),(R (R Z6876 u52 52) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3422⟩,⟨⟨(R u71 Z325 71),(R (R Z4784 u90 90) u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5673 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 Z2394 126),Z7054,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3633⟩,⟨⟨Z548,Z4971,Z548,Z548⟩,⟨Z1614,Z6142,Z1614,Z1614⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z7320,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3833⟩,⟨⟨(R u71 Z742 71),Z5305,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 Z1827 44),(R Z6611 u104 104),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z3115,(R Z7713 u104 104),Z3115,Z3115⟩,Z4247⟩⟩,⟨⟨⟨Z141,Z4547,Z141,Z141⟩,⟨Z1108,Z5513,Z1108,Z1108⟩,⟨(R u44 Z2194 44),Z6900,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3458⟩,⟨⟨(R u7 Z343 7),(R Z4816 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1364 u28 28),Z5733,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2463,(R (R Z7077 u80 80) u104 104),Z2463,Z2463⟩,Z3677⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5016 u106 106),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1659,(R Z6286 u52 52),Z1659,Z1659⟩,⟨(R u56 Z2831 56),(R (R Z7401 u28 28) u80 80),(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z3878⟩,⟨⟨(R u65 Z840 65),(R Z5340 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1873,Z6715,Z1873,Z1873⟩,⟨(R u126 Z3208 126),(R Z7817 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4339 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5374 u90 90) u106 106),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1955,(R Z6779 u80 80),Z1955,Z1955⟩,(R u126 Z3306 126)⟩,⟨⟨Z267,(R Z4615 u107 107),Z267,Z267⟩,⟨(R u7 Z1148 7),Z5567,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2259 44),(R Z6933 u80 80),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3534⟩,⟨⟨Z452,Z4884,Z452,Z452⟩,⟨(R Z1495 u125 125),(R Z5947 u52 52),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R Z7205 u28 28),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58)⟩,Z3750⟩,⟨⟨Z657,(R (R Z5212 u91 91) u106 106),Z657,Z657⟩,⟨(R u50 Z1729 50),(R Z6410 u28 28),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u57 Z2946 57),(R Z7517 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4055⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4403,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5422 u91 91) u107 107),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u7 Z1987 7),(R Z6816 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3376⟩,⟨⟨(R u7 Z306 7),Z4739,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u20 Z1193 20),(R Z5653 u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2332,Z6986,Z2332,Z2332⟩,Z3609⟩,⟨⟨Z512,(R Z4945 u90 90),Z512,Z512⟩,⟨Z1565,Z6046,Z1565,Z1565⟩,⟨Z2656,(R (R Z7297 u28 28) u80 80),Z2656,Z2656⟩,Z3789⟩,⟨⟨(R Z704 u80 80),Z5253,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1797,(R Z6514 u104 104),Z1797,Z1797⟩,⟨(R u57 Z3020 57),(R Z7591 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4463,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R (R Z5466 u91 91) u106 106),Z1079,Z1079⟩,⟨(R u56 Z2047 56),Z6887,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3428⟩,⟨⟨(R u71 Z330 71),(R (R Z4789 u90 90) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),Z5682,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2423,Z7059,Z2423,Z2423⟩,Z3642⟩,⟨⟨(R u44 Z555 44),Z4980,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6190,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2757 117),(R Z7333 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3859⟩,⟨⟨(R u71 Z749 71),(R (R Z5316 u90 90) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1836 44),Z6642,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z3121 u108 108),(R (R Z7749 u28 28) u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨Z185,(R (R Z4555 u106 106) u107 107),Z185,Z185⟩,⟨Z1121,(R Z5522 u106 106),Z1121,Z1121⟩,⟨(R u44 Z2243 44),Z6904,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3472⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4821,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5754 u106 106) u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),Z7087,(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,Z3691⟩,⟨⟨Z621,(R Z5024 u107 107),Z621,Z621⟩,⟨(R u1 Z1674 1),(R (R Z6310 u28 28) u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u127 (R u117 Z2865 117) 127),(R (R Z7418 u80 80) u104 104),(R u127 (R u117 Z2865 117) 127),(R u127 (R u117 Z2865 117) 127)⟩,(R Z3986 u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z5344 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1900 117),Z6720,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u127 Z3246 127),(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4344 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R (R Z5382 u90 90) u107 107),Z943,Z943⟩,⟨Z1968,(R Z6786 u80 80),Z1968,Z1968⟩,Z3327⟩,⟨⟨Z284,Z4643,Z284,Z284⟩,⟨(R u71 Z1163 71),(R Z5589 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2266 44),(R Z6938 u80 80),(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3568⟩,⟨⟨Z459,Z4926,Z459,Z459⟩,⟨(R Z1499 u125 125),Z5974,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2635 u52 52),Z7216,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3757⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5223,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1751,(R Z6430 u104 104),Z1751,Z1751⟩,⟨(R u121 Z2951 121),(R (R Z7529 u28 28) u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4068⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4424,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1049 u53 53),(R Z5432 u91 91),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1995 7),(R Z6834 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3384⟩,⟨⟨(R u7 Z316 7),Z4749,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5658,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R Z2344 u125 125),Z7024,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3614⟩,⟨⟨Z519,(R Z4954 u91 91),Z519,Z519⟩,⟨Z1582,Z6079,Z1582,Z1582⟩,⟨Z2663,(R Z7301 u80 80),Z2663,Z2663⟩,Z3824⟩,⟨⟨(R u7 Z713 7),(R Z5269 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1816 u107 107),(R Z6538 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z3033 57),(R Z7596 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4481,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5476 u91 91) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),(R Z6891 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3445⟩,⟨⟨Z334,(R Z4794 u90 90),Z334,Z334⟩,⟨(R u121 Z1280 121),Z5700,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u127 Z2435 127),(R Z7068 u80 80),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3649⟩,⟨⟨(R u44 Z564 44),(R Z4993 u107 107),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1641,Z6203,Z1641,Z1641⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7338 u104 104),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3864⟩,⟨⟨Z779,(R (R Z5320 u90 90) u91 91),Z779,Z779⟩,⟨Z1860,(R Z6666 u52 52),Z1860,Z1860⟩,⟨(R u126 Z3200 126),(R (R Z7768 u28 28) u52 52),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4563 u106 106),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1126,Z5527,Z1126,Z1126⟩,⟨(R u44 Z2247 44),(R Z6917 u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3509⟩,⟨⟨(R u1 Z398 1),(R Z4840 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z5766 u106 106),Z1447,Z1447⟩,⟨(R (R (R Z2506 u80 80) u104 104) u108 108),Z7096,(R (R (R Z2506 u80 80) u104 104) u108 108),(R (R (R Z2506 u80 80) u104 104) u108 108)⟩,Z3713⟩,⟨⟨Z631,Z5049,Z631,Z631⟩,⟨(R u65 Z1694 65),(R Z6338 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7489,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,Z3996⟩,⟨⟨(R u65 Z856 65),(R (R Z5353 u90 90) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1911 117),Z6734,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u127 Z3256 127),(R Z4308 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26298 ok26298)
