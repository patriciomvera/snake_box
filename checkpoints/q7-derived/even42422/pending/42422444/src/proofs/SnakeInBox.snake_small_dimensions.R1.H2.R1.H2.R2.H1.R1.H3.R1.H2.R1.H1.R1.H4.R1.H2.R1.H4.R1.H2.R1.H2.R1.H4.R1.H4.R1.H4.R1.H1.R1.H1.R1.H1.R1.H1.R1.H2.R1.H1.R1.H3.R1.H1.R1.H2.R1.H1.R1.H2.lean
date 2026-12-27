import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28742 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102258474123275) (lf 90117) (lf 90117)) (node (lf 10773132750418740527108) (lf 15301640244) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15101141137) (lf 9150593979034708475980) (lf 15101141137) (lf 15101141137)) (node (lf 2105581) (lf 828739306377019400) (lf 2105581) (lf 2105581))) (node (node (lf 106507) (lf 123152416636939) (lf 106507) (lf 106507)) (node (lf 106114751766673) (lf 126459138850916) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101321377) (lf 1144037459111002208) (lf 15101321377) (lf 15101321377)) (node (lf 3391773) (lf 7231790286609372577804) (lf 3391773) (lf 3391773))) (node (node (lf 14161207443) (lf 112155823800344) (lf 14161207443) (lf 14161207443)) (node (lf 869298094524989600) (lf 1026926274868150324) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 136904835899593) (lf 1130494775867523092) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490133) (lf 972874286467776532) (lf 3490133) (lf 3490133))) (node (node (lf 6936696433977169445004) (lf 837755298369716252) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15638012103) (lf 1144016568389943354) (lf 15638012103) (lf 15638012103)) (node (lf 679987) (lf 137999849865254) (lf 679987) (lf 679987)) (node (lf 3539327) (lf 1071957877122252832) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1335431) (lf 864793387331960843) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 12885590080) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 47834326425623) (lf 123152416637012) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093884496544365527102) (lf 6493929528659879837704) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 918828891648401540) (lf 918820090991050776) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1387172460461703204) (lf 94565113954348) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15369789603) (lf 1130488177992351752) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 693631312589963276) (lf 3457325) (lf 3457325))) (node (node (lf 10470203524) (lf 136347495645208) (lf 10470203524) (lf 10470203524)) (node (lf 15235342531) (lf 5772050484) (lf 15235342531) (lf 15235342531)) (node (lf 7315742797) (lf 1130494776001740822) (lf 7315742797) (lf 7315742797)) (node (lf 3408225) (lf 999917874464931860) (lf 3408225) (lf 3408225))) (node (node (lf 6375858207) (lf 8412634117704157593628) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 105559156768832) (lf 1663051) (lf 1663051)) (node (lf 991349) (lf 999895882152001584) (lf 991349) (lf 991349)) (node (lf 9060401176) (lf 1044953871946678310) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 9463472261) (lf 112159246434380) (lf 9463472261) (lf 9463472261)) (node (lf 11068532859376786243596) (lf 139651399532616) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 104576584825607806998102042) (lf 1026943867054456918) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3252619) (lf 8560009900915381501960) (lf 3252619) (lf 3252619))) (node (node (lf 1695879) (lf 688152) (lf 1695879) (lf 1695879)) (node (lf 34638576115739) (lf 918828889097732140) (lf 34638576115739) (lf 34638576115739)) (node (lf 9003074085041038983332) (lf 999873891919446024) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522875) (lf 7453376395475658784780) (lf 3522875) (lf 3522875))) (node (node (lf 50031738724379) (lf 112160655638556) (lf 50031738724379) (lf 50031738724379)) (node (lf 918844288368394372) (lf 7114276916) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449927727) (lf 138001058578458) (lf 7449927727) (lf 7449927727)) (node (lf 3506539) (lf 828752501456273430) (lf 3506539) (lf 3506539))) (node (node (lf 87045020344130017658339344) (lf 1035913683048022044) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14832738507) (lf 9150503904843137646664) (lf 14832738507) (lf 14832738507)) (node (lf 2089207) (lf 138004682096702) (lf 2089207) (lf 2089207)) (node (lf 85767678558219) (lf 130856380727406) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 1122439) (lf 6040502283) (lf 1122439) (lf 1122439)) (node (lf 7449485359) (lf 15033172054) (lf 7449485359) (lf 7449485359)) (node (lf 123160269275294) (lf 1117018059967332442) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260687) (lf 972885280778911752) (lf 3260687) (lf 3260687))) (node (node (lf 10805715081) (lf 6040223768) (lf 10805715081) (lf 10805715081)) (node (lf 69823350956079) (lf 1116987273641672748) (lf 69823350956079) (lf 69823350956079)) (node (lf 135805726941351) (lf 137998105034764) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260743) (lf 828747003763834900) (lf 3260743) (lf 3260743))) (node (node (lf 15944730714125) (lf 9150359765465805717532) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486430125394151096454) (lf 900822186095870010) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 202317522370664) (lf 118757994176544) (lf 202317522370664) (lf 202317522370664)) (node (lf 3539321) (lf 8560172038198548529174) (lf 3539321) (lf 3539321))) (node (node (lf 1335331) (lf 11543429164) (lf 1335331) (lf 1335331)) (node (lf 1695947) (lf 112155958083660) (lf 1695947) (lf 1695947)) (node (lf 9187586568371679461560) (lf 1130525565817438282) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 15033491552)))) (node (node (node (node (lf 155659) (lf 112155286732811) (lf 155659) (lf 155659)) (node (lf 94569074278532) (lf 17046683700) (lf 94569074278532) (lf 94569074278532)) (node (lf 123159128408208) (lf 1035940071595622476) (lf 123159128408208) (lf 123159128408208)) (node (lf 2007261) (lf 5903624711100845686792) (lf 2007261) (lf 2007261))) (node (node (lf 80999653353768227677749252) (lf 125351439925259) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 864788446912544912) (lf 15435907174) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 17248821465) (lf 1144039658134257764) (lf 17248821465) (lf 17248821465)) (node (lf 3178785) (lf 8191020978444014092300) (lf 3178785) (lf 3178785))) (node (node (lf 1220629) (lf 125351037141016) (lf 1220629) (lf 1220629)) (node (lf 1153027619828400288) (lf 109956934729780) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 136355080093896) (lf 101165002874900) (lf 136355080093896) (lf 136355080093896)) (node (lf 3424599) (lf 909828289731313684) (lf 3424599) (lf 3424599))) (node (node (lf 8117414155484147122316) (lf 864776895999770652) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128106595147913) (lf 1144016568390074426) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007219) (lf 138003206160422) (lf 2007219) (lf 2007219)) (node (lf 85763786211339) (lf 972886381901168672) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 1597603) (lf 102261695397899) (lf 1597603) (lf 1597603)) (node (lf 102266259734690) (lf 125357211287616) (lf 102266259734690) (lf 102266259734690)) (node (lf 136904298930377) (lf 1117018059967332436) (lf 136904298930377) (lf 136904298930377)) (node (lf 1153061709118554334) (lf 7453160220494521352200) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 647185) (lf 1008892084880637976) (lf 647185) (lf 647185)) (node (lf 12416606375) (lf 837764095804915756) (lf 12416606375) (lf 12416606375)) (node (lf 1876069) (lf 1130494775062216712) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 8781343810401557757964) (lf 3244337) (lf 3244337))) (node (node (lf 84023517438318590189256710) (lf 1144037459110920216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 46734143692867) (lf 7114227764) (lf 46734143692867) (lf 46734143692867)) (node (lf 892973) (lf 137998776123414) (lf 892973) (lf 892973)) (node (lf 3539297) (lf 8781695095570539806740) (lf 3539297) (lf 3539297))) (node (node (lf 10671579287) (lf 85767679016988) (lf 10671579287) (lf 10671579287)) (node (lf 99739700883462732043010058) (lf 1116998268757950528) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040053) (lf 134703329247300) (lf 2040053) (lf 2040053)) (node (lf 136348502523928) (lf 972886382974910512) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 10000375941) (lf 1117004865827602439) (lf 10000375941) (lf 10000375941)) (node (lf 11611185293) (lf 13691076684) (lf 11611185293) (lf 11611185293)) (node (lf 1826911) (lf 1117018059967332438) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 828759097586614280) (lf 3383707) (lf 3383707))) (node (node (lf 927837191354318982) (lf 15301640216) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1414197357163462682) (lf 1026915279752036396) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 57731273252903) (lf 1130534357481406472) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375425) (lf 8781559983183671934988) (lf 3375425) (lf 3375425))) (node (node (lf 87421711769747) (lf 125354795368476) (lf 87421711769747) (lf 87421711769747)) (node (lf 1630279) (lf 1117015860944044084) (lf 1630279) (lf 1630279)) (node (lf 140203773452495) (lf 909811794976522266) (lf 140203773452495) (lf 140203773452495)) (node (lf 3408241) (lf 7231871356900223533078) (lf 3408241) (lf 3408241))) (node (node (lf 106113677910173) (lf 1008892085552283676) (lf 106113677910173) (lf 106113677910173)) (node (lf 14832738501) (lf 109957203279944) (lf 14832738501) (lf 14832738501)) (node (lf 1693419988264583272) (lf 1103509465208782916) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 1144000075715018763) (lf 999906875724562494) (lf 1144000075715018763) (lf 1144000075715018763)))) (node (node (node (lf 1122313) (lf 136348502523990) (lf 1122313) (lf 1122313)) (node (lf 1450159) (lf 16643981398) (lf 1450159) (lf 1450159)) (node (lf 139652943691934) (lf 1144040757645852762) (lf 139652943691934) (lf 139652943691934)) (node (lf 3211543) (lf 8560181037701221892104) (lf 3211543) (lf 3211543))) (node (node (lf 1319057) (lf 7113965592) (lf 1319057) (lf 1319057)) (node (lf 11732696719070832476190) (lf 1026915280154820652) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9076843046387410583718) (lf 999876090942701580) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457353) (lf 8781343814799604269076) (lf 3457353) (lf 3457353))) (node (node (lf 1279038238836817932) (lf 85767544537116) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1646665) (lf 918836585679126586) (lf 1646665) (lf 1646665)) (node (lf 974965) (lf 1103509462792863776) (lf 974965) (lf 974965)) (node (lf 3391869) (lf 8560289131788860375062) (lf 3391869) (lf 3391869))) (node (node (lf 11208532131) (lf 126455380754476) (lf 11208532131) (lf 11208532131)) (node (lf 13893198023) (lf 112157300260940) (lf 13893198023) (lf 13893198023)) (node (lf 1007723) (lf 134705074339934) (lf 1007723) (lf 1007723)) (lf 15435874315)))) (node (node (node (node (lf 548883) (lf 5771788299) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 12482986042) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839167571) (lf 125351037157460) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 7305577260705321746440) (lf 1810621) (lf 1810621))) (node (node (lf 95118293082253) (lf 1144050653250650119) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959857203) (lf 17046683754) (lf 3959857203) (lf 3959857203)) (node (lf 1859683) (lf 1144050653250650218) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 6124994649384040972300) (lf 3195173) (lf 3195173))) (node (node (lf 46732801155093) (lf 139646433132568) (lf 46732801155093) (lf 46732801155093)) (node (lf 5033746499) (lf 112155823800372) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176133265261609034) (lf 1130512368053829652) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3440987) (lf 891794094777942036) (lf 3440987) (lf 3440987))) (node (node (lf 2214846487) (lf 864776897476165660) (lf 2214846487) (lf 2214846487)) (node (lf 128107668906181) (lf 8412634137495366893632) (lf 128107668906181) (lf 128107668906181)) (node (lf 2023603) (lf 1130534359494672422) (lf 2023603) (lf 2023603)) (node (lf 9060122648) (lf 828759099465662500) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 1409359877) (lf 105559156588555) (lf 1409359877) (lf 1409359877)) (node (lf 12483674274) (lf 112163608428616) (lf 12483674274) (lf 12483674274)) (node (lf 136354476007624) (lf 136347495776340) (lf 136354476007624) (lf 136354476007624)) (node (lf 17249067201) (lf 828747002958528520) (lf 17249067201) (lf 17249067201))) (node (node (lf 647215) (lf 1116978477548142616) (lf 647215) (lf 647215)) (node (lf 101167016493206) (lf 900814489246040108) (lf 101167016493206) (lf 101167016493206)) (node (lf 107598678076773038304280612) (lf 137997836599304) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424565) (lf 7453223273088327909388) (lf 3424565) (lf 3424565))) (node (node (lf 86871553228934) (lf 126450951569432) (lf 86871553228934) (lf 86871553228934)) (node (lf 55531042086981) (lf 123151745466420) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676941) (lf 134704671146006) (lf 15906676941) (lf 15906676941)) (node (lf 3457381) (lf 6493974572352735019030) (lf 3457381) (lf 3457381))) (node (node (lf 53328528793629) (lf 85769021194268) (lf 53328528793629) (lf 53328528793629)) (node (lf 13826097355) (lf 8486529200181396406336) (lf 13826097355) (lf 13826097355)) (node (lf 8121147479) (lf 134705745166440) (lf 8121147479) (lf 8121147479)) (node (lf 774704900767711243) (lf 999906881764573252) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 13221666949) (lf 6040485899) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 737364) (lf 130304007577765) (lf 130304007577765)) (node (lf 69825498701903) (lf 139646433312854) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260681) (lf 891813890416492552) (lf 3260681) (lf 3260681))) (node (node (lf 3288473613) (lf 17046683672) (lf 3288473613) (lf 3288473613)) (node (lf 12953559227) (lf 94564040491052) (lf 12953559227) (lf 12953559227)) (node (lf 108203214782563847118798918) (lf 1130484879725854732) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506497) (lf 6124994653782087483412) (lf 3506497) (lf 3506497))) (node (node (lf 837756402579759250) (lf 774704901304713244) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 56630687899719) (lf 1117019159478976564) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407076245678) (lf 1130531060154433562) (lf 131407076245678) (lf 131407076245678)) (node (lf 3359091) (lf 972874286601994262) (lf 3359091) (lf 3359091))) (node (node (lf 123705863938193) (lf 1144000075715657756) (lf 123705863938193) (lf 123705863938193)) (node (lf 8707854107422429315212) (lf 1008916274136957000) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905775456473) (lf 138003206422598) (lf 136905775456473) (lf 136905775456473)) (node (lf 425995) (lf 999917877820375110) (lf 425995) (lf 425995)))) (node (node (node (lf 79791760533807327459983364) (lf 125351037190155) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1958063) (lf 15435874394) (lf 1958063) (lf 1958063)) (node (lf 193520556818464) (lf 8486529217773582450784) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326231) (lf 5534689831825006821388) (lf 3326231) (lf 3326231))) (node (node (lf 1812111379) (lf 102261695397912) (lf 1812111379) (lf 1812111379)) (node (lf 175926223028256) (lf 1144008871808679980) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121032807) (lf 1103464382010146836) (lf 8121032807) (lf 8121032807)) (node (lf 3342667) (lf 7305631310497920057364) (lf 3342667) (lf 3342667))) (node (node (lf 103914386186389) (lf 1026906483658752028) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259970569) (lf 102261695610938) (lf 57729259970569) (lf 57729259970569)) (node (lf 974947) (lf 137999715647524) (lf 974947) (lf 974947)) (node (lf 3506557) (lf 891813891624452122) (lf 3506557) (lf 3506557))) (node (node (lf 1368227) (lf 12482723892) (lf 1368227) (lf 1368227)) (node (lf 16040714439) (lf 112157300277324) (lf 16040714439) (lf 16040714439)) (node (lf 2056379) (lf 1130531064717836382) (lf 2056379) (lf 2056379)) (lf 16643981323)))) (node (node (node (node (lf 1204357) (lf 136348502523956) (lf 1204357) (lf 1204357)) (node (lf 1324114368157466630) (lf 136351925076026) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1531287650685304900) (lf 123151745499220) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 69826438225983) (lf 5682272789415183171592) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 112711552835717) (lf 85765396856856) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466531) (lf 94563637559340) (lf 1466531) (lf 1466531)) (node (lf 7181459523) (lf 1103463281693196296) (lf 7181459523) (lf 7181459523)) (node (lf 3260711) (lf 972859992279531532) (lf 3260711) (lf 3260711))) (node (node (lf 85771907383428) (lf 139646433148952) (lf 85771907383428) (lf 85771907383428)) (node (lf 14161584323) (lf 1035940071326974004) (lf 14161584323) (lf 14161584323)) (node (lf 13355992209000575549514) (lf 1130531059751780372) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3277151) (lf 7453376399873705295892) (lf 3277151) (lf 3277151))) (node (node (lf 4228112411) (lf 8412616103305648078876) (lf 4228112411) (lf 4228112411)) (node (lf 14564270217) (lf 105558888316992) (lf 14564270217) (lf 14564270217)) (node (lf 1859795) (lf 1130512369932877872) (lf 1859795) (lf 1859795)) (node (lf 109960223064088) (lf 972885282792177702) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 2483134469) (lf 109960223178824) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 123158724870216) (lf 59926403915789) (lf 59926403915789)) (node (lf 12765696389844703002698) (lf 125351037190230) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1157564758855778496) (lf 7231844327605877866504) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1433745) (lf 12482723864) (lf 1433745) (lf 1433745)) (node (lf 135251876954262) (lf 918828887621337132) (lf 135251876954262) (lf 135251876954262)) (node (lf 9003074085041039229124) (lf 1130512367248523272) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359035) (lf 882806691430170636) (lf 3359035) (lf 3359035))) (node (node (lf 18143619751945) (lf 10469408796) (lf 18143619751945) (lf 18143619751945)) (node (lf 125907840344261) (lf 136347495612468) (lf 125907840344261) (lf 125907840344261)) (node (lf 1957999) (lf 1130491477735243802) (lf 1957999) (lf 1957999)) (node (lf 3359083) (lf 7305631311597431685142) (lf 3359083) (lf 3359083))) (node (node (lf 53330676293661) (lf 1026906483659030556) (lf 53330676293661) (lf 53330676293661)) (node (lf 42336231399437) (lf 9372062987713613070400) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114800375) (lf 138002265882686) (lf 17114800375) (lf 17114800375)) (node (lf 864776894657298443) (lf 999907981276201030) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 73735) (lf 136347495596043) (lf 73735) (lf 73735)) (node (lf 8707709976289488437388) (lf 868436) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 105785658223678075989245982) (lf 123152416637018) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244301) (lf 1044936277747367944) (lf 3244301) (lf 3244301))) (node (node (lf 9731940489) (lf 94565113888792) (lf 9731940489) (lf 9731940489)) (node (lf 12953559197) (lf 1008900880974168108) (lf 12953559197) (lf 12953559197)) (node (lf 131407277777063) (lf 1130493675819008012) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195205) (lf 7305586274501646270484) (lf 3195205) (lf 3195205))) (node (node (lf 102265185853586) (lf 774704903586414620) (lf 102265185853586) (lf 102265185853586)) (node (lf 98531217821735768226848774) (lf 1144050653250650164) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449976937) (lf 1130500274231050272) (lf 7449976937) (lf 7449976937)) (node (lf 3424633) (lf 1044936278686892054) (lf 3424633) (lf 3424633))) (node (node (lf 1008894837821505680) (lf 105564659515436) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7449731147) (lf 8412724213885960978504) (lf 7449731147) (lf 7449731147)) (node (lf 136904835801273) (lf 1130534361642156102) (lf 136904835801273) (lf 136904835801273)) (node (lf 13690830859) (lf 1071978771601277022) (lf 13690830859) (lf 13690830859)))) (node (node (node (lf 900799099506311300) (lf 136347495645195) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362477613) (lf 125359358771296) (lf 4362477613) (lf 4362477613)) (node (lf 123710025212065) (lf 1035951066711900256) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277083) (lf 6124985642184786214924) (lf 3277083) (lf 3277083))) (node (node (lf 12013707411) (lf 1035933474257109016) (lf 12013707411) (lf 12013707411)) (node (lf 106115557105825) (lf 102260621656116) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121032777) (lf 720657312494387220) (lf 8121032777) (lf 8121032777)) (node (lf 3375445) (lf 7305658332095684329492) (lf 3375445) (lf 3375445))) (node (node (lf 103914654638229) (lf 1144000075715215388) (lf 103914654638229) (lf 103914654638229)) (node (lf 119310502125765) (lf 1026922976333479994) (lf 119310502125765) (lf 119310502125765)) (node (lf 1007699) (lf 1130525563267301412) (lf 1007699) (lf 1007699)) (node (lf 3408255) (lf 7231916398394055458848) (lf 3408255) (lf 3408255))) (node (node (lf 1859747) (lf 688180) (lf 1859747) (lf 1859747)) (node (lf 15101190345) (lf 1026932871938129996) (lf 15101190345) (lf 15101190345)) (node (lf 2056429) (lf 1130534363923857512) (lf 2056429) (lf 2056429)) (lf 864785690750451723))))) (node (node (node (node (node (lf 155653) (lf 105557411659787) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 15435874356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 123159128408264) (lf 9371954907919625748556) (lf 123159128408264) (lf 123159128408264)) (node (lf 2105565) (lf 7453115184498247565320) (lf 2105565) (lf 2105565))) (node (node (lf 221195) (lf 1117015860944044043) (lf 221195) (lf 221195)) (node (lf 864788446912544912) (lf 15301689444) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101305049) (lf 9372063005305799114848) (lf 15101305049) (lf 15101305049)) (node (lf 3440925) (lf 7305577262904345001996) (lf 3440925) (lf 3440925))) (node (node (lf 12013756563) (lf 112156226453528) (lf 12013756563) (lf 12013756563)) (node (lf 1153027620096901296) (lf 1116998268757737524) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1117020816129425608) (lf 1103478675661520916) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539285) (lf 101165002375188) (lf 3539285) (lf 3539285))) (node (node (lf 8117288054694580748428) (lf 837755298638151708) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13490512009) (lf 1026922976736215098) (lf 13490512009) (lf 13490512009)) (node (lf 111830139851395718072385586) (lf 1130512369261789222) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 9059893259) (lf 1044923081460006944) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1597575) (lf 102260219002891) (lf 1597575) (lf 1597575)) (node (lf 12550791341) (lf 12885606464) (lf 12550791341) (lf 12550791341)) (node (lf 52232641372183) (lf 1117015860944044116) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445881521099734106334) (lf 828744803935240200) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 918828892453732493) (lf 85767544340504) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1387172460461703188) (lf 1116987273641361452) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15504007363) (lf 1103469878763061256) (lf 15504007363) (lf 15504007363)) (node (lf 3522861) (lf 7453178237092054122508) (lf 3522861) (lf 3522861))) (node (node (lf 1237015) (lf 139646433181720) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 6040485940) (lf 14161633475) (lf 14161633475)) (node (lf 7315742765) (lf 1130500273559961622) (lf 7315742765) (lf 7315742765)) (node (lf 3440993) (lf 1044953870738718740) (lf 3440993) (lf 3440993))) (node (node (lf 10805829787) (lf 8486421093999130017820) (lf 10805829787) (lf 10805829787)) (node (lf 50032947060803) (lf 1008911876090445888) (lf 50032947060803) (lf 50032947060803)) (node (lf 958565) (lf 1130525564072607792) (lf 958565) (lf 958565)) (node (lf 6039994379) (lf 118759605272624) (lf 6039994379) (lf 6039994379)))) (node (node (node (lf 10000343173) (lf 112155958018059) (lf 10000343173) (lf 10000343173)) (node (lf 11879686309) (lf 13690896460) (lf 11879686309) (lf 11879686309)) (node (lf 15101305037) (lf 123152416637014) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 828752500516749320) (lf 3318163) (lf 3318163))) (node (node (lf 1433759) (lf 704536) (lf 1433759) (lf 1433759)) (node (lf 1414197357364863026) (lf 9150503889449974857772) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 1892455) (lf 1130525561388253192) (lf 1892455) (lf 1892455)) (node (lf 3277119) (lf 972888579582279692) (lf 3277119) (lf 3277119))) (node (node (lf 85231410240267290920763402) (lf 10469670940) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026930679425286276) (lf 136347495645236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8523735119) (lf 137999044558874) (lf 8523735119) (lf 8523735119)) (node (lf 3539307) (lf 7231862349700968775702) (lf 3539307) (lf 3539307))) (node (node (lf 87046200935750735069642768) (lf 85769021243420) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15906480331) (lf 109957203263560) (lf 15906480331) (lf 15906480331)) (node (lf 2023655) (lf 1103490773510832196) (lf 2023655) (lf 2023655)) (node (lf 85767946993675) (lf 1044957171689521246) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 1237127) (lf 123151745466379) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 15301640278) (lf 4228243495) (lf 4228243495)) (node (lf 139653010940062) (lf 1144039658134208602) (lf 139653010940062) (lf 139653010940062)) (node (lf 3293455) (lf 8191237149027105013768) (lf 3293455) (lf 3293455))) (node (node (lf 11879456905) (lf 123151745187864) (lf 11879456905) (lf 11879456905)) (node (lf 69823350956063) (lf 8412724198492798189612) (lf 69823350956063) (lf 69823350956063)) (node (lf 131407143297191) (lf 1130512367516958732) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 7305604288900155785236) (lf 3293511) (lf 3293511))) (node (node (lf 18143888187405) (lf 837755296490618908) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035937878814244998) (lf 918836584202731578) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1657385143260479536) (lf 134704671227936) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3187075) (lf 972886381230080022) (lf 3187075) (lf 3187075))) (node (node (lf 2617548835) (lf 11543461932) (lf 2617548835) (lf 2617548835)) (node (lf 1695943) (lf 1008918473160163404) (lf 1695943) (lf 1695943)) (node (lf 9445854496202495295672) (lf 1103509465611436106) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 15033171979)))) (node (node (node (node (lf 286731) (lf 9060384820) (lf 286731) (lf 286731)) (node (lf 125355869642914) (lf 109963645616186) (lf 125355869642914) (lf 125355869642914)) (node (lf 123159128375440) (lf 1117004865827848268) (lf 123159128375440) (lf 123159128375440)) (node (lf 2007229) (lf 6124985639985762959368) (lf 2007229) (lf 2007229))) (node (node (lf 81000833945388945089052676) (lf 1144039658134208523) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105564995960976) (lf 136354877866086) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101272225) (lf 9372063007504822370404) (lf 15101272225) (lf 15101272225)) (node (lf 3211553) (lf 8559955859918876213260) (lf 3211553) (lf 3211553))) (node (node (lf 29139004465171) (lf 126450682986520) (lf 29139004465171) (lf 29139004465171)) (node (lf 9445602263833815416992) (lf 109957203165236) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136355080077512) (lf 138001058529300) (lf 136355080077512) (lf 136355080077512)) (node (lf 3490135) (lf 118759605043220) (lf 3490135) (lf 3490135))) (node (node (lf 8117414157133615890572) (lf 864776896133988380) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14564270277) (lf 9372062984415078187066) (lf 14564270277) (lf 14564270277)) (node (lf 2056439) (lf 1130525563401519142) (lf 2056439) (lf 2056439)) (node (lf 1105944) (lf 999917875270238240) (lf 1105944) (lf 1105944)))) (node (node (node (lf 873787397950718084) (lf 105558753935371) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11678351522) (lf 126456722931776) (lf 11678351522) (lf 11678351522)) (node (lf 15034163400) (lf 126450951569492) (lf 15034163400) (lf 15034163400)) (node (lf 1148555360443678942) (lf 972859992011096072) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 385035) (lf 1026906483658555416) (lf 385035) (lf 385035)) (node (lf 12416606359) (lf 7527136367765052981292) (lf 12416606359) (lf 12416606359)) (node (lf 57731139018789) (lf 1130500272620437512) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 828750301761896460) (lf 3309873) (lf 3309873))) (node (node (lf 10256777031044749778950) (lf 1035953265466703896) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 46734412161093) (lf 136347495596084) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693645) (lf 1103489670912180246) (lf 7315693645) (lf 7315693645)) (node (lf 3375461) (lf 7231817313704694988822) (lf 3375461) (lf 3375461))) (node (node (lf 14966579355) (lf 85767947452444) (lf 14966579355) (lf 14966579355)) (node (lf 99740291179273090748661770) (lf 1144019866924826688) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007269) (lf 16443441336) (lf 2007269) (lf 2007269)) (node (lf 136347495104523) (lf 1044953872617766960) (lf 136347495104523) (lf 136347495104523)))) (node (node (node (lf 11074117765) (lf 1144026463994478603) (lf 11074117765) (lf 11074117765)) (node (lf 15906218149) (lf 136353133035596) (lf 15906218149) (lf 15906218149)) (node (lf 53332690034775) (lf 1144039658134208598) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 972874285662470152) (lf 3178761) (lf 3178761))) (node (node (lf 1187857) (lf 15435874328) (lf 1187857) (lf 1187857)) (node (lf 12685107355) (lf 94565114216492) (lf 12685107355) (lf 12685107355)) (node (lf 61029808365607) (lf 666609718516678668) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408193) (lf 1044953870201847820) (lf 3408193) (lf 3408193))) (node (node (lf 102815008792731) (lf 10469851164) (lf 102815008792731) (lf 102815008792731)) (node (lf 47833655337027) (lf 1035953265466703924) (lf 47833655337027) (lf 47833655337027)) (node (lf 140203773452463) (lf 909811795379175450) (lf 140203773452463) (lf 140203773452463)) (node (lf 3441009) (lf 972868789043773462) (lf 3441009) (lf 3441009))) (node (node (lf 123705863954589) (lf 8486529180390187106332) (lf 123705863954589) (lf 123705863954589)) (node (lf 15906480325) (lf 1026930672914841672) (lf 15906480325) (lf 15906480325)) (node (lf 206716307161204) (lf 1130534361507938372) (lf 206716307161204) (lf 206716307161204)) (node (lf 11543830572) (lf 118760543928382) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 40133852209157) (lf 139647037456470) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879702695) (lf 17046683734) (lf 11879702695) (lf 11879702695)) (node (lf 1843297) (lf 136347495776346) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 999917873659625480) (lf 3227927) (lf 3227927))) (node (node (lf 1450129) (lf 136347495333912) (lf 1450129) (lf 1450129)) (node (lf 1581121) (lf 9150611975841031946284) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 1130525561656688652) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162443) (lf 6493974571253223391252) (lf 3162443) (lf 3162443))) (node (node (lf 1279039888305586188) (lf 85767678754844) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 57729259987013) (lf 9150503897146556252218) (lf 57729259987013) (lf 57729259987013)) (node (lf 958563) (lf 1130534359092019232) (lf 958563) (lf 958563)) (node (lf 3416479) (lf 828750302701420570) (lf 3416479) (lf 3416479))) (node (node (lf 1351843) (lf 11543593004) (lf 1351843) (lf 1351843)) (node (lf 14966972619) (lf 1117004865827668044) (lf 14966972619) (lf 14966972619)) (node (lf 1007707) (lf 134705745428584) (lf 1007707) (lf 1007707)) (lf 1106026)))) (node (node (node (node (lf 548899) (lf 6040223755) (lf 548899) (lf 548899)) (node (lf 125355869642884) (lf 123157785346106) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107603027) (lf 126450683002964) (lf 6107603027) (lf 6107603027)) (node (lf 9445858999802391134396) (lf 972858892499451912) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 112710479126669) (lf 1144050653854679160) (lf 112710479126669) (lf 112710479126669)) (node (lf 3557187619) (lf 139654620758136) (lf 3557187619) (lf 3557187619)) (node (lf 6913040483) (lf 16443179131) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 6493929530858903093260) (lf 3162407) (lf 3162407))) (node (node (lf 29139004465157) (lf 6040502296) (lf 29139004465157) (lf 29139004465157)) (node (lf 97322144410151951708749891) (lf 112155958018100) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13355992209000642732130) (lf 134704671129620) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3473755) (lf 1044916484390240276) (lf 3473755) (lf 3473755))) (node (node (lf 4228128799) (lf 9371810766343270563868) (lf 4228128799) (lf 4228128799)) (node (lf 119310502109321) (lf 8486421113790339317824) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056419) (lf 134702523875376) (lf 2056419) (lf 2056419)) (node (lf 102263641554968) (lf 7231916400593078714404) (lf 102263641554968) (lf 102263641554968)))) (node (node (node (lf 2483101701) (lf 105560230330379) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 13422461000) (lf 1417261) (lf 1417261)) (node (lf 136354476007624) (lf 139646433312852) (lf 136354476007624) (lf 136354476007624)) (node (lf 17249018081) (lf 7453178234893030866952) (lf 17249018081) (lf 17249018081))) (node (node (lf 81605370723245044590002182) (lf 1144000075715018776) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135252279705766) (lf 900814489514475564) (lf 135252279705766) (lf 135252279705766)) (node (lf 107598678076773038304034852) (lf 1103489669972656136) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473717) (lf 7453232280287582666764) (lf 3473717) (lf 3473717))) (node (node (lf 18143619768341) (lf 139646433312792) (lf 18143619768341) (lf 18143619768341)) (node (lf 97926681079912863791333380) (lf 125351037157428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676909) (lf 1130525562327777302) (lf 15906676909) (lf 15906676909)) (node (lf 3506533) (lf 828750302432985110) (lf 3506533) (lf 3506533))) (node (node (lf 35736342732825) (lf 1116978477548601372) (lf 35736342732825) (lf 35736342732825)) (node (lf 13691871426) (lf 9371972915721065496640) (lf 13691871426) (lf 13691871426)) (node (lf 8523800679) (lf 130854232694894) (lf 8523800679) (lf 8523800679)) (node (lf 85770967089180) (lf 1071964475802632260) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 13221798021) (lf 126452897726548) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 15033172052) (lf 130304007577741) (lf 130304007577741)) (node (lf 69825364451415) (lf 1144050653250650198) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293449) (lf 909828288926007304) (lf 3293449) (lf 3293449))) (node (node (lf 2214731785) (lf 94561490010136) (lf 2214731785) (lf 2214731785)) (node (lf 12685107373) (lf 1026915279752052780) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798886) (lf 1130485979237498892) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 6493929535256949604372) (lf 3522881) (lf 3522881))) (node (node (lf 86871888846994) (lf 6862963500321660567580) (lf 86871888846994) (lf 86871888846994)) (node (lf 56630687883331) (lf 1144040757645852724) (lf 56630687883331) (lf 56630687883331)) (node (lf 139654017433774) (lf 1130534358689366042) (lf 139654017433774) (lf 139654017433774)) (node (lf 3252619) (lf 882806692101259286) (lf 3252619) (lf 3252619))) (node (node (lf 123708011454621) (lf 9372062967922403770396) (lf 123708011454621) (lf 123708011454621)) (node (lf 1695823) (lf 109958277054536) (lf 1695823) (lf 1695823)) (node (lf 136905775456441) (lf 999907976779907142) (lf 136905775456441) (lf 136905775456441)) (node (lf 12482723851) (lf 1044953874094161990) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 9740205138888510980100) (lf 126452897726554) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 868442) (lf 16040452263) (lf 16040452263)) (node (lf 193520556818464) (lf 1026943867457142880) (lf 193520556818464) (lf 193520556818464)) (node (lf 3408153) (lf 5682263784414951669772) (lf 3408153) (lf 3408153))) (node (node (lf 1812127763) (lf 105558753935384) (lf 1812127763) (lf 1812127763)) (node (lf 175926222913568) (lf 9372062976718496792620) (lf 175926222913568) (lf 175926222913568)) (node (lf 7047274569) (lf 1103466581033435156) (lf 7047274569) (lf 7047274569)) (node (lf 3375437) (lf 972865490374623252) (lf 3375437) (lf 3375437))) (node (node (lf 103914386186381) (lf 1035913683047710748) (lf 103914386186381) (lf 103914386186381)) (node (lf 1477237857281687620) (lf 1116994970223018042) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 974931) (lf 1103489671851704356) (lf 974931) (lf 974931)) (node (lf 3539325) (lf 1044953871141371930) (lf 3539325) (lf 3539325))) (node (node (lf 12013854883) (lf 12885426228) (lf 12013854883) (lf 12013854883)) (node (lf 16040845519) (lf 1117004865827684428) (lf 16040845519) (lf 16040845519)) (node (lf 1007725) (lf 1071978764957499486) (lf 1007725) (lf 1007725)) (lf 17046757502)))) (node (node (node (node (lf 1335429) (lf 136347495333899) (lf 1335429) (lf 1335429)) (node (lf 1324114368627269638) (lf 139650460008506) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1531287650685304852) (lf 125351037190228) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 14093884496544902529118) (lf 5903633718300100444168) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 112711552966797) (lf 837755296490422296) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466515) (lf 94563771777068) (lf 1466515) (lf 1466515)) (node (lf 7181459491) (lf 1130484879457419272) (lf 7181459491) (lf 7181459491)) (node (lf 3309863) (lf 8191029985643268849676) (lf 3309863) (lf 3309863))) (node (node (lf 10470203538) (lf 123151745499160) (lf 10470203538) (lf 10470203538)) (node (lf 15235326147) (lf 112157300195380) (lf 15235326147) (lf 15235326147)) (node (lf 1941613) (lf 1130488178931875862) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 972886381095862292) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 9150485866255372320796) (lf 6375596059) (lf 6375596059)) (node (lf 15638012041) (lf 105559156752448) (lf 15638012041) (lf 15638012041)) (node (lf 1859763) (lf 1130514568956166192) (lf 1859763) (lf 1859763)) (node (lf 112155286503435) (lf 8191237165519779430438) (lf 112155286503435) (lf 112155286503435)))) (node (node (node (lf 4630618117) (lf 109960223342664) (lf 4630618117) (lf 4630618117)) (node (lf 1351139265060642852) (lf 125357748158536) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 12765696389844703002650) (lf 126450683035734) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3187075) (lf 7305631303900850290696) (lf 3187075) (lf 3187075))) (node (node (lf 1695889) (lf 12885426200) (lf 1695889) (lf 1695889)) (node (lf 16711688377) (lf 918828888023990316) (lf 16711688377) (lf 16711688377)) (node (lf 9003074085041039229092) (lf 1130514566271811592) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391803) (lf 891813890684928012) (lf 3391803) (lf 3391803))) (node (node (lf 1261025489527685140) (lf 102265050841116) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 125907571875973) (lf 139646433148980) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960551) (lf 1130493676758532122) (lf 7449960551) (lf 7449960551)) (node (lf 3391851) (lf 972865490508840982) (lf 3391851) (lf 3391851))) (node (node (lf 35736342700049) (lf 1035913683047989276) (lf 35736342700049) (lf 35736342700049)) (node (lf 1495254455082893380) (lf 918844280918343752) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16712130791) (lf 138003608223806) (lf 16712130791) (lf 16712130791)) (node (lf 918820090991050763) (lf 1071965575314260038) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 188423) (lf 139647037456468) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 16643981396) (lf 1433647) (lf 1433647)) (node (lf 140202833862863) (lf 1117015860944044122) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162383) (lf 1071957875511640072) (lf 3162383) (lf 3162383))) (node (node (lf 10805715085) (lf 1116987273641295896) (lf 10805715085) (lf 10805715085)) (node (lf 12684992669) (lf 1026915279752085548) (lf 12684992669) (lf 12684992669)) (node (lf 128108608413863) (lf 1130494775330652172) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162439) (lf 972859992816402452) (lf 3162439) (lf 3162439))) (node (node (lf 1286173) (lf 774704903854850076) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 864793389076840506) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976881) (lf 134702523744288) (lf 7449976881) (lf 7449976881)) (node (lf 3449251) (lf 891795194289569814) (lf 3449251) (lf 3449251))) (node (node (lf 1008911880453079196) (lf 109962706092076) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 6375989319) (lf 1026930673317609544) (lf 6375989319) (lf 6375989319)) (node (lf 9445854497302812360920) (lf 134704671572042) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1106004))) (node (node (node (lf 900799099506311300) (lf 139646433181703) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362477585) (lf 126458870415456) (lf 4362477585) (lf 4362477585)) (node (lf 15101321433) (lf 9150621011627589025888) (lf 15101321433) (lf 15101321433)) (node (lf 3293467) (lf 6493920523659648335884) (lf 3293467) (lf 3293467))) (node (node (lf 14161191059) (lf 918844280247222296) (lf 14161191059) (lf 14161191059)) (node (lf 106115288670369) (lf 102261695397940) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835916005) (lf 1130491477332590612) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391829) (lf 972868788909555732) (lf 3391829) (lf 3391829))) (node (node (lf 103914654638221) (lf 7084387479601361141788) (lf 103914654638221) (lf 103914654638221)) (node (lf 128106595147973) (lf 1035930175722438714) (lf 128106595147973) (lf 128106595147973)) (node (lf 1007667) (lf 1103509463061299236) (lf 1007667) (lf 1007667)) (node (lf 3441023) (lf 882806692772347936) (lf 3441023) (lf 3441023))) (node (node (lf 1351717) (lf 704564) (lf 1351717) (lf 1351717)) (node (lf 15101173961) (lf 112157300310092) (lf 15101173961) (lf 15101173961)) (node (lf 2056413) (lf 5460866824533992112136) (lf 2056413) (lf 2056413)) (lf 900814492534374444))))) (node (node (node (node (node (lf 286725) (lf 109960223064116) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 868404) (lf 125905692565667) (lf 125905692565667)) (node (lf 1008919579920498832) (lf 1026932872340865100) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2105533) (lf 972854494452875272) (lf 2105533) (lf 2105533))) (node (node (lf 614411) (lf 1144037459715145824) (lf 614411) (lf 614411)) (node (lf 105564995961004) (lf 136354743648356) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709890961569) (lf 9371981942711529554020) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490077) (lf 7453151215494289850380) (lf 3490077) (lf 3490077))) (node (node (lf 14161240211) (lf 6040485912) (lf 14161240211) (lf 14161240211)) (node (lf 1153027620096901280) (lf 1144019866924613684) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 136355080093924) (lf 792714906532446228) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359063) (lf 882806691967041556) (lf 3359063) (lf 3359063))) (node (node (lf 8117414157133615939732) (lf 837755299711893532) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 128107668906183) (lf 9150611983537613340730) (lf 128107668906183) (lf 128107668906183)) (node (lf 2023669) (lf 1130514568285077542) (lf 2023669) (lf 2023669)) (node (lf 85763786211335) (lf 8191237162221244547104) (lf 85763786211335) (lf 85763786211335)))) (node (node (node (lf 1335443) (lf 102260353220619) (lf 1335443) (lf 1335443)) (node (lf 12550774947) (lf 12885639232) (lf 12550774947) (lf 12550774947)) (node (lf 12618104422856248672326) (lf 1035953265466703956) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153061709118619886) (lf 7231799291609604079624) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 918828892453707908) (lf 85767678558232) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11363716796102272647188) (lf 837764094328520748) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15504007331) (lf 1130491476527284232) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 972862191302819852) (lf 3178801) (lf 3178801))) (node (node (lf 47830836387863) (lf 1026943867054456856) (lf 47830836387863) (lf 47830836387863)) (node (lf 15235375299) (lf 125351037141044) (lf 15235375299) (lf 15235375299)) (node (lf 893029) (lf 134702523662358) (lf 893029) (lf 893029)) (node (lf 3490145) (lf 1071975468502990868) (lf 3490145) (lf 3490145))) (node (node (lf 10805829783) (lf 918820093004709916) (lf 10805829783) (lf 10805829783)) (node (lf 58829979623499) (lf 1026926274868363328) (lf 58829979623499) (lf 58829979623499)) (node (lf 958549) (lf 1103509463866605616) (lf 958549) (lf 958549)) (node (lf 125353386082328) (lf 1044936280431722544) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 11074084997) (lf 112156226453515) (lf 11074084997) (lf 11074084997)) (node (lf 11879686285) (lf 13690945612) (lf 11879686285) (lf 11879686285)) (node (lf 15101304989) (lf 1117015860944044118) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 8560027915313891016712) (lf 3482023) (lf 3482023))) (node (node (lf 1695903) (lf 737304) (lf 1695903) (lf 1695903)) (node (lf 11585104751532957909018) (lf 94563772039212) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 61029942616135) (lf 1103509461182251016) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309887) (lf 8191264172823892541452) (lf 3309887) (lf 3309887))) (node (node (lf 85232590831888008332066826) (lf 10469720092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026932878448541828) (lf 139646433181748) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8523735087) (lf 1130511268944838682) (lf 8523735087) (lf 8523735087)) (node (lf 3285391) (lf 972867689532129302) (lf 3285391) (lf 3285391))) (node (node (lf 87046201075363972919820304) (lf 1144000075715526684) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13758980237) (lf 1026930672914825288) (lf 13758980237) (lf 13758980237)) (node (lf 2039929) (lf 134704671522884) (lf 2039929) (lf 2039929)) (node (lf 85769020735499) (lf 1071978769453793374) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 1368199) (lf 125353386082390) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 15435874390) (lf 7449468967) (lf 7449468967)) (node (lf 1144037465621381278) (lf 126450951569498) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326223) (lf 8560172030501967134728) (lf 3326223) (lf 3326223))) (node (node (lf 1187977) (lf 125351036878872) (lf 1187977) (lf 1187977)) (node (lf 11732417495893935505438) (lf 1008900881645305900) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9076870068535266394310) (lf 1130514566540247052) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342663) (lf 972862191839690772) (lf 3342663) (lf 3342663))) (node (node (lf 1279039888305635348) (lf 864776894657495068) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1035941177416278150) (lf 918836584336949306) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 202317522370608) (lf 999887086058979360) (lf 202317522370608) (lf 202317522370608)) (node (lf 3219847) (lf 999917874599149590) (lf 3219847) (lf 3219847))) (node (node (lf 3422871587) (lf 123156845821996) (lf 3422871587) (lf 3422871587)) (node (lf 1827023) (lf 1026932871938080844) (lf 1827023) (lf 1827023)) (node (lf 2056315) (lf 1130531063375659082) (lf 2056315) (lf 2056315)) (lf 15301927012)))) (node (node (node (node (lf 548875) (lf 5637570571) (lf 548875) (lf 548875)) (node (lf 1026915284114751620) (lf 112162668904506) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123158994157712) (lf 1144026463994724428) (lf 123158994157712) (lf 123158994157712)) (node (lf 1941725) (lf 828743704423596040) (lf 1941725) (lf 1941725))) (node (node (lf 81000834017446539126980612) (lf 1144040758250029158) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564995944592) (lf 139653412798566) (lf 105564995944592) (lf 105564995944592)) (node (lf 17248821409) (lf 1117019159479009382) (lf 17248821409) (lf 17248821409)) (node (lf 3244321) (lf 8781316788803793485836) (lf 3244321) (lf 3244321))) (node (node (lf 29139004497941) (lf 7114227736) (lf 29139004497941) (lf 29139004497941)) (node (lf 4765294659) (lf 1026930672914726964) (lf 4765294659) (lf 4765294659)) (node (lf 61030211084363) (lf 137998641905684) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359067) (lf 999900282278887444) (lf 3359067) (lf 3359067))) (node (node (lf 1302559) (lf 864776896402423836) (lf 1302559) (lf 1302559)) (node (lf 15638012101) (lf 900825484630753344) (lf 15638012101) (lf 15638012101)) (node (lf 2023651) (lf 1103509463195516966) (lf 2023651) (lf 2023651)) (node (lf 196619) (lf 1044953871544025120) (lf 196619) (lf 196619)))) (node (node (node (lf 1089541) (lf 105562176667712) (lf 1089541) (lf 1089541)) (node (lf 12483674284) (lf 12885770304) (lf 12483674284) (lf 12483674284)) (node (lf 16644833497) (lf 1117019159478976596) (lf 16644833497) (lf 16644833497)) (node (lf 17249067257) (lf 8191029983444245594120) (lf 17249067257) (lf 17249067257))) (node (node (lf 385055) (lf 1035913683047514136) (lf 385055) (lf 385055)) (node (lf 12416508055) (lf 864785692495446060) (lf 12416508055) (lf 12416508055)) (node (lf 59930162274341) (lf 134702523547656) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375413) (lf 7453205258689818394636) (lf 3375413) (lf 3375413))) (node (node (lf 10256777031044682629126) (lf 125351439925272) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55530505183301) (lf 139646433132596) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693613) (lf 1130512368188047382) (lf 7315693613) (lf 7315693613)) (node (lf 3391845) (lf 6051252714582900473878) (lf 3391845) (lf 3391845))) (node (node (lf 14966579351) (lf 1026906483659014172) (lf 14966579351) (lf 14966579351)) (node (lf 99740291233317385788735498) (lf 8486511185782886891584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523817079) (lf 14497022075) (lf 8523817079) (lf 8523817079)) (node (lf 139647037456408) (lf 909834889216999492) (lf 139647037456408) (lf 139647037456408)))) (node (node (node (lf 13221601413) (lf 9060401236) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 139651667968076) (lf 103915728511141) (lf 103915728511141)) (node (lf 69825498701915) (lf 1144040757645852758) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 101164197068808) (lf 3211529) (lf 3211529))) (node (node (lf 1140957193) (lf 868376) (lf 1140957193) (lf 1140957193)) (node (lf 12550824091) (lf 1116987273641623596) (lf 12550824091) (lf 12550824091)) (node (lf 65428391780391) (lf 1103463281961631756) (lf 65428391780391) (lf 65428391780391)) (node (lf 3440961) (lf 5903633724897170210836) (lf 3440961) (lf 3440961))) (node (node (lf 102814874558611) (lf 136349911810076) (lf 102814874558611) (lf 102814874558611)) (node (lf 47834058006599) (lf 1117018059967332404) (lf 47834058006599) (lf 47834058006599)) (node (lf 139654017630414) (lf 1130514567479771162) (lf 139654017630414) (lf 139654017630414)) (node (lf 3457393) (lf 8191102048734865047574) (lf 3457393) (lf 3457393))) (node (node (lf 123708011454623) (lf 1026906484061798428) (lf 123708011454623) (lf 123708011454623)) (node (lf 13758931085) (lf 109958277021768) (lf 13758931085) (lf 13758931085)) (node (lf 206716307144808) (lf 1130514570432561222) (lf 206716307144808) (lf 206716307144808)) (node (lf 11543085067) (lf 972886384317087812) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 40133852274697) (lf 139646433148939) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040468655) (lf 15033172058) (lf 16040468655) (lf 16040468655)) (node (lf 23623114846) (lf 139646433312858) (lf 23623114846) (lf 23623114846)) (node (lf 3277079) (lf 1044953869933412360) (lf 3277079) (lf 3277079))) (node (node (lf 1204243) (lf 139646432870424) (lf 1204243) (lf 1204243)) (node (lf 35738356162593) (lf 9371972904725949218860) (lf 35738356162593) (lf 35738356162593)) (node (lf 1908841) (lf 1103509461450686476) (lf 1908841) (lf 1908841)) (node (lf 3195211) (lf 828750302298767380) (lf 3195211) (lf 3195211))) (node (node (lf 88521223397517) (lf 85767947190300) (lf 88521223397517) (lf 88521223397517)) (node (lf 40136939708425) (lf 102260353433658) (lf 40136939708425) (lf 40136939708425)) (node (lf 958547) (lf 1130494776941264932) (lf 958547) (lf 958547)) (node (lf 3441021) (lf 972865490777276442) (lf 3441021) (lf 3441021))) (node (node (lf 12013838499) (lf 136350985551916) (lf 12013838499) (lf 12013838499)) (node (lf 16040714443) (lf 1144026463994544204) (lf 16040714443) (lf 16040714443)) (node (lf 1007675) (lf 134706148081774) (lf 1007675) (lf 1007675)) (lf 868363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351036878859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1324083581831888902) (lf 125356808634426) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 6107619411) (lf 7114244180) (lf 6107619411) (lf 6107619411)) (node (lf 2089087) (lf 8191020976244990836744) (lf 2089087) (lf 2089087))) (node (node (lf 95118293049477) (lf 10469212184) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557187603) (lf 900814488306352172) (lf 3557187603) (lf 3557187603)) (node (lf 7181475939) (lf 138003608412254) (lf 7181475939) (lf 7181475939)) (node (lf 3211559) (lf 7231799293808627335180) (lf 3211559) (lf 3211559))) (node (node (lf 46732801187861) (lf 123151745466392) (lf 46732801187861) (lf 46732801187861)) (node (lf 13356277955) (lf 112156226453556) (lf 13356277955) (lf 13356277955)) (node (lf 13355992209000642732106) (lf 118757188919316) (lf 13355992209000642732106) (lf 13355992209000642732106)) (node (lf 3490139) (lf 972885281584218132) (lf 3490139) (lf 3490139))) (node (node (lf 6375612447) (lf 900805693153017884) (lf 6375612447) (lf 6375612447)) (node (lf 128106595131529) (lf 918839884214009920) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056403) (lf 138000520953904) (lf 2056403) (lf 2056403)) (node (lf 102258473893899) (lf 8560081973902582349860) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 4630585349) (lf 1144019866924613639) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 13422477384) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232909840411) (lf 1144050653250650196) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018049) (lf 6125039683181291503624) (lf 17249018049) (lf 17249018049))) (node (node (lf 1187975) (lf 11543085080) (lf 1187975) (lf 1187975)) (node (lf 135252279705750) (lf 8412616112101741101100) (lf 135252279705750) (lf 135252279705750)) (node (lf 128108474425541) (lf 1130511267736879112) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506485) (lf 7231916387398939181068) (lf 3506485) (lf 3506485))) (node (node (lf 13745439023113) (lf 1144050653250650136) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907571876035) (lf 126450683002932) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906480301) (lf 1103509462121775126) (lf 15906480301) (lf 15906480301)) (node (lf 3359079) (lf 720658407912374294) (lf 3359079) (lf 3359079))) (node (node (lf 53328528777241) (lf 1144000075715477532) (lf 53328528777241) (lf 53328528777241)) (node (lf 13826089154) (lf 1035933474525855808) (lf 13826089154) (lf 13826089154)) (node (lf 8523800663) (lf 138001863180350) (lf 8523800663) (lf 8523800663)) (node (lf 85765396856843) (lf 909835988728627270) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 7231862348606289805445) (lf 7114227723) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460010125) (lf 15301640276) (lf 103915460010125) (lf 103915460010125)) (node (lf 105785658228184424664121374) (lf 1026943867054456922) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178765) (lf 118759604944904) (lf 3178765) (lf 3178765))) (node (node (lf 3288473609) (lf 94563637493784) (lf 3288473609) (lf 3288473609)) (node (lf 12685107357) (lf 94565114232876) (lf 12685107357) (lf 12685107357)) (node (lf 131407277777123) (lf 1130488178260787212) (lf 131407277777123) (lf 131407277777123)) (node (lf 3547567) (lf 828744804740546580) (lf 3547567) (lf 3547567))) (node (node (lf 102265185861787) (lf 7379472334386467536924) (lf 102265185861787) (lf 102265185861787)) (node (lf 98530627489893313900199942) (lf 136347495776308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144045712428351662) (lf 1103472079396962336) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3375481) (lf 891813891356016662) (lf 3375481) (lf 3375481))) (node (node (lf 123708011454609) (lf 11543150636) (lf 123708011454609) (lf 123708011454609)) (node (lf 5302214727) (lf 1117002666804461640) (lf 5302214727) (lf 5302214727)) (node (lf 136905775325369) (lf 1130525565549002822) (lf 136905775325369) (lf 136905775325369)) (node (lf 12886007872) (lf 8781695123058330501190) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 9740205143287027277830) (lf 7114276875) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450033) (lf 16643981402) (lf 1450033) (lf 1450033)) (node (lf 23623114784) (lf 9150612004428334268512) (lf 23623114784) (lf 23623114784)) (node (lf 3195163) (lf 5903624713299868942348) (lf 3195163) (lf 3195163))) (node (node (lf 10134659219) (lf 105558888153112) (lf 10134659219) (lf 10134659219)) (node (lf 106115557171377) (lf 102260219002932) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121032805) (lf 1130488178797658132) (lf 8121032805) (lf 8121032805)) (node (lf 3457357) (lf 8191075026037589147668) (lf 3457357) (lf 3457357))) (node (node (lf 121506572230797) (lf 85769020932124) (lf 121506572230797) (lf 121506572230797)) (node (lf 1477237857281687560) (lf 1144016568389894202) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 974899) (lf 1130514568150859812) (lf 974899) (lf 974899)) (node (lf 3359103) (lf 828752502127362080) (lf 3359103) (lf 3359103))) (node (node (lf 15235080355) (lf 13422362676) (lf 15235080355) (lf 15235080355)) (node (lf 13893214409) (lf 1144026463994560588) (lf 13893214409) (lf 13893214409)) (node (lf 208915397509228) (lf 1130534363252768862) (lf 208915397509228) (lf 208915397509228)) (lf 17046683659)))) (node (node (node (node (lf 1597573) (lf 139647037456436) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 109964048269376) (lf 15503515811) (lf 15503515811)) (node (lf 12544308434414017740820) (lf 7114276948) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902529086) (lf 6051207670890045292552) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 774704907479523460) (lf 864776894657298456) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12550824099) (lf 94564040212524) (lf 12550824099) (lf 12550824099)) (node (lf 15504023779) (lf 1103464381204840456) (lf 15504023779) (lf 15504023779)) (node (lf 3391789) (lf 8559964867118130970636) (lf 3391789) (lf 3391789))) (node (node (lf 10000416900) (lf 125351037190168) (lf 10000416900) (lf 10000416900)) (node (lf 13624729795) (lf 1117004865827602484) (lf 13624729795) (lf 13624729795)) (node (lf 893035) (lf 1103469879702585366) (lf 893035) (lf 893035)) (node (lf 3342687) (lf 8191246162823429537812) (lf 3342687) (lf 3342687))) (node (node (lf 4228112407) (lf 918820091662532636) (lf 4228112407) (lf 4228112407)) (node (lf 128107668906121) (lf 105560230494272) (lf 128107668906121) (lf 128107668906121)) (node (lf 1728691) (lf 134704671359024) (lf 1728691) (lf 1728691)) (node (lf 9060384792) (lf 972886382303821862) (lf 9060384792) (lf 9060384792)))) (node (node (node (lf 4630683653) (lf 1117002667811340360) (lf 4630683653) (lf 4630683653)) (node (lf 1351139265060642828) (lf 13422641224) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 12765696389844702937114) (lf 7114276950) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195139) (lf 972865489569316872) (lf 3195139) (lf 3195139))) (node (node (lf 1302663) (lf 13422362648) (lf 1302663) (lf 1302663)) (node (lf 16644571321) (lf 8265060173910305767468) (lf 16644571321) (lf 16644571321)) (node (lf 9003056068993060733092) (lf 134704671031304) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440955) (lf 909804095509348364) (lf 3440955) (lf 3440955))) (node (node (lf 1269787) (lf 105563585773596) (lf 1269787) (lf 1269787)) (node (lf 125907840311429) (lf 125351037190196) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523735147) (lf 1130494776270176282) (lf 8523735147) (lf 8523735147)) (node (lf 3441003) (lf 8191075027137100775446) (lf 3441003) (lf 3441003))) (node (node (lf 53328528744465) (lf 85769021210652) (lf 53328528744465) (lf 53328528744465)) (node (lf 1495254455082893324) (lf 8412634141893413404744) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2040055) (lf 134705744511038) (lf 2040055) (lf 2040055)) (node (lf 85770967351324) (lf 122060287705182) (lf 85770967351324) (lf 85770967351324)))) (node (node (node (lf 319495) (lf 139646433132555) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 17046683732) (lf 3288719399) (lf 3288719399)) (node (lf 140202833862815) (lf 1035953265466703962) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211535) (lf 118756383113224) (lf 3211535) (lf 3211535))) (node (node (lf 11879456909) (lf 102258474123288) (lf 11879456909) (lf 11879456909)) (node (lf 35738356244527) (lf 1035922479141044268) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407143526567) (lf 1130500272888872972) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211591) (lf 8191029990041315360788) (lf 3211591) (lf 3211591))) (node (node (lf 18143888236565) (lf 8486276978811053899804) (lf 18143888236565) (lf 18143888236565)) (node (lf 127007486189767) (lf 9150449853951027707962) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449944113) (lf 137999447212064) (lf 7449944113) (lf 7449944113)) (node (lf 3473785) (lf 972885281718435862) (lf 3473785) (lf 3473785))) (node (node (lf 1008911880453079184) (lf 112161729380396) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7449731143) (lf 9150611991234194735176) (lf 7449731143) (lf 7449731143)) (node (lf 9445854497302812360888) (lf 138003206455370) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 688139))) (node (node (node (lf 109960357789828) (lf 139647037456474) (lf 109960357789828) (lf 109960357789828)) (node (lf 11215908654132681342992) (lf 15033253984) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123710025179297) (lf 9371981940512506298464) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326235) (lf 828743704692031500) (lf 3326235) (lf 3326235))) (node (node (lf 10403111059) (lf 109957203165208) (lf 10403111059) (lf 10403111059)) (node (lf 141300197695665) (lf 105558753935412) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608659657) (lf 1103472078591655956) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424597) (lf 828759098391920660) (lf 3424597) (lf 3424597))) (node (node (lf 121506840682637) (lf 7527109337371195686940) (lf 121506840682637) (lf 121506840682637)) (node (lf 110514274869385) (lf 102261695660090) (lf 110514274869385) (lf 110514274869385)) (node (lf 811091) (lf 1130534359360454692) (lf 811091) (lf 811091)) (node (lf 3473791) (lf 891813892027105312) (lf 3473791) (lf 3473791))) (node (node (lf 29140078338053) (lf 737332) (lf 29140078338053) (lf 29140078338053)) (node (lf 13758963857) (lf 1117004865827717196) (lf 13758963857) (lf 13758963857)) (node (lf 2056381) (lf 5534653800828964536328) (lf 2056381) (lf 2056381)) (lf 94567060389932))))) (node (node (node (node (node (lf 548869) (lf 109955995041803) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 16643981364) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263389507728) (lf 9150611993433217990732) (lf 113263389507728) (lf 113263389507728)) (node (lf 2007277) (lf 5534689829625983565832) (lf 2007277) (lf 2007277))) (node (node (lf 42334217805837) (lf 1144037459110920203) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318457409680) (lf 139653278580836) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101304993) (lf 1117018059967381604) (lf 15101304993) (lf 15101304993)) (node (lf 3522845) (lf 972858892767887372) (lf 3522845) (lf 3522845))) (node (node (lf 7748434236364146507923) (lf 123151745450008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1153027620096835744) (lf 918844280247222324) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 128108541542600) (lf 134702523645972) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408215) (lf 891813891221798932) (lf 3408215) (lf 3408215))) (node (node (lf 8117414157133615939724) (lf 9150422815860589019164) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 119310502125705) (lf 9371981919621785370682) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007267) (lf 134704671277094) (lf 2007267) (lf 2007267)) (node (lf 85770966892568) (lf 8560172043696106668064) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1597587) (lf 102260621656075) (lf 1597587) (lf 1597587)) (node (lf 12550791331) (lf 123158187999296) (lf 12550791331) (lf 12550791331)) (node (lf 12618104422856248672278) (lf 125351439925332) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153061709118619870) (lf 7305586267904576503816) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 253969) (lf 85767946993688) (lf 253969) (lf 253969)) (node (lf 1387172460461588500) (lf 837764094462738476) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1035953273856082082) (lf 1103472077786349576) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211569) (lf 8191048000041778364428) (lf 3211569) (lf 3211569))) (node (node (lf 10256524826167014998022) (lf 1035951066443415576) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1613893) (lf 126450682986548) (lf 1613893) (lf 1613893)) (node (lf 893005) (lf 138001058545686) (lf 893005) (lf 893005)) (node (lf 3514795) (lf 8781650059574266019860) (lf 3514795) (lf 3514795))) (node (node (lf 14966595743) (lf 9150503880653881835548) (lf 14966595743) (lf 14966595743)) (node (lf 58829979639883) (lf 105560230543424) (lf 58829979639883) (lf 58829979639883)) (node (lf 958517) (lf 1130534360165761072) (lf 958517) (lf 958517)) (node (lf 126452897726488) (lf 1071957878195994672) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 13221568645) (lf 112157300195339) (lf 13221568645) (lf 13221568645)) (node (lf 15906250925) (lf 125358016593996) (lf 15906250925) (lf 15906250925)) (node (lf 14832738461) (lf 125351439925334) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 972868788104249352) (lf 3514795) (lf 3514795))) (node (node (lf 1695919) (lf 15033171992) (lf 1695919) (lf 1695919)) (node (lf 1414197357364863002) (lf 94564040474668) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 61029942616103) (lf 1130531058946473992) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 8560199054298754662412) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897410068490) (lf 123155772080156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026932878649892996) (lf 1026943867054456884) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 69826438324327) (lf 1130512368456482842) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375473) (lf 8191093041535610290198) (lf 3375473) (lf 3375473))) (node (node (lf 87046201075363972919787536) (lf 8486511165991677591580) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 112713566560397) (lf 1117002666804412488) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583272) (lf 1130525565414785092) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 1116978477548142603) (lf 1071984267011932264) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 1630343) (lf 7114244107) (lf 1630343) (lf 1630343)) (node (lf 7449600047) (lf 868438) (lf 7449600047) (lf 7449600047)) (node (lf 1144037465621381278) (lf 1117019159478976602) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162391) (lf 972886380290555912) (lf 3162391) (lf 3162391))) (node (node (lf 11879587985) (lf 126450682724376) (lf 11879587985) (lf 11879587985)) (node (lf 11732696719620923834398) (lf 9150593961442522431532) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 9076870068535266394278) (lf 134704671064076) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408201) (lf 8191048004439824875540) (lf 3408201) (lf 3408201))) (node (node (lf 1279039888305635340) (lf 900805692213329948) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1035941177349128326) (lf 918836584605384762) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 202317388120112) (lf 1130525562998865952) (lf 202317388120112) (lf 202317388120112)) (node (lf 3375485) (lf 1044953870872936470) (lf 3375485) (lf 3375485))) (node (node (lf 6644097059) (lf 125355869110316) (lf 6644097059) (lf 6644097059)) (node (lf 1958095) (lf 1035940071327039564) (lf 1958095) (lf 1958095)) (node (lf 1040507) (lf 1130534361910591562) (lf 1040507) (lf 1040507)) (lf 15436144742)))) (node (node (node (node (lf 286739) (lf 9060401204) (lf 286739) (lf 286739)) (node (lf 125355399856260) (lf 12482936890) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728595) (lf 9372062994310682837068) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 7231790284410349322248) (lf 1941693) (lf 1941693))) (node (node (lf 81000834017453136398098442) (lf 139646433312779) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1466419) (lf 16643981418) (lf 1466419) (lf 1466419)) (node (lf 9445746397716005191840) (lf 9372063008604333998182) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277089) (lf 5903633720499123699724) (lf 3277089) (lf 3277089))) (node (node (lf 46731190542357) (lf 136347495596056) (lf 46731190542357) (lf 46731190542357)) (node (lf 5033730115) (lf 1117002666804314164) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801099) (lf 1103489670777962516) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391835) (lf 1071957876316946452) (lf 3391835) (lf 3391835))) (node (node (lf 2214846491) (lf 8486367050803601473564) (lf 2214846491) (lf 2214846491)) (node (lf 13490495625) (lf 918839882737614912) (lf 13490495625) (lf 13490495625)) (node (lf 2023635) (lf 1130531060959739942) (lf 2023635) (lf 2023635)) (node (lf 94560952975371) (lf 8781695102167609573408) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 872488965) (lf 105558888153099) (lf 872488965) (lf 872488965)) (node (lf 12483657890) (lf 136352327729216) (lf 12483657890) (lf 12483657890)) (node (lf 16644776136) (lf 1144040757645852756) (lf 16644776136) (lf 16644776136)) (node (lf 17249067233) (lf 8559964864919107715080) (lf 17249067233) (lf 17249067233))) (node (node (lf 647199) (lf 85769020735512) (lf 647199) (lf 647199)) (node (lf 16577405095) (lf 9150449846254446313516) (lf 16577405095) (lf 16577405095)) (node (lf 107598678076773038304280644) (lf 138001058430984) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391797) (lf 972865489837752332) (lf 3391797) (lf 3391797))) (node (node (lf 10671546515) (lf 1144039658134208536) (lf 10671546515) (lf 10671546515)) (node (lf 55531042054213) (lf 6040502324) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315497005) (lf 1130514567211335702) (lf 7315497005) (lf 7315497005)) (node (lf 3424613) (lf 6125039690877872898070) (lf 3424613) (lf 3424613))) (node (node (lf 1318945) (lf 1035913683047972892) (lf 1318945) (lf 1318945)) (node (lf 113263389532354) (lf 9150593972437638709312) (lf 113263389532354) (lf 113263389532354)) (node (lf 8121147495) (lf 16846094520) (lf 8121147495) (lf 8121147495)) (node (lf 10469212171) (lf 118760410644548) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 11074183301) (lf 5772050443) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 704596) (lf 97318390243469) (lf 97318390243469)) (node (lf 69825498701911) (lf 136347495776342) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227913) (lf 882806691161735176) (lf 3227913) (lf 3227913))) (node (node (lf 2214731789) (lf 16643981336) (lf 2214731789) (lf 2214731789)) (node (lf 1126003273486450842) (lf 1144008871808499756) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 61029808136231) (lf 666609718919331852) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473729) (lf 6051207677487115059220) (lf 3473729) (lf 3473729))) (node (node (lf 102815008776339) (lf 139648446742556) (lf 102815008776339) (lf 102815008776339)) (node (lf 56630151028807) (lf 1144039658134208564) (lf 56630151028807) (lf 56630151028807)) (node (lf 139654017630382) (lf 1130525562596212762) (lf 139654017630382) (lf 139654017630382)) (node (lf 3482023) (lf 7231916392896497319958) (lf 3482023) (lf 3482023))) (node (node (lf 106113677893777) (lf 1035913683316555804) (lf 106113677893777) (lf 106113677893777)) (node (lf 15906480269) (lf 1117002666804428872) (lf 15906480269) (lf 15906480269)) (node (lf 141303956300009) (lf 134704671539270) (lf 141303956300009) (lf 141303956300009)) (node (lf 1105972) (lf 1044953873959944260) (lf 1105972) (lf 1105972)))) (node (node (node (lf 9739988966106397196292) (lf 123151745499147) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433767) (lf 15301640282) (lf 1433767) (lf 1433767)) (node (lf 193520556818464) (lf 1144050653250650202) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293463) (lf 8560289124092278980616) (lf 3293463) (lf 3293463))) (node (node (lf 1543675923) (lf 102260219002904) (lf 1543675923) (lf 1543675923)) (node (lf 175926223028272) (lf 1116987273641803820) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047274597) (lf 1130534357749841932) (lf 7047274597) (lf 7047274597)) (node (lf 3260747) (lf 7231844334202947633172) (lf 3260747) (lf 3260747))) (node (node (lf 86322065875085) (lf 1008892084880834588) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259986953) (lf 102260621869114) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007735) (lf 134702523777060) (lf 1007735) (lf 1007735)) (node (lf 3473789) (lf 882806692369694746) (lf 3473789) (lf 3473789))) (node (node (lf 15235063971) (lf 139649520484396) (lf 15235063971) (lf 15235063971)) (node (lf 14966972615) (lf 112156226535500) (lf 14966972615) (lf 14966972615)) (node (lf 2089211) (lf 1103509466953613406) (lf 2089211) (lf 2089211)) (lf 16644104312)))) (node (node (node (node (lf 1106053) (lf 126452897726516) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 12483117114) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161559698) (lf 136347495612500) (lf 14161559698) (lf 14161559698)) (node (lf 69826975227967) (lf 8559955857719852957704) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 112710479093893) (lf 774704900767711256) (lf 112710479093893) (lf 112710479093893)) (node (lf 1532083) (lf 918828887084269612) (lf 1532083) (lf 1532083)) (node (lf 7181492323) (lf 1130480481410842632) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 7453160222693544607756) (lf 3227943) (lf 3227943))) (node (node (lf 85771907383428) (lf 125351037157400) (lf 85771907383428) (lf 85771907383428)) (node (lf 13624713411) (lf 1026932871938015284) (lf 13624713411) (lf 13624713411)) (node (lf 13355992207901063921738) (lf 1103509461987557396) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 3539291) (lf 8191237155624174780436) (lf 3539291) (lf 3539291))) (node (node (lf 2080595991) (lf 900805693421453340) (lf 2080595991) (lf 2080595991)) (node (lf 15638143177) (lf 9150503900445091135552) (lf 15638143177) (lf 15638143177)) (node (lf 2056371) (lf 1103489672657010736) (lf 2056371) (lf 2056371)) (node (lf 105557411430411) (lf 1044953871812460580) (lf 105557411430411) (lf 105557411430411)))) (node (node (node (lf 1409392645) (lf 1144019866924613643) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416781) (lf 13422510152) (lf 59926672416781) (lf 59926672416781)) (node (lf 50033349713947) (lf 123151745499222) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248821441) (lf 828750301493461000) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302673) (lf 426008) (lf 1302673) (lf 1302673)) (node (lf 135252279607446) (lf 900814490588217388) (lf 135252279607446) (lf 135252279607446)) (node (lf 128108474179749) (lf 1103490769484300296) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522869) (lf 7453277316283856453644) (lf 3522869) (lf 3522869))) (node (node (lf 18143619768329) (lf 94568469331996) (lf 18143619768329) (lf 18143619768329)) (node (lf 125907840311491) (lf 7114244148) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307430383788) (lf 1130534358420930582) (lf 130307430383788) (lf 130307430383788)) (node (lf 3408231) (lf 7231844335302459260950) (lf 3408231) (lf 3408231))) (node (node (lf 53328528777233) (lf 85767947468828) (lf 53328528777233) (lf 53328528777233)) (node (lf 1679437) (lf 1144019866924957760) (lf 1679437) (lf 1679437)) (node (lf 7986798679) (lf 138001997414462) (lf 7986798679) (lf 7986798679)) (node (lf 837755296490422283) (lf 118760544862278) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 1105927) (lf 136348502523988) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 15435874388) (lf 130303739076749) (lf 130303739076749)) (node (lf 105785658228184424395685918) (lf 1035951066443415642) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195149) (lf 999900281473581064) (lf 3195149) (lf 3195149))) (node (node (lf 3288604689) (lf 94564040146968) (lf 3288604689) (lf 3288604689)) (node (lf 12953559213) (lf 1116987273641639980) (lf 12953559213) (lf 12953559213)) (node (lf 131407277777095) (lf 1130491476795719692) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359043) (lf 7231799298206673846292) (lf 3359043) (lf 3359043))) (node (node (lf 102265051635858) (lf 774704903452196892) (lf 102265051635858) (lf 102265051635858)) (node (lf 98531217785703672605851654) (lf 139646433312820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144045712428351662) (lf 1130494776672829472) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3408249) (lf 118759605059606) (lf 3408249) (lf 3408249))) (node (node (lf 864779649745649808) (lf 102266124582956) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 6375989323) (lf 1144024264971337800) (lf 6375989323) (lf 6375989323)) (node (lf 141303956185273) (lf 1103509465343000646) (lf 141303956185273) (lf 141303956185273)) (node (lf 13422878792) (lf 1044957173837004894) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 79174032212100) (lf 136347495645191) (lf 79174032212100) (lf 79174032212100)) (node (lf 4362477615) (lf 17046683738) (lf 4362477615) (lf 4362477615)) (node (lf 15101321437) (lf 9371972933313251541088) (lf 15101321437) (lf 15101321437)) (node (lf 3244315) (lf 6051198665889813790732) (lf 3244315) (lf 3244315))) (node (node (lf 10403094675) (lf 105559156588568) (lf 10403094675) (lf 10403094675)) (node (lf 106115557171361) (lf 102260353220660) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258185) (lf 1103469879568367636) (lf 7047258185) (lf 7047258185)) (node (lf 3490125) (lf 8560009907512451268628) (lf 3490125) (lf 3490125))) (node (node (lf 88521223348365) (lf 1116978477548339228) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490512069) (lf 1116994970223034426) (lf 13490512069) (lf 13490512069)) (node (lf 1007715) (lf 134704671260708) (lf 1007715) (lf 1007715)) (node (lf 3383707) (lf 7231871362397781671968) (lf 3383707) (lf 3383707))) (node (node (lf 1466531) (lf 13690830900) (lf 1466531) (lf 1466531)) (node (lf 15101190349) (lf 1008918473160212556) (lf 15101190349) (lf 15101190349)) (node (lf 2105595) (lf 1103512766159634536) (lf 2105595) (lf 2105595)) (lf 94561490010123)))) (node (node (node (node (lf 1204359) (lf 139646432870411) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 112163071557696) (lf 15503581351) (lf 15503581351)) (node (lf 1531287650685190164) (lf 136347495645268) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 14093884496544902398014) (lf 6124994647185017716744) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 918820095555379332) (lf 900805692213133336) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12550824083) (lf 1035922479140732972) (lf 12550824083) (lf 12550824083)) (node (lf 15369789635) (lf 1130485978969063432) (lf 15369789635) (lf 15369789635)) (node (lf 3440941) (lf 828747003226963980) (lf 3440941) (lf 3440941))) (node (node (lf 85771907383428) (lf 7114276888) (lf 85771907383428) (lf 85771907383428)) (node (lf 14161600707) (lf 1144026463994478644) (lf 14161600707) (lf 14161600707)) (node (lf 7315742821) (lf 1103472078725873686) (lf 7315742821) (lf 7315742821)) (node (lf 3375457) (lf 8781559987581718446100) (lf 3375457) (lf 3375457))) (node (node (lf 6375596055) (lf 918820091930968092) (lf 6375596055) (lf 6375596055)) (node (lf 8560262138234951729288) (lf 1144019866924777536) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224480056518695862450) (lf 118759067967536) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 5637341195) (lf 999917875672891430) (lf 5637341195) (lf 5637341195)))) (node (node (node (lf 4630814725) (lf 1144024264971190283) (lf 4630814725) (lf 4630814725)) (node (lf 1351139264859242508) (lf 136352864600136) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 12765696388194831515674) (lf 136347495645270) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227907) (lf 8191075019440519381000) (lf 3227907) (lf 3227907))) (node (node (lf 1433735) (lf 13690830872) (lf 1433735) (lf 1433735)) (node (lf 1531963) (lf 8412634126500250615852) (lf 1531963) (lf 1531963)) (node (lf 9003074083391570215076) (lf 138003205914632) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473723) (lf 7453367388276404027404) (lf 3473723) (lf 3473723))) (node (node (lf 50029725442067) (lf 109961632350236) (lf 50029725442067) (lf 50029725442067)) (node (lf 1026932878649893058) (lf 126450683035700) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8523735143) (lf 1130500273828397082) (lf 8523735143) (lf 8523735143)) (node (lf 3457387) (lf 8560009908611962896406) (lf 3457387) (lf 3457387))) (node (node (lf 53330676293657) (lf 1026906483659063324) (lf 53330676293657) (lf 53330676293657)) (node (lf 13758980293) (lf 918844282260521032) (lf 13758980293) (lf 13758980293)) (node (lf 17114783975) (lf 138004279394366) (lf 17114783975) (lf 17114783975)) (node (lf 85767544340491) (lf 127557845844072) (lf 85767544340491) (lf 85767544340491)))) (node (node (node (lf 581639) (lf 9060434006) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 737366) (lf 4228259887) (lf 4228259887)) (node (lf 139653010940110) (lf 125351439925338) (lf 139653010940110) (lf 139653010940110)) (node (lf 3244303) (lf 1044909887320473608) (lf 3244303) (lf 3244303))) (node (node (lf 1187981) (lf 109955995041816) (lf 1187981) (lf 1187981)) (node (lf 69823350956091) (lf 94565114265644) (lf 69823350956091) (lf 69823350956091)) (node (lf 127008828350631) (lf 134702523580428) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227975) (lf 8559964871516177481748) (lf 3227975) (lf 3227975))) (node (node (lf 18143888236557) (lf 774704904928591900) (lf 18143888236557) (lf 18143888236557)) (node (lf 927851487757353094) (lf 9371810782835944980538) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315726385) (lf 1130514567882424352) (lf 7315726385) (lf 7315726385)) (node (lf 3506553) (lf 8191237156723686408214) (lf 3506553) (lf 3506553))) (node (node (lf 1008911880453062800) (lf 11543412780) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7449862223) (lf 9372062992111659581512) (lf 7449862223) (lf 7449862223)) (node (lf 9445854497302812229816) (lf 999910175803162698) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1106006))) (node (node (node (lf 109960827576454) (lf 139646433181707) (lf 109960827576454) (lf 109960827576454)) (node (lf 106114751783085) (lf 136354475212896) (lf 106114751783085) (lf 106114751783085)) (node (lf 17248821471) (lf 1117015860944126048) (lf 17248821471) (lf 17248821471)) (node (lf 3375389) (lf 666609714825691148) (lf 3375389) (lf 3375389))) (node (node (lf 12013723795) (lf 1026930672914726936) (lf 12013723795) (lf 12013723795)) (node (lf 141300197630113) (lf 105559156588596) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835915977) (lf 1103473178103300116) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473749) (lf 7305703368091958116372) (lf 3473749) (lf 3473749))) (node (node (lf 103914386137229) (lf 837755298235498524) (lf 103914386137229) (lf 103914386137229)) (node (lf 14564270279) (lf 1116994970223067194) (lf 14564270279) (lf 14564270279)) (node (lf 811059) (lf 1130500274633703462) (lf 811059) (lf 811059)) (node (lf 3506559) (lf 1044936279357980704) (lf 3506559) (lf 3506559))) (node (node (lf 55528894341157) (lf 15033172020) (lf 55528894341157) (lf 55528894341157)) (node (lf 15101173905) (lf 1008918473831350348) (lf 15101173905) (lf 15101173905)) (node (lf 2105589) (lf 5682227753418909384712) (lf 2105589) (lf 2105589)) (lf 94563771711499))))))
set_option maxRecDepth 524288 in
private def p28742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x349e6a182131a511ae62f88a170522169c35c8d4105451ae669385ef152217c450b82910bca1ab43bb86b9058a0b7c51686b70daa1d842d382bb151e16b42e5461f8be2285c2f78a910bfa17dc30f82df145a0c1415d8a8f140a16842d682911a820a8c35b86d50ec2172a6a0c8cd02222962693cd2704263502897c70b0e4e1dfa30fc5f1142e29cc2f78a910bca299c2da84530c3e1de43b586bb225d1bee3b586faa2731dac35d9138a277169c14882a2a27317c450b85e5225d44de2cb858b057144d62da844f0c3d44ce14882a0a26317c4117822d004a030c84742138352084a0b7c5f101ee05bc0ab512f858a0a44502506f87ce154a3bac7770eea41ba808d011194144b61f380c8a19f0364867512b8bde154a67dc1e9041133d667d8cf519a2057466a4cf582c6057c67a4cfb99f634e40b08cd683eb169c0fa5129818a154a0fac29103e9449e1f083b4a24b0184072838300fd338e1d88ce3076e00bc04551238ea61a5a890c0d501a2325a88fc68d0c9f1d4c327511d9976412465c510b80ba442a88dc05b024d446609b81c0a22f016c05990d5025907d615081f5058944563bb86b8a22703a424581dca22303540688693192d338e82483b1078a338a887c0d701aa32925dbc5ef176a14fc5db510d8b4e0a8484485c8a21700c40374dcd9b0a133c6e646578eca195a884cd3d1a9a133c8248d469ffb160c2fa8ffd0ea1441e324861ea20b14fc881c53b18d9434e8698696a203074c18550ff87de43aa87ec18f02be02cc04590fb8cb61d8c32a50cf80820272857c5fd0bf6010402181888d270f84857464387b20f746e6463b8d261a6c31d86430c961b8c86750f98cbe02ca320c0b30cb6197c31d86410c961b7c867d0cf00e543de05983570cbe43d63a986dea1e71a6c38d86e2a1e3017402f8d82a1df078411850ed8622108c1ad50eb8bde11a2874c025046143268648d58a1cf0f641ee90e59b3641246cc50e3a0923752870c06f0006049a86fc045203d1a9e044827d0cae1d9435350dd808601da86dc3e10191436686880b28cd71d4c33550d78a7a234286ac66b21a71d4c32f50d18cc240e409346ab8c861aaa867c00706ad199e3b18666a19b01bc84fc0b3213e192a33cc7450cf142b685680b2a16742cc34950cb832e049a864c16d2175431e3b186928ceb1d9433a50c584b207ac11850c387d611a236dc7630db543063b2865c8ddf19e43a286eea17f1a240e150bd81ae42f2856d0ad0cc542f60e080b3213e1a2285dc5f102a942e606c80768cdb19b43a28698a16f049c03790b58cce42ce3b1864aa1630edc1d450af878a0ec2856c2152157190c34d50a98ef21cee3b5873aa14f037414350a58d3602cc3218662842717c4851420b8416006c1094393872601f2851c0fd02b1428613e80b30d4a427e3b1865aa13b0f6c1eb8dd92092379a03ec06100f91d362b186458c8a1d3284dcfe90b8d4266033831506c5425e00e802904114256023838ea1271874324c7750c921d9e3b385f4a123038403b508f8be20562836c3ef08d107d683686b883e707cc0fa859ea0b70b64223905aa11b106c38085cb0c8f191c3af508b836a11ba837c5ad20dd42263ab86af8ed61aba843c5a50822106a842c5b706a21092841c0c708cd41c62fa847120e21da2840c5bd0b5218d415d85dea0ff1c9432386d105e141f60f7802aa0f741bc83cc7750c921c7c2365077837e11ba391c46f0b4a104439186fd083541d60df82f0a0e71bec838c76b0e4141be2f3861ea0db1ddc356503385461ac62fa90330d6141ae2d085caa0d31a0c37ec75b0df91c3638687770cfd419e2f785b90c49419637c90638eee1c32382c7770e0941862f882cf053a08aa82fc75b0d61129e0128027094d41760fc82710455416e0e78093030d40162c985872009416616c8612a0af09bc115505588da10363ac875b0e45100e20180bb0819414e31685dca0a316942088418a09f00640138340a09b0184825c0e300ed41261f4831d0769411e05b80bb08c141160d68460a08717bc318904185ae184a81fc0bb018a076281ec06706bd40ee37090398e8a19b281bc0c1005512ce29285a3096640d62fa872f20671d6c3b641ef83da07bc2cf503180ce0fa41af502f8b72117a03cc39900f140b607081a503ad40ae07d8416a0530f94813c1a708c140962dd85e0a0471134238502181c2077e030807683b7077c05b81daa03f01841cd807a8bc716a42f1501d8b5216e42ef501b890240661f2840aa02f0184071807a872b01841ca807aa02b0bec145448d891a121c309447f88fe11dc309501387ca102c05b8464a02332ec21a8cc2875f0c5c1d7446387c6019c1bb831506c1117e23180c508bd403e0d38481201b0f94232500b80c20f8c1c18360871f0184072838f00f10ebe1df83e1075d40262fa82ef0ed21dac3655007888e0b6c309500585b2400e2238612a00317ac1d2852108723ffe2fa870d1ffb1ddc3b34ffb84e208b27fcc1f104513fde2f58521074a14527fac5a10b9212c43ab872d8ed61cb27f9c23b1fe317d4350874f0edd3fbe22186129fdb17ac1d2843e9fd70fe420080c89fd31d547f3c7770ee93f962d085b10b953f8e08281529fc316842e5857505413f7e29482790acd3f762f5844b082a10e27edc2790a5208ea2e3c5a10b8d) (ReplayFast.packedGroup 6 0xe8e134916e827f023c6f08dbb229e023c6c5919f1bea0f64041819900b2099c05986610e8a1b0c21b8c950bca04fc6d1855d1be20e8c05c80c70caa37541c08407076e132c17483d9016619743b286ed0a7a14fc1d580132149132e2ad80830332099c16090d3099a132c7fe465587b2020c0cc826723090e8e5db80590be208c48d381e107c642942678dd4827f19743b2863d0cb61d8c32a808f010601642f8826922de08b41188ceb046607840178de501120e8c09f8014970f0f8407591a90769023e8a7919f011e37046e6917d0336020c85680c704b609a41da918f1b02365418b84cf01aa46b46da408fa29e373485680c7076a00a412d85f104d208bc047869319b9023e119919f0b163734824859309d60ed418b917d0336020c02c85ef0be202cc32d87630c96372c30c8693170e020c02c80b30cb61d8c32a83b1076e05040478ce319b6461626790d29b9701646ec8dcb006a46128a1cbb70be2032c118802121b542b66e685f1046200a48934b87971214ec5c34de5805e02326e6d19f22fa020c0cd90ad04b6016421a82691b3603548a78d851bce031c05f90d30986131c6e691431bc9434e86980b2a15b10d485680d5019a366c8b78ce4a15b467c21a8de722fa066c04180590be2453c1188d8503c2099485650b781aa0f5485b4cdd81aa033466e51af81aa0f6c26490b6a32b465405951ad86da19028d3c5f1046200842fe85f90be208b411880c903d6469a8d5c0ed026146a601180c8a34f037c12c51a58be2468e1388231005246861f683b4a33f0f9c8cec5ef233709c42a951958cbe193c03951938916102a332c6650165463e6db8dbb209210d46dc518980b204dc094518586da01ca8a6c0b701860a1a5dbd14f176d27162f78619086a2712871d1951b7542de1b7864180b2190284ec0b30cc21d1436182e49af341246f04d578846445a69bc1372299190e3218dd907aa379a691cdbb035a34a268dc65b01652ede06280c30bde154c5db8cd399a609941338d8099a736441318dc0976f346c8cd9185031a030c02c85f1176e36446a98df5213a020c059865f0ea61a5c85b4bb79a36466c5db8cd31b1533668718de099a746146a78083031a031406180bd00b217c4118802903c207ac1da8d791bc200cc1ec90a50166130c267865b1baa1d8c69b4bb79a36334c0d285fd0bde17dc66c8307176e348c8c48d571b0236146bf8619231d46268779188a31f0bb421a8baaa3130f7c0c6917f80b2020c8564bb78bee17f466981a5060e0f7c8c2818d018617bc2f88d3d1a8634e469f861905da08c441b81e1176d33661ef8d1b230a336469e9185031a031406180bd00b217c4118916f0052078466a8081005e02cc852865b0986133c3b18d471a6f192c8c94cd987be346c66981a5031a016404180b30cbe1d4c34b8cd922fe355a66cc3df1a36063402c80830166348c33087450e32196c3b1864b0caa030c2f88d370c32336421a822d22de08cc8c48ce49a6f020c06185f1045a45bc119918919c1336668d8cd3034a063422a9185018617f42fd85ef22de458c0c389c5036a057c8c68cd89a5f133c11881e1042d348e06280c30be234861da80290461346e66981a50186034c06a80cd1ab245bc66b4cd3a336463c8c2818d018601642f88d1b1a4234cc04190ef1a5e08c4014912b1a6e09948ce90a501aa03346698d22a33b031405e84c3099e0d9c69650a5a14a085a8cdc5970b1646660d682b8a32f030c2a94bb784ca016406a80b30cbe1d4c34b82170a76130c5db5195834e35728c9c36106d201ca8c8c48b06fe102a8c6c0592319463e0919136a2570314061912aa1df030c2f890eea31b00cc0375189805e46228c5c13701a60974007518982be02228c3d1631af946162cb858b0426453c15c518380b200d41b88070a303063405b80c30c320b9c175828aa2ff030c2f890b7a1de0852007c05921c21c6c34d8215001e001485b50e180b2194c33790e0a2fb0f7c84e50d3a1a6086a8bdc61905cd45e63a286c2a2ef030c1454cd3a2de334a697c3d707b634bc8248d2ca183005405990c10c79458e0f59162a2eb018c0d68130a2e7043c0868af4a2e30c1c15e46e58d8e1b928b7c5f1048a08b28b6c0f5023945ae1368552a1f743ec0595169809609240f58208a2cf1974059516585f60af28a0d14105e5458e2f88243045d447e88f81c099f7013c67d516181e6049a8afc415089610ea8aec44b18ed452e061914a8e1f1684387515ba11e456607b818aa2af05640d1818aa2ab0b7c17751538bfa17e42f8915184b209a4118514f8be225d235dc76b0d75453602c80d303220704093866b0d19452e05b828aa29301840219090a0970184021904aa27f037489f514781ce0a2a1afc06707c60c541af5145809e04728a1c38106c945063ac86cc92eb07c4137823091d322bc4748b29021e25d2457c8af021a04444d848af921a0454457513f849e0a1a2e4c5c9227b17d43ab876b0ed144e63a28660a11b1684209908c8c8f191c3804d41930a04545b8470f8b5a172235cc7790c3f1dac38745cb8be2187c50b85cb145a17bc54882df035e0bc489c86ca8b971ae409185970b160ad415d8a8f0b9628123acc75b0eb1172e2f88a17052217bc54885ad0b4217942e587570ed61aec16446638cc602ca35cc6b91409)) (q (ReplayFast.packedGroup 6 0x23c5db85ef03c2430c22c41e1827e132c1a490490742023c5db85f103c243946a38d8301aa084c0ac80f7170d078609f83490b2e162c0f084cb234a0e8404780591aa634fc69e910907ba03541f083b5062e35141b691b50c76002c10b4349a29e0d222e5c05921a10d268cf8cd3027e0d24697808f176e354c69f8d4d1a8e34f404283d90b9643fc22c45cb81aa023c2e580590a76434a1a4d14f233e04fc6698d2f0692162c2c984eb0c86023c2f78d531a9a34f466c819308b2403c69c4cd9899e02140478d3f01aa17bc6718d4f0c322a325c3cd2d1a2204d4007488d976e034c06a90c919b921ce8938db8827f04fc1348872827f453c09f808f176e17c44468b8720920ed46a3802702b12e1e4468c6519a604fc5db8cd904d22e1a66cc08f0b962edc02c8d471aa634f46a6808507b2458c1d190ff1a76335422c81e3019a14ec852488d827e2edc2f784690b16319409f859703c2162c2c9834909d6023c5db85ef1aa634f46a780eb0c32133c134888d01912e1e2fe85fb0be2336209fd14f011e0f940638bb70be204fc37683e31a8d04fe0638bb7170e023c22c8c6519a6165c2c5813f03c3084c15c413f87a6031c04785f11aa634f46a68085074608c466a81e1019a04fa697c213226d336685d8159003e03dc66c80c899b703b46ab4cd981ba039c0c54cd78db6192a632c3e7215921ce0478bb70be2350c376d0e902b111660ce81a11a66084c6a7408f811e116406a86ed01a617bc43991431b2a369c8d88da290e711640668ce1229e11640668cdb01a6335c37690eb176e023c63288731baa019c5eb48738b26162c1a484cf09d621cc5eb4c65811e1bb42c9858b07c613ac8d984cf0bde3192376c3e7215a2edc37644cd88d236ea22cc459099a023c5db8d6d22fa35e46cc83dd07b234bc66c4d998bfa17bc2fb8dc11bea403c1838d6b05da28926bcd0e71b4d35b622c8d0187a64672376c271234d11668a784588cab01941c084db06c9116622c8d8f010601648cf8cd30166196c3b1864b099a023c5db86551b6e35e46c080672092469c6dc80b90dda118c6da80351a011bb6059865d0eca1bb42c9858b0986139c85283812161195622c8d8f010601648cf8cd3016619843a28719099a023c5db86551b22360c6b683e322de362a32ac4591b1e020c02c919f19a6023c2f7865521a602fc06384c3220a020c02c80b30cb61d8c3258dd9230a3406039836906c919562f88d9888b3162c8cf8593069213ac04785ef235a023c8cf858b0b260d242758d8f0106016466980b30cc21d1438c85ef0caa36446808dc708b2362a680c0c707c234041888d848cab13348cf8d8f19a62edc8d491a70172162c2c9834909d6023c2f790d5011e0d240418059016619743b286ed0cb61d8c32586551b8e372c6fa83af235e379c6fc8311071a463a8d4d19f1b1e334c2f880c71b33366411850b1880e004c858518f875245fe1db84069b3307848bf4655899a020c02c8d950332467c6d38267016619843a287190caa36648a783e31b2a369c0cc808f176e371c6d1916f8c3211548d3846b017217bc63683e30b26162c205853b0702139c6344655899a467c047914f0caa45ba8c2c00522fd45be1a4858b0b2613ac2f78d951afe369c6d18dd18c32133c63444cda29e1332697d0ff1a5d363e0cc918522de066a6bcc3e31b6d1436287850d1ff9066e0cc819b1b75197e07580c8899b1334075808f176e197c8568d791b6e362603391029af337046c085930b1617bc1a4918e8cbf13346c0808f0b26162c2f783e307ce46a46db44cd811e2edc2f784cd07a611a432f4d2f87a617bc5db846508f6374232fc65f22fa37d41ee83d91af2375232fc3d32159133632a808f176e17bc32f90ad099a362c6c8861901d621f488144cd8332020c02c865f215a334c05984cd00ce2edc5ebc0eb22051a5e0af89c4899b023c2c9858b0bde13ac6ea90d50999197e1f38cd30cbe0f8c8d9465f8332020c02c80b30cc21d1438c808f0b26162c2f7834909d6197c6c58d9108b3186422c8c6906a213146c48bd7072e363a32fc19901060164059865f0ea61a5c06385f11a5e06640418059099a02ca8dbc6dd0eca1bb2881c269019137562c9858b0bde37546ec84eb0c32440c63451b580b202cc32d87630c9601cc00290a488b3186422c51b3811e17bc6ea8dd92363186453b51ad9b0243546e04cdb8746336a8d4cdc1231f13ac86ac4cf18cb31a429e8c6499c30e8c67046df8166435409440078166196c32f87630ea6192c36f8071000e0d528c3c5ef201e35728c2c18f1ab945be2f7900ea2d7019413580c8a28717bc8078d5899af17bc80783a319ad43ae1d18ceea15b17bc8b5506d817637c606382869b9b0fcc13985529b8f2edc875408f8caa023a6b6cbb70bde41b46c14d018cba1d9431e808300b217c4118801b004a07840f58d6d00660054078811d1a01338e02c8bb70bde17c42678469018e08c40f090a4827f016409f4655976e17bc2adc3e508d1133632f87530d2e453c6c88cd300b2461c0f182148997097c1318d7e827f133c852408fa33e023c6fa813f209237541ee8083229e362c13284cf099a36ec0cc84ca899b023c09f80d5228609a46d144cb899641243208dd4899741246ea836d075e371a09fc08f027e03540668da319d6) (ReplayFast.packedGroup 6 0x1892167c5f1059d188e2f786228c4f17bc31345db8b52176a1b0c06706c101fe030807e8263018c09844b98b5612e2260c5ab098112f62d584bc897f16ac25f407b80c201ea2eec5a90bb917862d485e08bbf16a42ef436380ce0d8a1b2c06706c9326e1d08076992f023c88e4c95863a40c2632c045202d2eae07290de96bf023c66449c5811e330a4c9c08f197d26460478cba92f7023c65c487b811e32d241ac08f19551c6e0478ca88e33023c65246f1811e327a36ec08f19351b160478c968d87023c65046a1811e331a34dc62f0c251a5e29886128cf7447c0374661879a101a32ec74f0d41196e06a910a83070f3c2464181830618440c045e584be035c176827c8b97066402e91608ab7120481445578916076a0bbc17700920482286c47d03b50d9e0338366899703a42034459a1c20c2638d86c486030c243028300886f067400743a3889e2b421c7c6c70de1049e0778133024d01de8a780768583023c65740779a5e453c03b41e1834a03220ddc08f05f632ba03bc38f00ee34fc0478ca1233e354c0dd855d1aa101de03b838f233e078404781bb196107866e08d950aba36fa0ddc0e500c217f42fc85f10736437c03d801b00820964117407984e2155a03bc5ef00f2403c03b40b3886e3ff203bc079011e02cc03b8cba8167078403c865d071e023c16081bb0166330c03bc0e100c217c41d1855b00ed02ce1ec84cb0332165c2c585ef086a186443e82b9034a1164041808f0166036c0eb81dd02b605dc2358c9b08aa03c438e81450d8e19f2059c5ef10f61a5c89080b901660774330846b0e8a1c6422a42c189960664041808f0b2e162c6648d911bea018402e843507460ae46be81a5205a078c0ad82150d361c6c33d91ab0289078603c865d071e132c0cc8083011e0bac1608cbb1b0a366c6f08061074601748be8d750cb6078467242c1871e0bac03c865d011e17bc16085cb1952362c03084350c3221ec0f0850c8b970b04175805d0a1a172c0479011198618642f78a768a1b0f640dd84cb0332020c2fe85f90be21a5c05f80b90bca0e8c12c850d045d196e11a80d1214117960478cc32242186405986610e8a1b0c17342c183760bac26581990106023c6648df500c20e8c8be82c103c233ba160cd7d01a208d416041bb811e17c465580e1074606ec2adc01b0082454c11741bb811e077c65540798cba0e3c2fe85970b1617dc183855b0376366c6af82ed00f246646f041bb8ab6165c2c5919903750b066c8805d214106ee2fb85fd071e0c1c32e82c11afe35646bc8da71b4601740dd455b8bee17f41c783070cba132c0cc80830bde156c6c28d9b1abe0bb406b80791bc211a41e985e480f3023c65d80611bce17f42fd85ef0be218645d58b5f0282264c857818701b201e46ee455b871e19742f786dd0ab60b022f2c05d0be2031c116823321410b062fb85fd071e0c1c32e82c10772023c2f78cc9194a404466182ed0c322eaa160c5f70bfa0c1c2fd85ef030e1a5c05f80b90bca0bb41608c6500ba20d430c8d8a8bcb17f42fd81870cb635ac6b389c521ba33d2160c5e50bde17c41768c6507b206ec64a8ceb02be26344bd899305822642632cdf519de10d40af898c8cb7023c6648ca50cb6330a36ec5f70bfa0c1c2f78d7f1ab235e46d3805d0376156c6d146978bfa17e42f890c5045906ee2658199010617bc21a86191756248c0df81bb08aa02cc89c87188cbb44ac2fc85fd071e09c42f8822d046207ac12c865d01b60084896465d871e09c42f791290bf217f413885f1045a08c40f58259004208cc68084cb0332020c34b865d011e32a4652910f00ba0bb48504697811e32ac32ec0d92259190e06291968c2f198405945cb808240821dcc04100c242e21d1c04520410e3e2cb858b0be2172c061818d0c2e350c6a68d3d010a0174131912b1aa6458c1d1822d04620f6469d8cd50466006c01c838f099a033c69c81a505710e3e0478ca107720e3c6a246178b96030c04785930b1617c430b865d1962190c118802918ca139c805465d8cba185c0479125197519762cb858b0572190c30b85cb018617c40d281ad0cba0e0c34b801b04611a5e05b80bd00f5197604785fd0bf633246618ca50746061c32dc697192d190e89585ca8c2f020c2e5818d018a43c4856864319a6185c6dc8d811b8236dc8778311099e196c69480f319c2458c6b88039002a18f43b2865d0dba02cc87680cf21c5196e6c080c5215a37046db84cf0b16164c27585fd0bf6048c0d28d231aba10d467083a302be061c4e046178b16165c15c85cb018a42b406185f1035a185a2e5c65b011e172c658465b8be209a41188021176e196a632c0e30042006c1c4807a976f03ac5c3c3e30191172e2f882690b9608c232dc5f104d208c4010865b111b03ac439c3e50191196e63285f104d2185e11886170b97038c2e546178b16164c275808f0bde32a46648cb92022374466145cb8042143600d8076899b43ec04642c1858210dc30b850c88b340b4857909083c3010485c413f84da0a2a047c08f176e17c40f08d4302b2009c43981e1027e453c6c0434980b2172c059413f811e0784693813f033e06448c38dba827f04fc0f08d95011e349c6a185f1176e056407b8d0d026a2234885864b0ec6196c12e808500b217bc05983d307ae13320f0d14f0692))) (q (q (ReplayFast.packedGroup 6 0x119c05b8408875b46dc1d6513981d610221bdc31506f544de04283d70dd544d613181a121f1037602480dd048a0282899c5b30c3944ae07381a7019144a61f88364a24b0f8c203512184d2090c0f58228a1bf149486f47758eea1d5288fc4130875402613c9008a23b158c887c6450eb936066c083548d731ae421d510b8e4a1da2884c0ef01e639ca883c10302b11b7e02d86dea20b014c25b820ea1ff014c01550fd894643ee2e1859ea1e7031c05d822121df006c03d50c387d2430a876c7150efe1c4c39c853d0a2243ae2b8861a851b03740504285851a02e414246cda0be1b32874c4470136062a873ca0709ea2802872c6f921c73f9c30d50df892612c2869c41121a54376654846f21ab1c943bf50d39952106c37e877a824318d4309411b8242006408d50d18a7a1872865c5bd0bb543262928766a18b037c20450c3863a0d821a3c4af0e5e1cf219fc33f003a0d1a85fc6d70c8a159a85dc0df014142e638087689bcb147c6f250b78df61cb4257857d083111062298440a167104437d8418a123147484842c785be0b1a858c5270c7d379e2938de6a15b148c3b387350a29429636b87390a2d42762cc84bb0972014c18c83408d7b1af482f913aa05340a420d50918a7a145282dc1d30609414e3428768a0771cd437950318e4211b2816c4a1005510f6226843ca0531c043af906aa04b020c0428dcb08261c44810c6fd0835407e2d6906aa03b06fc23a501b8a4e0ef280bc4a1093e00aa0e8c2d30c25072e0e881cb0191404613c823ca01f04540b4500b8e721b5a802c5f50ade41aa164c767052244541644ffd8dea1c4a6fac2910591379e0428081077937960428dd09bc31d6439e4ddda27a41aa6ecc083010206e40b34dd5835e0c126e8c4950a2d372e209843e8dc7017437190f52156371e87c800b042d370604283d90dd536fe06d80c89b7700641044d2fa0b603221bcc31506f240f20e0c1c11a5e02226dcc04d013d36de027820e9b6b0c441b78da786ae335e66b80729b47069c07488729b37016c211875b207604b26ccc25f05da0b926cac5ab041d364601a80d506e201ca6c5c25f05da42726c2c4450315360e01a836d06ae360666b80709aff3b242678ec09af3110c0a98019013d35d60d480fd02a135c629a83d09adb02ec05c85529ad7022469781c2872b038c02383949acf067488d4d5f850e357606384069ab3012408e4d57873201fa15bc397056d354607582869a9f00cc0394321a2ee075a18fc321063e167a6a2d0b3042d0bfe18d834085f30bfc17c86129a530f941cc840a99eb078c67a918c843334a410c4387870e01ea6a1c0eb05150dee1bd83609a7f0bd43094d3b8cce42fa69cc26d050d078603181e09a67070c0458d2f8cae1a2a33dc02f02be19ea696c3ef06c934a687983589a4f0a441614d2381ca407a68dc029041d34461f1903c84af19b410b418381b6060a12ac25704aa184a686c42302593406010820899eb192c863821499df01140ef4ceb87c60d9a671c3f101913386292872699bb00941084cd9867214c480284b899ab199c3bb4cc98cb219ac88d4cc78bea1b4c178431b86360c642cf4cc380de42d46584cbf8c5a407265dc6490c3532e63b4872508d91a9e0688039046a1a9a65ac0f502612ede1c283648eef04dc65842b78bb214220c1c40b0306101a158c2b10b220ada3b9c21b0ee343cc1ab46a781021a9a266c08109991dbe02e90a48edb0174869476b8bce441a3b2c0cf21f91d8e04290b68c77017c31d475b87ae43b2093c191024d1d4e0338bb68ea306448c4474f8322462a3a2c0811bc907d62f681f48e7f023c808407380b201ca037c05900dd01c602c807080eb016403a45198bd2146228ac5e90a29145e2f485168a2717a428945118bd21442220c5eb088110f62f5843c887317ac21c41438106050a10ac05d04290236040808c828b020c0a241478106051a1abc05f06ad02260408088875702141d5435580be0d521adc05f06b50d6602f83588433017410c421780ba085a10dc05d043504b602d812c8253016c094412b80b604aa1d4c0850751022e040808a854b169c15242a38b4e0a8a153c5a7054d107e2d2841e883b169420e441b8b4a106a150c5a705410eb604283ac8c37179c30d42c38bda0b0a21fc5eb087d10ee2f5843a859317b416442c78bda0b1a162c5ed058917362d085cc8833169420c461d8bce1872310c5e70c4112be2d184ae8963168c25847098eb61c22397c75b0e5d1c9e3b587508d3b1dac34e46818ed61a0200ac75300291bae3b18d1a8dab1d8c37546d38daa1b4a360c6d50d811ade36a86b68d471b5435146878daa1a1a392c7270e491c5639387148e171c9c38547018e4e1c0237bc7270ded1a1639386848e731d3c39f46f58e9e1bd2374c74f0dd11cc63a787308b071ddc2c143138eee0c4a39ac7770e711c763bb87348d8f1b1c38e468f8e8a1a3a31ec7650c791b663b286d88d231d9434845f58ee617d23b4c7710be91d463b485f48daf1dbc2fa463f8eda17d22c1c7510b050c4e36b8312802b18fc00a463d8c7a005233dc0d300b219ea658c0f300b6432a32ac3e30ca932be2d39132995717ac8af4ca98bce44d2652c5a920a532862d49024993f03a480d44bb8b5612ea110c065044118ae2f7862a8c5317bc31446258bde) (ReplayFast.packedGroup 6 0x123476e81830786101c6b8822aa11309748d380d503ce067c00746df8b8e4224151400381aa097437586df0c96000c037526f80ce079c0318fb71fa63d5a8d3c1e700ce018473380631fa638aa416c0c1017e02f40108f171dba494c1e682590ffa20b48d38612905b13b42eb86370c5e21a4416886b1fbe443c38741798c0a05e424742f78c6e184c17b848ea49f018491d8e1324763bd41b480bf016a49bc1b6924f1e2a48546a18edd20820a1a937c0671e353f4e21187de9f9b3f341b88fd29f9f0db41b78fcea4db019c0308e66a46b007c00b9234a4d70da493352699e2e3712931c01f002e047a923c06700c63d8a0bcc01f002e05e408b52458046005c22183408cb30b4c0a8434f84ba078c11a84cd011a0d3c32c9123042d0bd617a8d42a46b0b6c08f4f1d8b72176a78bc023002e16ac1a14ef58182018401183b51937326c4c84ee7852e0b3a1e1c0c1016a0f0c20341e7a476079a76ec023002e0d0c29883409c2b101c298850a879715d415141e780ce079c78e925108f63c6a0f3d2630fc20da40f3836d0796018c23d84811db6491c77943cba49e018436e80631e423b7478b848b09123bd491a9267079638549228ee6a4cf030405a84069c2b03cc0c880d3076e0f347448cc982be33220f3c0611c2a0da40f384730862384a0f3c06108f6384a0f2c1e703ca160a932c5c70b061d52931c46b24a1498624a851f0961497e24e84baa4bb007c00b8447023d496e2858509093a12fa92cc0bf016a142c29982868ecb020c3b2525785b20af292ac263001d494e25b8db6a4a30da490a524f8046005c2d583431a1d49367a981371ef505c600f801702e2047a90cc4b7243133260178cc901153ce603380631e7204d4778524b8b5a186a924c3110751491605e801f02a6400c0ac52418eae1abc15051d3a3a617326d3c013000a369a652c5b9194948fe20890849e67018c0308f32a44714cc82151df8b7a0aec8ef4f8b8a66184a71fc111083d360e1868d8288e71e2c92280bd016a07747c5923f1c7e018423992231c7911ce03280630fc21f3c91184731e761c8409a86af05460a3c15c523f818202f491f4f8ba4820aec71f80631eca490c05e80b503ba3e2c923c1370f15491615d9240a487018473552419c7e3ef406080bd248218b42335241818202f42ef923f8b72119a799c66d1e6638340318061247b04cc7114f3380c619b40308e368cdb19b409b81391da919b677681351e6504b610b866d025948ee00f8017023948e615d81dca46b04d409b8ef4a4471f840df87d49c7f48cc91180bd0182119c3c58061016a018c00f80171c7e38b415d81dd1e7a04e408e8edc9c7f488c05e80c108ce1e2c91a82bb1c7d48de4268111101d38fe05e80c108ce02d4030801f002e077471f8133023a385291ac0bd016a007c00b8135026e0aec0ee811d1de9438e871871ea467019403182b0a46314fc30d522f85de48b636987808423005c01085310a6a0842874c2db21d11e9e90e83428f4b1e9c90e87a4a447488c3c587df0fc21f6c15d87d5037e11cc39086fb24261f3a915c0bf016a0a2a914c2d1060d1e763d9879ca44f04449099225a37644ea911c5b9194a0e5c215522180ce018c0308f551ca204dc7be47998f4e1e641a887a0a43f14cc260521d80ce019490dc49d09d1486600b8021041d485e23687050e3d485606080b50815484e08890869b33064c6cc521184ba1dba31dc63b042d483e118822b241b0a5c905c2d3059d48260d48130a40f078c902c265042d480e1ab80b1042d0e4e02080d8808f011c1c9436187e20d82900c4db22c147fe06280bb03b947f62e08624a3f7098406890f8a0070b5480149ad864a167a484c0510689036606c807a91cb0b6c0c38d8501ee0562455c6d70e721442405c7390e251ef63de880b115604444d6480b821a045448447bd91ca25c40878b248f3b1e1c3ce81150f211ece40587b302221ef2405c10f021a202a8fcc065019147de3868166a3eb17c41688612a3e716bc2e350418c6e4102675cceb073d47c6021807ca3df125425751ed8ae615d48df50ed8b8246e2854c51d089a43b42be85730a2242a430d50ed889a147487691e8a3d70cbc85b467b893a19ea8f4c44d0871479e29d84970a21479619a833b0055029602680a4a3c709d42b151cb8b4e472a3a5c72f0e9547862dd91df8c6a17726a2cd4500e5477637c8705084d476e08790868cf713f425c418f831e19ea8eccfe70c39475e38084188c53118431451d59dda3b840af8e7ca3a71d5c8e8c6af2275473e15186b70ec241aa8e6c7310d65472e3588caea3931d5c3578caea38f13b425d51c582220a8c8dd91c0a3870e9421c51c18826106a8dfc41b237b0a8c8ddc6b70e0546e63188626a36f1b5c3228560a3671d3436b51b18dae1cc425751af8e72144a6dac3d51b6946b68058512a3571b5c3228564a35317b439342c38bda0b0a8cfc5270ed146761489032a333113421d46478c8e106a8cbc6450dad4086810863ea31f42e420c518b8c220c2a8c4c5a10b8e1d5c39687270aee12c2757c1611d5d461e13781f1044146168c190b5a16a446a8bec26b22c145de52a8a43065a28ca11cc5a70d5e1c9c11c82a68587148c3b39115058545be0fb81f90b3d458e30f872108dd45860f48220a2bf42ec16d809ea287)) (q (ReplayFast.packedGroup 6 0x70606781c08d1b3bd406080bf016a17646a192590816142c14384830b5641020e1c19101de1d44335868d0386071c0b182eb1a863ad2047c46b0322034c04780bf016a005c33087510cd640e434686510386071c8c6815b05d602741458d9704aa3e4a3a8c3cf1ace3f221a6c19101a603bc32d825d0c96193c33390c70ea20d441a68dc68f3b105c2cf40d781ae003c09a878a8f27192c863821a88af058c0ae8ea4848b1c9423a40d7822e115c06b834d0f41035e22b8061001e1e4c71e87830322018407780bf016a015c3ce90d9019e035c7028e4b048a0a1a3cec06500c2391c1318e5c8f27115c08b8369018202d4205806109020834735445780c2045c0078369017a02d40998e3d08ae07742408e6b084648da22bc4572429047e00780610f16047c3c981351ca91e4e08f80631ead047e3c5800f0212047c7994661818202d433044379dba3c5c06080bf016a350c203840b050e0f2482043cf833e108c09441178f26045a08fc3690dd1045e0338fb7023e019c1e787931f521e4c0078117248e04d421b479386d21ba408f4791846a022232cc27905e5115e0e9879c886f0354033806500c63d8c7ce8fcb04ba10da126c24d02fd0f3e17d922a82f705ec309437586e2370a08fc00f022e047c0848f390f150a0e29285f48423196c12e909e82e702f405a801f002e05cc32c809c823f019c031811f0322064c7ad411f86d2030405a840b022e003c09c80d30062047c346864f00dd079e24183ce82ff005c680417185fa0a0a08fc46b022e003c09c80d30386003c0ad879c8233058c6994117a4a2018403380631c4e003c08b8e3b02660464936806100ce39a4728811f0f52175427984f70f49047e033806109f239a208cc06100ce494408b8e3b1cce13b4007806100ce018c71381331ca217641088374822f0184033848b1ccd003e1b480c1016a102c007811f022e0184245923b1c11045e08b846b001e05c408f81e706d2019c030819502320b046568e0d1ca2393c1ed830d0906115c3c88e01079e05fc931479180c2015c04080cf0cca098c726445780c2019c72880631c46108c1ed80c1017e1b94363835b08ae130c26786150aaa396a08cc00f00ce018408c923b1c210f3e2448613018202d41e784068233079c08f8171001e120c3fe879306d2018c030923b1c1e381c1b584231c2e04643c847fd83ce203c08f8171001e1e4c3fe88418912184a407c449018202f403180610046007c37883b5211e108c39f885e8ffb018400f8017023a326208cc061003e005c2d485d90c66385c73286a1109a0464197832b088a219434b884083070da403180610de23274712836b1c5e120c24485d903051e4e03180610ffa1e4c7038e2f24c6176492b47fd80c20dac91d8e0e8f2702fc03080210f261ff470b9263246a0b5411447fd8c22182c2fe860f002e00842ec820920820af23c9c4230c1e0da43c9860f00c2385c72284c1246a1ff440781ff10c9045e007806500c248ec705400f80ce019408b800f24763be20c1c7910c25003e08b811f03ce49442458e15032a48ec03380631db204dc0c180d3001d3856033923b1de11e4e2ec925a8f23030405a8e14811b08d404646e9891648521a7c49d0971084637487a90eba173208bd251022e0db40b8811f00c6122c91d8ed7026e3bba08bc1e706d2047c0b8836d06de49ac08b820d88461e8208bc08f018202d4031801f002e3d4c6958ed71ec217643d4840b0b9a11ac221848b09121d5c79b86af01a6065408b879102b644ec0e187930d1a0b543278613231a08447a1417186d2008c00b8341003e005c08e817082f3018c0308195033e386a0b8c11f02e2079c0bc92511fa6110c03086dd076e0f6c1b48f17017e018c76e83cd091612247388ecd0c26065410682f51da5083603180611c0e0334017836f1dbe01947688057002e008412e834f099a08347674d3fa4560bf617e8d3e841b08cc25b820c905b1764144c369085d060e03280671df2098c7884179823e079c1b492512476120c033806112f63c5c76e84890c26122c01180171de20d0403080671c22018c76c813701a6067c23580bd076e0efc1e68f191d0602141eb802f02f23b8c0c1815502b634ca0c1c06100ce384406980bf016a015c15f82d105a60a247888d8b1dfd05e609b80d3030505c61b48f17023e079c06080b500ce018c011801702f23b741a083b7079a20b47838f551d76067c0b8840a99931adc153417180c2019c72880cd00c63d54160848b091248847be861302e2060c7b8482da4760da408f81e7018202d40318ed50846102c2458f330f41101621a8ee082f30da4011801707920d0208fc17906d2008c00f8017080a110c2228341023e3322202c17906d2030405a8405079220b4664c06700c2384c78d836d1e2920b60bc8369018202d492e8404878706e423a418381e633220bcd24f03ce11241b480c1016a018c02b8021234e023c937925103060db41b79269078620b476d8f511eba3d9c0bc80d51dba494c2468f45080e3cec01983b7079a06541a78e98905b079c7e981828787112406080b500ca018c77d8f4b1f323e840bc84230785060e03380651f3a019c0318f63249e019c0c18fa8878720b4203418383ce469c928808f08920da406080bf016a019c0109089026e3c6c6e78f8902f2) (ReplayFast.packedGroup 6 0x38ce06181dc881b10342e64c2f8a7630ba3bac77520d513461a884d08a33125c2a385189c5b07ac25f4e29889e0b7c0dc90dc9c4f04548434e25865e4142710c1151c41388e19c84be9c4316c48144e1f867a081c25f4e1d9e063c3c30c8f0c9c37417c1514e198b4216945954e158a7e44ca454c111022a22a2708c4c901e1383e2f490a483eb0b7c0fa4e0b8bce1c9c3ab870e900b000c4024e078ade1c9a702c7570b8d37fe08a8dfd883e371e8dd82a69af3168c6bc4dc38372059244cc1bf1131369e1c084eb0a09366e2dc86269af317a428f8d789b2f106c6c0c58105450b262f682c89af312548524d6b8bce359e2d68ddc9aa714946434d4da27a17326a3c5b11bb92bee2f685e915f534fe2f385e916ad34f677a8d3e91cb111447240ad81a602b269dc08123f534ce02e91349a570f948a14361833e366a046c59b06c100e601c808c9a033f3c7e648658a7a42a2429c0eb224921062228d7888831054220475b80be1d6a416c0fd2411205e28e91e68fb313bc86f412780b6049a3a2c0cd0e891f2e16882ce8bab020c0428d4d2092351c8a78d3d234a354c2c9858b0ba91ece2f88157004e05543c8c0c50f0f0ed403b47838c6247f208fc1ab023d1bbe3168f1c8dd306ac7f1469f8c5a419a34ac26f1ff11a46267820c8d1b15f421f4661810637d232dc3f30c7709c406445d5899e13ac3f4454f8bce17ac43f454d810a219c7ee8874847f08fc3e843bd8b4e17b436b423f8fda146c11f85e90b4e021404086d70dea0ef211fc5a70c02146c042823f0a62211c2f4900b0a2a42448f385390a9a212a11ecff1047908fe11f85a70c02146c44485e92016021428a909123ce14e4445854d8fd212262df8624847f08fc3e685350fb108fe28d808103fe08fc241c69f20be1a8c2d382a10af617d222bc297056510de2f490ac8753009400c820e800f001c000800d1b010d8616782d320b90d3629284ae85ef04dc92a42898ace443c2e6421587da08461388550841b369c31d42018c5e189a0f3c51d0a4e149460241d78a522b2a0e1c4571d5e3db20c1c5b70b6216d4647417189ee05c20bfc5c3093a13920bccb0d178a04544cc4173947605c627c8a84828b0cc41978a30823f04140ac40d980820e6c06c411983c6098c10a4117894a00aa078c5ad2136186a06bc4d706c1033e0f89056815b065c09b8d3b0eed029e49b894903fe24e204ec54d018e153a047c6910d29015e026809c806f076482081d6804314ac257400f899e4812001c369242a018c0108003022e003c08f803700ae3d942408f3b02721e2a02bc36900c600dc1b68f5d248a198474c81090892015c79d848f02c604e43028d850f0d015e1b4803700c60db47ae8edd248a34c403086f108920bdc1b78f67086e3d443308e99017a02d424692191e8a08d40eb82db0f9500de03180611c5500869288003023e045c007836900420db401b80570062120c23d8489091611ac03180610de2030405a861303ce3b7479b8f5f1d2a034c09c819522fe046202bc0631e2e34aa01bc36f06da11ec245806500c600dc05680a700ae04e40ca8f691ebe3d3490c8cf51e8d015e0318f3d03423cd201bc36f06da00c423d848b00c60da40328057006e3cdc7978f3f1e7a198434683db1d1e3cc404080cd04ba459c37586570d22192c03792191e5a078c11a8791021a080201bc36f06da11ec1b4806500c6015c0698139006e499c0478f5f1e923d8474a83db0d1a05cc7a78f2b04ba196c041909e811f018c03280570cc20efc74e8e911d363a5c34683db010a084474940378272034c018846b02320edc935402188f6122c031806100061bc408f8117001e0da464e8e1b1c5a05e404782cb019e008401b8dfc819f0f6c0318061016a005c330915f02e638941db83c51c320c3471480f102ba10d41d486ef028900de031806100061bc464e8117023e023c165848b08f638b40bc83db1c36120c235800f06d200dc067816301ae38bc0b8823305b61ecc6b5417180c2000c03180651c3e045c26483db193a1bc408f80bf016a05fc70e884102e2388206bc06100c6019470f80570d1a388412e91670cae1e440448e1d046605fa047c3690c1e3b740c1400381ae0da4374800f051204d408b80d706d220b40078289026a1e0c08b836f06da175406b80ef023e0da405f806500ae11ac244847b0906000c069820d1f360d3404781c2841b003c1448135041a045a001c06500ae3e147bb8f87033e0f6c211868d00063de2144c5d501ae003c08f8117102e04cc429828882db05b404f485386d201842ec86e91a020dac71c481781ae045c1b48817105b219421848178baa035c08f811700c2205c3d485d90f4211ec2118e6306d639ba40bc0d706d21e9e2e2842e8bab035c08f882d0ba91e6620984188bab0da406b811f022e003c3d38799026a008c00b8343102e48742ea842e902f01940308d01102e13243748e34902f214c08888169a0301843748e4090cb083423947a7801e04cc3ccc0d7023e045c1b48023002e21942ea87a70f3121961b4842f01ad213630d8fe920d521060f19210901f1a5410a47fda21611d23d2c47b08c11d4620582cb89062102114c209097d00860418081017e02f4030801f00421d446ff82cb04520b6c0a847518106021405a8061002e05cc8af83c51c65)))) (q (q (q (ReplayFast.packedGroup 6 0x112421c41c1832a07027ffc1fb24292ae622491b88a5f2ae4297852115952ae65f4852315712c7e7ff911e96370b548928b1e952f2a5c58d8aa0963f2af46e58b1f074a2d5a92cc1850312036c0504c21957a372c60783a51921306629e856097c7006c014834090771fec5f18c19184220ec918c3a50d1946662b98fa0a1f716ac24e90fa9fc317a49184e2da00a1adc150857b0aea37725ffcac11ef92af62099198907b20f42908523157920f65ff852f15c920ee5f18521184120e692c872683af14740eb48058e061c0435b875f1fc11fee2f585e9183908a611483391c5a20ec40280030bd220e43fd883d0b62148c7af4e2d9c5a08a419e833724f61704931528588223e82931c025082e498a716c5311c5a08a419c833d066e3de40a5814d019e442c2e192850a1207e2942d28524f538b631c9246845314c41148e2ca51b04c41584e2d888e14c489380971c5a02fc113927a845300a400e849f04513cb6655844b1e594a2e1d883eb07da3e22944c4970a76144a5a0c5eb0bd22d02943c44b16714a1605f822aa5070b5416750a7860e09a4853528189f227d26a6c5a11a992c6e2978b1aa4ff0a74167527d87e6409a93dc2d5053a00ac93cc14d059d49b616a8ee7029a0b54773926d029604c214ec29d053e00aa938c2cf0b2249c2819c5a720651f2e3e591b8a4ef17ac2f48c6aa00b1d848025127a24e0f4293ac0df081549ce134822aa4e318c4830926f84e21892936c2970b82033c15c526b8be20a5c77d85c120bb41742cf52679df609c493352698ece418c7f652678b1e189c3008e2ca4cb0e948f452638b5617c414e84a10b3d49761d28864a4b7113c2da853d0c35151e24b85470a25496628e852915bd484628e9210a4af495c29085231585495e577852f1815178627d85e095831474560524b889e41e49255253839e0c1a917d22f0c39442e14b910aa4a314f47fb470fa23a1c3a927c4e909ce0fc481e4ed78a623b5a923c5ab0a62400a8f4c5e90ece418c36b873923d215f428b5245827a10fa7a2c4151e8949062de9237852e482616a9208a46b14f428885710c3948c62f385eb18d948ae09e8ee6a44307fc899d1332311415e2f59056a43b1c9c90cc6cb05e5485627684bca42314a45775209859e052c0a680cf22154816227908aa3f708d415351f3836a41c28f3c31707652b0629385291581475e38487109f1318b47c451cf827a3de2574c5290a4a2ba28e6c5b11ebd386e70d856f0af6473a8dec7150a561da28d3cca9187946960da816495e32bc42968c88a33b169c341868720be17d42bd82a29e73113479c518f83fe27928bfc1ff13d9457e229844d1889386e2d08e1aa28716846ee514183fe278a2e4c5a10b9144d62d08d669c373d7c31f85751c3544ce2ba8e9ca24b04f4167510f8b5217c414b85bd0b3d38b6716822aa21704c415c4ac5882a2b1287ec1ff14a9415682a870ea1bf3f7460b4f9384ea3e4a86ec415182d43667ee8b20a15b47bc8eb8732a15307fc4ec50a58662391a84fc5a50e4d426e81a91eea11b044420d4e2d894238b2814c6b7205142261988fa0a0cf0cbc20c50038be2400a832c5230ed1415e2098fa0a06f0cc485b502d88a63102814c5750541402e0888ece9eab07fc7aa4ff9821e23b27f4c5850b0e13927e9c44f0c353abe2088eae9f9f130425d833d20593f368e682a69f971c94227846c9f93166c1674fa98856176a7d0c5a5231d3e6e2d28f9b0ed13e7606784569f371c049094f99a37a484a7c9c1af05e5238e0dc81b311c53e262dc86229f0b188c29c85109efb16b42f38f5e935b0c8c4d64cc9999217d255fc51f157d2a5e2918521152d3de61688ee6980b3014296852b15813016574852f18092afe2918521157d3dde08a8ece9edb06e46634ecfa3da3b3a3e5c5910f953da635a86b70e0217d42bc841c9ec717043134d819b0210727afc5a71bb939362908e4c8e47113c3914f5d8be20a5c87e4f5b889e41c27aac5e9092a147c7a7d035096122ae2f484950a3e22aa7a6c11520493d2e1918105206e0ed20e8c5f103a13d2617d81df05813d1e1f0840a9e8b114c21c4f438bce1ff279ec02707693ce62278c389e6f0b5c0904f358b42168c5a64f338c5a366a41dc00310753cc692d84c09e5f00940138231018e0ed2690c0c3018a3482796c61f206137d609e8df49d2b149474a4f2b804e007408e43fd87fa032278ec5a90c66184a78cd14120d53c5e088908c9e2b16c46254dd18a3e3742788c109027a0622787c14b030d3c0e19283b49dff17a424b85af24c93bee2e0862a9df317b42d3919c9de31074707c7010e651a36346856b0ada145c405843e8d1b1d9c70790630d193bbe7ff8dca83f307e40f584ba9dbb14e48fe4ed989e247ca76bc3390cf53b4e15a8ed1835203f40a94ecfa0d63b363ab86af0df6365a75ac58108353abe8dd841a9d4b03a42054e9da482173274dc4f50ac53a663ac85cc9d2b13d46a64e938eae17321e5c7270c7e1d5c82f83cb0b8d3a466e3841a869f13ec1a74e8fa1721072737c73b1cd31d242b04e638b6648c25dac53f1769397629f8c2a9ca3045408888b29c9b125c7074e478826372c8328418913b0454088889c9c431044710471fa0c61c7a722c01d041d38ee2c286129c73068c1834e3585020962090c5a90241) (ReplayFast.packedGroup 6 0x202e60f8c3f1f362482011cabd0bd6008c2dc85bf16aa2a8c4058b5080472af4059862f0b46008c5aa8aa31592419438a8ad3a50604f45f0843a80470b54059862f0b5249e40114ac98826437255ec0b30c5e49e416a8b430b5216e4011c2cf0046417431249358b7216fc93b8c6b15c2319c405c53b2591008e0a5862f0b1e105c011926f0a1f0ffc1fb80c88747114c49a422990163fb2059c50f045202cc63985e915c6148c9208c4118e902ce11492410a1e02cc643926d191216b461382d5188e1044227829715ce317a059c29724da02cc2f4850f04520b5455e852315922bb45698adb082216b41d18ae6957b2af47af8f7d1e292af62d08d67169d2a862d08d46894717a493441178946045a49ac4150ed21c5455e450f926a143c53e4427a25e109a49ac50f154224d405982290bd62bac56a8ae923992bae2d1852d25952b9e83587570c3e2af6892843a954324d42f585a305aa143c550852d0ed21c5459b922b19551dd62d687748a1f147c05985a31ad6143a49ac0b30a1e16b42f38935157a2b7c28f8f5e957b14b496049358a1e185405985a3153a14b458d46a38b823e72287c0b30b4249b4114850f0d463f8449a8c6d16ae18fc37e883d126524d64f785a109ea3d5450446a38a3e2bc2287d26d14b902ce3519241045249b45948c8b18ea30a42d28c8715d6148c16a8c6123d243ac28780b318911a8e14b86a324f2490449a8c7f24da320c96685a316521d9c39a854718f63de42e180cf0296442a351d241126a2b9c5a4926d259a168c5948baf0bea1a8c7ed493595e64b1492092cd0b4649b4594893518de31ac3b39063239e2af2637d241259a24d45948b598b461d9c39a92ac926b168c5948b5918de18fc37e883d12692bce92092cd0b4649b459482d5259e2bcc5778ae1092a47a40598ad6a59f0a5c92092c5259a49b454985a316521d9c83185f50d464a0c09e8abd16862ea47edc1ff1fb54b36296851f15dd4b169208c31092a4b14611926d186a168c59482d5183e47a40598c16988316846a38c408a2704f483287670e2a1cd421d92c70a254b2e0ff8e2ca59314b48d7c5a3235d4b1e22485390c554b16296851f15954b0e2d18e94a583168c6ee52bfa1be1ab28ecd25301910ff620a83fd08751d1e8ec8746a4f30b5493c4d9b8c5a366c8eb84608e5f1cbc3ec4b458a7a2d1295ec1ff13dd337609e8184851f013c66e40b38ece418c2da8cab016604f414782cea1d711342d28727235a1de48754eb5822218fc81986fd1d694aee0888cc8a5731c9c95bc6cb0cb14ad62da853d21c7438c23752b39956112c0df9162874711341d152b1889a113c48952af892a144a956c495255714f42894ae98a3a2ba284dc5e921354aa62f585e918bd4a9e0df8244a54b03840c551af8dae12548d746cd8d9a0a8a8ebc62d0d3e0fcc6cd43fda3ae109a1f5c3eb08c10fd61fa83fc99c7019c67152a3883a383c8f743bb874a0eea942c0e100fd37461d283310f321bfc39c8dd0980b0cc49424abf957e3012950c44b08dd35660c28d59030d37f60888dfca53f12e40298208a0bb17c482e51dd8822477294ec50108554a6e28086eea0cb17a483252998c8a1b3a94bc539252b11247c44629818e09c43188628a52714e434f529184f22882947c13308dd4a1e2d08d6aa4d709e4512526787d60ec2932c3e10761495e29e870ea4a309e48d95231a32e3f7a8d5c2792355437e831843aa1b317ac2f48bfaa00b113c7314fff84f22b1a7ccd259009a06227c2c32b1f4132068f284b898fb09e42b14229a48208a2610c33b0979300e0888f988e3b1c743a34bff89da42fa5a2c53b18f927964f28279144d2cc605d84669653179c2f48c9096230cac828483b8bd21c9a114c2291076386454b8b1116862d046a38b2e963735ac5a24b1190762c445958229163a2d2470c841316aa4a1c8004b11845220ec70c8b1b16622d045948c03152e2c441d287690e2a43625fac4491f092ca66018b28963708a441d8e1916622a5c5fa8297045220ec70c8a9717fe2d043b4871516352ffe588926516592fd66b58b5696632a5c5a08d47166120f608891c0907708a441d8a7517ea20f42d38c0297eb20f42d3927724ae1da43b387350e2a2fd45ff8c21027a31a614b928297ff30049288c8297eb49dc3b4872518fe3244226846c907b49dc2d392570ed21c546118c3117d60e9486f483b845220ec5288ac10b4e20f480286b714e617a43b3863f1bba1cd43ac85710ae615d42e685131f420a842768539064e07ec8fe8601098120f656085a71fc220f42b98ddc907b2b042d38fe10c7e1d6482f8fa1064e2ffc41e85750b5e31a424e8c80907b3f847af483b845220ec41e85a718062fd2640c5cd1ffe0a82628c49d0979300e2f582d50b563b9c09e8ac10ed2415c38a8327223e1124933926a97eb2fd45608297082617ac2d387690e2a4a0c09e8abd19563fb46284bf595820a5c2f585a70ed21c54941813d157a32ac5fa483da4da20f25f0c4490c4d20f614b85eb0b4e20f43b4871517c2104c6018fed027a4a0a601cf7d18052f86640883d1ef920ee41d8be0982b1124311483b907614bc2f585a705aa3b9c09e87690e2a32ac9188c1497c320ec29785eb0b4e1da438a82d51dce04f46558be0a4c706fc179483b85aa3b9c09e883aa42b)) (q (ReplayFast.packedGroup 6 0x2a02725ce4b026e3d42157c221055e07ca7a7c2d9030d3abe2e2850a9cdf1ecc3614e6b86ee0d7a6abc31107aa0d5a038c02f00e12ad629485251569343605b80c5080d29260728d56938f01141078209131f14cc25c498b938e22b40df898e91eb03941cd840b0726100c1f083d0914b127427d84ba9127010c08e487d81c207721f4c3e9063a0d9a435c6e306ae1dbe00680130edd21a643481bf03722292434c8f5036a262a30dc3df08d911462a184510c35217e10e820890b716f42ee485789ea213629285a3231215c42b78f4e8e970cb42b0874b004107f60fe8cae903b1ce486e470f8a7a0c1c13a870e903339bc28843c5878a43123f0c6330852176a3efd07108923cca3d6c51d0a4e29223d4c2d5059e1624801853520c11e8611180b282fb068c07490da82f705f40bd477580b24652373c3d506220d52239c19f1a1910868ad86ca84af1bec37341e59d5e44ea077c0d500e5005e00b80bd0182118200bc0ef0f16005c07781299e6610b200bd0ed017a02d40318061003e005c0ee811d1ba103be07781290b8a10b2094c7df0fc204a440c881d089e11ca094c8570fc211cc22787f281df030405e84670fc248ec077806300c23c2c8978fbc81df48ec06080bd08ce1f84033806500c61eb42f387a10b4216b480f87551fce04a42278ca924863f447cf8f651e42098c210887d01de067409a911b03ca095a094c7a10f5a48ec06080bd08ce217c001806700ca018c0308fd11f3e3d947358f21109a1dd443e83dd06b203bc0ce81350dc240e409447a18f5a48ec06080bd08ce018c03087a910d21e846e880bd016a48e23d4c7e100c6113c23992431eca3c8409a87a88f5b48ec40e886b017a02d403180610f5a37440ee82bb10b6224a8c0d22d1acd003e1ee81e3001d456e35d82c4a257050465542c585220b1242dcfe50eae1bec909885a9c231044212487d899e384242bc7e12256030405e846710ae007c00b87a9023a10b40888f2090bf1f8443e844f089a217a897c7ad089e1e82895c893089e21a281ad0350041390609a81331c81160e2f682910b05191e32385c6a24b019c032806321d7170c77f859b0571437e27188849eaf18c47ab4bc181362f02579c51f15e5437628f92ae9c3f14d470f4f358a3e47ba01cc0d10071214e1c088529deb14cc77a4b818bce2e026c5c5a71e691e462f887908ee3099c8c046518326362a007c4cf0ee2003a002c6990ca201bc0028216a0fb011483e4239a1ba17cc11b823924314376393863f0d96417c8fd82f2a15b0a0413f80c8a14f16fc2a58624a113045489d506580a20d027f6c0e922592d562788b549fb70c0c7ebc26d22553d5e16883048d9b1b346b34c0b8a3a149c6054f0b9e16395409a8f569cc3096413f82309c6b024471a4d4785be48ba680cd011cc2351c7364f559fae3f441b78e6a9e77163c2c8810689c313842cf4d8585b2074c6c24f158892123a77fc5c309d13bd62508205097507e60fc82309c6702e47194edb8316061c5a4c0f72289060e0c18b489c6f113c65c466d8cda38dc91e8e0c9c930a44724418183560602733c9f913ea0cac4fb4b818bd617b45c04e4d8c0a062a724c2df058938f6309915b030d38ae02984b883db166c0f6929e9b7700946dd4e199dea061c0c5879101ee014403b83170055382e2d08e0a9c2b0ecc24f8317097d37466e88ef31c2604dc76d4dd19ba238ac09c8f3a9ba304cc09a8e3c8f2300a4012879102b135ae2d38e189acf0b7c1784d4786d6399a63fc5c318ce167a63dc03100e131d614882c298df04042cf4c678532319a636c5a11dfd319e14d802a989f000c3eb488584e60882426c5ad109921f6442887d089621aa164c5a70591313609c8e4898834ac448d84531229248e491844b1231001e02f8006986b014408e4c2d8b7a2f7a602c4451e392ff607c80fb0b3d1c8e088872297bf0a6c1594bc1888e35c25d7c2df1c29239604881868397072c064809111c92d5e16f89f096ab149c2e44b51857a4a325a4c5af18992cde136862496370e8428b4b0f89ee2c3a579c4950a212bc614b9279016618dc0e982d5060e09a411590a7003604746c24023a4da008c577cfe125852bae2f492c295cf170c2734ad38b621722562c5e70bd230ca55ec41308222e82289c3310a25008e14b80228a6f07fc4ef44d18a7613421d1c72d1cd1008e0118ac5157e14dc59482d515ce2af45648b290b460e8c6e88ad28747303c1d18bf295cf2ca42d182d5182e30d41d18c1e958b008c9208b29259a168c16a8ac5189e32441d18c6a958b02cc9668ae714ea2b245758c17158a0fec5e74aeda1be1d9a575cb29259a168c16a83a2884f16d4213861a95cf02cc9668c53186a104456283fb17bd2b8e916861c958716ec5614ac5865e13dc8564ac38c6610a427f85da8d7316d422984150d72186a49ac2d502960b3a289c32f1781008e0118abf0a2616e449a8ac90b7249dc2df85a315a62b0c6e88a4a95872fac61683a51c99144e0118ac50a6e144c5668aef1ba22b0a289cac5004614dc56485eb157e168c16a8ad3092a144c7734ad3986242246054ac580462afc29b9277183e2af661f8c0517f914de16a80b3088a17c429b8f1c8047170401192410bd64b342d1876720c62b24059862f15a524862098ac48047008c92092cd24ee) (ReplayFast.packedGroup 6 0x3a1c741825106fe1d4208cc66f2156001c73c818d0186495408c80d51cee39ec10cc2431aa1004e0038e7907d2086c0698e75034a39c40d38e891cfe004c74180c5016e4644743401389920dbc21187730026086210dc3e9000e39e40c6821b1d0613241b7886b04c639fa10dc0071cf20fa40c6821b1d0a021496e82f700023a3473f82630eda130c89442f784363a1417b8e8907d20314743869923060de47404699810a001c73c864f1a6639fa1f4c0a905ee3a241ed8e8307ae3a1410dc21b1d0d0bde0038e79031a06b40d38e711cfe0bdc73a439187ae0fa4742434986fe3b92079c0d500df4b7c6fd4047834a068c7388cb11ce5001e96292df008e3a347388dfb0002001c03740479ce2030c0f8804721be3a0c96f8dfb026e39d40d181a722123a240798472800f001c74340f38ce21b940f8822121be130c26c8e831d160f6c1b7835880df39d473f81a71d12068c73981f1008e3a3465883df04ce19bc1a4830901aa1dc2003cdfb026e01bc7468007072101be6fd813707b201bc01980f31ced01be09b80d3031a1a64037800921691a660008059031a034c97390cc808f030c11084d91d16437c74184c3031a02dc74380471bf60dbc34c8e8907b64b14738842325b60d6234cc1ad034e39c40038e74808f3a2c0ef8047008a314491688c88723330c74540019d0e000480a8e74800304dc7388e7d25a6031434c80011d1604dc7388e7d0bb2441474180d3031a016473f8267035239cc04190f921ea2edc217836907224b2c1ab5105870a10ba5dbc4c3099e2edc7415015a20a000673e80011d0d1a661ec8e8680030f640008e79202a4b221ecc3dd07b23a0c742821b86fe3252000c4c704ca063410d8e71034a39d4069800106d20dbc1b88e8306be3a0210dc265031a04dc73a81a3034e39cc7448e7f0106086c3b6869901aa45e43b8c7711cf5405609b8e751cfa4054743435988460d6280ad015220b3a2c06280b721c30e5c8c95015816e030c2ae90151cf5330e06280c309b21542006c00d06b61166261918681e7001c7458dfb01a6030c0f4920122c23a0c26184d91d1a0f746c191051d01001e0798e8d1bf6034c0c680071cee00cc661806f1ce6192c0d586671d124ac42118e831d0e138c1bf9128800f03cc7468dfb01a639fc8c28e8306de001c03a8e890c9606ac33387771ce503ce9708dfb01a603cc73981ab1cfe3a24069818d21c20c243b842e781a60bb422c82e6a30b030c2719160800f034c0c680b701860dbc21183db000e097c73d8243050d03ce9738dfb01e63a0c1ee834881e703cc9738dfb06920f64742831d031a03146fd91851d020ddc81e434981e6020c0c68348a5cf099c73f52e59cfe4b8e12f82671cf63a3407583e722d5078607381e0a5c3157473d52df94923a1a096c009001604b2637c0ff18dd4b761bf8e86a5b71b8481c812aa5b311ec74352d7857e056c0a84bd784ba2f5c73d52d59cfa4b4e1568e78a1ff0c6c87f52d1a59239f2967c39b00fd451e8a392cd85f639f2965c30d1d014b261568e70a58b0ab473e4e51832639fa6a2c55d1d1500062638e510002002c6a251d580ce368c2a581a707de1204233511985b602440c54a998bd24b120b0c16123a9254652e82df141d2356069911891a725e44884897912e234c4ab811112a1234e086810f1531225e46a8897022a234a962c5eb0bda2df2926d24d1c9d4ac609b812a87e30fc486f84e300520d9a8cac42d1b553fe602685ab062e4652728c265236926be2d482bd1a0d25ce45b88c1022a22521aac5a9057a32b2008c01106a922b645689af022225ca4bcce511ff225e2513d2b1128f251c0df81b51279251e51381b3128d4ac646388bb03722252854c9f3215228a2957c2d902354ab6071807ea2db01448b644a38a42128a94fc377097149e62f48aa0a4db021c08a816aa4d3045481952438366106e3b4868502c9070e209810f0835057e0e1815ea483043470d523d888a1a6a91dc2bd056948e684385a5217122ae2d188aaa00f14d480352358b22166c27250098a524022366c2910d9948be0dc921ca45b39dc2558e809f9f14c47e7522b8a6212e28e7c2db239d1a6e2f7869aa4430b4c1835219859a167a8fdc5e90a3a450a3a5c4f70e952b8e16f8ae31acd47be14a810b054547a62d591e89d37149474d518fa2d6139a68dc0531a360d0a53cd18f14f147a6127820aa3b315fc15050fd93be16ac87e51d78b5616a428551cfa15a47628e6c52d2441470e0e9848ea32b0f1c1a25189879a36e28adc0e704b1426e28f909a988326cc0888976924731044918928a0bb170c15c47cb834e068c3e54f57a3ae3ccc34f82d10c623d5a7edc2cd0dd241727abcfdb1ead44be29c86249c0b42dc70250c58bd618fa85dc53309753f5e1f98fd6a0c306ac16744d189e613427f6c29305451a9e176825f0d4d36de0f48db69fa311140a94f65809642ea74fc415238505867b281611d3d3e7e29884c09ed709c47f64f6582c63a7a3b9c4c904c61dca348c3dd0d211df604e855107e6189a324c271046115ae2f4851d0efa1ce428892350ad619223bec77d0dae15a430e4ee587c60d92755c4f5213501ee688801d00f5057e7438ee502be3bca74fceab02ba3a7a0b0c1611ed52a065408a8509de2a2a7a8ca8522fe281a540c4f509e2))) (q (q (ReplayFast.packedGroup 6 0x426384c91d1a3a0c1368ce2816302c43f380b109da4492058c18d1d1a000405882b71cf102c6000916b07a6071c74183e107ca4b947428e8925be37ec042836f043602c432041c784d6071a0f9c1f304410ade881826525be37ec00080c707a603fc12d829d8ea63a0a12dc36f041903fe96f80fe831b00040094151831a0542126c38909b643cc1b24197800203ac8b5418d857e366203ac13725a1001603a80e51bf6065c73d8e8b07ce39f4126818d1cf2097473a80f3001a000412d84c309ae3a0c74383970bb2142c002820d06da3a0425b8e7703c6085c863864b231a04dc0544005801a0014744801f22ea39c212dce8b1cfa0adc743418d817213642aa82ad031a39c203ac3e70002096c0cb8e7b04ba3a2c73e824d1cea03cc1f3800d00023a1c1cb85d90816142423d84c309ae3a247418005032a01d421180a884b739e413991f8849b3a1c07483e721c1065e74583e719a23334075826d0256101c09681439cfa03ac6a182fd0a6a0a1a096c4070886102a083cd431cfe0bac8bd40ff816237ea06bc00d01ad02c60698e7501e639ec00083671cf902a60988e70800b0f6c74183810009004e0758012803f39d46fd813701fe007c73d80671d060f5474280a90162019473c8e7d017e02d41e98cd1199a33d473b8287049a094469e847f0782102207fc00101fe09b4446401f80ca007a07fce751bf639ec3a78e79031a4b641e9800108cd03b6139801f8e9e39e2006c02709c23a0c00683d307d100360068e8900020f94174400d820e39e4012800d01e639ec135814309860882006ce7f001a138474180ed01fe39c40cf8423003e39cc081825b222e065c74682b50b821864436400d89c23a0c07680ff1ce211cc33886e5020e39e40cf842304b604b40069116825b007c739810519a233340798e7b04d60abc2618142820f041c73d84e11d060a7474684cf04d203fc738819f0846096c0768143025a445a14ec1071cf603fc738819f09c23a0c211825b01da09b41c89117032f009c0cb4271899e01d2083c0f301fe39c40cf84e11d06108c12d802700ea133c7468107032f02148d08e84820f03fc738825b033e138466d8e8280eb1b8c3b7835a803f39fc00f80751cf5007e0cb8e8d003e0004136865f032e0f9c746407584e203cc03a8e79004a0a7417a8106853b03fc738801f00020f4c06480e501d237ec3a78e7484e309c40cbc29d1cf603cc0cb429d84d20a72174c7a51d0d065e2708e8307ba03fc738819704b6020c03a85cb1cf10a762708e8307ba01d473c84cf01fe39c40cb808304b61db40a1c4e11d0603fc73880ed003e000406580c907ca0f8474483611d0901d6137829d01fe04f479d807501e639ec13592df1a860a6c15a8dfb05f6034c73a407580ea3a2c26c84e11d063a341ee80ff1ce2065c041825b01da007c000911708463a241378143111a39ea0a1ce7f00ea3a2c26c8e8d09c23a0c1ee868f020f138474180ff1ce2020c0cb80ed04b6445c74384231d12016c331830922ce19d432882e5028639d4175815b0a1901d673f813d09c23a0c07f8e71003e0004276810704e60e4417483d3019203a403a80e51cea192c66a8dfa85d303fc270813d09da041c13983911ce2065c0418e8300b6096c07680010cc6185c184903908e63a241f982e90c2a11a2174c2e90d1f0afc4ba41079e7648d42728599020d13861f184e08433086474544e1804e4b7481e41c780021d4a07fc0ff038e09c61388e8c838f03fc0e382691cf50d9e17d91131d0d071e96a802706ce0f7474181c71a890d9e079801906ce37ec2ae8d231d150d9e27080fd1ce6020c12d80ff018e009c1b38e830b97133c3b6436786ce40f426183692369138607e8e73033239fa1f4c3d5076a3a121c8c01f0002032c89640ff81fa03fc012831d8462482c11542f5857e08c203ac0e901ca39d46fd813706de01d214ec0250441096e12d92e71d19096e12d80250462096c00f82f5004e00640128cd1199a0a7418e8221070b1374270431d84b60094082920e85ef482c06742f5803e39e4173c2651d1a00041f38bd68437068473f4219870a3a1a0e3c3811a21064613680c905160fcc876418d8c2a39d40c88e7b000204dc73f92e305cd035e000813080df09a410c4047a28e39d2009c26d2259001e1368550800b0f6c0028e82800301bc0008e7e800b0f7c1eb8e8d01ae3a12000c0131d16001c73c818d018a02dc0618263008e39c40d481ad034a39cc7448e750106034c00080051cf6086c17a8689038d0bd60038e7900ba063489b86eb1d0a0f7c1ed8e8d1d060e0406bc31d01ad086e1758d42800b00040238e71034a39d406980131d16063406280b705da00140e3c1c708d6102c095c3971d0d001600080471ce2069473a80d3035239cc04181ad1d12001c73c826300ba0634344868f0dd600141ed84c307223a0a000c0471ce2069473a80d3035239cc04181ad1d12001c73c826300263a2c02e818d19a2332c6678ccd00023a1c7468e7d0bb2441474183db0dd61a940958e7b0bca14a48db412b872e343406280b70816030c17a8d390a6a0b2a023c0131d16031405b80471d0e04dc1cb8119a32639d2023c0071cf2098c0c680c5016e030c6688ccd0232172c023812b1ce639d40d580d30e9e3a2467a8e7b084639f473b8d5105ea) (ReplayFast.packedGroup 6 0x49c206dc0db1b71198e2d085a7168505b606d816c80b7016c0ce866286cf16342cd859306cd1dc61988e04881b103484545418b5e2d5213bc2770a82158a3b7c2750acd1db6227907a8ec702cc3adc53520051d4e27f91e08ea3149c2b04747893a486c6e684e4827f0aec09f46eb9e560ed2373c4430d351b962e08ee7052e3b4a371c14115d91b8688e85c68d4f042466e46a58366359a101c5a50405191e08786468d330c9c33d468f888a470a344c53503a119d6294863e8ce316ac7c5466f89f6477a335c51d24ad199608a841e8cbf04540b246558a7a14fc6464651991e14ec648464187ce102a31dc5a30b4a2f12252c4a504610e8e292853d07463cd22e5c7470ac114467e687d884530e9411485108ab716948104303860646e2270c5a70dae17d439886b709c1143629681ff0e5a1abc270d1d90961133e2d392ba8993472480f44c78b4e3ad2239c2df1951119e2f38f9a88b304340888988880f16fc22d85490c450fa619c8f9e860718c418283031fae18920a2c14507d2291a1f6c0511e560d0a18fc31f20790fa68bb8145065628ea0a2c14522ed0f6645683d9021e045447343d99216043459340a381b6028a1e3c63723e90eae29e90dc872316fc313438f86da335c373437b8c7e15dc257409f86624a8a024c049013d0d9e18f836286cb11348714361889a458c21d40478b0a162c023435b808a01f2192d01709790bf619283b285eb14ac28f8bfa85d3147c8d742e794e6125453740fd9ef203f48c382b880430cc401042b78aee3fd214ec49d09fa3082138c2db0309096e2938f84848f033c82e421b8ade353210cc5b10b5e30ea106c5b114bd080e0879020838f071c4d5810d1645071e087811112d9065e0d5815882a30a5c88341438b1e167415a413f8c6e0b6482d412d8b7a04ae41682b4801f0194007411981d64062083c115244a107a07fc51d251103ce29984be81db0c9c1d08bc081af14e48f140cb88220cc420c40b18a6a02ca057c5eb0b4a2c7a054c59b0b1a0aca03ac11b0cd9007e1e391e6801b058c353400985b20c1a002c6031c99000600080eb0009000673d800104be39fa000c001001239e406b8e71000a4b7c6fd80e901d639d43a78e7a8013002474181f10caa3a2c00690df1d19003600280eb25c1002606b8e71000a4b7c1ee83db01d23a3400f8e88800339fc002800101d639ea000c075010639cc00480d71ce2067400292df1bf6003400080e91cea04dc176911b1a6e19bc0ad830902a101d606b8e71033a001406592df1bf6016437590f90d1219ac06b8e71033a001406592df1bf60164006800101d203ac73a8e7b0eee0bb43288e7325ae2352007c1e921fd00160028e8300ce00041f1863b016203fc0578e85010a003c0028e830162130c772400f8152003c03a8e7904ba03cc3b640b19d1a0014741800f07023512057c00520923a0a054ce8701ae39c41e980051d06019c00792df1bf600041ec8e8d01523a241eb8e8506fe436c076811881530f6474680d71ce2001474192df06fe007c8ea9128800b00340008005015e02a2002c0751cf2001496f8dfb001e097405880f3041a0da407fc00d0002394473a81311ce2067c64f8e888163003400080a9826202a2002c4cf0992001474640a9801e01d473c825d25be37ec0798e710152130c0588e8d000a096c1ed8e890ab6007a058d2df1bf6003c03a8e791ce20974079869107ba09c41b484231d0e3a2423d90188153003c03a8e7904ba03cc0548e8d099e0f743f4876c8153003c03a8e7904ba4b7c6fd800509921d8c10a8e8480eb09bc03a408f891610ca03ac0650002436c742808f00ea3a0a047c06500022e1a03ac065000201d44398e8880eb003c96f8dfb011e0da41b780051d0e3a3410d826106220f5404280f325be37ec02c90f921ea01d43ad92d080eb0984079808525be37ec02c8665071e370432584c322c239dc8c680a900ea39d2054c48b0a76100c1db83aa811f0f540428065001e03cc96f8dfb011e00147468261043619043ba84c30066458473b408f801e4b7c6fd800101920f9c74684c504c2086c3b1400f9cf6003c1f180011b11003e0588e8b19a23334007812b080e04b41348142808f14d4820400f9d06031c007828b01fe011c73c92df1bf64b3473a80d307a6031c0608059001a000444683e105ce3a247428195010a43e487a875b0151011e6f880b101fe0f4c0638e8b230e011c96f8dfb01a61844306800d0002087403a8d831d020e341e484031fa23de419f84b71cc1003e74180b101fe0f4c06380c11d164b7c6fd800119a200146a1888d07c23a341438e891d0a0b5c007803500663a0473b838d096e0944090850a801f350c0838e79001e01bc73b400fa40e023c00741078622071c1ad86e122f2086c9738106801f0c441198cd103c6003c10183690952142c1238f3681ff116473c84c301623a2c07f813f1d1a133c74181972186214c23183e3050a04b46b840ff88b239e426180b11d1603fc69c82871d1a031c2678e8306f6065c28390c310a604b429883d0832f02c410c40ff84fe02c422c80ff1cf1063629d8a9081ff00040028e8d099e0a72058d2df1bf602c4261818d1cf2065c8be80ff1cee00cc1f18e83098a0dbc746807307da0fcc3258e851d121b6c37381c79cfa108c964418d8162)) (q (ReplayFast.packedGroup 6 0x319a0e5c00303950fd600183f49613000c93f4b0780063f3a55ac00323c926660018dbe91f7000c697488d8006368a41dc0031119032600180c88c77000c7f5402b800600aa21cc13d1a8105e65198a1d107610e4587862d0c7605e4292893f147206e43e7865fa0e211247b14179907610e43f5863b0f9e2f644cc8b0d02f206e447d86830c7e197c55a8ab1827a483247dc6fd210e2f2a342cdc7242510e641d8b0f0c5a16a43f5863b160e10e422186890f9e14943b487010d0a23ec45e87cf0366043c0b59087161208e455848fb8f9e227c4ca8f9b12cd10e621c8b0691bf045408788de887318ec3e785250ed21c0447d8331177610e451b4bbba0a22f32583c62d0b521fac5868b070a36149c55a81d108862ef2583c7cf11fe3e6c5e54a3b83660bca41dcb0f160e16a43f5862d0ec628ec292842b0dde13b447d83311076415c5e84b07961e1fac627863b179123ee3e78bbb160e3e6c47d4bc98bde0b54602851b0f9e1da438a85a9088a18b470785ef05aa301428d87cf1e6611245e484111dce1a7c09e8539087646bc5e94bc997762f3421c8bc8989f1fac2f782d5180a146c6274e4b874a22aa5e7c1b90ffb149c3fe4b0f8c762f745e78525147e16c43e78f5f161e17225e7c7cf179d383e3448022979f3a545e74bdd97ba2c3480588fe8fd728cc3f58a0a98df149c65c4c4f8f9e2f2c47f8bfb9f362c325edc535208505f6001809b21d22f040be8188978f3e842b9914295e716fc8dc4ae78a6a3cda41dc3310a4a42dc390874908da4a5c3a847f38c9218923f7c2db01362f040c483a124891fae4fa8a35244e22f23f3c51d17b510e61d2833108261e6437f86f90e72418c579929708711f965fd8e928fb716bc2e447d78e923082289cbc70a262f72177c55d05dd032e0108e0f01951f5632c929918411f3e2f48a3c8f1741fc23a46e1844a111c04d85cb06320c8c6b845cb800649ea268c21d15cd0a26637813080070a2400182bb24650d3624b84d085131fbc3e7878b20161f6a060c63705b2440205fc527051102f609b81331931019e2f585c880cb10a484040639c1e0d32030c4f10dc1005e208841c8007000c3eb80171ce6018421487ee80c3018c00180610fce39cc3f784ff0fad018e033806300ca43ac03087e6816b16ac299848c80c339dc3f287eb10761bbc03080bf098603042aa80bd016a16f462787f30fc214fc27781dd1f1d018605f80b505161fac41d86ef0faa018c030878b0fe6392c2d9853f09de149417685ca907739cc3f747eb9cee1f9427687eb0a4a168c29d883b1cd139de73980031cee1f5c28087ee9cef39cc3f78c4f00ce01841cf8339016a03042048e758b7a1f82739d2330b8a0af2370c5af0dc139c6293886a9cc3149496046e18a3a14ec3704e5185b6026c29a82589c9b0b6c2998c04891318bc24447718a561dc271ac52b092640d2716c42f1e15386628e853b0ac123960e788e494f3461c22b47d986a23f5236cc7d9054615ec2c08e8e8ccb041492c41e9894207a425d435994f227fa0b9c605030905c60b884f502e505c60b88a3e86870d0c1a0853124bd0a96332811505490936126835a833f067c21192db06b119a604080851d4515ae29e856a866719a436c83329c0b0e94852418d8a7e06326e0c05f07ba43da5cdc4151735271e28e8e0a88d311a423044df8c5e429a126c04503be02e48b0909503d2093426c84dd138d09366e0824d09bd370602281df017245840f48dc1041d137e02281df0172458484a81e909be271a234c4690c5e18926fdc9a7154226726f8c9ed04f228ba6f0cd43018e19526e6c5e70bda2e2a6e1c5a7022a33226e0c4fd02fd36d605b80c50815369e8168c769b333b646f080fe9b1345d415c4d83a57a28226a8c6251fae189a32ac0eb0815194632a86509a8b18c40044d41a0a6370a1b9c09b0a6a449a12bd05104ae0dca69ec605214e143a69cc5270ecd108609e84209a6f168c84d4d33822231021e5c5a1079523d684a88f49a4713f492f4cdd8e4206fc66e4ce3893a03ca66ecbe108dd108621082f0936b087c15c49798a3a2812469c97911a626d40868b2c99b747443654c819dea3202470c381253d23760a092bf2275071e0e38905022a238244dd1731136237266bc0e5259d33560d78f14988348948e048eb91d63104087810d165523ae48788b1022a23aa668c5ed1a99333e7ac8f4109563d4a587c4f5161d333627a91329997043410185812065330e77b8e411e7d32c62d285a715f932462d285a713f1323e0d986cc991b14745f4429b8b360a6c64044cd81a21332580cb4712e206e458048ef820e252a44dc8ef12fe044444d48ef822a04344774c7d9a82281261dc5250a3a24b20fac1fb03e905760ae8d66854b46ec1524c218a5231f25fdc52b206d03f614d80fc86b30f6c1ac4bd78b6a3f4a5dbc2d924a52e1e28e92aa96ab0b6471a47a58be21e92011c4a9004518a60618628963f0f5492443678b0e0d9a347c6370d1d011e2218046819b06948894071819a01c21e2c3e10789060e2e28182880f18bc2034aed8352428a485c5ef0b16164c04e84e9209201da473c0df231123566d3850a915b018483e468d8bd61a32439c2d71cc121ae2d38e2c90a714a48d547d98b4a3da23d2c5fd1c311dde06a8db4830716b40c1477385a2) (ReplayFast.packedGroup 6 0x3bd414d90fb1a662f3214dce8109da0a6c20141ed841207b4744414389da08742e086311d0e43b40a182d71db1050e6dd820903da050a10ec5c10c0214cc3138dbb212e08245868143843a3622080c49d0b8217bc2d584ed1dae48ac2688337043a2f24104802b0202050c15e83c917b52016740849d020e17042e284ed0032014c02284b92456180430786270c4a429c2a48403073e44e4204888d060e0fc405b8b50854b2a641528a050a3a242a152c86b100a0a94476c527191913c6025804f031513260af8e810b561274264829d020e17bc2768c51066a2f24193925f0a62183c306851b2176105c81581051f323b9c54c84f1153223b4485cbc713f123b65e39241228616c44d444f19542230a268c49d24360c5492744c99d0213b492f853118a22f8c300849d2176041c853822a8867458415c440f8b823204312827305710df628e8a3c863f111431b9058848f14cc820417f8a3a149c6044107820e057e47685e90a3a13c45508a64820f041c18f817e820f05fc74082470cf6014c2d58335161a1274276815f0b8a0df415e843318ce0c9c76b81fb020e0ecc03b4107979241042078105088a3de4083901f0eae1bec20c89f90992283a219c67b00a612742d5820903d21344485843286fb170c0bf8e81048e19ec0298a1b156a13b41be8e810cf63a0419a8d3f0716264a69fcb0d1d0212742e185ab179234ce08082b4943719ec19a8053161a170c27681e90565091e0bf8e8102be17149408ed3048e0af450d851b0c1a183c29885331dee074c7b28eda94373b4c0bf8e81093a16ac27684b900a6286c84e8d3f0681286e74085c5048e0af4769815f0b56110c1e38d32848f4a04740849d09da091c50d84b8848f3b4c0bf835b1d0212742d585c5048e0c6469fcf5d1a674a0427c8a0b946628dc6998a0a848f014c58685c309da0b045e480fb048e003c0808e2c848f170c927417f9d0212742e1815f0b561714276925f18a242ec2fc817f057a35b414e8335161a1d1c0e68289048d1d1e628838b0e8d03ee07d8c3482ff3a042768c51064e497c298860f0c1a17e428d849d217616ac69f829d066a2f245868ed1156a40ac0828f99059e05fa50dc51b14353bde27c9241127d3b4e27c88bc8e8f497c306860118a2123c1bb87469da3170c744c21d056535b674084ed24be34fe28d9281143713e47be8a4082bf057c50d48b3805222ca67dc58d0b360ad407a813101863a2250dc4f1151a29ec53285e70ab123b62788a8891c317a454848b3804e007484b85331d69227e05c8db889cf02e406384088867170c321828920b90c7e0fd851b10d64a1c69f417fa50e041a0afce81093a17142768ed309ce14cc25c909502be3b5c47084091ada05fa0afc4ed093a42ec103853309723bd476985c30b5636d4201840b079a0f2419b80e9161a00ac809843313262f245fe8289063e041447682711ba2057c7aa889e89cf13b47408ed3093a170c2d58a1b1dae3b4428d85f90c1a183c20480b9016e35b407480e501be139c0bf837f06ee12f41448cfb031637444594ed9881203a489c83069da70f8c1f3817e9da3286c24e85c309da497c25c88e10676217c90d4a1b89da100c298925f093a48ac029820909a235b43204107941229744a7810714350a9615284189d6b13b455a8bbd09713a26250822101510a962098411165e16042098411054a26da1bec37d049a486a69fcd3f1d11249e4c581b30372249a751c93f1eee28ca74ac5c1019e3a12749c5c108ba189a747c1150ab533562f68cd483e7050c0f94da79b4e3152746d14113f92cc605b8b309d170a5c48c44318b8a10c248ccf791da2091a488d0b30ef123b68158dd1124522ce94388b282570a5c09548b3923224444768e2111650bde14b8457025704ac17b408d905a0232744caa116753a0627a8e809d0f43b41f9878298ff31fc3734e858c5e0a5c7b182b908ba20b40988025241d3a0e29390c49d03298c2d88a550b8a23248738e7f9e2e29ba73ec29705aa39ee773882d057139e61f98bca8a97152c2a480c88ab3113c2d090310ab21c9a73bc5e7212532262f385e9191133562f48b8289cf170c2738eff06ba154a2acc559249505f6223817c8ed7331c66a876a9ce70b6c734c09b088e061a6e3c63703a600226dfc5251c15207629e881c8fdf111c3f74da3a2de08ba6a8c297035a06ac17b82b89a8b3b4415c4d418b4646c269ec5c121da3f6c3c14d2fa3ee10fa640c77d0c491cae395873521b9045e2df81170b3d313e05c8d5c97bb18c4640499b84da0c1a4cad1570311259e313927d0c49237e084865a8fd70a5c773882d2475196e8748f931ca105e632d81790fd60aec627465b8cb628ca41dc5c11ef243b407e845d02a5196e3f581790cb6237c4b3883a8407104410149678c621d8c2c48585126a46e4312800301d62eda46fc4030cb72f743f581790cb620ee2858171085e046c41d88df1e4520ee4cd8967132a265c44f85b11e2d196e01181d31a8a09fc217868f08ba20ea001c0030cb532060018d5098ff000c69e4c678006320214dc0030535313e0018f568607000c181432580060c9208bc003022d2f6600190da979b000c87f40138006004a0c8c00303212f2e00191ce9793000c63f4bbd8006405a5ddc0031ed52c3e00190ac8a1f000c2874b0d8006))))) (q (q (q (q (ReplayFast.packedGroup 6 0x127419282d7050209fc0798be3097a08c43c190ed03220a5c83044bd80aa040413a8fe11a9a171447689791f06402c458432580aa08bc1928ac10f0614e47458275020223c47a74325864a08be02a85c5045e14cc13f8509230e42ec0fc859b0b1a35147bc43418c6217043c1826d0ef90c662e08c80845f01542e2927317c6128425e40558b56015424e822f05b2227c299825901e6025418ac5c317c60d0418c83151eba25d432484ea913f08bc44f86310f0643b40048bb70392000a44fcac1045e04046e3848781663232117c055093a16ac117853305ae0964079804d17c60d0444f83191eb90c967458ac102023232117c0551d163bda07ece1500ed028e5ef9175056101562018dc70b8a08bc243811b00aa14cc2fc85ab097a16642c68da280ab183c2998637060e028c0ea8509097a01fc2c6805501fa0c92243c22f17321302117cdc717c616ac1178533090e227a117c22f0c1e2f8c31b8307045607546ae422f97c616ac827822f078e3de470b8fd0890f18dc16883c7090e0c1a181c5c106053e3e19d83350b953e1628e8f849f172bec2e44f8795822a642e44f858a4e2da27c1c1151d9b47b476685c69efb15e46a64f73822a0f2a7b3c5270b8e1d642d085c91d063d9a6b6cd6d14093dae27e8c509333038c12c48418c620c1c81f87cb1331036e29985ab078e0b5c06d81cd03aa03cc4208fc89ed311248424c0d8b421c9c70585e918193d9e2f689829ecb11740644f618c22096276cc1ab01912e7e560890b1db114be20c852f1c162e7a264c4c90e4d012602480b904613d7e6a2920a913f21cc44f8230973f2e7c7ef8ace9eb30e5c3474ef7958224ca74fc8cd01fe232a643c951144112f628484bc91b3147446c4c618a623bda603cc4918c2321c74f8c069b1314746c44bd9a19e2f627abc53905d13d562e080c3190124ce08089329e2b11ec10041178bde045a4eec75113b91cae3959260941b283c50a8f1514190a368978b1a8097012c14647f38bde45bc3f94f538c62429a7a7c5a1236508a624b814104513d1e2098411136d38d61988e3484c31e2413088a09e8342541e84f3f926e3f7c49e4373888e0dca79dc52924a1354e28e8d529e7341a48ed4f378a3a14ec58d4ef78f3a12fa397c72f0c7d144e77b85129e270e943464f0b8b820ad48ba86269de33fec3124e5f82aa06ac313479d86361e72717c1011a9905960d981648f1706fc3c54e17818608aa010c3311de2008211ec0870479330e6618e2f1c2d397672f8f8302723c4a5ecc6110c1e0f446da80e517b130ce7a383d08143265405080b702b130be617853d1cb930be6178c329977179c65d4ef79dee3c2c6144f1589ea1f92785c32b065e301a77bc32d065e2faa76fc6330bbd13e627c8d4c91f3249c47c4c63a2ba318a732c50b1cc939b683686549ccb05c43504cc3998604e409b8ede9c833e1c73281371ec1063e7368f671f1a3b2c7b98137031d33ee24e8cfa9c5f390471748b1916202fc45048d98a5223620ecc0b90186076276cce0b14b93b4e1f18654805f00c401780009abf03ac6af4c8b989231842298c8a9da3039403f4e899d123eba755c4fb23c13a4e07484089d1339541b68fb68e6340fc75244af8b4a1b5c398832f095e15f47d042578656095a0aece4902ba44ea740c5c706f71d5c3ac872d06f51fbe2928c728acf0cac3e742618a4e1d4423a846d0ace186c130819521791e668e0879902121fba716c5910fe52e662e28508872b0e4c1ca8258957b2af45cc4e0f8a3a1c9a6d3cab501e536262928a829adb14746364d3f872e142a44ec07f072647c49524459913a11644794c6d8bd235323b7c76f1ca1238e2088c6c9133238c44c474b8b461d2a2c1c5a70b0534ce2238e0e91cb0b5c47242b78ade0ada583c143160d1e962fd87a48cd318bc7494143893e050a021c0830cd1010685780190f6617f42fd85f10082010c4ca42398b4e08e2371c5ed0dc52c6e2f491ac825b0aec096437b8b460dea40cc0592199027e295809e8e97147c75545f38a3a2062114c52104510e3e01a838e85d317a417442b78be60ada348c52b0e9509961328690954f17b48e5434d8b6e0d324b7cb1b1781226644c896e813341445534051803a0264028912693a32a646a6493391e23532323c5790bd22b144e88647126532365c08d4c98ff1d74322912f1841319e13c9154973710b47df4b9997362e62478c1010bda15bc2bc85e9130a2dc432388f09813074c2228d8501ee3d3a5edc4e720dd199630685f90b3e2ff433247ef864e1fba146c24f05192f1e20a84530dc52d4694889de956f2bcc22e84df0c75286e79c8da6830306042304993984e3ddc4e64941928214844a542098c6e16fc3b991b91fb618920f4c1e90411242e2648bc6900b14742948ab6899315e420c42a59f4215f48d6421da01227520f7c5ed0bd22aa20f6c2db0ce1057e2d885af1669050e19b922a825711e418341079b76425c104841703dd04060af84c903f6041c2e085ef1d0216ac2e284ed093a0404317840709be3a4c06482890286087425c832703da31fc14d82bd056204ac0e582a485372c3c0ea82d7060d07b66dd9097082e2f220a1c4c91d02081c083810109be006c11541019d02127426481070b8217bc2d585c509da10b44028101043a12e40a182bd03da) (ReplayFast.packedGroup 6 0x45452145738a3e2fa47108bf08acf28142f4851f15422c4a256c115054e12b46c04541820214ac264833114b217a471740678202019a297c5730b821684317820d074a2fd480044c98b423a042b8856f236112f62f3863e87970f2c2b7857b0dbd121e088868483ef07dc716417d85b605f2242c5f90bf63d0223ec5ef08be0fec932807688af179c3b542a58b4a0a921a0c51d0e1d0c561758926841334f47bc41ef8b8239f20e3c5b50ed9060e0ad889a81af056c0e3408d811a060c08087830b9a1d74322801f03ce035a0c1c08d0202060c3188bb71d0e371c2044183811a007c2d081830f0614e40f3820904c207bc8db42619d0e43b43c185c105ae18c42f782971ef2354411186e9161e21043be82590c0e09161c283248413023487687831d0e060c31886690536000a0f7c5ed1419060e046801f04121e0c29c8abf030607bc8e689dd13ae19141de41ef957e168412289f08307007c0468209030643b422487830b823de47ed81ef04c207fc1ac80a7081a22d2130c11b0a721cac4578cfc83df27dc3f289f883070234104801f157e060c13091cd13c207bc5694261803e2afc033c9fb0b62019c4fe42118bd62a72104c08d003e168410487830a72084455f8a15048b17b48db4211a1da1e0c2e085c51ef23f6c08d87bd085a344a104c01f011a168455f90ed0892060c50a894914c629bc20a86e283070a5c48c883a811b04040c1808d149a297454883310e95060e046801f150d023600f808c81f7402c61340db9eee2f92050d08917c902362d685e703ce1722026c5cd048a1d7a01bc6451831007e046849d006e03cc19385331a4604042d5801f009a0b6c13088ed01b501365f19151009a0c5200fc08d093a00dc07985331a46170c00f85ab0be20a5c16982ff009a09641118d42806f171400f82bd0202023407d80370d463dac19380a081f704042e2801f057a2b042178dad1a9900de04680371ed6040419385cd0eae1bec5cf40378202007c01b40a19582036a01bcac1006e028206dc0fb01b502862e687570eba1bec3228f7d0a5d0236050801f0b8a060c2e0808d01e6461c2cd82bd056502362e2801f011a040423e838d0411036e06d8d4c8307084400f85c5030605ee15e817a830702842e2801f030603cc8c3858d057a115a0c1c3271fc2060a104c2bd1735028604680a102020822138d04700050236050844504e217bc31781ed158219a408085ab011a2742192c2971cf509c600f85c5064a09c40799187057a02a2138c271064e2e040c1c1010b9a1d5c37d81831a990c96080827117020c92138c0a1088a007c08085c50be20b541a0848501e60af467d80b504e11216050810108fa0d0424280251f1d12161128ab488fb007c207c1010b8a0646217819084e30b54138818b029a02545de434195823f846a643259582353218cc5290a4e2aaa046c5c10bde0a5c8fe840f011a0a220c8c509057a3efa0bdc5c114f103ee2d080a50eae171c2b79198814b1bec26440a18202029447687fb0141036e2f685e916e1029606d80a50202064407d817b0b623e2c6a68f830bda17a44c241918b82088c640862f01f6064493c85cd0ebe1c943ae8645140a3e0c4e489a508da1d4422485391df50646636819082f733440bd42618b9a1d5c37d90511216149c130429d8a3a149c5f840db820203ec06d426196263ddc4ce4191940a3e0c4de417f8822160a0bdc9811f062bda07dc8ed12f205fc7c185af0a4e47ec4d240a5803e040456080a10ade17a42e38a050eba19145338f3f1c422962050c5c90b6216bc59a89bb1ee6304a01bcd4d0ade171c3ab85c9181a159c562401f803e00dc052849d1ed613f414e8d23217605ec059860d0bf20cd42e1849d05b216ac5e48b0d01f619940508f9882f7170c27e81d3156e1d1a052c0a502f609fc0c8821b8c620c620c8c211014a00dc00f8f79029608948c3814d1f1e03cc2c6910a82f70294299803705b216ac12c81910bde18c40bd83068323007c01b80a50a660b6412c8095032208460808b810f5a35320c8c2250b963e3c24f80f2814b08441a08211006e007c08080a50321084601b81011b8e082605985cd0eae2b042d08e071f0d06465608486830723b40bf90510a8214745f8412ba1da3a1c7aa8460806f007c01b849d09fa348c85d851b1d1624ca01bc03700ab1e0c7438210806f00dc17581010b9a1d743af86450e4a036c476897900aa3ddc80588a90f0a098206dc21b032100de00f80db0a66348c01b827f0c6e0c6406d8533003e348c080812b1fc23534476897902fe402c7c185af1ece2282095c01f01b614cc6918297230e3d7c2c680f3071a42ea06dc037003e0296134914d0c7500de2d580a501b614cc70a82d70c6e0c1c03b81cd090a075401b40db814a18dc56080db21da11f418382d11265036e560810101b63a2c64640db83062b040c840a58c6e16ac05290ed01b614cc16b812b2085036e3c185ab01b608247fd40db8b8218dc41d8ef0814b040405280db17023534117c8ed12f2250408a8054814b007c080811b045e3dac27e80a51f563e5c7918ecb046a225a117c183158204040c8cd4d1c16191a06dc6370a660b5c12c80db060d01564768ecd12f1007e2e2819100aa14cc79884030a6616ac0e9831f0f4a007c03b40559abe01520c8c055045e)) (q (ReplayFast.packedGroup 6 0x17ec2f8801d076e08cc4ba8117040a090c25b82490c9235c466983a120922eac64b90f110f639bc41a86c516be0f7401d8d8f0999045e2fe85970b26162c2ca853309e20ce41ca83bf193503de3498076803b16ac16d809b003a39a407b875b200e24643c880c3046103de08b85f7003a43a416d8e6901ee16ac0ee877b066e2f044d682cd1a42441a0eece5104d207e46a141178bee007487482db1cd203dc2d5858f0b1a387c08b8b0701e6173c19c83371792142208bc01d21d20b6c73480f70ef60cdc5e081171a42056208bc01d21d20b6c73480f70ef6050c2e7858d1c3e16442c781f90b56088c0a58bad07ea18e408b8508803b026c22382db0a6616ac0ee82f9004e007424685f106e50be60ee82db0a6616ac1fb8787091907760fc91ff05f20ed40fc8027003a0cdc07481dd018604740be4373823a265217cc0e917e907e604d844705b607e417c8207096e2f041f089bb039e072406482230d4e06241b9802702390dce17c81f9096e0dca4ddc2f905b643a45a48e6890e717c4690908e85f3111c04d8e5105f243a416d8e6901ee026c22385330cc90be616d85330b560be42ca858b0b26165c8a9879109e2009461a818883f3026c2998ef5028626ec0fc80190b9621ca0fcc14305b626ec0fc90e901ee39a20fcc1cf0136050c4dd8c09040e3bd429981f9018e0ed45facbc10672102a0fcc5cb03f1237e2bc857b237d15ae1d2856a8b3707ec36988de8123180c30082db0122456c88c44218842042489d86ad222a349a210c44701360b6c8748189035e1082162c1af0b3507d616f809b03ea1b2c35786bb22763c4416241f59ace45540d782751cd2394409e81f48db3169436c4bf1836a2692493c5a70bd22c6c2bf903289e316ac25f85f90b3d09561d484f104aa249c107425584aa082a5dfc51d0a4e2efa5f4cbc3161604544cb4bd7889e41e45eb490b92162a8a5f2c20b1ea235ea5efd14d1c712ef616c85ab0bde18c434b45e18b7617825d6c2230a1d2e7e2fa90290b9117762dd85dc8e4706fc3914a29822233744f3c6af0df6279a239d18108e5286e168898a93cf0a8c2c0908c9317461c19247d78a3a2c6a286c50d0fad217e2d391a88687170c24e814324560cf4927885f068525be4f38a2882bb1b4c35b86c102b91dee103820500551d2e2de82bc8e5f179c4698d08855f09cc15782a90709017e02f808507aa43e20c5c18b030e03dc449431593160c540da8bac8e1313ec85d4621837e1f7a213ce531cae10d47184425966a286c62543538a4a1cba199c51f0b4634dc36b83270e7225ba12dc5a70bda147429e856b23521d9c3bc91150c4210d472441278822096a01ec4110b66113c5eb874b084e1de43bd877f0df61c243929087084a11bc01e812706a60cca5cdc44f08222f5c21387790efe1bec392928f210d2e662988e2296e307ec5534b478a523fcc79d81fb238d2b4e2d58ad28ccf169c66443cf813a3e02008c6670db6108c1ed8011079d2cd650d8c629627278413c8a22961b14fc3ea490f8b46243a4ccc3b9133201fa580d1ff1d492b4e2988fee958b16f476f4abf9d7638041b68eb8956f34b4894862290fb390c2558e4e8347181430180050312068c43e455587ce1552555c5c1014643b2550c603231529e6469853f07b128362d38c7493d7141454086a08bbb13ec2ee49e784f2279a4eec9110c7d275e45a827911752726442869e93773bd40158207160d26e628091de894314cc2508205097d26968119073238126862d485ef0c5a401a4ced20521aa40124c9c5bd0c6617724c0c7671e761c1429c8c15247d257e2f5844b18dd1c2e24b8b1a869b13cc1a645778a52169479d87690a721c2c2bb4933889a24ca4a4c44f12650d9e1b39099097124ce23690d51cc5249e3c88d589233111c2988e3c8d2f111c34b49118a5214744f5490f8b4a169c592471f99561c7c950490b959a04544b0436188260d822f9c1ff099d0e8e2f3857c81db0e8c07685f291e3421c83992048afb3e842be8d4086070b5c18148b18b6616d453248af8bce37547ad48a18566458415a80c30261227e6198402913728140ff89ea83e716f42d481f30561215e45f8331118121062f38f5a8e571cac45a47e5804a0a6478547a5921e308c0da89b2894f0a242538130825b0a5c0968f788f0b3a1c23090ec8efb168c71a476d8b6a114c65d476b8b46149438e47518bce38da3a5c91117ad1d1e9378c80869b0d3470c471d8b6e14fc3a345779f1210447b4435f992a0d7c1e840638aee15e43e7906709ee018a1a6c71d06991d1e2278cba8e5707fc45b470f8a7a2812371c4a512ea3bfa196c32f065a2e3a353cf3d02b11a16318893524de46e473c86248ccb3cac61a91268c8f162c71d463b81ea3562014c0291c8916be0fd88568b3744ec35382c484ab095476d4583841602322b9c5a30a5a07fc7f945678b46149431f454192be3e0c565452f8bce036e2d18ce0809b013400f85411342036c58b404d8a4e1504046801f0a5e040402685670b6217242f48992809b04045a38b010099159e00f854113722ccc7bb8c108a5f159c080852715a614ba2b3c541003e4aa2297c1010a4e382c2a0801f0b42312c62385e90ece172439a85710a5d012602491508a83150408085c50ace15cc4d285e90a3e37ea2b9c5730796) (ReplayFast.packedGroup 6 0xa944688339117216a411981e904110ce645b8129119207fc199c52d154d0a9612b88cf03d2225409488c90b462314466851f025a22e44ed88c284af04a446481e903db233428f8101116e25cc1e541e9916e04a446488cd0a3e07a43958023154e22e20f4c1291192233424a85e9066613b408091df119d077e27684f70fc2070a0a1c44503d904a64618129119e16c48fd88cc825304a40a188d103be10a494d41df83d2232c0ef88bf1186070c1a884f304ae23020f4c1df117e04a446285eb11862b0c0e181271181077e094814311a2077c15488ca83bf04a40a188d1118a0fec0e185310886130c77288c1118613cc1a885ab0dce17ac2dc85ef0c6622dc0ef88bb0aee22d472681d112e6310445c41df918a0b648fa92af112a25cc45c8e5f02823b8a0a1c143117e04a41fd81c3118623042d281df09f6232c77283510a7e07a445a85290eda23120f4c12907f63b444bd8e4d023625cc78d85d91e0d077e09483fb0a62077c0fd81e90a620d3c193812907f622dc58383431bfe393444a41e99186070c298861511960d9c1a884f30a7e2eaa0efc1c30c2a230c26088a52132165404e83731195050e09485e70c66230c46081270386140421490ca8253275c094929d028504a6466812903d2287429888c7118216944eb85e90dae1ce474f834f064e0a940ef8cb883d323042d289d7118e0ce44688a31119a17a40f48a270fbd0ce651888c10b4a231c0f48a271082230a0f4d1df13ad04a646388c3025223445e488cc8253230445f88c70b4a04a446685e918dd04a60a184490251077e29c929521ad050e46085a513ae230c0a18a1d03be007445a81e911960ce4468862d0b724a6c37784b7177a070c27688b9117617b44c04339943a231c46085a50e3907a6298849d1dae16ec27d88a5069e134425d81e883bf050c50e88c71182230c2d289d703be13ec377875111a1050e46389d7112a050c45f81df0b7613ec2ed86ef0c6a234445d81db0bce0df20efc8c71186275c465894911a24a6c2014143912a231c46088c313ae28cc465834d03864a6c280833911a20fa40a18595013a113c6758fd9008a2cc40ef434d869a2332519c531114a0d3c0fd83271bfe22da518c51d119928762938529117e007445a49d7919e275c45f801f03f6149c467886b116d275e4eb88d1119e231c80f875f1f96230a4ebc8b7119e23047bb8895003a2ef415e842d050a275c7d14473837e11ca04bc447012d282e0878bf0853718dc14d48b3916600a2384c49d0e1127d62d58c60854b17a415240a58b4a02924edc5eb178d24fe2e08e84877714841dd48dd8a52404214dc0b7053522f608a841317c2237227cc10d2349114e29484f8838727d445e8a0b117a00dc0968a1d052e16f40e182d513164a0c51b813d0296114c52081791b360aa627d82a888a728d422992b31471114e51a845303860b542f88037180a146c0578a3286fb06e46b08bce838724fc3e78a37117a28cc0e185a50dfa0df431f403793ea00dc0fd89da806f1da45188a3d0a4228fc080801f02f2290480f80370eb9276e51f876914621f3c4ed852711ff16845cf47698ed228fc4fa88ff003a3a8a4edc101147d23fe51f89db0a521f3c71747698ed212a40bc8a41147e05c46df47e78752054a3b4c8ff0f9e1f9c51a8bfb17891ac67c18a5286070aec181467b8c5a16e43a343f7994a0fda241c3350cf509062d385290ed1058e241852d03fe09e412085a70d620a9c0b192b8890707fc2968482986716ac9114c2785a216fc067c0cf0649308e37492189603122c5804c15980615ec7cd4c1388223a42606c48714a52fd66628be39bae0db46e448db91b62a8c0888acc979314f45eb47eb8b820b4c3f54239847205aa5d6c63124512eae04e8fd496931c3c5eb4b37968218fa583c4fb00760d0a572c5250b462aae2f587268f3b2aac3f2888489bf110c34442a98b721f8465285a90bde127434f84df06862b9462884d1209e0aa43ce4ae59b76425c20b82af249d041e24e925f0976041a26fc69f09be16e43f08ca50cd216a42f78533069e1344157850f21392a262dc862f0e8d26ee08a86d89333421c71f832b146912ee71584ba92eb0a5c7af449f893e12fa4b7cd83150d1cae39588c89233088c1fa40ed8a7a03b2483c44f256923e62d391f291474774909489b8b4a1d4243dc3930315091e2d582468f33104c3cc484d92f203ee28e852501f630ea3ecc1010b990ed622382db01360ed23a6c74d07791f5e1ad89988ef714748d946c584f227ca353c77b0fae1b1442686a68ef742a43bd82790fae1a9c4f085b123f6226a3ebc96f0ef71b1414282bd1f4a34fc7d146c582021a9e6f8820b1ea20a1415e8f908d2f14742948ae48c9310b46f545fd8c622cdc14345cf8c6218922cdc60f0c020c122cac53f0a7a2a22136c0b904da463a2c7c1011509143648381b9114513c62d190c8899b346468b861281db125407644b78b5218b43b1449789de1432246c5ab0d2d11a631a850119b10fde04e8fc6876b37d40c44395852217348e98e9d0b361d8219ec4a11dea14045f14097812e0cf41e8437389e61f6218ac13919e90be610582851f290b364a189f9021a2302134d0d70fad096e18a88f883f30b7c12d41dd800611a208bc4971e6d00ee2c98533007612e41df80768077))) (q (q (ReplayFast.packedGroup 6 0x13c7818f4b221d0c8e00e808501022f0402183270446052c83783f51d7a3b248098ec50c32223c41f888b0a3a379424a84f7068d0bf623282fd07660c8c887446582ea0204042804302963af46cd84650baa153422f8ec48a9b0214040861907ce3b22232c175010202140218ebd02960204042919b08ca3b2476286190a9908fe6bf82211d65079e417886d05be20920bac23f02ea026c0418085251635246a5824903ce1c243f48117108e196c6f341e782ea08fc04d8083010a079c2f188710d1a22222f1c09b0b46020c04281e72516352c3b38d7920c621546e588748bab153c041808510fe212c42e85a51b96418c3b38521111d153644385d5109505d60ba862d047f020c11f8881110e21bc29e86b910c508fe04d823f0a9a17560418085010221fc436901b1ffa32aa2a6c0850102406c2f186f320c6153211fc0851096211c432884482eb05d416d85a90baa08fc30945778aee175416d87d68d7f348479781588bab021404085f10baa1afc3888ce48d7f17543c885f1013608c403b80c7076115de3d585190fae0b543ee857710061fdc40085ed0b4a020446e85291fe115de2bb8111204a1af635e88268aef02043cb878f0f2a198435f865d11b9146628c87f1210210a42bb82d903a6111443d80850fae17c42ea89910e233cbc43945778a321fc438887d10f6615dc84084290efe1eec3d1879a8eff020c04087b10f1e1dfc3ff47b38f6617523d1c7df0f123d343d147df81060204088902513321f0c3818687201d1eee2218ae68f37020c04087bb0f36210c3bfcf39201d1c463f8880d0e221e7a2bbc577101a1e7c3bf87118f7e043435e87108eff08cc3ef45778fa21dfc11985770fbe1e222bbc77f0466044435e85770fbf0b643d587d7847e30123d5d1310ba91dfe0b4868320be1bf43bf81151b2d1dfe45b91db102105a60418081201e05a408788b68ed7403c40d46999b96216228cc6990a321eac34c851910f2206c42c87518222409228cc7510a3220343a587170d821984388c12d1045146611f8083010a372c72390250e260c9c39c8711116e043c3da82d90ed620242238121140a17bc6f2881f102a14641a787e88ed702140418e470656429440389b910291c4604280831b961c5c36087130dea1c4437e90250c6a16a4040883d022a19843ca87890ec6406c3cd47518ea2218235ec6bd0cc11d463d1881310a2489c09688268e97020c0428dcb1fba213a34cc88310de218c20a8083010a10fc4ff87170d8219840968a128cb71bdc8cf45e3810a020480d903b212116be26c88848aef04b43db446d8ac24b1c236455989521a9a033c1010a5a473403340eb81d6100c29a889e8a8b07ac12c440d98e624b420689cc8a873dec7bf84ab1ee914ae4ff88b7113206d44b244bb9a9a15ec25d450da0660a4450c44d183ae402c46c44bb854235b2210cd531816007490843ad839200221becd071a16184a053c3590e5606d4053437387f63b421b3c11b077245240c54343913a18343eb433987524512188c529182909c62e082d31dce3d8c0d582710c4906de28688f28363044436c4071995e284a01ec44f0bce00f4637803d076e11ac30a8d2b007a0edc2938bd70a8a150c29f846b0b6a113c19c840306d201c46b284711d261c841f183e10c3e374c6ef912b06220eb46ab407188d6100c1b481b5036e06c403883e307c2374c6ef8311010a3702038c40306d2102489c80e501be36846608ce900b201c43278d3a8673185429e8cbb1a562f6c6f9403d807a0ce401e83430a4a317c0a08f2c8687243c4ed889b18390ce622785b50a3a14f44878cba807b00f41a6844f12922f2423687210d5e0ce42988a05211232bc0fd88a518550ce63578a05211230c2050c907140900f60508e290079028622785e708da1c8435780db01422c5a01ec36702b600f419c8bc917290ce619c85bb09f611ac31a8fa8807b0d9c01e8343137238a45c9434386ce0dcc1be8ca90efe1c941a1437d85be26e45c74373889e179c81886fb213e414428d869886cf0d34227846d0e421abc58e908917d50d3622785e70ab2415201ec3690a7e1dac802877f0e4a00f41a1d20512010ce619c844f129211b439086af163242245f343399292268a199cb4518f10c0e21486330a02176c3a585e2859b007c0fd8e70854b17a4707426985760b0212bc5a70bea1b0469341ed8a3a44d20f4c2cd021e044449c4163825223240b188bf0a56230442b90571189058e45b81291192058c46781e90212386c28f88cc83d307a445d8163119e04a446481010b9a1d8436988b7239a22d40f685af0cb507b60b188cf025207b4464416383d222ec45b81291192168c2d48257118e110c319816311a2179c134868911720b7c210889502ba0a0a134c16311a2179c12b88c70c6616a445b81291192168c45a872b0a5a2a9c31f88b920be34cc4b982a682c7095c46386330b5222dc09488c902c60a9444a416384ae231c46284430b7218cc2d488b702c61a2445c88bd1181058e46285eb03d222ec45b812902c6232212bc25704d1058e0b188b484d304a446485a3119a125413442578b5222dc09488c90c5a095c152cd33134222e445a872b0665095e0f4846b144e28c412b85e91199095e09488c90b461f7a0f4c257119e0a9446881e9060622d20f4c257119e) (ReplayFast.packedGroup 6 0x7ec3ae86450ede0faa1bcd2a907f60fba083c527228503ee0bc80fb13fa0de45d2810717f2149c08092a91a99041e61c83951fca1d7c3928417052e088c083441798aa0f0c4df439599aa2de460d8f77137e0e541f7cbf90a4e38ba1cac10107290de60bc89fd06f22a6496143798a4a13d41bc83b309910fae27a92c30ade43643b887fa876729141988a5086f3088c14b8107058d03ee4fe823b06f2284408085ed01f635321bcc23b142227f411d8379076607ec5538527148a2ef416343b38c6216ac0ac85990b1a1fca1bcc9fd06f207ec0468bbd070f2f0c5f48ece86f327f4553851d17a50d1e4c18f7716dd0c8e3f38f788623170414b8684847702c43188270817f02fc53b4107926a0fd205fc28314e9018653b89fd0506018457092770a52202a030ca77020e01844fe8283006e1a9c080823f0a520c4400f81fb017e15bc47f40bf803e07ec29485c70eae1a7411d4061820e2acc1918adb020208fc05f8ed700c102fe05f8aba864729dc08382830ab10c4676b831080c32b7c0308adc862329cc0308a70820f29dc4fe8283020e1f3c5ea8ab30a520c445b082910646265c9348bc2864705e45de8b71003d0c460bc828f8b560822083ca77020e0a3a163c9451eee2942083c5ab041229d450890ed1d0e170431882c70f0a409c8a683070c1e3d542d585ef09fa041a163c20d20d61d5c3578caf03f60fec00f4209816202cc104428f94ea29bc2928e8d19990a0e4fe8283058e0a3a17ecc5d15863152163c1630c5a16e45288a2914da2b0c33d428f85060abc14188f7051e10a48408a24851f0a3c1578ba0851f294414782afa3be0aec27f80a2851f489c3168b5b04e20c4455642838c5a2c2c2dc8283178623f45148bd102f20aa41418b0b178623f431685b914522a245e840a38c5a16e431387e51392028a141c1790c5a2e34337878305761e7211fd26b13c5085e93192a70da1079e08889e683b314a40dc92b8834b356408d4185834a2eea0bec28f228905d609c816282d3040447541678a0a2e6428441599732007a075c1bf14a503861f28ed881bb0b64061814b245206140c387a901b902c6334878321da3a1c2e0863724de000c14d8e948157026c6c24085a4d21604747408382120ed2040c1d91119002e3f6800b0202020474c873c810317a400585a1010a147428b85711bb9002e04080eb0a32020400586830dfa200c4158e27105d020604080830f990206005808104f2237432e86cf05e606cc3c6400b80161eba041c0e1001614640418085010202ac40988030f6a27fc4068413037234ba055c16701c202c4055851902b205a408a8f4d0d7905a64288a5310561d2c3868dd882cf02ac07080b10016020c04287c30f7e372c38b86c10cc21edc0acc62d04e10386041808502b219fc831911501c202c4055862d0b7216a400587b31026198441382d324de1b947738f63127e1ba4157862482b3002c041808101d605643e18813201e2142075c00b0a32020c04087b901d6200a0acc00b010602040ac816702d206cc3cf41598f6a1efc3a8878881c3372c21f8415109d02ae0058083010a0204055887f0f9221746e587170d0e0562055c175015605f4529886f010602140408dcb0e2e1a1c80789fe8157153c041808501561d0438a81e7042e03840428d7910e1085e05886330a9e02ac3a086f70e861b0400587b30a32020c10b8831058e379c413884505a62b4a10bc54f01561d0438a81e70e6a020c042843f0ada14743b340ab810a02ac84881e78106021443a844110cd02ae042906301564244278888881571c5c3609063016218cc00587b30a32020c0f38833058e20a41698ad3108e02ac42a41e7810a42420bec00b010a05f4389873921221f120bec00b0f86020c04284410f8105d6005817d0f921f1400581750f8505f628c8083010a02040be887f106e06e4697841510d905f62a78083010a05f46ec867f0d0e418c21e88130b4e17d428e887482fb146404180850102200c418843d0e2e1a1c0754175810a21920acd00f103d047e2d1828281d7403c41540e18a3a1a32058c87910b2002c3e3808301021dac04180850cfe418c34c40ab8b4a34e2005c7f10a3215dc00540798be2167c16789ad020a105a027c5bd1315010e0888a528017010c00580b28087013c02180830fa61fd416382df0d761b2c3f190750f19013e00587f91042020c40185290591010e005862d0b723bc2005c0b11e6605d408f8081010a3af4042811f010205d40058ec9009e02c40758ec4801705d40408085023e013c0218ebd02b22bb474b80b11d8a08cc0f384231d823b0c1bc8ebf00f2002c2128533069d002e0408085001602ac26184e309ae3acc76384ab042e3ac489190c722421aa43258eb71b2217947018ead008a03841c34159809e05d408f8043018e0314376411f809e468c35f80b11f12013c0ba808301023a9c7548ea101d718640f38887089621fa058c04f02ea02c40d5804323461a7c22f40b1809e05d41f5902f0b5202140408ce500860564883811f004a167c2308081010a031c1f983ef094a08fc3f4404f82ea0bf402784b705b60c8c22380c502961bac0c4404f82ea0bf425b82db0646111c058804f1ce6062402886e1221e47fc781404f844a1e840ba82fd07ea12dc1918447077e0f840be80eb1ca2)) (q (ReplayFast.packedGroup 6 0x1f643aa8705020214a40b3818f152a2a7c91f8a9a814f0fec053418f9f0625744ac923f12a9059e294851d01462b2a095c84d0fb21d5c2d0812b0e4e17ac0308b3c8257028c08087d90c5e3b7400187570eba19142d086150e4e0dec2f58037065e158c7ff8a20814f029c05187d90eb2168454b8b36814f028c21f804c814b25e46578f848147000c0388a990fb21d6408085c50146003c05283fb032102962d0822f0c7d028e0388093953202063ec87590b42213431f4071800617143f54047975a02c40234055852e0912023c7cb0f09009605190ed004a477c26c8782804b0aec1588c2d22e9000e0238003004a0b5c31885c10f06003c4cd8c80808f000c0128047186611e4876404b8b8a007c0b390ba808f000c3188079025500962e086311de20a3c00140098c4e0fcc312400787520232001c00705b218c42e08e8721da1e0c00181d31b8e02c4334899b161e01542c14003800e43b400481c90f06073c0014009804a001c3c190ed1d0e170416c86310012266c5e581ab1ce602341d4914500960292012c7d90ebe1c943ab86af21da112400387831d0e170416c86310b0602cc01280470012266c02ac44705b245342fe88fb012645640cb4047835e11ba012c35900e1001e02a8615000e0da401b85eb0b420094574913d0fb100963188025072211740d385bf0c4a14e422481010c2a001c1b480370bd60b5c18385cd04ea1d5c3ae86451d3604042d08e0f081900962df86310c4a00942a585bf0c6218942a4839105361182012cae9004a04044e840258476001c3b98583008e054c012822b07f618a2023c23b0ee60b443188bde800f1e0c040800707ce132a003c0070102327c1f38ea5008e46e2040c1f7000e0b5c318899b1d0e154202bc84d25521c9a003ceaf020243b400380810862082c7c680a71f2d001e0fb87831d0e001c0fb86310b822adc41d8e5f0cd243b40808eaf02f217bc17585830f4e3b4424083ff1a020c1c02b860b094e063a0fbc7d90eba19140fb8ae90f0614e4080856083ef07dc2038f5315e60a6c7b241f78c621e0c16682ff06460fc40fb905c86473abc17f8f530dc50bfe87685bf184e35441918260859b43b4743904485430a844c2852312a50a8614882a10a46252a150c54112b2255c471895c836b294c9138a1282ff16dc0bf407180e227fa0c0c5010fc1057e16a8f1c82b307fc1ca410788d618b4529898915fa32c4479811b08b2076c0da8cf90cbe14745ce40cfa06616042ad40a58c4e259c0c040998aea0a840af4079801e170c04c80cf0b8a0af41f5400f8b86127404c85ab0a660564052801d020e110c16682d30be20a5c2cf8079241625d40829169001e0f42166c2970be216ac2cf89f5020a4832083c01d05a617c42d582970b3e3b9c6da8fe2814b0564252801f03f6041c052424d9ef20f1c31b81051fa2073491041078b86127404c85ab052e17c40ac85330b3e041c7bc8105080634347e883c6820f007c2e1849d090602642d582970be2056417f85330b3e427416985c5059a136c1268403057a041a166c5c301320b4c192410785963a22052cbbf10d502662528159059a041c00e80990bda1f643ab86af195e0294298849d03f612fc19386fb0eb2168431f851d03ae414456a40a58b8a114c3b44099820e0b3400e8531093a1f643ab86fb083207ec25f83270132283c29480a48133026455244198fb21d5c35784a502b2041c166801d054215d42bd81010b92201422991fb15510b3625287d90eae1abc166801f03f632bc5b285b123f62da2166c2cd0949041e25287d90eae1abc0808419003e07ec65784d7054215ec2ba810689af2d8c7c1897c8077110c01d82468833106450784a50fb21d5c20c86af0b42135c8d4851d2276043448644d7883226a42d891fb13611066298849d09ae07ec25f8327094a1f643ab86fb02023e0c7a3841889af12943ec87570d5e32bc15082a70aea13268fd8c7c819f0b44067415989fa1274264898f064e12940ac87d90eae1abc0fd82a10b0215ec76b86fb0b421c9c20c88ec8993129424e81591dae10fe0fd8101158210fa25bc7d90eae04042d087271c162382252c1011ad9120e1038e1f003d10fe47f856f0af6443202dc43f101d002e005805a88cb002c40c445b80164302220c00b0ee910fe005863c884b002c30b40158016005220bc00b21410fbe336816287d7170c7ce41dd88b6077207ec533007603f21cac52d09c1018e30a80628553018c5378a77055219ec53b4379918a27f45288a5f244e2842051c2bb0145018e5288037065e149427b836900c615f2163cc5b245e2ea2146ca05187a307448f922716f90866291828c81f72d0c61f8b7f183e489c0b140bf958e3ddc4ad406198363ddc4df403794ee0a0c4fe8061017e03ec10c8379006e14cc169801f040e081416385c10b96088c241822106490de610c801d06f23b5c2e08387a30e25d21bcc9fd003a0e1a10cc9fd043200741bc8386843327f41418663006e007c0fd821920d61d5c3578caf14210866299856f0b62086435b829d0be90de629981010b9a1d5c3578379043315d410c82a103f6348a1bcd1fb068f270c7bb8c1c856f171c3ab86af195e0d1a07dca7700c202fc4fe817901f60de415b820d1cc10ade10684f50af61b7c2f488e90a4a083427a85c7056e) (ReplayFast.packedGroup 6 0xaf405dc3971b55019e2d482fb0175004e304860b0026019c04fc3b90315019e00980dd00ce329c0b18d55017a0a82033c007002616a406285ab00ce3d440b180fb000e004c2d585a91ea20af409784ed013e2cac59c8b1d01961254502409f8b52296c5348a4b0222104404f8a8e825f16ac2d48c4918522d3490992270df22e1483183111916301a033c0dd0b52031415e81630b56012c04680fb00ce25bc2d685ab140239fc52a40678b56012c4b785ad00ce43f478b914080cf019c4ea40fb872e43a46b18cbd01f604dc69840c5818a058a06ec6090c1647a476d40c581ba0312009c0070026046c0b181e919ae3262009c01302c6046c304860b0bfe181c0978cf706fa04dc09cc2ad19e104be09a813902ce356a009c16300d2046c2d48013085a358c09c8d128027046c00386090b56161c2c285ff0b520e5c2478dd1035a004c46a40fb8c12182c416863a81bb32b46ad86090c1617fc303818f027206a41be80f5034903166ad86090c1617fc3038cad031e04e465a837c802f16a432440078b52001c8b280c5002d02ee0e99194800f005c0628007002e04046b480dd1b7a18242d5860b0bfe181c1568131196a363400c83a9099a098c8268d7b198a034c18a4007802e012c13a86090b56182c2ff8607229602ec08087d91b7a35a43ae8645000e046c26687bd11a603740d68def0c323a6a003c1011ad2182430580071ab206a406ecd350422058a003c1011ad2452c2d58007075205240978e731af634d4108872a818b04046d840bb818a030c2c2858901b9005e2c285890176030c062914b002e037617d81e1056902f66aa86090c1604e41158cfd035204bc0d24017817606448a5860b0bfe0c142d585a914b6058c87381111502452c30485890c1617fc07d905d017a0d9c08d822f01ba09b489d86b50e022a1453484ab002d02f62d585a914b6058c873811119ee33c405e8a491a2503ee2d485ab14b6058c87381110c12161430582ad035204bc1928d591432046c1228cf3028203ea0c8c5a902c6182430585ff0c0e35a41088d35035204bc6ac811b11d6133205dc5a9017616ac0cb8f51035603241458e8703220d741f38fe8832f16a40b180bb0c1216ac30585ff0c0e065c0d5828b03960bec6d88d6f21ce296c1d481ce8397065c0e581ab8b5209ac13f82bd0355072e2d48163017618242d5860b019208d489f83a919de451476d8131039623ac0fb42358b5616a46bd8a8106ba004c7f44197832e02ee2d485ab017202dc05d80e301ce0a1c14082350536058c7a88d55194e0a861158139196a33f214dc3f501190a3e304860b0bfe181c6628d69027204dc266916d1a690a1e07380e3016e058c2d482bd1ab60d5409c818f196a26ba13ec4e9150109b62d48a18848b16a44a641978b56161c2c285a9229a41b4143819704da2a020c8ca81032108ee0808dea846b16ac587820a845f16ac1178c9d1946329c6db80bc845f16ac1158d1d1aaa04d46db8cf6845716ac09c813719e20ce468f418f831e3492108c6090c1617fc30381370266331482584cc83ef326409b8cf6839f4514088837c839716a469a816919e106ae2c285890565065e2d585a917c906462d4809d0ca237da0c7ccad026e356a0bfc5a9150105ee7a88cfc82f318644b74167855a34720afd1451329057616f8cc68257043c47840a5888a0292068c52d0be5029e9498f3a814b17c40af40a384f2351a04ccbaf02ba1e02038c2db03e9015e068823504f9012e08087d90eae1abc37d804b00ae01c404c8a05022a12b41e5409995d6012a038c00f00e217a44a54071a586012e03880570096024e0808f771ad9015e02b810114b2295c2f4851d0fb5012e00789391286003c3ec87570d5e040402b85a10096024c05182a10e4d024e00185c5057a1a8a025c00f0b821f643aa875700ae012c169898a80971abc2d080a31d9e1c9c04981fb0096124404c851d139e05fc4de40998a3a31f2049ccaf01321322038c057001e01c44e68d99139501c62528f7714a9015e03c800f0b4204043ec87570ebe1c9402b84a500e20a944e64071800601c43588f770786288202bc05702f201c43ec875f0e4a1d7432287570202024a051c5ed0af617a457d8c7d0545015e3ec87570b42015c3ec875706d218545728036812714942e091eb08da294a00fc5290a3a2aa2007c071001e02cc053400f8006171400f8081001e05ea040c7d90eae1bec04085eb0af217a43fd8b41211a247a00fc0930fb21d5c3578101003a007c0fd80a5097501c6051812b00e218bc2e0874680e319a431790a7080e01c40e5412b814618bc3ec87570df6187c0538f6305aa3b9c224813d0256170431786250a7204f43ec875d0c8a1d5c30f8101000614a463f8563157a10ec935412b8bde18540958037158e2b445888e251576123456d412b924210ea053c7d90eae16840538afb12f21c9a053c7d90eae168405385eb09a21c9a053c7d90eae168454c88388147170431780030146189429c87d90eba19143ab81010b42059c0538a211556308456340a782ce04ac053862f01463d8c22480790fb21d5438287570202168430a818f03223e0c5558037136e48fc4e0419182ce1f643ab8101000618bc2d085c10e4e31fc2f58afe831f16840c782110e4d059e09580a70c5e028c7b1844900f2)))) (q (q (q (ReplayFast.packedGroup 6 0x37b400380319b3a15746f5401380260034072847b1a51004e0068a49006200340728d311bd2004c1c1807a802737ac0088ded1b9e3fa40094031801a03941cd807f0019004e21184c514c900460068011008a07ac6ca4011802600341cc8011001a001c2d5860b0b52181c6bb8f5107720962009c0130022003400386090b56182c2d4860706b60e4c43d825911d6046c0bd4013a50a0032008c00d00620034942804b0a7200442248013020203c401988d28027004c768800c802700d40198012806b0e640064033801a1824305809e80230034008803187360e6411d401794a622a44ff40138236344a008c01300220032009c00d0c1217fc524848e80230394320400d8022005c6bb800d0026371425585ab0b52163a009c017075e376c0098017197a001c6ce80111aee00cc1bb8dcf001a1ddc26180308027004c0064017801a16ac2d4817106fe005c01c827307ce154c01a85850bfe189a01cc37f001a13b42d585870b0a16a401c403586fe003427685ab0b0e16142d4803500731394540403586fe005c00880070b56162430585ff0b52181c139888d060e1a9c12c80df03e2038418e4031806a003200bc00d09da16ac2c385850b5209f2006c017001a33141cb91d6801b005c00684c3000e161c2c2803100720da41bf838b072e13a46eb8fe91b923694139830d01aa353c32586530db61aac1ab83db1bde223402b8d688073005c8eb8db1000e182c2ff85a922e216a40474031802e00442d585a91a7e35ea00bc0111aee00c400b800d06d2130c0038deb197a36746e7838d006603546e28073061a192c36d90c706ae0f746f684d91b0e078c90140318b5616a42858dea802f37ac2d585a90702142a006c01700a636f40188deb07f6122c7728d69198a00446bd8033001900c600885ff002e014c6628d7b006636f40038da50c1600c424583071ad20bb401c800d9bae00340334039944216ac231837f1b92070c195832d172100c60298dea802f17fc2c280170c4e0044018840309ce0da42aa8053007100c600880070b56182c2d486070062096406f83cd00be070c205850307c62fd202fc5ff0b0a005c313809d002216ac2d483690a0a00e60038cc51b4a35ec6de8def1bee0354019825f03420f7c22040318bfe161400b8627002216ac2d4809d0a0a17fc2c286270b5635ec6de8df702f237ba00bc3e50892004400380170062014c6e48cc51b4a35ec6de80d504be01a40748c9f090210241b483b700e6192c326864f0db61b5432b803919da0f146f18deb06fe375c02f838f1aae2c7c0ce81990b6e0ff2034c00700a63694662801101aa36f400b80310b56182c2ff85a91ad20c1c03380690ca61aac2f282330d4d01a603983691a59015e0038da51b7a0bb412f85890c16179402b823319da09bc34a80df01c20b3a033c193000e369412f80d51bae01a422083dd07aa37dc10a8de280a716ac2d485048063032c659803f194d005e2d585a908c6005c1c68502802f00440038cc51b4a35ec6de8dd701aa00cc0068c9f111a12041b484e700e60edc1e6864d19da195c01c400d998a00cc0038da504be18242d5860b0bfe181c6b48193002e0f546f18ff9062e0efc6768909001a133200bccc5000e369406a828f08c90046029801109da019c2d585870b0a005c05e8031011213a46db8138811300d4008403180ce004400b80bd017613b41cf85ab0b0e16140188089193102f627680070b56161c2c285ff0b522a040b48fe909d20f9c10f82bd176e0eb406440899b6e13a401ac5ab02fd00c60918163026a04dc01885a919ee122c21640318b5616142c48db70571005e00880bb00ce001c2d5837f197a36746e280d5006a36443268657002e344c6db914502fa046c6c380f50466056c698808919ce05dc3a78d62802f00d41b485ab0b522a0426180dd1a6204d40b14011817600441c0837f1bd5004605d836900ce182430585ff0c0e0314018839f1b9200d400b84cd002234d415680071b4a03546eb8d8d04ca37dc0c281751ad1005e0038da501aa16ac0be811b0466056c077864d0cae02241248cec8023001c6d280d51bae04d463d864b002237bc23d8016806302ec1b48067000e16ac30585ff0b520e5c1d48505098600c409182bd228a02f418385850b1226d444640bd9b9e344c09a819f1bd100c62d583390b5216ac0338505098602ec1b480311a1e33c401a80071a060ab405e8cfe806316a42d580670a0a130c05d839706d234c401880dd800e0ab46c380bd1b39031605d8cc5072e32f205dc1c323ae03142d583e3005240f2033c0671b52014e02980070b56182c303820b005236541a283cd0a89019e0fd85ab0b52082c65680671b6202ec28540bd84ba1e4c07740679926001c6c982330b5616a46c890e70c9a157c32b8101150a296c1988dc314961d144a6809b19bd001e03380bd000e16ac2d492ad02e2331205ec0bd000e475c73580dc817b001c8eb80070b5202f42178dea817b001c0e185a906de10bc6e7406980d202f45f140dd800e070c2d4842f1b8a0dc46f540cb806a00cc6b940c597ea02f605e8375196d02f61b5836f1965019e00391d6802716ac2d48170800f001c27682750c12161430585ff0b52181c0098067023602f417d8bdd06fa23ac469866b11d102f6073832080cf004c00380670b52) (ReplayFast.packedGroup 6 0x29b4022816314a21c8c52f405393c6014c02b81c3007201140098a7305ce13dc29e80ed0d22291202bc00f1586004c16d804500ae0b7c0278a1080af003c319801300720fec17a84291586111402285a71162115a029c4a90071011653b80630073014c4f180570072003c0098e4d0be216f40c0801d008a29dc2f381c300b201840338b67024e2dba033c5e705be095a030c51d0519016601c8013003a0a740098039003a003c02b85bd0302070c5288163148a0cac0d840399872015c0298adb18be00e402c8bf90a424aa448e8f9b1835016600982db001e18cc22281f5009a2de202bc053002601640308a770bce019c00e805717ee149c48d8a531f3630da02bca770026007403489051206149c02b4069802600742f385a7037e294439187fd17dd019e53b8ad911ae2b1c3918ad080c3016402982eb00c22b6411f821711ad0186007828306d2004c02fc01d08050166029800f00262b6c02c89a10c5a0a0c5fc8271187233540938a5480b3315453b8c8900b2147462f40598b4e1d9c7f38c5f24b630e202bc89b1225014e0298a7714de04a42948a5f08ce2942029c00f0c5a16f4537804514da04a45148a50808b185401cc2a9001f29cc01c851d001e29d43ec87570e76151c03c8a70801f29d4022800f002501167f08a750fb201143ab403994ee004c0078a7480670b540e48f0e8027004c0b14015865e070a009c0130066005401b87d90eae1d8434086d300a625b40d986a515f2035c0b2816b027a00e2029c03320162942009c013002a00dc01985e703da2e9a019c015038600cc009805700b2017c57f83fb0632014a02fc05f0a4a005402c81b300ae070c0198a75002616f43f08e8d047e13b417986cb0e5a1abc25891d913f9017e00a803700b206cc02b8a75038600cc2358e7509da140417e8b0d15b5016602b8a7512b6005401b81c300662b0c4e08013131a25b429f8497137e140473a4057802a070c0198a75158600dc009830300ae26fc4c689c10a4a168c2d9853f00b2260c16f8e7680b329d402b8013006600540e180371586270418189bf09de18cc2f3804d133e1df44d54057802600cc00a81c3158600dc02b8aff167e06cc2d9853f15c62be42de838680af004c019801503860c0c319803708d6015c17e8059174a02642938b79009a2fe202cc013006600540e18057060604342d380370bce014c0d986cd007a2de2029c015006e179c02940578a4a001c019810d0c66294436c8ef90766137c508403d9562490a01cc01315fe083478c9287046e483454e40318a3a033a00ac945023627f4086801514a23454665851d14e500560098015128a06cc512401594be27f401c805900d601b4018803308d6004c512894506f2294415f92131806079c8f684110df21c0c2bf8293052a19cc36587070d0e04ec0b28125028e19dc33e8679002a1b1c1a58329062638441eb8455084a0b8417840398026046c4fe80310072155c704403986d23b42019ca6d0066004c01c8aff131a2d6c01e8a7700962ea4083811503ca2e8201eca6d0072004c0198b5b131a00f45d0403993fa00cc5368945037211d439086af142242245284033807229dc01989c312da179c28e88a7098e26aa019c03914ee004c019805713fa169c02f8ba9155a004c0348ba7174a147429e84951635017e53689fd0b4e00cc01c805714ee179c00982970372017c030806705c60b84905813d00d221dc635851d0a7a0a9458d841b058e1de42b884990936044c085827b08a2116a034c007052e089490585330be216f44ba9187114a43ec1a781051799019e0dc85e705e23db4364851d1fce469a030c1b900c20bcc36582a515bd0186009823e80bf278c53b85e7052e29bc278811f0e6a1a1c905813d09f20eac48f405794ee179c009805713fe2bfc0ec85a51645015e2f385290b4e014c0ec808514a5014e0098085144100e6536803300a6015c01c81b900be198c1528c6a80bf001c2e085f100261a7c799844908e21ca436982f3047e48344ba867b09ba308a01cc96d0b4e00e202bc72107862512029c013144900ce00985a10fb21d5c0198053054a2e9a019c5a10fb200cc3ab40538fb21d7c39287570b420a9423a81b9138501162d080db054a317a01cc2a5138500ce1528c58802700e4009803314ea000c25b8529017d00e6009803314ea1f640018a770bce1d6433186751539004e0198a75000629dc2f387d90eb2198c0098637007201340228052809b001c26f4045806629d43ec87570d5e000c53b85e70cc601340fd82a701ae25043934039802600cc53a800314ee179c3ec87590cc600e401d804500a742c458a4045806629d4009803b009a07ec0018a770b5a040415b4039808a00e459e4045806629d43ec8757000614bc53b4013802600cc53a87d9000629dc3ae8c591b32207462b807918a900e6019806114e9004e0198a7500261f643ab8663054a00cc1a38a74802700cc53a8003002629da01ac1e70e4100ce09683788063043408889aa80270d3459740118d5a1abc7f386cb05de1872006c0ed0045001e2d585a9000e142c0038013002200342d585870b0a16a41ce83890a0a13ac1568daa800f00440038033006a00c46f640338b5210bc2d585a90089004e2d585a9002600cc01c804582e237aa01cd1d7006700341cd80130022)) (q (ReplayFast.packedGroup 6 0x5540d0c19707623ba479384351e3d027e04f8021186611dc876409f801e01440cb809d02363ca2010c0210a0a2a040d082d701c2027c0cb809d1bf106860d2800300a2041c0d085108043000c54081a509260144092800b01f6104c01041e9897a051a0c7ce5b1f66070c7dd40f79c1a070c7834037806e058a028c0dd0212361407b863703a6111416c80510576058c07d8111020d01462cd8050828314f40a3413b831e04ec225814083870db40e141e586a2070a038c44700e1078e28e8c18816302c413040978a62025a0f0c5250745077608d872e83a3168c1a941cf8b4a1db2062c5f10189011624e85c30089072e05182df0ad215d416141c982ee05d40b68439241907060a3925b00f106f627b81c2837716f452485da81e30864089409f8a6a027a001c00301e106d6001850c8357000c46d41a98006242a0d2c00315150686001917e833f000c3d2419d800637320cdc0031be1066600188ea832f000c328419380062b220c8c0031651063e001915e8317000c6a94187800622420c2c003182d060e0018b768303000c622417f80062d720bec00317d505ee0018b1c82f3000c5f9417780062e5a0bac003180105c6001884882df000c4a6416d8006269a0b4c00312c1059e0018b0282cb000c53f415f80062a4a0adc003159905460018aae8293000c5dc41478006303a0a2c003171505060018c528277000c641413980062daa09ac00316e504be00189868253000c50c41278006274a092c0031495048e0018ad6823f000c534411d80062a8a089c00313d9042e0018976820f000c5034101800628ba07dc00314b5036e00189b2817f000c049803b1aa5024e0018c0a80ab18fc3b3905f222a0152046c1111df102060018023248e03c203dc08d0cd218bc14b85c10bde482c93789751fc601ec640407980062a3a039c0030841012e2988337093d01162f882970089000e001804b1fc22a4428e8e2e8007000c08089c714b1000e80f87590b42000c3d684bc8007407c3ab85e700063ddc4bc909e80070204001801d203e1d5c2d080728007000c9438529069a2782030c0db1271000e00187d90eae16840308073854a252a030c0930fb21d5c2d082a514b1000e3ec8759017e17142d080fb00c2000c3538073148e3a0c005407385b611143ec875d0c8a040405f853500e62a1c5418d891831000e05f806101f6040400182d90c6e074c54383411505018607d87d90eb216840308003001e3f844ee406180f200743d6806080f301e4560806080f303ec1fd8079081d03ee3ec87570b420a9453e40e387261844041915101c643ba06dd13b127502fe0258aee812b111c0a68664811b18bc8fe4061809612da02ec32b038500b603085f905b2023412c83b900c217e416c808d229e096404a8e510bee08cc41a871b00ba097418382eb02da01dc36183b124ce44440cd802c811b17e40308b5505b217c405f9151011a006c7a440bf801e026c1dc81bb077202fc4e285ef0e32036c0b782130dba1bc4099892281b7002c349873e811b17ec2fc85f122a21e440c3406185b201dc93285fb0be2026c797815e805b0f4c20b400f801e111412380fd088a074c06d824f1b8d003e00783b91812224c6c2400f9b8e00b4032800f04fe01842f7858b0b2627ac04680bf1eb20dfc83784e4817f499c03b408d88fa1a3a030c02d088a074c16c806104a6061c005813d04a20194007808d01e2296c5478e05149500b622282d9113a00b405f82bb1b8e00b422282d9113a094c73280ba817f111406082c104a60182016c00f028a003c22281d305b2343460480bf210204c46c28f2b1a2222740e1833f08f60474016823302b60bac15d8f7b157e3ec492681c0817f003c16c844503a618dc05f808d067e3434604889d02c605c428585130262390207ac1b3021a08e2078cc4902c62d346a98c15185103be2d3876681d304f434640e7888e026c019891881c314d4221806081bf3ec47d684351edd03760f4897281b70b6c76d40d58b72035410080d788ba077206ac0d50dde02e405b867b01ae16e42f7869f09aa1364055905c81af0a640a8920e81ab16e478a407580ea058a041c60d1ec10156041913a806317a40184007800e0152068c0070499032e0038208818b001c61140bf800e095205ec007247902ee003831e8157001c144409f800e1b9a04cc0070ec5023e00386888113001c3ad4085800e2f3203dc007070901ce003869a80db001c803406b800e22b2034c00717f9019e00381d080c7001c1654061800e410202cc0070635014e003847e80a3001c3094045800e167a01bc18312fe04444b1401386be0f8c93a400f800e11140e9863705ae14d402680ab200e026c73980510f22083c8a8400b8026003c01b813f001e00dc009800b00820b6431a8045091a100a022ca6f001e002c01b91df09da04b40e180630a4a2e042578a50808309a4020807c80730b6c1a1400b801e002c2149081006f00e4512400b82c60da401b80390016297c022844f1745002e52f8369006e00e40228ba315fe28842da8b9b2426228c08892270df60494869872104ce11bc30d82e5037a0c24005404586d200dc007812d05761d4c5288045173606d44ff4045808a489c29f8b3e808b14fc5bd403993fa00e40b18053008a179c0688a5080af13cc0e1405380a6) (ReplayFast.packedGroup 6 0x4440188078808b058c00180450a4a3052022c033085a058c2e08a530a4a01140cc811b033e036c68a8ef311f22ae40ed40458a4a001400681350bda3be455384f10212024488a83b502b500ce00283fb00660014221862f0b8210bc24783ff01ad00ce01985c1193e0802019c3fb000b049400580451ad600144af8184800b00142f68d6b012618fc82f8107195e07ec00580330dae1ce437a807907760e941938331102e025c00140338126049407d803300150116023816500f2015c0018d8b000a049400583a50bda34e445590630a72011202bc62f000a024c2f7814300ae05ec04a8ef880af17bc31781430016001403c809300ae06946b58107093a14cc2f686d716e21bd425f83270775015e00583a5000a17b4049853b102e1ce41de86d7021615b41144047808e0594002809300de015c0d58ef880af01bc005862f00f200142d385ed01260ef442f82c9141a17d432e87390d961adc02b8ff70a2a05c40bb83a705ba237432c81fd0ec901be005807902f60e9408e862f1ad6015c21b4047808e059202bc5390a76020c312404780f2041c0028051001644ec359873901fe069424485391fee0492002c005025204940658093008e008c300807900160e942f48107023e169c077841520021cd4224881707220692023c107008e024c2d3805702de012411e4057808e024c0a8804902d2169c2fa86d30135011e13a80470335001609480070016041c2d3800500f217a4049805700de0e9404a81c880df024c074920c80af001403d40458c5e1704311819324290026230800908bd00ae7dc8f71086a3ed2009c0130805008607b8f04800f0b4c2f8812d00ae3de401085c3008a00ac8dc85cf0dd2001a022c12d00ae01e40588199013e04b402b8f79008a054c2f8806f01c20084112849d1b4e3432037c12d00ae02c4005816302de057c0b28a0b01f501160968057004202c40cc80791ef20414022809e804304b4111821b032e027402b8199023600842168f24805700fc037824b044a00147bc85c30332046c059820f093a011406280d1085a00ac79040b383f600140838207031606640c88666813f057c29e800321ba1cf404f80fa815f13b48db409f8dfa016e843811e807f057c01f800300f2062c0c88b58807f041c002816f00f2064407d80990b4e1c9c3b387350c7e417c3a48737022a49a46e189bb23de3fb42bf857503f600fc1938b8719c6487c0a48187034a065c276881709a609dc187805a813728ec0b140998a3a01e204bcf6b034902560be811502d902460ff8106810716fc0d24053825e045409a403380ba415a015c13b0015008e16a8297059e04f4029802b000a020c011402b829a052c09e80fb0b4a002c2f580050066008c16a85f101221234578863900e63bbc1d080970056089c2874091827a014e01980050be202cc05d8079001603ec20985a500ee0b54251817700a605ea011c0050046000a042c601000a0202041d097009501de002811280b3149c16a82cf027a3c4c0054057800a2bc2029c2970b4a17ac294827920120b3c09e80af0ae6000c02981a5022e01e2029c279093a2d1c30c815e80670b5405e800d8166001600682d5000a3b9c005813d00f2014c00180330a723bec224851f00ad001611185350136001202bc0af1e2605f2002c00d00a6000c03c85c1000a3d5c31540058be201b44468e73012a0012019c05300060ba403c400d8446014c001800d241a002c0c98079029604f42d184a305d2143c0a0400d8016003402b8099006618e202bc15f00a6000c03c853d00ae392c0ba405780f2014c001849524ba05e492e81c10ef21cec5c3400d82ca014c001800d00ae057c2f385a32379015e006813d02be015c03c400d827a057c029800300b2026431c807901ce06f40064059889a05f488f87130e720eac03c4057874a10f47a281808067111c04d80330a6a0b540c4822311ca0b3c1fa889f053e30d2029c00b00a601e400e807300ae14f4029815e80af041c0a385a70bd21d9c39a8ff680a714cc083801d00e617c402980570b820a5c7b18efb126a01dc0d28ce30a96348c02c9065012101de29c85a70e1601e202bc2d50a6602f43d0820505aa014c2f88057093a16fc14b8ee71df60534042898f0b5e07ba02bc205044207ba029c3e505aa14cc05e85c11aa21182024c5e900f100860108049020e169c01d80570a66002c0f682d700a201e405f8077013e03ec45984130f0e014c04190ed0b1a263c193841d0dfe1bf437a83bb03d1020e0f6805700ee027c0108533009208141038eb5016a003c01d808300160b5c028805321da027408d81eb0342030c6ba8432816b0084299800b00760b5c02885970b22040c07c8053237202740d040838c6e0324079407783da008401d83b100920b5c31b8077016a020c079c2432441020e010853305ae014c276800b03da003c08d81388093015c20080210a66002c0f6803b05ae003c31b80fd08ee020c26084a101e613b42c68a1b009204e2041c53305ae0cec1c683351b723bd40419151156a2c3c0a78b0881fb0b5c07e8670819307540e682230191051e0a3817d039e05e20f6c3f900af06942848057013d04e616b8021007643b40288637013a07ac0e68079017e065c1d88f1f074a0c1c0bd813904ea1d320f5c021001e00ec876809d00a2))) (q (q (ReplayFast.packedGroup 6 0x2160008a2c810700045d8408189f6000a03dc4ff000501e6000828480ef000451540758a02000a039c5d9000501be2ef800280db00044ec406980022eca032c001144d017600181df00b7169c2f3919703c6296202bc00d128501460e38001116e1e2c51140478002288a020c00113e500f60068968807716f4001402f986a0fb400185d1096a01a2016cac500050096504802d022a0092016ca6b141200bc5438525005900be4a78a09005e293400e89ef0a5200b2017ca090a4e00b660a8162804f28240b18a5d022200960188a908047147452c400d8002000c4fc85a71442046c0128a5303b600ac0b1810d004633e47768ef3179e17642158a5514860fa40068a58804b058c000800301aa046c4fc85a7144206cc086802714ba00942f386cd0a4e283c8ce803d01ea277a012c0251485009e00189f901aa009c1fd8a42804f00040868a210366169c2938ef9233a05ac0438a5d141e277c2f3803c804b0004001810d144206cc06a863314ba323c507804d050a2d447758b011e01008e0008525144206e42d18cf90ace076482f89f902c6277c89d803d141d003e1d58a588003000c15d802d01ba000c0b18025005a07740968001000604b400789b900b614940678ef9141d008629480ce800300040019081091600b43984001800600b4840802300a211ec08d8a49004e00840008d7500e90006001802d023601448408a491c1a239c01780011dda034c23d8f0d032a11ac1758ee102c202b40e28ed50d16195c04583b7209e343409840279e1a32546888f09004e055c202800a8047008c32a83008047000c2018023079200ec1348ae7018e08b201dd0950047000c201802d0c6a008c072840b018e0104185803b23bd010616b8bd88077000c63280e508160f8420180d9090a39b4573853501c5008e0018403060239b476982d70a6a008c1348120804736d4201802d0782002c55081550232008a012c025000500b60018025000604b40164005808614fc002402d800600ec0d782d9001e169c31a80570082179c0b1806d008e1ff45b1802d003e22bc5b64047807606bc0e9804100ae058c03685e7001e169c3fe8a43005a075c02e404182c6003c0208b75022200c45c440418006015c01d81af05b2003c2d386350bda011c03789b9008212343fe8a4c808f000c2f691df09da003c2d38065008e003a037c00f052229548e2800a80af00ec0e98a130076074c0b18057001501b60078111134a002a032c1590ffa2b3c0168bec80bb003c2d3808d1e86294a02dc00f14aa28549138a6280af003c0218c4114a500ee001863505b20c12007c003001e42041cb91de801f000c15d8003001e046c840842b00a2015c782803b1ccd015e001800f02364204215805100760cfc7558a03213227ec024c1e51e0d003e0019081085600ec007805d1abe030201dc003210200ec024813f08550126001806513fe27ec01d8469121e281402b82a50ef2496c0244057940a000c174853d00dd00b60018635005a01b201dc00300ae00ec4dc8003116e01944ff8b33164a25c40958049855e2d3a01dc0030076015c3378a008077016c0398077009200ec4ff800b00f22cec4998a6480f301e45a48b52809301dc02d805716662d2c5a7894913fe110c0244079889616dc0f292171c2101ce001805b00ae4204592803b0855016e4fc8003210201cc02d407780064204039c0d50855016e2d28a09140627ec4ea85290bce104438e855b00a227fa02bc05700b624e4001806513fe22dc4fd812b00df0abc504405d8576000a02dc00300ae25a415d8003164222dc03289ff0ea62c9c02d899d1659016e157800280af06f402b801513f10126001811b15ce3b440244057800642042158051140a3cd43998701083e27e2029c1bd1401010e02189fe8093037436e40238046037a022ca53022200c453e40338b2a0634546402b944203ac0db4023884e070c015400d83f6147433340099caa3ebc0e18fb6800f030c84140058b6a43948434003820e0034002800300a6002401940058046001c02480450b4e026485c8004808b03ec03c85e900060904380819900b50036001809903323be2002c00302b606a484381228007169c011800d0bde00142e08631177a01b40018079092a03c201fc05d20a10036011803f001a0644028809901f648e408f403f813203ec02281288067067404c81b48047041c00481010132008c07d8033020e169403c85e90bea1adc01f806f0a7a015a037d0890289015e08a8926807f01e4093812f03f2002a019c079006614f40af403381f6169403c803f054a1d2404c819b0ac9008e011800502be00cc03c405585be179c2fa815d0d6e1b04162403380aa00cc011812500ae0b7c2b5800a80af01dc0944055806601dc04c8a2102fe059c022c08d02c500ce08081070b4e01e429e85e710a5008e6b58023013201140198106808b01e401180450202057c089853d0395008e0118128808b002408340338bda0152011c0850045002602b80090066058c0c280050c5e17bc036808100dd00260198163008a0024006806f80e602340c14047822231040054045830a00ce0b185a7000a00cc022804714a6015c006801d177a04d40ad8a210bda14a40df92b880af00cc004c047085a17040cc811b033e3bcc0ed863121da069c004404782c6) (ReplayFast.packedGroup 6 0x874020400b803227ec4fc8a050b6a434400487790df6002c01d80bf007e27da005c77901ba187c37d87990015007e5968af508e62c82008c70f1735002600489f9000e009c2f3800913f610444bc855a801b14cc04c803b015a17c41698062801300340048092801b00440068023003e004400680230d2e009428e8c42804b146c606922703f6284c169804f018a009200fcc1514c1004600f8011001a00642f3800513c224dc4888202803f0044006802f0062146c2948ad5014a489c00f40118132003400c8011088a0b6c02d8535011201c400e8647017e01bc0188b8280b70044006805b244e30547c2851b0149016e006829d005d004600680110062299a008c099001a00642f385b5007602fc01c8443011e00446658c8f0a3a285a01cc7ad005d004608d808f1da2018449d86cd05be06bc0088e5c801b0064006803913be283c66d8c668073008c52980190076016c006802314a6006401d80bf000e015c5278a0f01a2111401c82db0b6a44ec05e80110d4100360118a53003200ec006805b014a015a02dc51b0a66016602e8a548093290c02c8a58801b0a5c01d9209000a0032022c0f114aa14dc0de80e28047006401a85a70bce06fc02280230e4d0116390846f089e293a01ac1e701bd00be46f80ce80030aac000402d813e0002015c097000100a60398000804b14743f7400d801a255a010c01503c1006e04980f1243900660038026802f04f41b0800a80272974003c0d5002629f428e80068027005c28e8a590026281200bcc9102c6005c009809314b217a407d40179922058c5a080fb0081004e0b1809b0076079c0888cdd001300c4042400782c627fc5308c1514a5001608d80dd000a058c119807904f2341402b8007004224e2003c5290366427c95b400582c60004002808b0236037404980410466031c0468ef300e6001c023921318261c0c0fd80c90d0e0fa49368090800f10ac77940058126010406a808d004a179c2948cca8003001c00080b5072e000406a802c8003000406c84ed000e02c40b18027000a002428382c10026037406680790032044452b809313be03c429f80168033280c02089d50a7e09e400bcc4d0fa9004e00080070162009c0028009058203642838017002600bc7958363013a16540c7401380f2001c0588efd0692004c02480f4802f0b0400080070132050c08d847b013a3872002c5e702c6026406b8017000a29545008d891f35001606c84ed0a4a001402d89f8800b149400380b10009005e00380b1149e298c2928005802a415c0054001816600b4000800500f6001c01d837f246a0ad4065882d002d001600282c1000241bc321821f0031005e03d801701f1006601d82b1015202aa002ca49000d000601d80050952000400d801900520ea445091450b3a165c03583ee8033000400d8019005a001c002839701f2333c2a18163026e04cc01a80c10056025201ac87d1cb1006e01d80f300020ac4110829905690006003802d105a000400d8017072e03e200bc6030c0a18ec00b401b8196001a00bc60302e50006002811b0116077429280171dda000406780ea802f046c00d808b11a629e41e780171292030a00dc08b07b2036a00cc007071600b2004c07f00fa02e405b801b003208849464005800a00d401388b1001201140df8907140a01143918c2f17ad01160498b9b0a7a02ea004c0e1089e0024617890d0a3a32ea004c89b0a3a2524498400593fe00140228928800b27fc002803b000e10ac03a80f90c02027400480e900d2130425c81fb015245f47d3855f154e0bdc50940698716001a01ac035122a27fc52980430062310a01ac02702c6011c0df88b114ca14fc1b2800a800b001448b8c11166604440188c46800b03bc0418449000a24bc63b806914aa00d45a7400592920012077cb3501dd00165298005124903be0168007072e020c0778fb91f86131404e8fc481df0d24003408394ca2d2c6388083190a24ac3918c2481c302742d28c2f1b65037e390901c81b703dc77640d3a506002c09e871e81830ee401580de806b00d483b409581160252059c11b0116037404ac0651dd901be00a85250db100b62158006802727a413c8076801314fc1994007805a0304003809501c202cc037807b0c02180c30280d31f4636d420188f5002640340048fbd079a009c0778d1b04b1034e00380b300f6036a003cdaf01fe3ef40608007201a06b406940ff818203fc5328027089e29ea07fc0c1013a03fa077c0f5089e03ba07fcfc10182063207eca0511de285a015c6030c0a0d9a000c0010055000e0dd800281f7188400140d581aa000a07cc85b0005029e0538002814b029400140f78002096a027c04f000503d60008b1281e7000471940f180022d42077c00113c903ae000852a81d30fdc00140e780021b12072c33d0005038e00082f881c3178400140df8002068a06dc0011bc103664c9800281af177400140d383e6000a068c001190d033672680028197000406640c9800242a2063c001128d031645280028187000443440c1997e000a05fc7e1000502f678e8002817700045da40b5994a000a059cca1000502c62148002815b176c001409f8bae000a04dc62d000502663198002812f174c00140958b76000a049c001144102460008a1e811b000449e408b8002076a043c0011609)) (q (ReplayFast.packedGroup 5 0x14a46488bfe800f039c0208c91005213b46cf80a6800b00040168007004e002400680050102003c049805713be295c92385b30a7e028c507400f8012244400b4005800200140038009001e058c574801100262952008c537002a06c2007c0270bce058c03a8ae9001e131c29b400f95d2003a006c0091582058c64880131582001c01385e7000213b407890be8013001c0138001005a00ac00680090022015c52185270806313c02c84450a66039403382308023058c08880388013001c013800100520044040801d01ba046c00480770a7e0274792400982c60034008801d00ae046c06e800503f6012c0008081005a00a400d851d006a00241b9804d06c6384c78d81c301f9006e008801d002e015a008c00109da362400b801114a9005e0b18013822200ba006c007000201ec03a8d8900660032008c007004e015c0768a58801f179c2638a54801b32442768007004e179c8db40098a3a29f2002c007004e002400084ed001a03c4648800514b1003601385e70012058c006804100da04442948666801b0004004802702c600344ea848713c100362d285e709da14a491840098012179c00c4009800213b400489f9000e002c50081d10966280c03d80148017009c64880010102280c29f8979015d002600c800902c600042768d8909c2133c52a40098c2a000403a80810012002c02b802902c6037466b811b1bfa384c0e18ee51e35002e000808100ea033404e803316be0d6c6be4009800201d402f800100520374032811b01163bca002c5e70a7a1dea000c1630012001c00081110076003c05f800b000a011404c89df001a0a5c9238048801b024c2d38a0f12a20a441618a58801700ec0078099015a002c004800102220424006801100ad003601d80930b4e0374521844505b6149c02c8055001a283a008c48b21d1003e00480010222002c00885e714aa13c439a800e8023004400480010222024c02181bf0016179c2d380dd003a1ff45214011801200040888093008606fc00585e70b4e075c00d400b8002002408880128007009c5ab804080030024003800113fe000c469803d01d6043c050896a8007001c005800113fe000c0088093003e06fc00b4011800e002c00089ff0006008c00880868047001c005800113fe000c00c800113fe06fc0504017852e034a001cb3b008e2c8416f81bf15ee005c63440018032002c0048001007602fc02980dd00820b7c4f8800d246d000604c80030082026401d80ad0916006400582df00120424661882d0002008c002920d006d008e94189f08017001c013800b00a227fa005c00b000e008c0134005800a225a011c5e71922) (q (ReplayFast.packedGroup 1 0x24500800300f60082001c6151406002c00182d3009d002e29f85b30a4a324473b40098c2a179c002800a800f0014000823300f2001c01385e701ce) (ReplayFast.packedGroup 0 0xc8001000a001c4ea89f909da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28742 : (runProg 6 (evenMask 217) (s28742,get4 s28742 0) p28742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h56 h64 h76 h84 h85 h90 h91 h95 h104 h106 h107 h109 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s28742 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4259 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z2074 104),Z5736,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 Z3201 126),(R Z6721 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4659 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1222,(R (R Z5178 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u104 Z2489 104),(R Z5849 u117 117),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3452,Z6893,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4849 u76 76) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1653 u95 95),(R Z5346 u90 90),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2706,Z6120,Z2706,Z2706⟩,⟨Z3713,(R Z7124 u44 44),Z3713,Z3713⟩⟩,⟨⟨Z699,(R Z4970 u107 107),Z699,Z699⟩,⟨(R u104 Z1850 104),(R Z5565 u109 109),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u57 Z2947 57),(R Z6416 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3886,(R Z7452 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4371,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5117 u20 20) u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2204,(R (R Z5770 u106 106) u117 117),Z2204,Z2204⟩,⟨(R Z3235 u64 64),Z6753,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4740 u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5204 u90 90) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2542 121),Z5968,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,(R Z6923 u95 95),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4881 u76 76) u109 109),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u65 Z1701 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2780 62),Z6184,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3759,(R Z7167 u44 44),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z725 7),Z5006,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,(R (R Z5617 u107 107) u109 109),Z1871,Z1871⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6521,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7628 u44 44),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4518 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1102 u30 30),(R (R Z5137 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2321,(R Z5796 u107 107),Z2321,Z2321⟩,⟨Z3322,Z6791,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1459,(R Z5264 u117 117),Z1459,Z1459⟩,⟨Z2612,Z6017,Z2612,Z2612⟩,⟨Z3596,Z7016,Z3596,Z3596⟩⟩,⟨⟨Z609,(R (R Z4910 u20 20) u84 84),Z609,Z609⟩,⟨(R Z1760 u106 106),(R (R (R Z5393 u90 90) u109 109) u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 Z2832 56),(R Z6256 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3808,(R Z7205 u28 28),Z3808,Z3808⟩⟩,⟨⟨Z779,(R Z5031 u109 109),Z779,Z779⟩,⟨(R u104 Z1952 104),Z5661,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6600 u95 95),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,⟨(R Z4087 u107 107),(R (R Z7765 u28 28) u44 44),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4591 u107 107) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z5826 u109 109),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3386,(R Z6859 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4791 u76 76) u90 90) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1562,(R Z5290 u109 109),Z1562,Z1562⟩,⟨Z2657,(R Z6068 u95 95),Z2657,Z2657⟩,⟨Z3647,(R Z7058 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z657,Z4935,Z657,Z657⟩,⟨Z1814,(R Z5524 u109 109),Z1814,Z1814⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6333 u44 44),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3864,Z7270,Z3864,Z3864⟩⟩,⟨⟨Z811,(R (R (R Z5064 u20 20) u84 84) u107 107),Z811,Z811⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5708 u106 106) u107 107),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3121,Z6664,Z3121,Z3121⟩,(R (R Z4162 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4271 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5087 u20 20) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R u104 Z2080 104) u120 120),(R Z5743 u117 117),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u126 Z3205 126),Z6733,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z268,(R Z4679 u117 117),Z268,Z268⟩,⟨(R Z1232 u120 120),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u104 Z2497 104),(R Z5859 u117 117),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3469,Z6898,Z3469,Z3469⟩⟩,⟨⟨Z440,(R (R Z4862 u76 76) u106 106),Z440,Z440⟩,⟨(R Z1657 u95 95),(R (R Z5354 u90 90) u107 107),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6131 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3719,(R Z7131 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z703,(R Z4981 u106 106),Z703,Z703⟩,⟨Z1854,(R Z5583 u117 117),Z1854,Z1854⟩,⟨(R u121 Z2953 121),(R Z6436 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z3975 u76 76),(R Z7470 u44 44),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4407 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R Z5121 u20 20) u84 84),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z2285,(R Z5777 u106 106),Z2285,Z2285⟩,⟨(R Z3261 u95 95),Z6758,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4744 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1369 91),(R Z5231 u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2560,Z5980,Z2560,Z2560⟩,⟨Z3547,Z6931,Z3547,Z3547⟩⟩,⟨⟨Z515,(R Z4888 u76 76),Z515,Z515⟩,⟨Z1714,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1714,Z1714⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6200 u95 95),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3764,Z7172,Z3764,Z3764⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5012 u106 106) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1893,(R Z5630 u109 109),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6538 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4042 u76 76),(R Z7714 u44 44),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4545,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1108 85),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z2401,(R Z5805 u107 107),Z2401,Z2401⟩,⟨Z3341,(R Z6829 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z5271 u106 106),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2623,Z6028,Z2623,Z2623⟩,⟨Z3614,Z7026,Z3614,Z3614⟩⟩,⟨⟨Z626,(R (R Z4915 u20 20) u84 84),Z626,Z626⟩,⟨Z1765,(R Z5401 u90 90),Z1765,Z1765⟩,⟨Z2868,Z6269,Z2868,Z2868⟩,⟨Z3827,Z7219,Z3827,Z3827⟩⟩,⟨⟨Z787,(R Z5038 u117 117),Z787,Z787⟩,⟨(R u104 Z1961 104),(R (R Z5672 u107 107) u109 109),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6622,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨Z4119,(R Z7773 u95 95),Z4119,Z4119⟩⟩⟩,⟨⟨⟨Z141,(R Z4614 u107 107),Z141,Z141⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z5831 u109 109),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3424,Z6867,Z3424,Z3424⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1579 u27 27),(R Z5299 u117 117),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2663,Z6089,Z2663,Z2663⟩,⟨Z3656,Z7067,Z3656,Z3656⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4942 u90 90) u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1818,(R Z5538 u117 117),Z1818,Z1818⟩,⟨(R u57 Z2933 57),Z6342,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3874,Z7290,Z3874,Z3874⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5068 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2016 71),(R (R Z5713 u106 106) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6690 u44 44),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4279 u90 90) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5107 u20 20) u84 84) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2086 57),(R (R Z5755 u106 106) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),Z6741,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z287,Z4729,Z287,Z287⟩,⟨(R u57 Z1242 57),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2507,(R Z5871 u117 117),Z2507,Z2507⟩,⟨Z3489,Z6904,Z3489,Z3489⟩⟩,⟨⟨Z456,(R (R Z4867 u76 76) u106 106),Z456,Z456⟩,⟨(R u1 Z1672 1),(R (R Z5363 u90 90) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2740,Z6144,Z2740,Z2740⟩,⟨Z3737,(R Z7138 u95 95),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z710 7),(R Z4987 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1858,Z5602,Z1858,Z1858⟩,⟨(R u121 Z2957 121),Z6448,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z3986 u76 76) u90 90),(R Z7512 u28 28),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4439 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R Z5127 u20 20) u84 84),(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R u85 (R Z1075 u69 69) 85) u117 117)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5784 u106 106) u117 117),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3294 126),(R Z6769 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4749 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5249 u107 107),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2582,(R Z5996 u95 95),Z2582,Z2582⟩,⟨Z3566,Z6953,Z3566,Z3566⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4894 u76 76) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1729,(R (R Z5383 u90 90) u107 107),Z1729,Z1729⟩,⟨(R u126 Z2815 126),(R Z6218 u44 44),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3780,Z7191,Z3780,Z3780⟩⟩,⟨⟨Z762,(R (R Z5017 u106 106) u117 117),Z762,Z762⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z5638,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z3021 57),(R Z6562 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4055,(R Z7745 u28 28),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4559 u106 106) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1115,(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),Z1115,Z1115⟩,⟨Z2409,(R (R Z5813 u107 107) u117 117),Z2409,Z2409⟩,⟨Z3355,(R Z6841 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1530 126),(R (R Z5277 u107 107) u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2634,Z6032,Z2634,Z2634⟩,⟨Z3618,Z7040,Z3618,Z3618⟩⟩,⟨⟨(R Z646 u69 69),(R Z4921 u90 90),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1773,(R Z5410 u90 90),Z1773,Z1773⟩,⟨(R (R Z2874 u117 117) u120 120),Z6288,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3833,(R Z7244 u44 44),Z3833,Z3833⟩⟩,⟨⟨Z799,(R Z5053 u117 117),Z799,Z799⟩,⟨Z1975,(R Z5680 u109 109),Z1975,Z1975⟩,⟨Z3105,(R Z6640 u44 44),Z3105,Z3105⟩,⟨(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7827 u44 44),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨Z163,(R Z4627 u109 109),Z163,Z163⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5838,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3430,Z6884,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4822 u76 76) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5309 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2671 56),Z6102,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3670,Z7075,Z3670,Z3670⟩⟩,⟨⟨Z684,(R Z4946 u90 90),Z684,Z684⟩,⟨Z1834,(R (R Z5547 u106 106) u117 117),Z1834,Z1834⟩,⟨(R u57 Z2939 57),(R Z6368 u95 95),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3878,(R Z7355 u28 28),Z3878,Z3878⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u71 Z2022 71),(R (R Z5721 u107 107) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6704,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4306 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R Z5113 u20 20) u84 84),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5761 u106 106) u109 109),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3231,Z6748,Z3231,Z3231⟩⟩,⟨⟨Z292,(R (R Z4735 u76 76) u90 90),Z292,Z292⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5198 u90 90) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2524 57),Z5958,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3503,(R Z6913 u44 44),Z3503,Z3503⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4875 u76 76) u107 107),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u65 Z1694 65),(R Z5368 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2745 u21 21),Z6164,(R Z2745 u21 21),(R Z2745 u21 21)⟩,⟨Z3754,Z7152,Z3754,Z3754⟩⟩,⟨⟨(R u7 Z719 7),Z4996,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 Z1862 104),(R (R Z5608 u106 106) u107 107),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2961 121),Z6508,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4002 u76 76),(R Z7608 u44 44),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4478 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,(R (R Z5131 u20 20) u84 84),Z1095,Z1095⟩,⟨(R Z2316 u46 46),(R (R Z5790 u107 107) u109 109),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3315 u120 120),Z6785,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5258 u106 106),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2607,Z6004,Z2607,Z2607⟩,⟨Z3589,(R Z6993 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z557,(R (R (R Z4905 u20 20) u84 84) u90 90),Z557,Z557⟩,⟨Z1750,(R (R Z5388 u90 90) u107 107),Z1750,Z1750⟩,⟨Z2825,Z6236,Z2825,Z2825⟩,⟨Z3801,Z7195,Z3801,Z3801⟩⟩,⟨⟨Z774,(R Z5023 u107 107),Z774,Z774⟩,⟨Z1931,Z5652,Z1931,Z1931⟩,⟨(R u121 Z3045 121),(R Z6580 u95 95),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4071,(R Z7751 u28 28),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4583 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1128,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z1128,Z1128⟩,⟨Z2427,(R (R Z5819 u109 109) u117 117),Z2427,Z2427⟩,⟨Z3375,(R Z6846 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4780 u76 76) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1542 126),(R Z5285 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2646,Z6048,Z2646,Z2646⟩,⟨Z3633,Z7046,Z3633,Z3633⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z4928 u107 107),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1790,(R Z5417 u90 90),Z1790,Z1790⟩,⟨(R u56 Z2879 56),Z6308,(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3860,(R Z7255 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5060 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1993 7),Z5687,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3117,Z6652,Z3117,Z3117⟩,⟨(R (R Z4147 u20 20) u84 84),(R Z7850 u44 44),(R (R Z4147 u20 20) u84 84),(R (R Z4147 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4643 u109 109),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u56 Z1197 56),(R (R Z5172 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2484,(R Z5843 u117 117),Z2484,Z2484⟩,⟨Z3446,Z6888,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z421 65),(R Z4833 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1646,(R (R Z5332 u90 90) u109 109),Z1646,Z1646⟩,⟨(R u56 Z2683 56),Z6111,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3707,Z7100,Z3707,Z3707⟩⟩,⟨⟨Z690,(R Z4951 u90 90),Z690,Z690⟩,⟨Z1846,(R Z5560 u109 109),Z1846,Z1846⟩,⟨(R u57 Z2943 57),Z6392,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3882,Z7436,Z3882,Z3882⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u104 Z2061 104),(R Z5726 u109 109),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 Z3197 126),Z6712,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4263 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u104 Z2077 104) u120 120),Z5737,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u126 Z3202 126),Z6725,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4667,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u104 Z2491 104),Z5852,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3454,Z6894,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4851 u76 76) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1654 u95 95),(R Z5350 u90 90),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R Z2713 u120 120),Z6126,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3715,(R (R Z7128 u28 28) u95 95),Z3715,Z3715⟩⟩,⟨⟨Z700,(R Z4971 u109 109),Z700,Z700⟩,⟨(R u104 Z1851 104),(R Z5573 u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2948 57),Z6424,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z3895 u76 76),(R Z7459 u95 95),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4383 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1051 85),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z2207,(R Z5772 u106 106),Z2207,Z2207⟩,⟨Z3258,(R Z6754 u28 28),Z3258,Z3258⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4741 u76 76) u106 106),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5206 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2547 121),Z5970,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3534,Z6926,Z3534,Z3534⟩⟩,⟨⟨Z493,(R (R Z4882 u76 76) u109 109),Z493,Z493⟩,⟨(R u65 Z1703 65),(R (R (R Z5374 u90 90) u106 106) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2781 62),Z6192,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3760,(R Z7168 u44 44),Z3760,Z3760⟩⟩,⟨⟨(R u71 Z733 71),Z5007,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1876,(R Z5625 u109 109),Z1876,Z1876⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6524,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4019 u76 76) u109 109),(R (R Z7693 u28 28) u44 44),(R (R Z4019 u76 76) u109 109),(R (R Z4019 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4519 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1103 85),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u126 Z2388 126),(R (R Z5798 u107 107) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3326,(R Z6796 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1469 u21 21) u30 30),Z5266,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2613,Z6020,Z2613,Z2613⟩,⟨Z3610,(R Z7023 u44 44),Z3610,Z3610⟩⟩,⟨⟨Z620,(R (R (R Z4911 u20 20) u84 84) u106 106),Z620,Z620⟩,⟨(R Z1762 u106 106),(R (R Z5395 u90 90) u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 Z2833 56),(R Z6260 u95 95),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3809,Z7207,Z3809,Z3809⟩⟩,⟨⟨Z780,(R (R Z5032 u109 109) u117 117),Z780,Z780⟩,⟨(R u104 Z1953 104),(R (R Z5664 u106 106) u109 109),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6602,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,⟨(R Z4091 u109 109),(R Z7766 u28 28),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4595 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2450 u107 107) u109 109),(R Z5827 u109 109),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3388,Z6860,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4792 u76 76) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1563,Z5292,Z1563,Z1563⟩,⟨Z2658,Z6076,Z2658,Z2658⟩,⟨Z3649,Z7061,Z3649,Z3649⟩⟩,⟨⟨Z663,(R Z4938 u90 90),Z663,Z663⟩,⟨(R Z1815 u107 107),(R Z5532 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6334 u44 44),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3866,(R Z7274 u44 44),Z3866,Z3866⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5710 u106 106),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3123,Z6666,Z3123,Z3123⟩,(R (R Z4163 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4274 u90 90) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5103 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z5748 u117 117),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u126 Z3206 126),Z6735,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z269,Z4691,Z269,Z269⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5185 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u104 Z2498 104),Z5862,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3470,Z6899,Z3470,Z3470⟩⟩,⟨⟨Z446,(R (R Z4863 u76 76) u106 106),Z446,Z446⟩,⟨Z1658,(R (R Z5355 u90 90) u109 109),Z1658,Z1658⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6132 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3722,(R (R Z7133 u28 28) u44 44),Z3722,Z3722⟩⟩,⟨⟨Z704,(R Z4982 u107 107),Z704,Z704⟩,⟨(R u104 Z1855 104),Z5586,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2954 121),Z6440,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7483 u44 44),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4431 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u117 117),(R (R Z5122 u20 20) u84 84),(R (R u85 (R Z1072 u69 69) 85) u117 117),(R (R u85 (R Z1072 u69 69) 85) u117 117)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z5779 u106 106) u117 117),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R Z3263 u95 95),(R Z6760 u44 44),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4745 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u91 Z1370 91),Z5236,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2576,Z5988,Z2576,Z2576⟩,⟨Z3550,(R Z6936 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z518 u27 27),(R Z4889 u76 76),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1723,(R (R Z5380 u90 90) u106 106),Z1723,Z1723⟩,⟨(R u62 Z2789 62),Z6202,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3775,Z7180,Z3775,Z3775⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5013 u106 106) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1894,(R Z5631 u109 109),Z1894,Z1894⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6554 u28 28) u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4043 u76 76),(R Z7728 u44 44),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4551,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1109 85),(R (R Z5146 u20 20) u84 84),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z2402,(R Z5806 u107 107),Z2402,Z2402⟩,⟨Z3351,(R Z6835 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z334,(R (R (R Z4763 u20 20) u76 76) u84 84),Z334,Z334⟩,⟨(R u85 Z1481 85),(R (R Z5273 u106 106) u117 117),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2626,Z6029,Z2626,Z2626⟩,⟨Z3615,(R Z7032 u44 44),Z3615,Z3615⟩⟩,⟨⟨Z628,(R (R (R Z4917 u20 20) u84 84) u117 117),Z628,Z628⟩,⟨Z1767,(R Z5403 u90 90),Z1767,Z1767⟩,⟨Z2869,Z6271,Z2869,Z2869⟩,⟨Z3828,(R Z7223 u44 44),Z3828,Z3828⟩⟩,⟨⟨Z788,Z5042,Z788,Z788⟩,⟨(R u104 Z1962 104),(R Z5674 u107 107),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6628,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨(R (R Z4122 u20 20) u84 84),(R (R Z7778 u44 44) u95 95),(R (R Z4122 u20 20) u84 84),(R (R Z4122 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z156,(R Z4618 u107 107),Z156,Z156⟩,⟨(R u71 Z1161 71),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2454,(R (R Z5833 u109 109) u117 117),Z2454,Z2454⟩,⟨Z3425,(R Z6878 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4797 u76 76) u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1606,Z5301,Z1606,Z1606⟩,⟨Z2665,Z6092,Z2665,Z2665⟩,⟨Z3661,Z7071,Z3661,Z3661⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4943 u90 90) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1821,Z5540,Z1821,Z1821⟩,⟨(R u57 Z2935 57),Z6348,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3875,(R Z7297 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u71 Z2018 71),(R Z5715 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6694 u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R (R Z4174 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4283 u90 90) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5108 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R (R Z5756 u106 106) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3210 126),(R Z6744 u44 44),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z288,Z4730,Z288,Z288⟩,⟨(R u57 Z1244 57),(R (R Z5192 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2509 57),(R Z5915 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,Z6906,Z3498,Z3498⟩⟩,⟨⟨Z457,(R (R (R Z4868 u76 76) u107 107) u109 109),Z457,Z457⟩,⟨Z1680,(R (R Z5364 u90 90) u107 107),Z1680,Z1680⟩,⟨(R Z2741 u21 21),(R Z6154 u44 44),(R Z2741 u21 21),(R Z2741 u21 21)⟩,⟨Z3738,(R Z7143 u95 95),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z713 7),Z4990,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1859,Z5603,Z1859,Z1859⟩,⟨(R u121 Z2958 121),(R Z6494 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z3994 u76 76),Z7514,(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4455 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1076,Z1076⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z5785 u106 106) u117 117),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 Z3302 126),Z6773,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4750 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5250 u109 109),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2586,Z5998,Z2586,Z2586⟩,⟨Z3568,Z6965,Z3568,Z3568⟩⟩,⟨⟨Z547,(R (R Z4900 u76 76) u117 117),Z547,Z547⟩,⟨Z1735,(R (R Z5384 u90 90) u107 107),Z1735,Z1735⟩,⟨(R u126 Z2816 126),Z6224,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3782,(R Z7192 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z770,(R Z5019 u106 106),Z770,Z770⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5642,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z3029 57),(R Z6565 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4058 u90 90),(R Z7747 u28 28),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4570 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1118,Z1118⟩,⟨Z2413,(R Z5816 u107 107),Z2413,Z2413⟩,⟨Z3357,(R Z6842 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4768 u76 76) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1535 126),(R Z5279 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2635,Z6036,Z2635,Z2635⟩,⟨Z3619,Z7042,Z3619,Z3619⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z4923,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1779,(R Z5411 u90 90),Z1779,Z1779⟩,⟨(R (R Z2875 u117 117) u120 120),Z6292,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,⟨Z3854,(R Z7249 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z800,Z5056,Z800,Z800⟩,⟨Z1977,(R (R Z5683 u109 109) u117 117),Z1977,Z1977⟩,⟨Z3106,Z6641,Z3106,Z3106⟩,⟨(R (R Z4135 u20 20) u84 84),(R Z7828 u44 44),(R (R Z4135 u20 20) u84 84),(R (R Z4135 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4630 u109 109),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),(R Z5839 u117 117),(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3433,Z6885,Z3433,Z3433⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4828 u76 76) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5312,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2672 56),Z6106,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3671,(R Z7078 u44 44),Z3671,Z3671⟩⟩,⟨⟨Z686,(R Z4947 u90 90),Z686,Z686⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5549 u106 106),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u57 Z2940 57),Z6370,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3879,(R Z7393 u44 44),Z3879,Z3879⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2023 71),(R Z5723 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3181 62),Z6705,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4186 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4307 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z5114 u20 20) u84 84),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5762 u106 106) u109 109),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z3232 u64 64),Z6749,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z293,(R Z4737 u76 76),Z293,Z293⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5199 u90 90) u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2525 57),Z5960,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3505,Z6914,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4876 u76 76) u109 109),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u65 Z1695 65),(R (R Z5369 u90 90) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2772,Z6172,Z2772,Z2772⟩,⟨Z3756,(R Z7154 u44 44),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z720 7),Z5000,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z1863 104),(R (R Z5609 u106 106) u109 109),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 Z2962 121),Z6512,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4007 u76 76),Z7609,(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4498 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1098 u21 21) u30 30),(R (R Z5132 u20 20) u84 84),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R Z2318 u46 46),(R (R Z5791 u107 107) u109 109),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3318,Z6786,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1427 91),(R Z5260 u109 109),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2608,Z6008,Z2608,Z2608⟩,⟨Z3591,(R Z6994 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4907 u20 20) u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1754,(R (R Z5389 u90 90) u107 107),Z1754,Z1754⟩,⟨(R u56 Z2826 56),Z6240,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3803,(R Z7198 u44 44),Z3803,Z3803⟩⟩,⟨⟨Z775,(R Z5024 u107 107),Z775,Z775⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5654 u107 107),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z3046 121),(R Z6592 u95 95),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4079,(R Z7753 u28 28),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4586 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1129,Z1129⟩,⟨Z2435,(R Z5821 u109 109),Z2435,Z2435⟩,⟨Z3382,(R Z6847 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z362 71),(R Z4782 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 Z1546 126),(R Z5286 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2649,Z6052,Z2649,Z2649⟩,⟨Z3642,(R Z7049 u44 44),Z3642,Z3642⟩⟩,⟨⟨Z652,(R Z4929 u109 109),Z652,Z652⟩,⟨Z1791,(R Z5513 u109 109),Z1791,Z1791⟩,⟨(R u56 Z2882 56),(R Z6310 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3861,(R Z7258 u95 95),Z3861,Z3861⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5061 u20 20) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1995 7),(R Z5694 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3118,(R Z6658 u44 44),Z3118,Z3118⟩,(R (R (R Z4150 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4645 u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u56 Z1202 56),(R (R Z5173 u20 20) u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u104 Z2485 104),Z5845,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3447,Z6890,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z422 65),(R Z4838 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1649,(R (R Z5336 u90 90) u117 117),Z1649,Z1649⟩,⟨Z2694,Z6112,Z2694,Z2694⟩,⟨Z3708,(R Z7103 u44 44),Z3708,Z3708⟩⟩,⟨⟨Z692,Z4966,Z692,Z692⟩,⟨Z1847,(R Z5561 u109 109),Z1847,Z1847⟩,⟨(R u57 Z2944 57),Z6394,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3883,(R Z7445 u28 28),Z3883,Z3883⟩⟩,⟨⟨Z864,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z864,Z864⟩,⟨(R u104 Z2067 104),(R (R Z5728 u109 109) u117 117),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 Z3198 126),Z6713,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4266 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z897,Z897⟩,⟨(R u104 Z2078 104),(R Z5739 u117 117),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 Z3203 126),(R Z6727 u44 44),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4670,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5181 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2493,Z5856,Z2493,Z2493⟩,⟨Z3456,Z6895,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4860 u76 76) u106 106) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1655 u95 95),(R Z5351 u90 90),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6127,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3716,(R Z7129 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z701,(R Z4975 u117 117),Z701,Z701⟩,⟨Z1852,Z5575,Z1852,Z1852⟩,⟨(R u121 Z2949 121),Z6428,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z3973 u76 76),Z7465,(R Z3973 u76 76),(R Z3973 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4387 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1054 85),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R Z2210 u44 44),(R Z5774 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3259 u95 95),Z6756,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4742 u76 76) u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1312 u28 28),(R Z5225 u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2548 121),Z5972,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,(R Z6928 u44 44),Z3545,Z3545⟩⟩,⟨⟨Z500,(R Z4883 u76 76),Z500,Z500⟩,⟨(R u65 Z1704 65),(R (R Z5376 u90 90) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6194 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3762,(R Z7169 u44 44),Z3762,Z3762⟩⟩,⟨⟨(R u71 Z736 71),(R Z5008 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1879,(R Z5626 u109 109),Z1879,Z1879⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6526,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4026 u76 76),(R Z7695 u28 28),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4523 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1105 85),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u126 Z2390 126),(R Z5800 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3335,Z6804,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1470 u30 30),(R (R Z5268 u106 106) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2619,Z6022,Z2619,Z2619⟩,⟨Z3611,Z7024,Z3611,Z3611⟩⟩,⟨⟨Z621,(R (R (R Z4913 u20 20) u84 84) u109 109),Z621,Z621⟩,⟨(R Z1763 u106 106),(R (R Z5396 u90 90) u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2834 56),Z6264,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3823,(R Z7211 u44 44),Z3823,Z3823⟩⟩,⟨⟨Z782,(R Z5035 u109 109),Z782,Z782⟩,⟨(R u104 Z1954 104),(R Z5666 u106 106),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3071,(R Z6614 u44 44),Z3071,Z3071⟩,⟨(R Z4107 u117 117),(R Z7767 u28 28),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4598 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2451 u109 109),(R (R Z5828 u109 109) u117 117),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3390,Z6861,Z3390,Z3390⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4793 u76 76) u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1574 u27 27),(R Z5294 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2660,Z6080,Z2660,Z2660⟩,⟨Z3651,(R Z7064 u44 44),Z3651,Z3651⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4939 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1816 u107 107),(R Z5533 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z6337,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,⟨Z3868,(R Z7287 u44 44),Z3868,Z3868⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5066 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5711 u106 106),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3124,Z6668,Z3124,Z3124⟩,(R (R Z4166 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4275 u90 90) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R (R Z5104 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z5749 u117 117),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u126 Z3207 126),(R Z6738 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z270,Z4706,Z270,Z270⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5186 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u104 Z2500 104),(R Z5864 u117 117),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3471,Z6900,Z3471,Z3471⟩⟩,⟨⟨Z452,(R (R (R Z4864 u76 76) u106 106) u117 117),Z452,Z452⟩,⟨(R u1 Z1663 1),(R Z5357 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2722,(R Z6136 u95 95),Z2722,Z2722⟩,⟨Z3733,(R Z7134 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z705,(R Z4983 u109 109),Z705,Z705⟩,⟨(R u104 Z1856 104),(R Z5590 u109 109),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u121 Z2955 121),Z6442,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z7484 u44 44),(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨Z35,(R Z4434 u107 107),Z35,Z35⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u117 117),(R (R (R Z5123 u20 20) u84 84) u117 117),(R (R u85 (R Z1073 u69 69) 85) u117 117),(R (R u85 (R Z1073 u69 69) 85) u117 117)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5781 u106 106),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3291 126),Z6761,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4746 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 Z1375 91),(R Z5239 u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2579,(R Z5990 u28 28),Z2579,Z2579⟩,⟨Z3563,Z6940,Z3563,Z3563⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4890 u76 76) u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1724,(R (R Z5381 u90 90) u106 106),Z1724,Z1724⟩,⟨(R u62 Z2790 62),Z6208,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3776,Z7188,Z3776,Z3776⟩⟩,⟨⟨(R u71 Z749 71),(R Z5015 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1897,Z5633,Z1897,Z1897⟩,⟨(R u57 Z3019 57),(R (R Z6555 u28 28) u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4046 u76 76),(R Z7742 u28 28),(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4554 u106 106) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,(R (R Z5147 u20 20) u84 84),Z1113,Z1113⟩,⟨Z2404,(R Z5810 u107 107),Z2404,Z2404⟩,⟨Z3352,(R (R Z6839 u28 28) u95 95),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u85 Z1490 85),(R Z5275 u106 106),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2631,Z6030,Z2631,Z2631⟩,⟨Z3616,Z7038,Z3616,Z3616⟩⟩,⟨⟨Z631,(R (R Z4919 u20 20) u84 84),Z631,Z631⟩,⟨Z1770,(R Z5406 u90 90),Z1770,Z1770⟩,⟨(R (R Z2872 u117 117) u120 120),Z6272,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,⟨Z3829,Z7224,Z3829,Z3829⟩⟩,⟨⟨Z794,(R Z5043 u117 117),Z794,Z794⟩,⟨(R u104 Z1963 104),(R (R Z5676 u107 107) u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6632,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨(R (R Z4123 u20 20) u84 84),(R Z7799 u44 44),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z159,(R Z4619 u107 107),Z159,Z159⟩,⟨(R u71 Z1165 71),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R Z5834 u109 109) u117 117),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3427,(R Z6879 u44 44),Z3427,Z3427⟩⟩,⟨⟨Z387,(R (R Z4798 u76 76) u90 90),Z387,Z387⟩,⟨Z1614,Z5302,Z1614,Z1614⟩,⟨Z2666,Z6094,Z2666,Z2666⟩,⟨Z3663,(R Z7072 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z680,(R (R Z4944 u90 90) u109 109),Z680,Z680⟩,⟨Z1822,(R (R Z5542 u106 106) u107 107),Z1822,Z1822⟩,⟨(R u57 Z2936 57),Z6352,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3876,(R Z7303 u44 44),Z3876,Z3876⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5071 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2019 71),(R Z5716 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6698 u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4291 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5109 u20 20) u84 84),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u57 Z2095 57),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3211,Z6745,Z3211,Z3211⟩⟩,⟨⟨Z290,(R (R (R Z4733 u20 20) u76 76) u84 84),Z290,Z290⟩,⟨(R u57 Z1245 57),(R Z5196 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2512 57),Z5942,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3500,Z6909,Z3500,Z3500⟩⟩,⟨⟨Z459,(R (R Z4869 u76 76) u107 107),Z459,Z459⟩,⟨(R u65 Z1689 65),(R (R Z5365 u90 90) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2743 u21 21),(R Z6155 u44 44),(R Z2743 u21 21),(R Z2743 u21 21)⟩,⟨Z3739,(R Z7148 u44 44),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z714 7),(R Z4993 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1860,(R Z5604 u117 117),Z1860,Z1860⟩,⟨(R u121 Z2959 121),(R Z6500 u95 95),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z3995 u76 76),Z7520,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4465,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1088,Z1088⟩,⟨Z2310,(R Z5788 u106 106),Z2310,Z2310⟩,⟨(R u126 Z3303 126),Z6780,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5252,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2589,Z6000,Z2589,Z2589⟩,⟨Z3569,Z6984,Z3569,Z3569⟩⟩,⟨⟨Z548,(R Z4903 u76 76),Z548,Z548⟩,⟨Z1741,(R (R Z5385 u90 90) u107 107),Z1741,Z1741⟩,⟨(R u126 Z2818 126),Z6226,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3784,(R Z7193 u95 95),Z3784,Z3784⟩⟩,⟨⟨Z771,(R Z5020 u106 106),Z771,Z771⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z5643 u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z3030 57),(R Z6572 u95 95),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4059 u90 90),(R Z7748 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4575 u106 106) u117 117),Z87,Z87⟩,⟨Z1119,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1119,Z1119⟩,⟨Z2425,(R Z5817 u109 109),Z2425,Z2425⟩,⟨Z3372,(R (R Z6844 u28 28) u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4774 u76 76) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1536 126),(R (R Z5281 u107 107) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2640,Z6040,Z2640,Z2640⟩,⟨Z3620,(R Z7043 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z4925,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨Z1787,(R (R Z5413 u90 90) u117 117),Z1787,Z1787⟩,⟨(R Z2876 u120 120),Z6294,(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨Z3858,(R Z7250 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z804,(R (R (R Z5057 u20 20) u84 84) u90 90),Z804,Z804⟩,⟨(R u7 Z1990 7),(R Z5685 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3107,Z6644,Z3107,Z3107⟩,⟨(R (R Z4138 u20 20) u84 84),Z7832,(R (R Z4138 u20 20) u84 84),(R (R Z4138 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4635 u109 109) u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1182,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1182,Z1182⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z5841,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3443,Z6886,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4829 u76 76) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1643,(R (R Z5330 u90 90) u106 106),Z1643,Z1643⟩,⟨(R u56 Z2677 56),Z6108,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3675,Z7079,Z3675,Z3675⟩⟩,⟨⟨Z687,(R (R Z4948 u90 90) u117 117),Z687,Z687⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5550 u106 106),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u57 Z2941 57),Z6380,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3880,(R Z7401 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z2057 104),(R Z5724 u107 107),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6708,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R (R Z4187 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4310 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z958 91),(R (R Z5115 u20 20) u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2161 u46 46),(R (R (R Z5764 u106 106) u109 109) u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3233 u64 64),Z6750,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4738 u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 Z1279 121),(R (R Z5200 u90 90) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2535 121),Z5962,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3528,Z6915,Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4877 u76 76) u109 109),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u65 Z1698 65),(R Z5371 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6174,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3757,Z7155,Z3757,Z3757⟩⟩,⟨⟨(R u7 Z722 7),(R Z5003 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1864,(R (R Z5613 u106 106) u117 117),Z1864,Z1864⟩,⟨(R u121 Z2963 121),(R Z6518 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4010 u76 76) u106 106),(R Z7614 u44 44),(R (R Z4010 u76 76) u106 106),(R (R Z4010 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4506,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1100 u21 21) u30 30),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R Z1100 u21 21) u30 30),(R (R Z1100 u21 21) u30 30)⟩,⟨(R Z2319 u46 46),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3319,(R Z6789 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5261,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2610,(R Z6014 u44 44),Z2610,Z2610⟩,⟨Z3593,(R Z7003 u95 95),Z3593,Z3593⟩⟩,⟨⟨Z599,(R (R Z4908 u20 20) u84 84),Z599,Z599⟩,⟨Z1757,(R (R Z5391 u90 90) u109 109),Z1757,Z1757⟩,⟨(R u56 Z2827 56),Z6244,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3805,Z7199,Z3805,Z3805⟩⟩,⟨⟨Z776,(R (R Z5025 u107 107) u117 117),Z776,Z776⟩,⟨(R (R Z1948 u40 40) u46 46),Z5657,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6594 u95 95),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,⟨(R Z4082 u106 106),(R (R Z7763 u28 28) u44 44),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4587 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2437,(R Z5823 u109 109),Z2437,Z2437⟩,⟨Z3384,(R (R Z6852 u44 44) u95 95),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4785 u76 76) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1555,(R Z5287 u109 109),Z1555,Z1555⟩,⟨Z2652,Z6060,Z2652,Z2652⟩,⟨Z3644,Z7050,Z3644,Z3644⟩⟩,⟨⟨Z653,Z4932,Z653,Z653⟩,⟨Z1797,Z5519,Z1797,Z1797⟩,⟨(R u56 Z2885 56),(R Z6316 u95 95),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3862,(R Z7268 u44 44),Z3862,Z3862⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5062 u20 20) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1996 7),Z5696,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3119,(R Z6660 u44 44),Z3119,Z3119⟩,(R (R (R Z4151 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4646 u109 109),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1203 u20 20),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2487,Z5846,Z2487,Z2487⟩,⟨Z3449,(R Z6891 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4841 u76 76) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1650,(R (R Z5342 u90 90) u106 106),Z1650,Z1650⟩,⟨Z2695,Z6114,Z2695,Z2695⟩,⟨Z3710,(R Z7118 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z693,Z4968,Z693,Z693⟩,⟨Z1848,(R (R Z5562 u109 109) u117 117),Z1848,Z1848⟩,⟨(R u57 Z2945 57),Z6400,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3884,(R Z7446 u28 28),Z3884,Z3884⟩⟩,⟨⟨Z881,(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),Z881,Z881⟩,⟨(R u104 Z2069 104),(R Z5730 u109 109),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u126 Z3199 126),Z6714,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4218 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4267 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,(R (R (R Z5086 u20 20) u84 84) u90 90),Z909,Z909⟩,⟨(R (R u104 Z2079 104) u120 120),Z5741,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u126 Z3204 126),Z6731,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z267,Z4671,Z267,Z267⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5182 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u104 Z2495 104),(R Z5858 u117 117),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3458,(R Z6897 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z436,(R (R Z4861 u76 76) u106 106),Z436,Z436⟩,⟨(R Z1656 u95 95),(R Z5352 u90 90),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6130 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3718,(R Z7130 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z702,Z4977,Z702,Z702⟩,⟨Z1853,Z5580,Z1853,Z1853⟩,⟨(R u121 Z2951 121),(R Z6434 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z3974 u76 76),Z7466,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4391 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1060 85),(R (R Z5120 u20 20) u84 84),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z2212 u44 44),(R (R Z5775 u106 106) u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3260 u95 95),Z6757,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4743 u76 76) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5226 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2556 u117 117),Z5974,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3546,Z6929,Z3546,Z3546⟩⟩,⟨⟨(R Z514 u27 27),(R Z4884 u76 76),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1712,(R (R Z5377 u90 90) u106 106),Z1712,Z1712⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6196 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3763,Z7171,Z3763,Z3763⟩⟩,⟨⟨(R u71 Z740 71),Z5010,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1885,(R (R Z5628 u109 109) u117 117),Z1885,Z1885⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6532,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4030 u76 76),(R Z7696 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4539 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1106 85),(R (R Z5142 u20 20) u84 84),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u126 Z2394 126),(R (R Z5803 u107 107) u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3337,(R Z6814 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1471 u21 21) u30 30),(R (R Z5269 u106 106) u109 109),(R (R Z1471 u21 21) u30 30),(R (R Z1471 u21 21) u30 30)⟩,⟨Z2620,Z6024,Z2620,Z2620⟩,⟨Z3613,Z7025,Z3613,Z3613⟩⟩,⟨⟨Z625,(R (R Z4914 u20 20) u84 84),Z625,Z625⟩,⟨(R Z1764 u106 106),(R Z5397 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2836,Z6268,Z2836,Z2836⟩,⟨Z3826,Z7212,Z3826,Z3826⟩⟩,⟨⟨Z783,Z5037,Z783,Z783⟩,⟨Z1957,(R Z5670 u106 106),Z1957,Z1957⟩,⟨(R (R Z3092 u44 44) u64 64),Z6620,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,⟨Z4115,(R Z7768 u28 28),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4607 u107 107) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2452 u107 107),(R Z5830 u109 109),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3422,(R Z6865 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4794 u76 76) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1578 u27 27),Z5296,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2661,(R Z6086 u44 44),Z2661,Z2661⟩,⟨Z3653,Z7065,Z3653,Z3653⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4940 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1817 u107 107),(R Z5534 u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z6340,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨Z3873,(R Z7288 u44 44),Z3873,Z3873⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5067 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5712 u106 106),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6672,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4170 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4278 u90 90) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5105 u20 20) u84 84) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2083,Z5752,Z2083,Z2083⟩,⟨(R u126 Z3208 126),Z6740,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z271,(R Z4719 u117 117),Z271,Z271⟩,⟨Z1235,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1235,Z1235⟩,⟨Z2503,Z5868,Z2503,Z2503⟩,⟨Z3472,Z6902,Z3472,Z3472⟩⟩,⟨⟨Z453,(R (R Z4866 u76 76) u106 106),Z453,Z453⟩,⟨(R u1 Z1666 1),(R Z5361 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2731,Z6138,Z2731,Z2731⟩,⟨Z3735,(R Z7136 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z707 7),Z4986,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 Z1857 104),(R Z5598 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2956 121),Z6444,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z3983 u76 76),Z7488,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4435 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R Z5125 u20 20) u84 84),(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R u85 (R Z1074 u69 69) 85) u117 117)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5782 u106 106),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3293 126),Z6762,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4747 u76 76) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1376 91),Z5245,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2581,(R Z5992 u28 28),Z2581,Z2581⟩,⟨Z3564,(R Z6942 u44 44),Z3564,Z3564⟩⟩,⟨⟨(R u91 Z531 91),(R Z4893 u76 76),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1726,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1726,Z1726⟩,⟨(R u62 Z2792 62),Z6212,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3778,Z7189,Z3778,Z3778⟩⟩,⟨⟨Z758,(R Z5016 u106 106),Z758,Z758⟩,⟨(R (R Z1919 u69 69) u109 109),Z5636,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u57 Z3020 57),(R (R Z6556 u28 28) u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4051 u20 20) u84 84),(R (R Z7744 u28 28) u44 44),(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4555 u106 106) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1114,Z1114⟩,⟨Z2407,(R (R Z5812 u107 107) u117 117),Z2407,Z2407⟩,⟨Z3353,(R Z6840 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1496 u95 95),(R Z5276 u106 106),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2632,Z6031,Z2632,Z2632⟩,⟨Z3617,Z7039,Z3617,Z3617⟩⟩,⟨⟨Z637,(R (R Z4920 u20 20) u84 84),Z637,Z637⟩,⟨Z1771,(R Z5407 u90 90),Z1771,Z1771⟩,⟨(R (R Z2873 u117 117) u120 120),Z6284,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,⟨Z3830,Z7240,Z3830,Z3830⟩⟩,⟨⟨Z798,(R Z5047 u117 117),Z798,Z798⟩,⟨(R u104 Z1966 104),(R Z5678 u107 107),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3102,(R Z6638 u44 44),Z3102,Z3102⟩,⟨(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7813 u44 44),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4623 u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5837 u109 109),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3428,Z6881,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4816 u76 76) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5308 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2667 56),Z6100,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3666,Z7074,Z3666,Z3666⟩⟩,⟨⟨Z683,(R Z4945 u90 90),Z683,Z683⟩,⟨Z1828,(R (R Z5543 u106 106) u109 109),Z1828,Z1828⟩,⟨(R u57 Z2938 57),(R Z6362 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3877,(R Z7354 u28 28),Z3877,Z3877⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5072 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2021 71),(R (R Z5717 u107 107) u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6702,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z4182 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4294 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5111 u20 20) u84 84) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R Z5759 u106 106) u107 107),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨Z3229,Z6746,Z3229,Z3229⟩⟩,⟨⟨Z291,(R Z4734 u76 76),Z291,Z291⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5197 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2518 57),Z5956,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,Z6911,Z3501,Z3501⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4870 u76 76) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1692 65),(R Z5367 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2744 u21 21),Z6162,(R Z2744 u21 21),(R Z2744 u21 21)⟩,⟨Z3741,Z7149,Z3741,Z3741⟩⟩,⟨⟨(R u7 Z716 7),(R Z4994 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 Z1861 104),Z5606,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u121 Z2960 121),Z6502,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z3999 u76 76),(R Z7562 u44 44),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4467,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1092,(R (R (R Z5130 u20 20) u84 84) u109 109),Z1092,Z1092⟩,⟨Z2313,(R (R Z5789 u107 107) u109 109),Z2313,Z2313⟩,⟨(R u126 Z3306 126),(R Z6783 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5254 u117 117),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2602,Z6002,Z2602,Z2602⟩,⟨Z3570,Z6986,Z3570,Z3570⟩⟩,⟨⟨Z551,(R (R Z4904 u20 20) u84 84),Z551,Z551⟩,⟨Z1744,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1744,Z1744⟩,⟨(R (R Z2821 u117 117) u120 120),Z6232,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3786,Z7194,Z3786,Z3786⟩⟩,⟨⟨Z773,(R (R Z5021 u107 107) u109 109),Z773,Z773⟩,⟨Z1924,(R Z5649 u117 117),Z1924,Z1924⟩,⟨(R u57 Z3032 57),(R Z6576 u95 95),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4067,(R (R Z7750 u28 28) u44 44),Z4067,Z4067⟩⟩⟩,⟨⟨⟨Z88,(R Z4582 u106 106),Z88,Z88⟩,⟨Z1121,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1121,Z1121⟩,⟨Z2426,(R Z5818 u109 109),Z2426,Z2426⟩,⟨Z3373,(R Z6845 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4776 u76 76) u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1541 126),(R Z5283 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2645,Z6044,Z2645,Z2645⟩,⟨Z3621,Z7045,Z3621,Z3621⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z4927 u106 106),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1788,(R (R Z5414 u90 90) u117 117),Z1788,Z1788⟩,⟨(R Z2877 u117 117),Z6300,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3859,(R (R Z7253 u28 28) u44 44),Z3859,Z3859⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5059 u20 20) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1992 7),(R Z5686 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3115,Z6646,Z3115,Z3115⟩,⟨(R (R Z4142 u20 20) u84 84),(R Z7849 u44 44),(R (R Z4142 u20 20) u84 84),(R (R Z4142 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4641 u109 109),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u56 Z1191 56),(R (R (R Z5171 u20 20) u84 84) u109 109),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u104 Z2482 104),Z5842,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3445,Z6887,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4830 u76 76) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1644,(R (R Z5331 u90 90) u107 107),Z1644,Z1644⟩,⟨(R u56 Z2678 56),Z6110,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3677,Z7080,Z3677,Z3677⟩⟩,⟨⟨Z689,(R Z4950 u90 90),Z689,Z689⟩,⟨(R u104 Z1845 104),(R Z5557 u107 107),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2942 57),(R Z6386 u44 44),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3881,Z7415,Z3881,Z3881⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R u104 Z2058 104),(R Z5725 u109 109),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 Z3195 126),Z6710,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4311 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z961 91),(R (R Z5116 u20 20) u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5766 u106 106) u109 109),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R Z3234 u64 64),Z6751,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4739 u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 Z1280 121),(R Z5203 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2541 121),Z5964,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3530,(R Z6922 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z4879 u76 76) u109 109) u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u65 Z1700 65),(R Z5372 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2777 62),Z6178,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3758,Z7162,Z3758,Z3758⟩⟩,⟨⟨(R u7 Z723 7),(R Z5004 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1868,(R Z5616 u106 106),Z1868,Z1868⟩,⟨(R u121 Z2964 121),(R Z6519 u44 44),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4011 u76 76) u106 106),(R Z7627 u44 44),(R (R Z4011 u76 76) u106 106),(R (R Z4011 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4511,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1101 u21 21) u30 30),(R (R Z5136 u20 20) u84 84),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R Z2320 u46 46),(R (R Z5794 u107 107) u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3321,Z6790,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1447,Z5262,Z1447,Z1447⟩,⟨Z2611,(R Z6016 u44 44),Z2611,Z2611⟩,⟨Z3594,Z7010,Z3594,Z3594⟩⟩,⟨⟨Z606,(R (R Z4909 u20 20) u84 84),Z606,Z606⟩,⟨(R Z1759 u106 106),(R (R Z5392 u90 90) u109 109),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2830 56),Z6252,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3806,Z7200,Z3806,Z3806⟩⟩,⟨⟨Z777,(R Z5030 u109 109),Z777,Z777⟩,⟨(R u104 Z1951 104),(R Z5659 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z3055 121),(R Z6596 u95 95),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R Z4083 u106 106),(R (R Z7764 u28 28) u44 44),(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4590 u107 107) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2448 u107 107) u109 109),(R (R Z5824 u109 109) u117 117),(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3385,(R Z6854 u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4787 u76 76) u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1557,(R (R Z5288 u109 109) u117 117),Z1557,Z1557⟩,⟨Z2655,(R Z6062 u28 28),Z2655,Z2655⟩,⟨Z3645,Z7051,Z3645,Z3645⟩⟩,⟨⟨Z654,(R Z4933 u117 117),Z654,Z654⟩,⟨(R Z1813 u107 107),Z5520,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2891 56),Z6328,(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3863,Z7269,Z3863,Z3863⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5063 u20 20) u84 84) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1997 7),Z5707,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3120,Z6661,Z3120,Z3120⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4647 u109 109),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1210,(R (R Z5176 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u104 Z2488 104),(R Z5848 u117 117),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3451,(R Z6892 u95 95),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z427 65),(R Z4843 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1652,(R (R Z5344 u90 90) u109 109),Z1652,Z1652⟩,⟨Z2700,Z6118,Z2700,Z2700⟩,⟨Z3712,Z7121,Z3712,Z3712⟩⟩,⟨⟨Z695,(R Z4969 u106 106),Z695,Z695⟩,⟨(R u104 Z1849 104),(R Z5564 u109 109),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z2946 57),Z6408,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3885,(R Z7451 u28 28),Z3885,Z3885⟩⟩,⟨⟨Z882,(R (R (R Z5081 u20 20) u84 84) u90 90),Z882,Z882⟩,⟨(R u104 Z2071 104),(R Z5734 u117 117),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3200 126),Z6715,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4219 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28742 ok28742)
