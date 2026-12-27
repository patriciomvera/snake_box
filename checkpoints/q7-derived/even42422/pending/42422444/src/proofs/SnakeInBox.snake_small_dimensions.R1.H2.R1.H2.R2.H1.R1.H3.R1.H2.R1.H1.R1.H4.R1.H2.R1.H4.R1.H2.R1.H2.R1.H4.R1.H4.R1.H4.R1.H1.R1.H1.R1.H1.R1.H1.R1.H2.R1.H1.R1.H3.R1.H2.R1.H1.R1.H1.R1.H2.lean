import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s38618 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522869) (lf 936831195260567564) (lf 90117)) (node (lf 14966841503) (lf 126452897726550) (lf 936839992964333604) (lf 14966841503)) (node (lf 15235342531) (lf 8043681238323460374586) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 1130514567882424352) (lf 1892455) (lf 1892455))) (node (node (lf 13490069641) (lf 3506533) (lf 1044949472155336716) (lf 13490069641)) (node (lf 88859811084653856798556166) (lf 9150422815860589019164) (lf 1044936280029069354) (lf 88859811084653856798556166)) (node (lf 128107668906181) (lf 1035937872572366920) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676941) (lf 138001864130628) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456905) (lf 1035913685531148316) (lf 999917874464931860) (lf 11879456905)) (node (lf 4228243495) (lf 109956800512040) (lf 118761216000062) (lf 4228243495)) (node (lf 14966989007) (lf 1117018059967381604) (lf 14966989007) (lf 14966989007)) (node (lf 974951) (lf 1130534363923857512) (lf 974951) (lf 974951))) (node (node (lf 1269787) (lf 102263641784378) (lf 936842191316533274) (lf 1269787)) (node (lf 105015911276715) (lf 9150566939844758159404) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853149) (lf 1130534357749841932) (lf 14832853149) (lf 14832853149)) (node (lf 3178761) (lf 936839991085285384) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138823) (lf 3547567) (lf 936838891842076684) (lf 1138823)) (node (lf 15100813471) (lf 123154362876000) (lf 999900283352629284) (lf 15100813471)) (node (lf 125907840344261) (lf 9150566947541339553850) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 1130512369127571492) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 8191075026037589147668) (lf 81000834017446539126980612)) (node (lf 58827026571307) (lf 1026906483659014172) (lf 114362364067908) (lf 58827026571307)) (node (lf 58829979607107) (lf 1117004865827848268) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449927759) (lf 138003206357054) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403111059) (lf 119855827861544) (lf 828752501456273430) (lf 10403111059)) (node (lf 105564995961004) (lf 125351037141032) (lf 1071978771601277022) (lf 105564995961004)) (node (lf 8265082710607389065360) (lf 1130488177992351752) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9445854497302812360920) (lf 5903624711100845686792) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6862900449933387776138) (lf 900825487650652224) (lf 972886381498515482) (lf 6862900449933387776138)) (node (lf 1564735) (lf 105560230330420) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 1130531059751780372) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293455) (lf 1044931879700856840) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483134469) (lf 3375437) (lf 972870987395973132) (lf 2483134469)) (node (lf 6644097059) (lf 136348502524010) (lf 118759068319782) (lf 6644097059)) (node (lf 98530627489893313900199942) (lf 981890277923536960) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 1130514568285077542) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 385041) (lf 3375485) (lf 101166882127892) (lf 385041)) (node (lf 1417261) (lf 1008892085552283676) (lf 1071984266475061352) (lf 1417261)) (node (lf 182524098199564) (lf 1035953265466703956) (lf 182524098199564) (lf 182524098199564)) (node (lf 974899) (lf 134704134668358) (lf 974899) (lf 974899))) (node (node (lf 1252017190627065862) (lf 1008900880973791243) (lf 999900282413105174) (lf 1252017190627065862)) (node (lf 11363716796102272647188) (lf 1035953265466703912) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232641470535) (lf 1103492968507588616) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007261) (lf 828744803935240200) (lf 2007261) (lf 2007261))) (node (node (lf 103914386186389) (lf 918844284206678088) (lf 7305676353091263610912) (lf 103914386186389)) (node (lf 1581121) (lf 5772050484) (lf 1581121) (lf 1581121)) (node (lf 123709890896033) (lf 138002669158422) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391773) (lf 8781541966586139164680) (lf 3391773) (lf 3391773)))) (node (node (node (lf 73735) (lf 3440987) (lf 118759604977676) (lf 73735)) (node (lf 29140078370853) (lf 774704903452196892) (lf 972886382303821862) (lf 29140078370853)) (node (lf 57729259986953) (lf 1026930672914825288) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608659657) (lf 138001461411902) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1302663) (lf 9060384779) (lf 7305793440084505690132) (lf 1302663)) (node (lf 97318390243469) (lf 7113965608) (lf 118760544862278) (lf 97318390243469)) (node (lf 130305886822541) (lf 1117018059967332438) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056371) (lf 1130534361910591562) (lf 2056371) (lf 2056371))) (node (node (lf 10805747849) (lf 119852807651339) (lf 7010483408616565243930) (lf 10805747849)) (node (lf 1107986675349635222) (lf 8043645201829859950636) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1558297154224275530) (lf 1130493675819008012) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 17248821441) (lf 7231844327605877866504) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375612447) (lf 1117004867103031372) (lf 7305766425083811184672) (lf 6375612447)) (node (lf 9445602264933595545760) (lf 119853881704500) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 114359545012250) (lf 1876069) (lf 1876069)) (node (lf 3457321) (lf 6124985642184786214924) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 155659) (lf 3473723) (lf 828747003226963980) (lf 155659)) (node (lf 53328528777233) (lf 136347495612427) (lf 101166882258980) (lf 53328528777233)) (node (lf 1613893) (lf 8265060181606887161914) (lf 1613893) (lf 1613893)) (node (lf 56631493189671) (lf 1130525562998865952) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 221195) (lf 3457383) (lf 7231799298206673846292) (lf 221195)) (node (lf 15503515811) (lf 864776896133988380) (lf 8781650071668893925418) (lf 15503515811)) (node (lf 119311039013001) (lf 1035940071327039564) (lf 119311039013001) (lf 119311039013001)) (node (lf 1957999) (lf 13960151157) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 1116978478823964700) (lf 5903651740395191353366) (lf 14027202705)) (node (lf 11879702695) (lf 1026930672914726952) (lf 999917877686157380) (lf 11879702695)) (node (lf 16040714443) (lf 137999716098084) (lf 16040714443) (lf 16040714443)) (node (lf 2040055) (lf 5903588682303826657288) (lf 2040055) (lf 2040055))) (node (node (lf 50031738724379) (lf 981886982677020730) (lf 118759068221466) (lf 50031738724379)) (node (lf 9224227824150620029098) (lf 9150593961442522431532) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 1103472078591655956) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 828755799051681800) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3211591) (lf 7010510422517748121612) (lf 1204363)) (node (lf 106113677893777) (lf 1117015860944044043) (lf 936857585150640164) (lf 106113677893777)) (node (lf 1026932878649893058) (lf 9150593969139103825978) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 135805726941351) (lf 1103509463061299236) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552868493) (lf 3359091) (lf 8191093040436098662420) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 981870486714236956) (lf 114362498285638) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 126450683002964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040706222) (lf 1130534361105285182) (lf 16040706222) (lf 16040706222))) (node (node (lf 14161240211) (lf 126452897726504) (lf 8191102048734865047574) (lf 14161240211)) (node (lf 105564995944592) (lf 123151745466408) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229187940496) (lf 1103473177297993736) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056411) (lf 7010429355525432049672) (lf 2056411) (lf 2056411))) (node (node (lf 8043618172539877081226) (lf 105562176667712) (lf 792723705108398112) (lf 8043618172539877081226)) (node (lf 4362592303) (lf 109956934729780) (lf 4362592303) (lf 4362592303)) (node (lf 23623114846) (lf 1103472078725873686) (lf 23623114846) (lf 23623114846)) (node (lf 3162391) (lf 909828288926007304) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 855780695619387404) (lf 9463472261)) (node (lf 11476967587) (lf 85765396955164) (lf 882806693175001126) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 8412697187890150195264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274537) (lf 138000521838634) (lf 7047274537) (lf 7047274537))) (node (node (lf 385031) (lf 3473789) (lf 909823891684802580) (lf 385031)) (node (lf 164929764409356) (lf 1116978477548781596) (lf 114361961480254) (lf 164929764409356)) (node (lf 130306155323595) (lf 1117019159478976596) (lf 130306155323595) (lf 130306155323595)) (node (lf 13651122103079349665842) (lf 999907976779907142) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1237139) (lf 94565113888779) (lf 8560172038198548529174) (lf 1237139)) (node (lf 12819308695) (lf 136347495776296) (lf 12819308695) (lf 12819308695)) (node (lf 12618104422856248672326) (lf 134704671031304) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1810621) (lf 972859992011096072) (lf 1810621) (lf 1810621))) (node (node (lf 103914386137229) (lf 981894675969933323) (lf 882802294725836832) (lf 103914386137229)) (node (lf 106115691421857) (lf 126450682986548) (lf 106115691421857) (lf 106115691421857)) (node (lf 9445746397716005191888) (lf 1130534358420930582) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522845) (lf 118761215557640) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122439) (lf 3318163) (lf 8191210129628363997196) (lf 1122439)) (node (lf 88255274378863047984037892) (lf 900805692213329948) (lf 1071975469710950438) (lf 88255274378863047984037892)) (node (lf 114912455614661) (lf 981894675970048072) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355080093924) (lf 138002266718282) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695903) (lf 774704907143184412) (lf 8560172037099036901396) (lf 1695903)) (node (lf 103915460010125) (lf 981886979388424232) (lf 114362766786634) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 8412724223781565628506) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224480056518695862450) (lf 138003609157726) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563844233) (lf 125353654517812) (lf 7305649328194964455450) (lf 14563844233)) (node (lf 16711688377) (lf 8412634126500250615852) (lf 16711688377) (lf 16711688377)) (node (lf 12765570287405265141786) (lf 138000521592844) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195139) (lf 6125057697579801018376) (lf 3195139) (lf 3195139))) (node (node (lf 4228112407) (lf 125353386082388) (lf 8560172043696106668064) (lf 4228112407)) (node (lf 1597507) (lf 123152416636980) (lf 1597507) (lf 1597507)) (node (lf 13134604253569890156580) (lf 1130534358689366042) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3260715) (lf 7010429357724455305228) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548883) (lf 3309887) (lf 8191048000041778364428) (lf 548883)) (node (lf 10625756950164884652048) (lf 1035947770123173978) (lf 909823892758544420) (lf 10625756950164884652048)) (node (lf 55530505183301) (lf 981886979388653626) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777123) (lf 1130496975964553252) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1269899) (lf 3441003) (lf 828747003763834900) (lf 1269899)) (node (lf 57727112241189) (lf 8486367050803601473564) (lf 13960151216) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 112157300277324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 909415) (lf 138003608961118) (lf 909415) (lf 909415))) (node (node (lf 1812111379) (lf 9328558120) (lf 936833394954944534) (lf 1812111379)) (node (lf 12819226795) (lf 112155823800360) (lf 999917877820375110) (lf 12819226795)) (node (lf 8781650092566125297862) (lf 138003608412254) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 206716307161204) (lf 828739306377019400) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 85232590831888008332066826) (lf 1035930177937129530) (lf 909828290133966874) (lf 85232590831888008332066826)) (node (lf 9224227823600260169882) (lf 900822184887795764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376087639) (lf 138001058529300) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 8781415865796572561416) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3342663) (lf 936839991353720844) (lf 1597587)) (node (lf 8265006124671624773776) (lf 125351439925259) (lf 1044949473765949476) (lf 8265006124671624773776)) (node (lf 1026932878448541828) (lf 1116994970223198266) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394278) (lf 101166210785318) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552966797) (lf 3408249) (lf 7305658332095684329492) (lf 112711552966797)) (node (lf 102816082665643) (lf 85769021210652) (lf 114362766721098) (lf 102816082665643)) (node (lf 8043708269824413548682) (lf 1026940568519524436) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 24696963176) (lf 134704671522884) (lf 24696963176) (lf 24696963176))) (node (node (lf 46732801187861) (lf 136348502523944) (lf 114361021677590) (lf 46732801187861)) (node (lf 1532083) (lf 1008926169741606952) (lf 1532083) (lf 1532083)) (node (lf 6107619411) (lf 138000521560072) (lf 6107619411) (lf 6107619411)) (node (lf 2056429) (lf 936830095480487944) (lf 2056429) (lf 2056429))) (node (node (lf 15944730714125) (lf 1026926277485690944) (lf 792724804620042272) (lf 15944730714125)) (node (lf 12953575611) (lf 109958276907060) (lf 12953575611) (lf 12953575611)) (node (lf 123710025212121) (lf 138000521674774) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293463) (lf 1044936277747367944) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000375941) (lf 3490133) (lf 118759068106764) (lf 10000375941)) (node (lf 12013854883) (lf 85767678656540) (lf 118759605190694) (lf 12013854883)) (node (lf 927851487757353094) (lf 8412724209487914467392) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7047258153) (lf 1130512369530224682) (lf 7047258153) (lf 7047258153))) (node (node (lf 1187979) (lf 3383707) (lf 1071953478270435348) (lf 1187979)) (node (lf 103915728511147) (lf 94565113888808) (lf 909834889216999492) (lf 103915728511147)) (node (lf 112713566560397) (lf 1035947767908483158) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 1130534361642156102) (lf 2007251) (lf 2007251))) (node (node (lf 10134659209) (lf 105557411659787) (lf 936859783234404374) (lf 10134659209)) (node (lf 12819259559) (lf 981879282806980652) (lf 12819259559) (lf 12819259559)) (node (lf 15101272265) (lf 1130531058946473992) (lf 15101272265) (lf 15101272265)) (node (lf 7986733119) (lf 6051225685288554807304) (lf 7986733119) (lf 7986733119))) (node (node (lf 8117414157133615939732) (lf 109960223342664) (lf 1044931881311469600) (lf 8117414157133615939732)) (node (lf 141300197744801) (lf 123151745466420) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040483) (lf 1130496975293464602) (lf 6913040483) (lf 6913040483)) (node (lf 3277089) (lf 1044953869933412360) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122313) (lf 3440993) (lf 7453376395475658784780) (lf 1122313)) (node (lf 125355869642914) (lf 85769020932124) (lf 101166882308138) (lf 125355869642914)) (node (lf 119311039013063) (lf 109958277021768) (lf 119311039013063) (lf 119311039013063)) (node (lf 136355080077512) (lf 16846094512) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1140957193) (lf 918820094950866972) (lf 8560181044298291658772) (lf 1140957193)) (node (lf 8707655931444491223180) (lf 1116994970222805032) (lf 127557308973160) (lf 8707655931444491223180)) (node (lf 5302214727) (lf 9150612001129799385178) (lf 5302214727) (lf 5302214727)) (node (lf 958549) (lf 122060287156318) (lf 958549) (lf 958549))) (node (node (lf 14564139169) (lf 136348502523956) (lf 7231871359099246788634) (lf 14564139169)) (node (lf 34638576050203) (lf 981879282807259180) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 1103490769752735756) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260675) (lf 7010501413119470108680) (lf 3260675) (lf 3260675))) (node (node (lf 10805829783) (lf 136347495596043) (lf 936859783905493024) (lf 10805829783)) (node (lf 5570650179) (lf 1117018059967332404) (lf 5570650179) (lf 5570650179)) (node (lf 130307766132933) (lf 1130496975696117792) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457325) (lf 936830095748923404) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 7305631306099873546252) (lf 1138821)) (node (lf 10805829789) (lf 119856096428122) (lf 855785095276511268) (lf 10805829789)) (node (lf 97926681079912863791333380) (lf 8265123232001670463546) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 1130507971080994852) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 42333143965709) (lf 3285391) (lf 8559982885914686996500) (lf 42333143965709)) (node (lf 10920940888539839889416) (lf 9150485866255372320796) (lf 130854233178222) (lf 10920940888539839889416)) (node (lf 50033081294923) (lf 1008918473831350348) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960551) (lf 1130511271360757822) (lf 7449960551) (lf 7449960551))) (node (node (lf 5570256915) (lf 112155286634507) (lf 7305631311597431685142) (lf 5570256915)) (node (lf 16040583343) (lf 1117004865827602472) (lf 1044949476316086346) (lf 16040583343)) (node (lf 123709085556937) (lf 1103463281693196296) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956185305) (lf 936825697433911304) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 102814874558611) (lf 102263910383674) (lf 7305766421785276301338) (lf 102814874558611)) (node (lf 12953559213) (lf 1116994970222805044) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195679) (lf 1130512368053829652) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162383) (lf 891809492369981448) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 828755799320117260) (lf 1409359877)) (node (lf 3422855203) (lf 1117018061242564708) (lf 828755801064947750) (lf 3422855203)) (node (lf 56629748359235) (lf 918839884214009920) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870067985174806694) (lf 1103489671985922086) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046286980976582794) (lf 3506553) (lf 8560036929110215540756) (lf 7527046286980976582794)) (node (lf 783720904639398026) (lf 8486484144393913319452) (lf 130855843790958) (lf 783720904639398026)) (node (lf 981897982089117834) (lf 1026943867054456916) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958563) (lf 1130531062973005892) (lf 958563) (lf 958563))) (node (node (lf 10537312403) (lf 837764092583575563) (lf 882806692101259286) (lf 10537312403)) (node (lf 12550824083) (lf 1117012562409111592) (lf 12550824083) (lf 12550824083)) (node (lf 1531287650685304900) (lf 1103489669972656136) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2105581) (lf 8781316786604770230280) (lf 2105581) (lf 2105581))) (node (node (lf 1279039888305586188) (lf 105560230330379) (lf 7453232291282698944544) (lf 1279039888305586188)) (node (lf 12953575583) (lf 1008918473160097844) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179297) (lf 1130511268676403222) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244315) (lf 8560172030501967134728) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 882806691430170636) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 1035913683047612444) (lf 8191210143922015158310) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 918844280918343752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047028777) (lf 1130525563669954602) (lf 7047028777) (lf 7047028777))) (node (node (lf 1695889) (lf 3506559) (lf 114361558532116) (lf 1695889)) (node (lf 95119232770189) (lf 119852807651368) (lf 1044942878038360132) (lf 95119232770189)) (node (lf 114912724033677) (lf 123152416637014) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 138003206455370) (lf 2023635) (lf 2023635))) (node (node (lf 14563942551) (lf 9060384820) (lf 1071975468637208598) (lf 14563942551)) (node (lf 16577454231) (lf 7379535393577343860780) (lf 16577454231) (lf 16577454231)) (node (lf 1794139) (lf 1130484879725854732) (lf 1794139) (lf 1794139)) (node (lf 210014640521278) (lf 972862191034384392) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1302559) (lf 981896874993221643) (lf 114361558630432) (lf 1302559)) (node (lf 141300197695665) (lf 136347495612468) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789635) (lf 1130511268944838682) (lf 15369789635) (lf 15369789635)) (node (lf 3227943) (lf 5534689831825006821388) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205138888510980100) (lf 3375461) (lf 8191264172823892541452) (lf 9740205138888510980100)) (node (lf 125355869642884) (lf 8043618171436002656284) (lf 118759068352554) (lf 125355869642884)) (node (lf 128106595147913) (lf 8412724213885960978504) (lf 128106595147913) (lf 128106595147913)) (node (lf 1630363545429098570) (lf 138004279984232) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10805715085) (lf 85770967367708) (lf 118761215655956) (lf 10805715085)) (node (lf 1433647) (lf 1035933474257109032) (lf 130856380727406) (lf 1433647)) (node (lf 7449731143) (lf 9150612004428334268512) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 1103509466953613406) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320429716) (lf 900822189115768890) (lf 8191102050933888303130) (lf 972878685320429716)) (node (lf 1414162721943142426) (lf 1116987273641639980) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224362949183415074970) (lf 138002669076492) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 6272640657369000624136) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 123154362794070) (lf 1071971071261786144) (lf 12819095707)) (node (lf 14161584323) (lf 7379562422871689527354) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 1103489671583268896) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391797) (lf 8781316788803793485836) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 8559964867118130970636) (lf 155653)) (node (lf 8191210140627843104918) (lf 126453166162006) (lf 8560036937906308562980) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 8265042167208377647162) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 114359947665440) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 900799099506311300) (lf 3539301) (lf 1071971069919608844) (lf 900799099506311300)) (node (lf 10847144904496058220550) (lf 7379562406379015110684) (lf 8781505956480817807402) (lf 10847144904496058220550)) (node (lf 119310502109321) (lf 9150620998433449492552) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676909) (lf 134703463465030) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940553) (lf 85769020735499) (lf 1044953870738718740) (lf 14026940553)) (node (lf 7449468967) (lf 109956934729768) (lf 972886384317087812) (lf 7449468967)) (node (lf 16040730831) (lf 1117019159479009382) (lf 16040730831) (lf 16040730831)) (node (lf 974935) (lf 5460866824533992112136) (lf 974935) (lf 974935))) (node (node (lf 32437673631771) (lf 102260353220619) (lf 8781415875692177211418) (lf 32437673631771)) (node (lf 105015911276699) (lf 8412724198492798189612) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305037) (lf 1130485979774369812) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 8560036922513145774088) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3178821) (lf 6272640659568023879692) (lf 1204359)) (node (lf 10805813393) (lf 123152416636939) (lf 1044936279626416164) (lf 10805813393)) (node (lf 112713432342661) (lf 8412724206189379584058) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526599) (lf 1130514568150859812) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112709673787525) (lf 3482023) (lf 8560009907512451268628) (lf 112709673787525)) (node (lf 58827831877675) (lf 1035913683047972892) (lf 118760410579012) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 119852807929940) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902862) (lf 1130525565012131902) (lf 16040902862) (lf 16040902862))) (node (node (lf 12013723795) (lf 123154362794024) (lf 936838892513165334) (lf 12013723795)) (node (lf 97318457409680) (lf 126450682986536) (lf 97318457409680) (lf 97318457409680)) (node (lf 941365585509941392) (lf 1130491476527284232) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9445854497302812360888) (lf 6124985639985762959368) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8043492070650799079562) (lf 918839882200645643) (lf 8191246166121964421146) (lf 8043492070650799079562)) (node (lf 35738356244527) (lf 1116998268757737524) (lf 35738356244527) (lf 35738356244527)) (node (lf 123160269275294) (lf 1130534358286712852) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326223) (lf 855785093397463048) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630618117) (lf 3391821) (lf 8191120057635816423436) (lf 4630618117)) (node (lf 3422904355) (lf 136347495776267) (lf 1044931881714122790) (lf 3422904355)) (node (lf 98531217785703672605851654) (lf 1008911876090413120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 138002669289510) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647185) (lf 3391869) (lf 855780696156258324) (lf 647185)) (node (lf 24741897609229) (lf 9150611967044938924060) (lf 882809992917844030) (lf 24741897609229)) (node (lf 182524098150412) (lf 125351439925332) (lf 182524098150412) (lf 182524098150412)) (node (lf 811091) (lf 138002669551686) (lf 811091) (lf 811091))) (node (node (lf 10256777031044682629126) (lf 1026915282369413164) (lf 1044936278686892054) (lf 10256777031044682629126)) (node (lf 1387172460461588500) (lf 1117018059967332392) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 47834326425623) (lf 1130514566271811592) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007229) (lf 7231799291609604079624) (lf 2007229) (lf 2007229))) (node (node (lf 121506572230805) (lf 109960223162440) (lf 8781415878990712094752) (lf 121506572230805)) (node (lf 21475369022) (lf 119852807913524) (lf 21475369022) (lf 21475369022)) (node (lf 141302345441489) (lf 138003206029334) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440925) (lf 936859782294880264) (lf 3440925) (lf 3440925)))) (node (node (node (lf 188423) (lf 3473755) (lf 999900281742016524) (lf 188423)) (node (lf 55528357437477) (lf 8412490002516081475612) (lf 118761215803430) (lf 55528357437477)) (node (lf 57729259970569) (lf 1035937872303784008) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 134703329181764) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433735) (lf 9060401163) (lf 936856484565254164) (lf 1433735)) (node (lf 130304007577765) (lf 136347495333928) (lf 999907981276201030) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 126450951569494) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859795) (lf 16846094544) (lf 1859795) (lf 1859795))) (node (node (lf 12416458901) (lf 123154362794036) (lf 7305631313796454940698) (lf 12416458901)) (node (lf 1107989974287171734) (lf 864785693569187884) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1558297154224275482) (lf 747674511809495052) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 141303889002688) (lf 936836692550352904) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2080595991) (lf 9060401236) (lf 936853186835628064) (lf 2080595991)) (node (lf 9445602264933595480224) (lf 1117012562409111604) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731139018789) (lf 138002669191194) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162411) (lf 6272559594774731063308) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286731) (lf 3506491) (lf 7010456379322219577356) (lf 286731)) (node (lf 53330676293661) (lf 136348770959446) (lf 855780697230000164) (lf 53330676293661)) (node (lf 42336097181763) (lf 918836585679126586) (lf 42336097181763) (lf 42336097181763)) (node (lf 61029808136231) (lf 1103509462792863776) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 352267) (lf 3228009) (lf 7305586274501646270484) (lf 352267)) (node (lf 15503581351) (lf 8043645193033766928412) (lf 107764488994884) (lf 15503581351)) (node (lf 128107132035209) (lf 112157300260940) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960551) (lf 16443375800) (lf 7449960551) (lf 7449960551))) (node (node (lf 7674638256168252833928) (lf 94560953106443) (lf 828747003898052630) (lf 7674638256168252833928)) (node (lf 12819243183) (lf 1035937872303685672) (lf 8781650085962545086532) (lf 12819243183)) (node (lf 14966972615) (lf 16845766773) (lf 14966972615) (lf 14966972615)) (node (lf 2023655) (lf 6124949611188743929864) (lf 2023655) (lf 2023655))) (node (node (lf 50031738740763) (lf 1008908580172857402) (lf 1071953478673088538) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 9150611975841031946284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034775) (lf 1130493676355878932) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 7010528434717234380808) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3227975) (lf 7231871351402665394188) (lf 1335435)) (node (lf 123705863938193) (lf 1117015862219309152) (lf 972886382169604132) (lf 123705863938193)) (node (lf 918844288368394372) (lf 1026922976736215098) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143297191) (lf 1130534359360454692) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95118293049477) (lf 3391859) (lf 6272640663966070390804) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 1008892084881113116) (lf 118760544796742) (lf 90068884478223274941366282)) (node (lf 120410416455883) (lf 7114244180) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407076245678) (lf 1103490773510832196) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7748434236364146507923) (lf 126453166161960) (lf 792727002972241942) (lf 7748434236364146507923)) (node (lf 1466419) (lf 125351037157416) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1130494775062216712) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 7231790284410349322248) (lf 2056379) (lf 2056379))) (node (node (lf 1286173) (lf 105558888153099) (lf 7305649331493499338784) (lf 1286173)) (node (lf 4362592287) (lf 1008916274136809524) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818464) (lf 1130493676490096662) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211543) (lf 114361558433800) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 882802293383659532) (lf 10000343173)) (node (lf 12013838499) (lf 837755296490520604) (lf 891813892429758502) (lf 12013838499)) (node (lf 113812943986883) (lf 8486484164185122619456) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500754985) (lf 138001058709546) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385055) (lf 3506557) (lf 114361021661204) (lf 385055)) (node (lf 1351104630041640972) (lf 900814488306286632) (lf 118760007991358) (lf 1351104630041640972)) (node (lf 114912724082829) (lf 136347495776340) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 1130525565549002822) (lf 2023669) (lf 2023669))) (node (node (lf 1302679) (lf 1116987273641295883) (lf 936857584211116054) (lf 1302679)) (node (lf 16577454265) (lf 900814488306352172) (lf 16577454265) (lf 16577454265)) (node (lf 12618104422856248672278) (lf 138003205914632) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445858999802391134396) (lf 8191029983444245594120) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 121506572181645) (lf 1008916276754251848) (lf 891809493980594208) (lf 121506572181645)) (node (lf 106115691389105) (lf 7114227764) (lf 106115691389105) (lf 106115691389105)) (node (lf 9445746397716005191840) (lf 1130491477735243802) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178785) (lf 999913475613114376) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3342687) (lf 7305793435686459179020) (lf 1237127)) (node (lf 125905692565667) (lf 85767544537116) (lf 8560289140584953397286) (lf 125905692565667)) (node (lf 119310502125765) (lf 1008916274136924232) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108541542600) (lf 16443375792) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1695919) (lf 85765396856843) (lf 936857584076898324) (lf 1695919)) (node (lf 130303739076749) (lf 1008908577555300392) (lf 1044946176573243466) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 1008926170412744794) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 134705745363048) (lf 2007157) (lf 2007157))) (node (node (lf 14564139157) (lf 126452897726516) (lf 6272640667264605274138) (lf 14564139157)) (node (lf 2039993) (lf 94563772039212) (lf 2039993) (lf 2039993)) (node (lf 121510733373595) (lf 138001058463756) (lf 121510733373595) (lf 121510733373595)) (node (lf 3219847) (lf 6272631650169745866760) (lf 3219847) (lf 3219847))) (node (node (lf 6375596055) (lf 126450682986507) (lf 936857584882204704) (lf 6375596055)) (node (lf 4765294659) (lf 1117015860944044084) (lf 4765294659) (lf 4765294659)) (node (lf 13134604255219358924836) (lf 1103472079396962336) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3309867) (lf 7231790286609372577804) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 8781343810401557757964) (lf 548899)) (node (lf 10625756967207516225564) (lf 1035947770391609434) (lf 114361021792292) (lf 10625756967207516225564)) (node (lf 55531042054213) (lf 1008908577555529786) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643271) (lf 138000521789476) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1400971) (lf 3457387) (lf 7305604288900155785236) (lf 1400971)) (node (lf 57727112241161) (lf 864776897476165660) (lf 14497022128) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 1117004865827684428) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927727) (lf 134705745166440) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 102263909990440) (lf 792721505414021142) (lf 1812127763)) (node (lf 16040452267) (lf 981896874993221672) (lf 1044953874094161990) (lf 16040452267)) (node (lf 114912858317001) (lf 138004682154094) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303956300009) (lf 7231754255613330292744) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 85232590957989897477251082) (lf 1035930178205564986) (lf 114361558581274) (lf 85232590957989897477251082)) (node (lf 12953559227) (lf 981886979388424244) (lf 12953559227) (lf 12953559227)) (node (lf 6376087631) (lf 1130507970007253012) (lf 6376087631) (lf 6376087631)) (node (lf 3260685) (lf 101166882029576) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3408201) (lf 8191102043237306908684) (lf 1597603)) (node (lf 1335331) (lf 125353654567012) (lf 999917875538673700) (lf 1335331)) (node (lf 1026932878649892996) (lf 900825484362317888) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8781695141208057757862) (lf 134702523793446) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 6346382602072256233604) (lf 3424633) (lf 7453232284685629177876) (lf 6346382602072256233604)) (node (lf 102815948431523) (lf 1116978477548617756) (lf 14497218736) (lf 102815948431523)) (node (lf 927853687049044106) (lf 1035947767908483156) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3014766) (lf 138003206406212) (lf 3014766) (lf 3014766))) (node (node (lf 46732801122309) (lf 136347495235595) (lf 118759068188694) (lf 46732801122309)) (node (lf 1466531) (lf 1026940568519524392) (lf 1466531) (lf 1466531)) (node (lf 14698569923) (lf 134702523547656) (lf 14698569923) (lf 14698569923)) (node (lf 2056413) (lf 972858892499451912) (lf 2056413) (lf 2056413))) (node (node (lf 18143888187405) (lf 1035933476472012864) (lf 828753601639006240) (lf 18143888187405)) (node (lf 106115691405487) (lf 1117002666804314164) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025212113) (lf 138001058545686) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326231) (lf 1071957875511640072) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 999895883695505420) (lf 11074117765)) (node (lf 15235080355) (lf 981870486713860124) (lf 999900283486847014) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1008911876761583680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738601) (lf 1130514568553513002) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187975) (lf 3408255) (lf 855785094202769428) (lf 1187975)) (node (lf 97318390292621) (lf 1116987273641295912) (lf 114362364133444) (lf 97318390292621)) (node (lf 130305886871693) (lf 119853881704534) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 114362766237770) (lf 2007219) (lf 2007219))) (node (node (lf 14563860629) (lf 105562444922932) (lf 118761215672342) (lf 14563860629)) (node (lf 12819259543) (lf 1008900880973856812) (lf 12819259543) (lf 12819259543)) (node (lf 16711950553) (lf 1130534357481406472) (lf 16711950553) (lf 16711950553)) (node (lf 7449862207) (lf 6272586614173472079880) (lf 7449862207) (lf 7449862207))) (node (node (lf 8117414157133615939724) (lf 1117002667811340360) (lf 1071953479075741728) (lf 8117414157133615939724)) (node (lf 106115557171377) (lf 125351037157428) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181475939) (lf 138000521707546) (lf 7181475939) (lf 7181475939)) (node (lf 3195173) (lf 8560289124092278980616) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134925950981) (lf 3490145) (lf 936857583540027404) (lf 40134925950981)) (node (lf 1026915284114751620) (lf 1116978477548339228) (lf 855780697632653354) (lf 1026915284114751620)) (node (lf 128107132035271) (lf 1117002666804428872) (lf 128107132035271) (lf 128107132035271)) (node (lf 61030076801099) (lf 122057602801758) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 2214731789) (lf 918820090991050763) (lf 936859783100186644) (lf 2214731789)) (node (lf 8707709976289488486540) (lf 900825483422728232) (lf 130855843856494) (lf 8707709976289488486540)) (node (lf 6375989323) (lf 1035947768177016922) (lf 6375989323) (lf 6375989323)) (node (lf 958517) (lf 138003609223262) (lf 958517) (lf 958517))) (node (node (lf 14564139145) (lf 136347495333899) (lf 7305658335394219212826) (lf 14564139145)) (node (lf 32439015923739) (lf 1026915279752052780) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675210) (lf 1130512367516958732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3285391) (lf 7305649318299359805448) (lf 3285391) (lf 3285391))) (node (node (lf 12819112095) (lf 136348770959444) (lf 118761215754272) (lf 12819112095)) (node (lf 6644392003) (lf 126450951569460) (lf 6644392003) (lf 6644392003)) (node (lf 128108474179749) (lf 138000521756704) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506477) (lf 972858892767887372) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 936836692818788364) (lf 1204357)) (node (lf 106113677910173) (lf 1117012562409111563) (lf 882806693040783396) (lf 106113677910173)) (node (lf 112713432342723) (lf 8412697184591615311930) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777063) (lf 1103489671851704356) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 42334217805837) (lf 3375473) (lf 828750302298767380) (lf 42334217805837)) (node (lf 1333122667058085896) (lf 8486421093999130017820) (lf 118760007925822) (lf 1333122667058085896)) (node (lf 50032947060803) (lf 9150593979034708475980) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076833839) (lf 1130512370872401982) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10403094675) (lf 9060384808) (lf 936836693489877014) (lf 10403094675)) (node (lf 106114751783085) (lf 5772050472) (lf 122060287901790) (lf 106114751783085)) (node (lf 114912724066449) (lf 1130484879457419272) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303956185273) (lf 972854494452875272) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120407060603027) (lf 1116994971229945914) (lf 7305793443383040573466) (lf 120407060603027)) (node (lf 12953559197) (lf 900825483422728244) (lf 12953559197) (lf 12953559197)) (node (lf 123160269373646) (lf 1130514567077117972) (lf 123160269373646) (lf 123160269373646)) (node (lf 3211535) (lf 909823890879496200) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 7010528436916257636364) (lf 2483101701)) (node (lf 6644080675) (lf 126450951569419) (lf 101166882275366) (lf 6644080675)) (node (lf 56630687899719) (lf 105558888316992) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 1130511269750145062) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980775231620) (lf 3539321) (lf 792727002838024212) (lf 7527046286980775231620)) (node (lf 837765199746654346) (lf 981870487788011548) (lf 122060287639646) (lf 837765199746654346)) (node (lf 1679437) (lf 1035951066443415636) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 1130534361507938372) (lf 958547) (lf 958547))) (node (node (lf 10537312389) (lf 864785690750451723) (lf 891813891356016662) (lf 10537312389)) (node (lf 29140480991253) (lf 1026943867054456872) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531287650685304852) (lf 1130511267736879112) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2105565) (lf 5682272789415183171592) (lf 2105565) (lf 2105565))) (node (node (lf 88521223397525) (lf 1116998269764829248) (lf 936839992695898144) (lf 88521223397525)) (node (lf 12819325103) (lf 1026932871938015284) (lf 12819325103) (lf 12819325103)) (node (lf 141302345490641) (lf 1130512368188047382) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277083) (lf 7453376393276635529224) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 891813890684928012) (lf 13221798021)) (node (lf 1351717) (lf 85769020833820) (lf 8191237165519779430438) (lf 1351717)) (node (lf 1646665) (lf 8486421118188385828936) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 1103509463463952426) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302667) (lf 3539327) (lf 999900282278887444) (lf 1302667)) (node (lf 130303739125925) (lf 123151745187880) (lf 1071964475802632260) (lf 130303739125925)) (node (lf 121510062301325) (lf 1117015860944044118) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023603) (lf 999910175803162698) (lf 2023603) (lf 2023603))) (node (node (lf 12416376969) (lf 5637570571) (lf 8560289131788860375062) (lf 12416376969)) (node (lf 855785096216887446) (lf 8264979109117012951084) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 52232909905995) (lf 1130485979237498892) (lf 52232909905995) (lf 52232909905995)) (node (lf 210014103650366) (lf 8781343808202534502408) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 2214846491) (lf 1008918473160097803) (lf 999900283084193824) (lf 2214846491)) (node (lf 141300197630113) (lf 1008926169741606964) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369789603) (lf 1103490770692259866) (lf 15369789603) (lf 15369789603)) (node (lf 3260711) (lf 5682263784414951669772) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760605864921497911300) (lf 3391845) (lf 8781559983183671934988) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 8264979100320919928860) (lf 909828291207708714) (lf 1368103)) (node (lf 119311039013061) (lf 8486511190180933402696) (lf 119311039013061) (lf 119311039013061)) (node (lf 1630363545429098538) (lf 138004682637422) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11879456909) (lf 85767678558219) (lf 999913476418420756) (lf 11879456909)) (node (lf 3154468903) (lf 105560230330408) (lf 1044957171689521246) (lf 3154468903)) (node (lf 7449862223) (lf 1035951066711900256) (lf 7449862223) (lf 7449862223)) (node (lf 991351) (lf 1071978764957499486) (lf 991351) (lf 991351))) (node (node (lf 972878684649324680) (lf 900822184887795723) (lf 8781397861293667696666) (lf 972878684649324680)) (node (lf 105016045559979) (lf 8265123224305089069100) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224371956382669815962) (lf 134704671064076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3449251) (lf 792724803009429512) (lf 3449251) (lf 3449251))) (node (node (lf 14966579355) (lf 123151745466379) (lf 999917875270238240) (lf 14966579355)) (node (lf 15235326147) (lf 8043645209526441345082) (lf 15235326147) (lf 15235326147)) (node (lf 9003056068993060733092) (lf 1130511269347491872) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424565) (lf 6272568601973985820684) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 6125012663782550487052) (lf 286725)) (node (lf 1318945) (lf 7114244107) (lf 8781397866791225835556) (lf 1318945)) (node (lf 15235375299) (lf 8486403096093294919738) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 138002669240352) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1138699) (lf 3359079) (lf 999917873928060940) (lf 1138699)) (node (lf 10847144907794660253702) (lf 7527136358968959959068) (lf 936857585553293354) (lf 10847144907794660253702)) (node (lf 128106595131529) (lf 1117002666804592712) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906480301) (lf 138001998348358) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879587985) (lf 1116978478555529244) (lf 8560289130689348747284) (lf 11879587985)) (node (lf 7449600047) (lf 981894675969933352) (lf 118761216049220) (lf 7449600047)) (node (lf 13893198023) (lf 137998105485324) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 5534653800828964536328) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437539397651) (lf 981886982408585274) (lf 101166882177050) (lf 32437539397651)) (node (lf 105015911211163) (lf 8486511174787770613804) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101304989) (lf 1130488178797658132) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 8781397851398063046664) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3227973) (lf 792724803277864972) (lf 1335431)) (node (lf 12953329821) (lf 123154631311456) (lf 1071957877390688292) (lf 12953329821)) (node (lf 125907571875973) (lf 8486511182484352008250) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 134704134389796) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293082253) (lf 3506545) (lf 792723704303091732) (lf 95118293082253)) (node (lf 58827831894059) (lf 85769021194268) (lf 999906881227702340) (lf 58827831894059)) (node (lf 99740291179273090748661770) (lf 123151745466452) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040902830) (lf 1130531062570352702) (lf 16040902830) (lf 16040902830))) (node (node (lf 14161207443) (lf 125353386082344) (lf 828753600967917590) (lf 14161207443)) (node (lf 864788446912544912) (lf 136347495596072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322190992) (lf 1103472077786349576) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445854497302812229816) (lf 792714907404632072) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8043618172539944263818) (lf 105562176651328) (lf 118761215705114) (lf 8043618172539944263818)) (node (lf 35738356244511) (lf 918844280247222324) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610177917086) (lf 1130488178931875862) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195157) (lf 882806691161735176) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 8781415867995595816972) (lf 4630683653)) (node (lf 6644129827) (lf 136348770959466) (lf 1071953479478394918) (lf 6644129827)) (node (lf 98531217821732469624815622) (lf 1035933474257289280) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032807) (lf 1130525563401519142) (lf 8121032807) (lf 8121032807))) (node (node (lf 253963) (lf 3416479) (lf 882802293920530452) (lf 253963)) (node (lf 1351104630041640972) (lf 1035913683316555804) (lf 891817192172601406) (lf 1351104630041640972)) (node (lf 114912724082885) (lf 1117018059967332436) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 134704671539270) (lf 811059) (lf 811059))) (node (node (lf 1252047977422446598) (lf 1035922481355735084) (lf 936856484699471894) (lf 1252047977422446598)) (node (lf 12416606375) (lf 126450951569448) (lf 12416606375) (lf 12416606375)) (node (lf 52232641372183) (lf 134704134160392) (lf 52232641372183) (lf 52232641372183)) (node (lf 1941725) (lf 7453160220494521352200) (lf 1941725) (lf 1941725))) (node (node (lf 103914386186381) (lf 109960223178824) (lf 101166882226208) (lf 103914386186381)) (node (lf 175926223028256) (lf 123151745450036) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709622460577) (lf 1130525562327777302) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473693) (lf 972888579313844232) (lf 3473693) (lf 3473693)))) (node (node (node (lf 319495) (lf 3490139) (lf 1044936278015803404) (lf 319495)) (node (lf 55528894308389) (lf 8486276978811053899804) (lf 1044949473900167206) (lf 55528894308389)) (node (lf 1477237857281687620) (lf 109958277005384) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 136904835899593) (lf 138001864065092) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695879) (lf 136348502523915) (lf 972885281584218132) (lf 1695879)) (node (lf 103915728511117) (lf 900822184887795752) (lf 1044943977549987910) (lf 103915728511117)) (node (lf 8117504253868195217548) (lf 1117019159478976598) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859763) (lf 122059750285406) (lf 1859763) (lf 1859763))) (node (node (lf 14563942549) (lf 123154631229492) (lf 6125057707475405668378) (lf 14563942549)) (node (lf 1107989973884518550) (lf 900814489246040108) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1558297154224209946) (lf 1130494775330652172) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162371) (lf 8191075019440519381000) (lf 3162371) (lf 3162371))) (node (node (lf 4228112411) (lf 5772050443) (lf 7305793446681575456800) (lf 4228112411)) (node (lf 9445602264933327044768) (lf 1026943867054456884) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13134604255219359170628) (lf 138003206062106) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3195179) (lf 792714907673067532) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548875) (lf 3522875) (lf 7305604284502109274124) (lf 548875)) (node (lf 53330676293649) (lf 1008926169741606923) (lf 882802294994272292) (lf 53330676293649)) (node (lf 46734143692867) (lf 1026922976333430842) (lf 46734143692867) (lf 46734143692867)) (node (lf 108203214782563847118798918) (lf 1130534359092019232) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 614411) (lf 3359083) (lf 936831195797438484) (lf 614411)) (node (lf 1035923583015338118) (lf 8265006121918684200988) (lf 108864000622662) (lf 1035923583015338118)) (node (lf 128107668906121) (lf 1117004865827668044) (lf 128107668906121) (lf 128107668906121)) (node (lf 909419) (lf 16846028984) (lf 909419) (lf 909419))) (node (node (lf 1204243) (lf 94567328481320) (lf 7010456384819777716246) (lf 1204243)) (node (lf 16040468655) (lf 109958276907048) (lf 118761216065606) (lf 16040468655)) (node (lf 16040714439) (lf 138001460928574) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583272) (lf 6272523563778688778248) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 50031738707987) (lf 1026922976333217803) (lf 882806692369694746) (lf 50031738707987)) (node (lf 9224227824150619963546) (lf 1035922479409578028) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510338139) (lf 1130496974890811412) (lf 6510338139) (lf 6510338139)) (node (lf 3178765) (lf 7305676339897124077576) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3260743) (lf 7305658327697637818380) (lf 1597579)) (node (lf 123708011454621) (lf 1035953267949748324) (lf 8560181053094384680996) (lf 123708011454621)) (node (lf 8412634141899923931268) (lf 9150611983537613340730) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 1130496976098770982) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112710479093893) (lf 3252619) (lf 792724803814735892) (lf 112710479093893)) (node (lf 90068884532267570048622602) (lf 1026906483659030556) (lf 1044943977013116998) (lf 90068884532267570048622602)) (node (lf 120410282221763) (lf 136347495612500) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407076245678) (lf 134704134651972) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1220629) (lf 9060565032) (lf 101166882144278) (lf 1220629)) (node (lf 3959857203) (lf 126450683002920) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 1130496974085505032) (lf 5839167571) (lf 5839167571)) (node (lf 3113076) (lf 7305577260705321746440) (lf 3113076) (lf 3113076))) (node (node (lf 18143888236565) (lf 981890277923356683) (lf 936838893184253984) (lf 18143888236565)) (node (lf 4228341791) (lf 1026930672914726964) (lf 4228341791) (lf 4228341791)) (node (lf 193520556818464) (lf 1130494776001740822) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227927) (lf 118759604944904) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 891809492638416908) (lf 11074084997)) (node (lf 15235063971) (lf 900805692213231644) (lf 909828290939273254) (lf 15235063971)) (node (lf 127007486189767) (lf 981890278997311552) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121032805) (lf 1130507971483648042) (lf 8121032805) (lf 8121032805))) (node (node (lf 647215) (lf 3539325) (lf 118759068172308) (lf 647215)) (node (lf 164929764360204) (lf 981879282806915112) (lf 1044939579503476798) (lf 164929764360204)) (node (lf 121509793849541) (lf 1008926169741606998) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056437) (lf 1103509465343000646) (lf 2056437) (lf 2056437))) (node (node (lf 10671546515) (lf 1116987274916986924) (lf 972886381230080022) (lf 10671546515)) (node (lf 12416508055) (lf 94563637559340) (lf 12416508055) (lf 12416508055)) (node (lf 12618104419007622332438) (lf 1130525561388253192) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986864223) (lf 8559964864919107715080) (lf 7986864223) (lf 7986864223))) (node (node (lf 6936696433977169445004) (lf 1026930675263766600) (lf 114361021759520) (lf 6936696433977169445004)) (node (lf 106115691389089) (lf 136347495596084) (lf 106115691389089) (lf 106115691389089)) (node (lf 9445746397716005126304) (lf 1130493676758532122) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211553) (lf 1044949471886901256) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1368199) (lf 3375457) (lf 936856484028383244) (lf 1368199)) (node (lf 125905692565637) (lf 981870486713958428) (lf 8781650069469870669862) (lf 125905692565637)) (node (lf 128106595147973) (lf 1026930672914841672) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 16846028976) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7600842271574581133446) (lf 837755296490422283) (lf 972886381095862292) (lf 7600842271574581133446)) (node (lf 6936768500368374268044) (lf 1035930175722176552) (lf 14497218744) (lf 6936768500368374268044)) (node (lf 8707854109071898083468) (lf 9150593986731289870426) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 991349) (lf 130855843307630) (lf 991349) (lf 991349))) (node (node (lf 12416458889) (lf 126453166161972) (lf 792724804217389082) (lf 12416458889)) (node (lf 16711688377) (lf 94565114216492) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 1130507969470382092) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 792723703497785352) (lf 3227907) (lf 3227907))) (node (node (lf 6375858207) (lf 7114227723) (lf 972886381901168672) (lf 6375858207)) (node (lf 5033730115) (lf 1035953265466703924) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425541) (lf 1130493677161185312) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375405) (lf 7305577262904345001996) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 792721504742932492) (lf 77978150488493595035746308)) (node (lf 10625756967207516225552) (lf 119853881704455) (lf 118759068303396) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 1035930175722405946) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608643239) (lf 134702523777060) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1663115) (lf 3506539) (lf 936833394820726804) (lf 1663115)) (node (lf 57727112224777) (lf 9150449837458353291292) (lf 122058140155998) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 981896876067078220) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 909391) (lf 130854232694894) (lf 909391) (lf 909391))) (node (node (lf 5570224147) (lf 105562444922920) (lf 828750302432985110) (lf 5570224147)) (node (lf 12819226791) (lf 1026932871938015272) (lf 1071975471858434118) (lf 12819226791)) (node (lf 123709085573325) (lf 1103458883646619656) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303956299993) (lf 7305541231908302716936) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 85232590957989897410068490) (lf 102261695397895) (lf 999900282681540634) (lf 85232590957989897410068490)) (node (lf 12685107373) (lf 1008908577555300404) (lf 12685107373) (lf 12685107373)) (node (lf 105784551419033653416149022) (lf 1103489670777962516) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293453) (lf 855780695350951944) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 8560036924712169029644) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 1117018060974129252) (lf 8781695104366632828964) (lf 2617548835)) (node (lf 1630279) (lf 8486403099391829803072) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 138001058676774) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 936839991890591764) (lf 7526974222789667537028)) (node (lf 102816082649251) (lf 8265123215508996046876) (lf 122059750768734) (lf 102816082649251)) (node (lf 981897982156300426) (lf 119853881704532) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3014760) (lf 1130525565414785092) (lf 3014760) (lf 3014760))) (node (node (lf 10182836931262867980292) (lf 136348770959400) (lf 999895884366594070) (lf 10182836931262867980292)) (node (lf 1466515) (lf 1035947767908483112) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 138001058430984) (lf 14698569875) (lf 14698569875)) (node (lf 2056381) (lf 8191020976244990836744) (lf 2056381) (lf 2056381))) (node (node (lf 1279039888305635340) (lf 1035933476740448320) (lf 7231871362397781671968) (lf 1279039888305635340)) (node (lf 106115691405471) (lf 112155823800372) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025179345) (lf 1130507970141470742) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162395) (lf 936856483759947784) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 1044931879969292300) (lf 13221601413)) (node (lf 12013887651) (lf 1008892084880736284) (lf 1044936279760633894) (lf 12013887651)) (node (lf 1035937878814244998) (lf 9150611986836148224064) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8121032777) (lf 138002669322282) (lf 8121032777) (lf 8121032777))) (node (node (lf 1302673) (lf 3441023) (lf 882806691967041556) (lf 1302673)) (node (lf 130304007577771) (lf 109955995041832) (lf 118760410644548) (lf 130304007577771)) (node (lf 121510062301381) (lf 1117012562409111638) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056439) (lf 134704134701130) (lf 2056439) (lf 2056439))) (node (node (lf 10805764233) (lf 109960223064116) (lf 1044949472826425366) (lf 10805764233)) (node (lf 12013854871) (lf 94565113954348) (lf 12013854871) (lf 12013854871)) (node (lf 16711885001) (lf 666609718516678668) (lf 16711885001) (lf 16711885001)) (node (lf 210014640652382) (lf 828747002958528520) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 8117414155484147122316) (lf 112159246417996) (lf 882806692772347936) (lf 8117414155484147122316)) (node (lf 106115557105825) (lf 126450683002932) (lf 106115557105825) (lf 106115557105825)) (node (lf 7181492323) (lf 138001058578458) (lf 7181492323) (lf 7181492323)) (node (lf 3162407) (lf 8781650052977196253192) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 972886380558991372) (lf 40134926016521)) (node (lf 125355399856260) (lf 7379535384781250838556) (lf 891809494651682858) (lf 125355399856260)) (node (lf 114912455614601) (lf 8265123239698251857992) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076604459) (lf 138003608895582) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731785) (lf 85770967351324) (lf 8191264177221939052564) (lf 2214731785)) (node (lf 8707709974640019669132) (lf 981890277923356712) (lf 122060287705182) (lf 8707709974640019669132)) (node (lf 7449731147) (lf 1117012562409242714) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 134705745428584) (lf 2040053) (lf 2040053))) (node (node (lf 828750302433935496) (lf 136348770959412) (lf 7453232287984164061210) (lf 828750302433935496)) (node (lf 1414164371814629402) (lf 1035922479141011500) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029675162) (lf 1130514566540247052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 936838891573641224) (lf 3293443) (lf 3293443))) (node (node (lf 14966595743) (lf 119855827861590) (lf 999913477223727136) (lf 14966595743)) (node (lf 13356277955) (lf 1117019159478976564) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 138001058627616) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522861) (lf 8191020978444014092300) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 6125057699778824273932) (lf 1335429)) (node (lf 123705863954589) (lf 1117012563684425818) (lf 891813892295540772) (lf 123705863954589)) (node (lf 125907571876035) (lf 8486484160886587736122) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805324288199) (lf 1130511269615927332) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 80999653353768227677749252) (lf 3408241) (lf 7305631310497920057364) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 918820093004709916) (lf 999903582692819006) (lf 1400875)) (node (lf 58829979623499) (lf 9150611993433217990732) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960527) (lf 1130514569895690302) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013707411) (lf 9060401192) (lf 8560009908611962896406) (lf 12013707411)) (node (lf 106114751766673) (lf 119852807913512) (lf 127557846040680) (lf 106114751766673)) (node (lf 123709085556881) (lf 1103464381204840456) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956054201) (lf 8190984947447971807240) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120409073885339) (lf 1116994970222805003) (lf 7453376403172240179226) (lf 120409073885339)) (node (lf 12684992669) (lf 981890277923356724) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708908190) (lf 1130525562193559572) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244303) (lf 114361021562888) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3260747) (lf 7305676342096147333132) (lf 4630585349)) (node (lf 2886000675) (lf 1117019160485757030) (lf 891809494383247398) (lf 2886000675)) (node (lf 56630687883331) (lf 105560230494272) (lf 56630687883331) (lf 56630687883331)) (node (lf 7047274597) (lf 1103490771497566246) (lf 7047274597) (lf 7047274597))) (node (node (lf 139275) (lf 3187075) (lf 936842190913880084) (lf 139275)) (node (lf 837764100167843978) (lf 9150566931048665137180) (lf 127557845778536) (lf 837764100167843978)) (node (lf 42336231399437) (lf 123152416637012) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 1130514570432561222) (lf 974947) (lf 974947))) (node (node (lf 85771907383428) (lf 900814492534374444) (lf 909828289865531414) (lf 85771907383428)) (node (lf 1387172460461703204) (lf 1035951066443415592) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12544308434414017740820) (lf 1103490769484300296) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105533) (lf 5903633718300100444168) (lf 2105533) (lf 2105533))) (node (node (lf 88521223397517) (lf 1116998268757737483) (lf 8191102054232423186464) (lf 88521223397517)) (node (lf 12819325087) (lf 1035940071326974004) (lf 12819325087) (lf 12819325087)) (node (lf 123710025113761) (lf 1130514567211335702) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326235) (lf 936857583271591944) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 909828289194442764) (lf 7231862348606289805445)) (node (lf 29139809902627) (lf 1116978477548240924) (lf 8560172046994641551398) (lf 29139809902627)) (node (lf 57729259987013) (lf 9150503904843137646664) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 1130534359763107882) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1433739) (lf 85770966892555) (lf 1071957876316946452) (lf 1433739)) (node (lf 103915460059277) (lf 125351036878888) (lf 909835988728627270) (lf 103915460059277)) (node (lf 130306155323533) (lf 1035953265466703958) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056419) (lf 1130525565817438282) (lf 2056419) (lf 2056419))) (node (node (lf 14563860617) (lf 9060401204) (lf 8781695096670051434518) (lf 14563860617)) (node (lf 1107989974287270054) (lf 837764095804915756) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 52232909840411) (lf 1130488178260787212) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018081) (lf 792721504474497032) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214846487) (lf 1026932874287022156) (lf 1044936279357980704) (lf 2214846487)) (node (lf 7121298999747529801888) (lf 1026940568519524404) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504007363) (lf 1130512368456482842) (lf 15504007363) (lf 15504007363)) (node (lf 3309863) (lf 5903624713299868942348) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205152082650513412) (lf 3424613) (lf 118761215590412) (lf 9740205152082650513412)) (node (lf 25841275035683) (lf 8412553052910864777244) (lf 114361558712362) (lf 25841275035683)) (node (lf 128107132035269) (lf 8486529204579442917448) (lf 128107132035269) (lf 128107132035269)) (node (lf 1630363545428901930) (lf 138001461477438) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14026940557) (lf 981870486713761803) (lf 1044949472692207636) (lf 14026940557)) (node (lf 4228243499) (lf 1116998268757737512) (lf 1071978769453793374) (lf 4228243499)) (node (lf 14027448523) (lf 1117015860944126048) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 1130534363252768862) (lf 8121147495) (lf 8121147495))) (node (node (lf 972878685320429704) (lf 918836583665713163) (lf 828755800259641370) (lf 972878685320429704)) (node (lf 105016045559963) (lf 8486484153190006341676) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305051) (lf 1130525561656688652) (lf 15101305051) (lf 15101305051)) (node (lf 3482023) (lf 828753600028393480) (lf 3482023) (lf 3482023))) (node (node (lf 12819095703) (lf 125353386082390) (lf 792724804888477732) (lf 12819095703)) (node (lf 13624729795) (lf 864793390150582330) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 1103490771094913056) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 792716007184711692) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 548869) (lf 3440955) (lf 6272586616372495335436) (lf 548869)) (node (lf 53328528793629) (lf 136348502523990) (lf 792727003911766052) (lf 53328528793629)) (node (lf 8338874188302428700867) (lf 900822187169611834) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 999887086058979360) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 106507) (lf 3424615) (lf 792716007721582612) (lf 106507)) (node (lf 10847144907794593103878) (lf 864776895999770652) (lf 972886382572257322) (lf 10847144907794593103878)) (node (lf 128107668971721) (lf 1026932871938080844) (lf 128107668971721) (lf 128107668971721)) (node (lf 130307430383788) (lf 138002266783818) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 14027071633) (lf 1116978477548142603) (lf 8781650059574266019860) (lf 14027071633)) (node (lf 11879702699) (lf 1008916274136809512) (lf 1044949475913433156) (lf 11879702699)) (node (lf 14966972619) (lf 137998776573974) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 5682227753418909384712) (lf 16712130791) (lf 16712130791))) (node (node (lf 50029725442067) (lf 981886979388424203) (lf 114361021710362) (lf 50029725442067)) (node (lf 102816351084699) (lf 1008900881645305900) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738461) (lf 1130491477332590612) (lf 14832738461) (lf 14832738461)) (node (lf 3260681) (lf 792727002032717832) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3162439) (lf 828753600296828940) (lf 1597575)) (node (lf 15100813469) (lf 1117015861950873696) (lf 8560172045895129923620) (lf 15100813469)) (node (lf 125907840311429) (lf 1008908578226700346) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941383) (lf 1130525563267301412) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112710479126669) (lf 3539313) (lf 936838892378947604) (lf 112710479126669)) (node (lf 58827831861283) (lf 1116978477548601372) (lf 1044942877501489220) (lf 58827831861283)) (node (lf 99740291233317385855918090) (lf 125351037157460) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 1071961172771455038) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013756563) (lf 125353654517800) (lf 936839992024809494) (lf 12013756563)) (node (lf 105564995960976) (lf 119852807929896) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322158224) (lf 1130493675550572552) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9187586568371679461560) (lf 828743704423596040) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8043618171440365453450) (lf 105558753935371) (lf 8781650062872800903194) (lf 8043618171440365453450)) (node (lf 4362592315) (lf 109956800512052) (lf 4362592315) (lf 4362592315)) (node (lf 1843297) (lf 1130491477466808342) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 891813890416492552) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 101166882062348) (lf 4630814725)) (node (lf 11208532131) (lf 774704900767809564) (lf 855785095410728998) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 8265123235300205346880) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047274569) (lf 1130534359494672422) (lf 7047274569) (lf 7047274569))) (node (node (lf 385035) (lf 3441021) (lf 891809493175287828) (lf 385035)) (node (lf 164929764409380) (lf 9150620974244193681436) (lf 909831590682116158) (lf 164929764409380)) (node (lf 121510062301387) (lf 126450951569492) (lf 121510062301387) (lf 121510062301387)) (node (lf 679987) (lf 138003206422598) (lf 679987) (lf 679987))) (node (node (lf 10256777031044682629126) (lf 1035922481624170540) (lf 972885281718435862) (lf 10256777031044682629126)) (node (lf 12819308711) (lf 1117019159478976552) (lf 12819308711) (lf 12819308711)) (node (lf 65426780905495) (lf 138002669043720) (lf 65426780905495) (lf 65426780905495)) (node (lf 1941693) (lf 936831194992132104) (lf 1941693) (lf 1941693))) (node (node (lf 121506572230797) (lf 109960491614280) (lf 855780696961564704) (lf 121506572230797)) (node (lf 21475368992) (lf 125351037141044) (lf 21475368992) (lf 21475368992)) (node (lf 141302345375905) (lf 1103509462121775126) (lf 141302345375905) (lf 141302345375905)) (node (lf 3490077) (lf 8191264170624869285896) (lf 3490077) (lf 3490077)))) (node (node (node (lf 581639) (lf 3539291) (lf 7453340366678639755276) (lf 581639)) (node (lf 55528894341157) (lf 9150359765465805717532) (lf 999917875672891430) (lf 55528894341157)) (node (lf 1477237857281671176) (lf 1117002666804412488) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1117020816129425608) (lf 138001998282822) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1433759) (lf 774704900767711243) (lf 8191237155624174780436) (lf 1433759)) (node (lf 130304007577741) (lf 102260353220648) (lf 1071965575314260038) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 136347495776342) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1728691) (lf 134705074274398) (lf 1728691) (lf 1728691))) (node (node (lf 12416360585) (lf 125351036878859) (lf 792723704705744922) (lf 12416360585)) (node (lf 1581241) (lf 900814490588217388) (lf 1581241) (lf 1581241)) (node (lf 1558295504352788506) (lf 1130496974353940492) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3187075) (lf 8560009900915381501960) (lf 3187075) (lf 3187075))) (node (node (lf 6375596059) (lf 119852807913483) (lf 936856485370560544) (lf 6375596059)) (node (lf 9445602263833815416992) (lf 1035951066443415604) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13134604255219359170596) (lf 1130525562596212762) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3244331) (lf 828743704692031500) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286739) (lf 3277119) (lf 7453178237092054122508) (lf 286739)) (node (lf 10625612834976808796176) (lf 1026940568519524363) (lf 891809494249029668) (lf 10625612834976808796176)) (node (lf 46734412161093) (lf 102261695610938) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 1130494776941264932) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155211) (lf 3391851) (lf 8191029990041315360788) (lf 1155211)) (node (lf 22542605918217) (lf 8412580074508629049372) (lf 111063023878218) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 1035940071327055948) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960527) (lf 16846094520) (lf 7449960527) (lf 7449960527))) (node (node (lf 1543675923) (lf 3489988619) (lf 7305604289999667413014) (lf 1543675923)) (node (lf 11745452199) (lf 1117002666804314152) (lf 1071971073811923014) (lf 11745452199)) (node (lf 16040845519) (lf 16846028917) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583272) (lf 792710509358055432) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85231410240267290920763402) (lf 1026922978950807610) (lf 891813891624452122) (lf 85231410240267290920763402)) (node (lf 9224218816401005428890) (lf 1116987273641803820) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510338135) (lf 138000521658388) (lf 6510338135) (lf 6510338135)) (node (lf 3195149) (lf 8191120055436793167880) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3293511) (lf 7453232280287582666764) (lf 1335443)) (node (lf 15101075617) (lf 125353386131556) (lf 118761215787044) (lf 15101075617)) (node (lf 1026930679425286276) (lf 1035930175990972474) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394310) (lf 138000521805862) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112711552835717) (lf 3375481) (lf 828753600833699860) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 1035913683047989276) (lf 1071965574777389126) (lf 90068884532267569981440010)) (node (lf 120410416439491) (lf 1008926169741606996) (lf 120410416439491) (lf 120410416439491)) (node (lf 24696963176) (lf 138002669535300) (lf 24696963176) (lf 24696963176))) (node (node (lf 46732801122323) (lf 9329000488) (lf 882802294054748182) (lf 46732801122323)) (node (lf 3557187619) (lf 7114244136) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 134701986676744) (lf 6107603027) (lf 6107603027)) (node (lf 2105595) (lf 7453151213295266594824) (lf 2105595) (lf 2105595))) (node (node (lf 18143888236557) (lf 1008911876090232843) (lf 6272640670563140157472) (lf 18143888236557)) (node (lf 11732417495893935505438) (lf 1035937872303685684) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 23623114784) (lf 1130496975025029142) (lf 23623114784) (lf 23623114784)) (node (lf 3277079) (lf 999900281473581064) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3473749) (lf 114361021595660) (lf 13221568645)) (node (lf 11476983971) (lf 85767544438812) (lf 114361558679590) (lf 11476983971)) (node (lf 127007486173379) (lf 9150566950839874437184) (lf 127007486173379) (lf 127007486173379)) (node (lf 7047258185) (lf 1130511270018580522) (lf 7047258185) (lf 7047258185))) (node (node (lf 81605370723245044590002182) (lf 3359103) (lf 1044931880506163220) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 1008900880973791272) (lf 891820490707484740) (lf 97318390292645)) (node (lf 130305886871749) (lf 1026940568519524438) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007267) (lf 1130531063107223622) (lf 2007267) (lf 2007267))) (node (node (lf 10805764245) (lf 102258474123275) (lf 8191246163922941165590) (lf 10805764245)) (node (lf 16577405095) (lf 94563771777068) (lf 16577405095) (lf 16577405095)) (node (lf 136904298930377) (lf 1103509461182251016) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986864191) (lf 5903651732698609958920) (lf 7986864191) (lf 7986864191))) (node (node (lf 8117288054694580748428) (lf 1035937874518523976) (lf 118759068270624) (lf 8117288054694580748428)) (node (lf 106115691323553) (lf 119852807929908) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746396616225063072) (lf 1130494776270176282) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3244321) (lf 999917873659625480) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3408225) (lf 8560172032700990390284) (lf 1630343)) (node (lf 94569074278532) (lf 1026906483658752028) (lf 8781695105466144456742) (lf 94569074278532)) (node (lf 110514274869385) (lf 1035937872303800392) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355080093896) (lf 16443441328) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187857) (lf 864776894657298443) (lf 8191246162823429537812) (lf 1187857)) (node (lf 8707709976289488486564) (lf 102261695397928) (lf 122059750834270) (lf 8707709976289488486564)) (node (lf 1695823) (lf 1026940568922259546) (lf 1695823) (lf 1695823)) (node (lf 958565) (lf 138004682899566) (lf 958565) (lf 958565))) (node (node (lf 14563942537) (lf 7113965579) (lf 828753601236353050) (lf 14563942537)) (node (lf 1531963) (lf 1116987273641623596) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 1130511268005314572) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 828752500516749320) (lf 3252619) (lf 3252619))) (node (node (lf 10805829787) (lf 136348502523988) (lf 8560181050895361425440) (lf 10805829787)) (node (lf 5033746499) (lf 125351439925300) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 1130494776672829472) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391789) (lf 7453151215494289850380) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 828750301761896460) (lf 1106053)) (node (lf 10625756967207516209168) (lf 119853881704459) (lf 1044931881579905060) (lf 10625756967207516209168)) (node (lf 97926090784102505085681668) (lf 102261695627322) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726957799) (lf 138001058660388) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1155085) (lf 3539307) (lf 8191048004439824875540) (lf 1155085)) (node (lf 1333122667058085924) (lf 900805693153017884) (lf 127555698294888) (lf 1333122667058085924)) (node (lf 1663051) (lf 9150566957436944203852) (lf 1663051) (lf 1663051)) (node (lf 909359) (lf 138004682702958) (lf 909359) (lf 909359))) (node (node (lf 3422773267) (lf 109960223064104) (lf 7010483406417541988374) (lf 3422773267)) (node (lf 16040452263) (lf 1035940071326973992) (lf 999913480042299466) (lf 16040452263)) (node (lf 123709085573321) (lf 1130480481410842632) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905775456473) (lf 7453115184498247565320) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 102815008792731) (lf 102261695397899) (lf 1044936278955327514) (lf 102815008792731)) (node (lf 12685107357) (lf 102261695397940) (lf 12685107357) (lf 12685107357)) (node (lf 123710025195727) (lf 1103490770289606676) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326221) (lf 882802293115224072) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3162443) (lf 792727002301153292) (lf 872488965)) (node (lf 2885984291) (lf 1117018059967332363) (lf 792727004045983782) (lf 2885984291)) (node (lf 47833655337027) (lf 900825485704495168) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266164902) (lf 1130507971215212582) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046280383705464964) (lf 3473785) (lf 8191102047635353419796) (lf 7527046280383705464964)) (node (lf 6862972516324592599178) (lf 8412697168098940895260) (lf 127557308907624) (lf 6862972516324592599178)) (node (lf 981896882577490058) (lf 1117012562409111636) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974965) (lf 1103509465208782916) (lf 974965) (lf 974965))) (node (node (lf 10182981046450943836164) (lf 94561490010123) (lf 1071953478404653078) (lf 10182981046450943836164)) (node (lf 12550824099) (lf 119853881704488) (lf 12550824099) (lf 12550824099)) (node (lf 119860928987282) (lf 1130507969201946632) (lf 119860928987282) (lf 119860928987282)) (node (lf 2105589) (lf 8559955857719852957704) (lf 2105589) (lf 2105589))) (node (node (lf 1279038238836817932) (lf 105562176831552) (lf 7305658338692754096160) (lf 1279038238836817932)) (node (lf 12953575599) (lf 981896874993221684) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490649) (lf 1103489670912180246) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195163) (lf 972885280778911752) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 1071953477733564428) (lf 11074183301)) (node (lf 15235113123) (lf 1026906483658653724) (lf 1071957877524906022) (lf 15235113123)) (node (lf 1035941177416278150) (lf 1116998268758081600) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8121032745) (lf 138003206193194) (lf 8121032745) (lf 8121032745))) (node (node (lf 1433745) (lf 3473791) (lf 891813891221798932) (lf 1433745)) (node (lf 103915460059301) (lf 5771788328) (lf 999906881764573252) (lf 103915460059301)) (node (lf 130306155323589) (lf 1035951066443415638) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 138002669584458) (lf 2023651) (lf 2023651))) (node (node (lf 12416458903) (lf 109955995041803) (lf 999917874599149590) (lf 12416458903)) (node (lf 12819161239) (lf 1116987273641361452) (lf 12819161239) (lf 12819161239)) (node (lf 136354476007624) (lf 1103463281961631756) (lf 136354476007624) (lf 136354476007624)) (node (lf 210014640652350) (lf 7453178234893030866952) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 8117414157133615890572) (lf 112155958018059) (lf 891813892027105312) (lf 8117414157133615890572)) (node (lf 106115288670369) (lf 7114244148) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 1130507970409906202) (lf 15504023779) (lf 15504023779)) (node (lf 3211559) (lf 8781695088973470040072) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740061023700435124228) (lf 3539297) (lf 8560181039900245147660) (lf 9740061023700435124228)) (node (lf 1026915284114751620) (lf 7527109337371195686940) (lf 909823893161197610) (lf 1026915284114751620)) (node (lf 128107668906183) (lf 981894677043822664) (lf 128107668906183) (lf 128107668906183)) (node (lf 58830516477995) (lf 134705745100904) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 9731940489) (lf 85767544340491) (lf 8560199058696801173524) (lf 9731940489)) (node (lf 8707709976289488437388) (lf 1026926274868150312) (lf 127557845844072) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 1026943867457142880) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 138004682965102) (lf 2007269) (lf 2007269))) (node (node (lf 972865490509791368) (lf 864793387331960843) (lf 936839992293244954) (lf 972865490509791368)) (node (lf 1414164371814563866) (lf 94565114232876) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224371956933029609626) (lf 134704134193164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 8781388844198808289288) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 119852807929867) (lf 1044949473497514016) (lf 10671579287)) (node (lf 13624713411) (lf 136347495776308) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 1130507970812559392) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375413) (lf 8559955859918876213260) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 792723703766220812) (lf 1597573)) (node (lf 12953329823) (lf 1035951068658057312) (lf 114361558663204) (lf 12953329823)) (node (lf 125907840311491) (lf 981886980462428218) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288167) (lf 1103490771363348516) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81000833945388945089052676) (lf 3441009) (lf 936836693355659284) (lf 81000833945388945089052676)) (node (lf 25841543503907) (lf 9150503880653881835548) (lf 1044939578966605886) (lf 25841543503907)) (node (lf 58829979639883) (lf 9150621000632472748108) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960495) (lf 138002669486142) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161191059) (lf 9328836648) (lf 792723704437309462) (lf 14161191059)) (node (lf 864788446912544912) (lf 123151745450024) (lf 130856380924014) (lf 864788446912544912)) (node (lf 1008921229322191048) (lf 1130485978969063432) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136904835801273) (lf 5534689829625983565832) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120409073868947) (lf 1116994971498381370) (lf 936857584479551514) (lf 120409073868947)) (node (lf 864795044787617948) (lf 1026926274868150324) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123160269373598) (lf 1103509461987557396) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260687) (lf 118759068073992) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 7453250294686092181516) (lf 1409392645)) (node (lf 3422871587) (lf 1117019160754192486) (lf 114361021808678) (lf 3422871587)) (node (lf 56630687948871) (lf 1116998268757901376) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 1130512369261789222) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253969) (lf 3219847) (lf 8191120062033862934548) (lf 253969)) (node (lf 837765199679471754) (lf 8412724189696705167388) (lf 130856380661870) (lf 837765199679471754)) (node (lf 182524098199620) (lf 1117015860944044116) (lf 182524098199620) (lf 182524098199620)) (node (lf 974931) (lf 114362497802310) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 94563771711499) (lf 114361558548502) (lf 1237015)) (node (lf 1387172460461703188) (lf 123152416636968) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1531287650685190164) (lf 1130512367248523272) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2007277) (lf 792716006916276232) (lf 2007277) (lf 2007277))) (node (node (lf 86322065875085) (lf 1116998270033264704) (lf 792727003643330592) (lf 86322065875085)) (node (lf 864796144299262110) (lf 1117004865827602484) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709890961617) (lf 114359276576790) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375389) (lf 972886380290555912) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3391835) (lf 114361558466572) (lf 1105927)) (node (lf 29140078338083) (lf 774704901304713244) (lf 936857585284857894) (lf 29140078338083)) (node (lf 40136939708425) (lf 109956934828104) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835916005) (lf 16845832368) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695883) (lf 112159246352395) (lf 8560145015501272629268) (lf 1695883)) (node (lf 103915728511141) (lf 126450682724392) (lf 114362498351174) (lf 103915728511141)) (node (lf 121509793800333) (lf 125351439925334) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056403) (lf 1103509465611436106) (lf 2056403) (lf 2056403))) (node (node (lf 14564139159) (lf 5771788299) (lf 828750302701420570) (lf 14564139159)) (node (lf 1107989974287270038) (lf 7379562415175108132908) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 50033349713947) (lf 1130491476795719692) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018049) (lf 828750301493461000) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228128799) (lf 112157300195339) (lf 1071957877122252832) (lf 4228128799)) (node (lf 9445602264933595545776) (lf 1035947767908483124) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007331) (lf 1130514567479771162) (lf 15504007331) (lf 15504007331)) (node (lf 3326247) (lf 6051198665889813790732) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205152083120300038) (lf 3457381) (lf 999913475881549836) (lf 9740205152083120300038)) (node (lf 10846892702916925472774) (lf 837755299711893532) (lf 999900283755282474) (lf 10846892702916925472774)) (node (lf 114912455598217) (lf 9150611991234194735176) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630361895557480490) (lf 134703329247300) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10805715081) (lf 981870490002604060) (lf 1071971070456479764) (lf 10805715081)) (node (lf 7449468971) (lf 918844280247222312) (lf 8191237178713918963774) (lf 7449468971)) (node (lf 14027448519) (lf 9150621013826612281444) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 1103512766159634536) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878685320413320) (lf 102260219002891) (lf 7305676349792728727578) (lf 972878685320413320)) (node (lf 103916399583387) (lf 981879283881033772) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853197) (lf 1103509461450686476) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 7010510420318724866056) (lf 3383707) (lf 3383707))) (node (node (lf 14966579351) (lf 125353654517846) (lf 828753601907441700) (lf 14966579351)) (node (lf 14161600707) (lf 900822185827434554) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041038983332) (lf 1130512368859136032) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506485) (lf 7453160222693544607756) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p38618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51c6a218df2a7f3076c0ee8dd327f236c2a37c72909ea13e4a36ce69272a399aa35c67507de1574254546981224fe2a33d3951d9551963d68140a8c70434089941d1ba151860899456a8bf01dc0018140a6db01349b6545d812a516e27e80eca8b3514c06754578ee6033aa2ac8ad0f59514e3d69451915a1e723b9c7730f3d513e0038442a89b19d46de544b8112022c6e8544980a609baa23c8bd0f5150e61a38e5ea83f018ca0f541b80c600ec07a93f780ee033c9fb8780a7f715140a34e1d868e392a3ddc8990f75349e70e8d2708be38829f6c72b049e0afa9e7d3cf0ed5011e11b808b09b2132c75d8ee1008e0fb400a53538782083a3b5d4471c561daca1c8e4726a60a3c1488d531e0201a40248083091a3bda9a9d3fb288e38ac723823500ca1dac047943927da1cac73d830b05a6397404582fb26a6506c1df83cb04fe1f6445694250f3a03b427780cea8374fb43b582d31cba0bec045806504023bf49f980cf0f3a1dbc3ec93fca6a7391c9f6876b1cf60b4c72e82fb288e1b743708259286238347158235011e50e407a8d531dde01249a981fd03f237246f4811300ca506a3b9c7730f5e05029a9c06906161cac37086df0dba1b541df80ed079613f427f935306c2101c0a49386a81b503406754478ed64fb41708e7aa88b078c0a05443837a50a2a08c66104e9500645e87d48ed736049f6943f286238340798087282208040fe81f91dfa37246f481af0226018ca0081410f521eac3b3876b0f961edc108858d032150469f6943f06161caca0883bea88322fc3db543f8e6a1cc439582f305ee024c188943aa8734fb439a87310e56034406a80d7077e0c74a1c82f3287b0bdca1dc249057d50e607e8eeea86f132c77754358a0e1692413c8bd104d50ce45f879aa86307cc395830b285f0f3c1df483d8f76226441e542d8f960842a06d40d0f414f9e39a872f0e564f9aa15c72b077e03b41e084ef041e033c9fb87caa8531cac3949427812206926d1cda3035e023c6c054258dc21b54035806d06c1508e06a831ea8431cac0f983cd077d507e08980cf0f321e6c3ce87670ed61dbc3e587b70f5a08440c8858b028550760fc93d2a837050413f94198f5e22643ed5417828201dca0ac7a9117a1e02a09c7cd0f4b22fc3d2541187963a5a13cc09304f1503e26584b4a6fb02549be540d84fe502e3bb87dca813234c447c8c5111d501e185940581f60c8aa01c7dd019e1ddc3d053f98e561ca49fc427986220aea138c271003a09e29fdd4011c1a076439593fb077e0f3c73d540183b21cac39481db03ba37a46e493ff81224fe29fec23d04fd4fee0ec872901ba03ac9fd85a51df94fee395872903d6079c6e48de927f304840d453f7917a1e626d1c1ab035a06bc6d18d8127eb014405953f38e5213dc27993f19da24e5477053e980d24fa29f7c8d711431ac43bec77d11414fb673d830b06464fae0848eeea7d31cd4397872b010605cc0b780d527cf035c08083e7077d4f9639886dd0d9a013402785fca7c71c343bdc8b30ef6227c35753e18df61d5c995d32b0e194f7e03783f508a94f7600f93db806609ba9ecc04f26a54f5e3ab877f919e1dfc460c8c10e594f560808322a7a71cac39493d1812206a2996c6fb26594f3e1a38e96a79b03a41df539f8caa4e7a3fbc7f71005094e12882530dd14e9e1cd8587274d4f2e05384eca7931bec3ac53c791624f1646287f8a78722cc3bd881907854f06378852d0a754efe382843b0a914ef607585a2a7771c249dcc6f50ebe0da439253b78eb24ed6467877f10da16a240ac77f10291fde46887f6a7030cfc3fdc72d27021fea9d9c6ed0e214c3e348843b261d213645a884c9093212442ec8d110b94ec611685cea75f1524424885591a221529d6c72b07160e3419b82b8a75722d43fd53a98b0e029c11581d2a74f08a405381d2a74b0e6c3a553a386220ada9d0c30f05714e7e386939d8b5214a645988b510e1147e28f80d90a514e6e378852d0a714e6600d80310855092e125824927254e5e1c593930126092418882b88b8f0ff42e35395812a14141fe84b8871f1cac1ca838ea7271cac1c7539187321d2a9c7c06f08a14e36416938b91321eba9c4c6130c3a1ba29c3c0df01ca00d29c2c6ef0bd64e0e396887d270322d4463424d84960934374537f80de1414228537d8a0e12e29bdc50f01d94de62c184e8a6ef07d42ce53758e0e1c9a9b9c03102794dc62c184eca6df034c0708230a6db01a42458082a6d71a143a553698b7a4d9e2808526a6cb0c9c0738230a6c701a40808082a6c301a42428082a6bf04149aec3d7064d4d6e18686aa8b8f025428284b08b83171c2e0874aa6b316ec2d9874aa6af140429380d50b414d566a1855d1a994d3e04a83f7269d167e27f806f08d20fd4229459b8b3e03a42cd534b89fe4d2a9a9c069020611fc041535183ea16f428085a0a69f131427e84b0a69b13fc23a8450a69711d429353498e5a0f0c46188c5102d4d1e2c3839d0e954d162c3874aa68712742b093418e5a217499fc8d111814cf618982baa677093c15b5339893a19f299bc6ed0e1e179c458887b918a21ea99ac2c726671cb43f888a311914cc62c1874aa65f12742b3532d8e1e1d5c995c8af2653234446753278dda1bfc38853258252068a991c58b0a621582386c6ed0e19) (ReplayFast.packedGroup 6 0x510c01785290b2609844678b5d171e200c1b48b62919f1cd4398872b05ee0bd4402c307057d164e3958bf7172e2cfc1b48ba1078e0e9c40b881f118a208440288db06ea1b043ac45298dc21b541af94311cbd0cee5388071067654a41b58bf6867729c4038952906d60d9c3958c57100630c212ec3cd04c20a5412d8a7100e254a41b386f328d2024439a86e10daa1cc4395947904ba22cc196833b116a2ff45ae881907860e841b295152a560bd4a778d8c84bb0f3414a86f314e201c4a949479116622d44388819115e234446788b7114620d445888c5100a1fe437d826504c2097412d836700c251a404886cd0e521b8436e86d50e621cac19f812d02ee14a407a93c907860e840ef83a9074e53fc1b28c1f132e30ac2fc85fd08121204603952b0b26033c3ce88ad0f5a54546d7810f2991545639595148b27164c3aa84f908c954ae39887352a554f26394872b137231345fe837906ea0bf415581df0fca22fc3cd87cd019e08542c985a88a5329c4a34872b1b4e0f1c08789b917fa0de41ba93c905fa14a2a95c29d05de0bd407d8a92aa5351a437086d502ea537c1af55278d5238329e4c1eb03d24f241ba952591a6548e4628804aa43018407a81dd041e0504a2a87ceaa3f03541934de58e661ca4397859b0b4a145c2e74d85820a0c9a538cde514e236140b58dd4aa3b01bc27f83f508a1535e6e693ed81f60b8418f4a719baa29c40b88de495270c241934a719baa372c53881df29620d246eb4a719ba61cd4399812d03a237541b38a7129b652846e680fb011e54746eb951f069a0c246d293ed063e018ca6b8dd128960b043d782fd046e2264549551f9baa0f346e794fd051e056c690551d9ba61cd4399812d03a237541b38a7129b652846e680fb068e0d241858dcf1b4a0c7c032823529ae0b0416987af1ba2512c44c82fb15271fa41554a718e5629c45498a7f10070cb41d38802a73f1bec2c6939ea943023c07d82e12941546ea188dd2aa3308bc2e75517aa162062a8ac24f061e0afaa89c5a70b351dd63f5801510d21dd2387c70f2a231cb445888c51185543e45187e0a9a71aa46e454798df61c3a9fcd47927f23924a378d31055603d4a69550381221ca439581a9034a1cd4399802f0036046c13782e103ad53b6469885f918a217a6e1c6890c612cfe3948be10b222f5a57dc4730a4514a6155814128aa1f9a1e6c72b29da2bbc1e68afb074e08141e29503102d0f36a768529167e375c1e68dd4967f14a4a7682050e522cdc497872b03de06941168b3f0b1a16ac2c6886f10e6231443a885f11b2158c35f87588a53370c09f94ed040a1cac3948b37125e1b8436a83a106be0da41eb8b490dda1bec6e981ef034a08b459f858d0b5614a4388550b916a22ca3d0c7a1019d370ea76950b02ae542ca7681711b8550fea18943ea9db1cac57787350e5e53b41d083a715f654361b383e0aa1736cca84d4691ba9216e42d887511b153b63958aef0e522cdc59787030b221d6446988c5100a53b2a83c8c51095540e46288052a055416379832d067d540e39594ed15dd540625c8e9ca9ff1cac5ae83a716c553f637086d506c920561e58dd490070dd41e18815100553ee381858f0eb153e6196833ca9ef3a7427a8ea8a9eb024439582bd057600bc07393d2a9e70f5ca218d690586384aa34c1f728d153be04887290e5653baa78c0910e521cac01b80391ada364ca77c11b037e069aa76c375065a2b82a75c5030d5153a66e886751bbd4f9e06a80ff27cd4d569aa8d20a9cf143c35454e58a0603b2a31c0631cb23944a3181eb27f538fe27b84f31c7d538e07b9492a9c30c6435454df82365072a6ec24704dd4fd606a80db27e9536ea6d94dd1ab206b46ae54dd836606bc6c254db9b0e372c0d88d5ea9b31caca6c54bb8de652eaa6cc367077d52ee19694baa96352c46d281db1b4d535e0a08113021e3612350c0650f3e1f6c06786a1050d535615594d3819e50cc3f247e3917a1f8aa68c7291ca64e5472854cf8e5212d4a5a84bb006e027aa66c23d0c160a1aa65c8ad0fb153260a08daea98f1f3ca62c8ad0f09530e3948d43272a34faa3bc72b010a02240458dcf1c5a07e4a3b54c180c60502a5fc72909ea13e471fce41272a38fa0a3c063019e514c0a354b7821a044ca5b54bd8e5215142d28e44a9770cf43fb8374a973234440154b7a83a373aa5ac729012a4e5425a8d7309963b0a9e3d3c70e1d52ce0b68d2ca96307740f18dcaa95f1b8436a942106c152b645f878ea9571ca46e78ddf0c164e546ee533f8d921cb499f88a8a9531dfc3ac54a78dda1dfc9e454a5a65221e2a51cec329323ba2a50c0530165527e45f87e4a8a351443ec549d845a0f9aa4dc06528fd5266285947aa92f076c0d780cf013e52563cc88bd0f19524e047804901655246395868d185d523e39a873302aa513e0a881d0a81f1cd43998049009607523eac4fd281d1de627a84f91d791dde41880cf0ef21e8a3b3c7d50fba1d9c3bb8781105e513a3b7c76f291b1e74067548b819e1e643ce87670ede1e04415944fa89e01eaa44c0cf08861e74a43c8ad105552163ee8869105d520e03280671c7d520611982bea8ff08f4140540f811e1ca4a07547d87de1514224547b8e521692a3cc72b0112022c6e98e4928ef4f4c1889475805e0afaa39c311057d)) (q (ReplayFast.packedGroup 6 0x3abe39a8733040a0a840e980e901b61ca401e9353096a1f542688eaea6a700ec07393529a4f1cd439982a103a60744073806100e201dc03c828f1a4e4d4e71193ed1cd1349e02880e901b61ca49ca84b50972134469380b127b5361e39a8733040a0a840e981ab027e07640308dcf0112044c3fc87ad115a1ee40c88d871c821f547214d878dc21b542ae8e4504020d92150c6e10daa51a40fc836501d2039c60795590f1e5534150478f8116021c0468d671ca61f5472a42a1981e550c0f781f903b201841508e4d1be203d46c380cf0f3a1e3c456800328c9361e60780e901ce0c143548e5c8f1f550c0f78c0f1be203d4aac81d901aa039c06d80610e521cac3cc879d117a22b43c687cb0f5a0504a98810d0782069c72481ab063e361c160809c85431e3caa181f903b20184150800329e2050417e945885431e3caac954303f2076407480e701c2036c03087290e560a840d3802f0062043425c81410f5e22643cf882d019e0bf417f828d1d3a3aa4300862b28fa3a6a3c7c0f10f1d0a860f782a1282e07e4150952703565564aa181ef03b2018406787990f3a22f445687cb0f5a05149a98df2aa4f0bf473042a1835655640fc81d901d2039c03082a10f1e361c06782fd05fe1aa47544d87aa8607bc0ec80610f321e7445e88ad0f961eb40a08145021e361c9a9c58f0421361e6af94ef1b0d1e3e0c081a503de03a407380f51c0a357c3ea95271c010a860d58c0f030206940f781d900c2025c078878f05820a8416180cf0f3222f43e59353048e2cfc137478f81e25564aa181f903b203a40708061013a22cc3c8878f08b622b445f87ad0f360514067854505fa0bfc74d8ea90c56115aaaccc0f2a8607bc0fd81f903b2035407380db00c21ca43958ea31c12396407a808b05fa556406787990f3a22f4456878d0f961eb4a98814107820434001810f1cea069c6ce831f035653bc160809d1af955660fd80e901ce1ca4aab8edd272a3b2c27c86a91df9555e07480e709e213d47658efd2aab18ac35655538cea3b72aa8c6a91c8d553e030803d08c601e271fc7291c7d553627d86a927e5552e1828e5caa4f19d4a93554981d2036c03080710e52388c9ca84b91c420fa41fb85451a4e1102767c62b28be388414a8eceaa8f117c22155458c020a32aa1d46903f637140fc8db501d2039c3a994d2aa830f04193545f81d2039c30d86aca82f03d46f947dd81ce036c39593fd04fe52046f8478980c21e2443487dd04fe003c00294168f1301843c487b128bd54fe27d93f2a8a35144142553d9c024e546ff553b9be22e5c6f6553183b2036c03087290e560504107810d2a6154e61e0953785820c7aa9ad4f31ab554ce39484f309ee36f49ca8dbaaa6306ac0d3535383b2035407387350e620bd46f69353063d54be08981e301160dc40c7943b8ff251543dc5433802a033ca1987688fd721a43f54e138e56384c724809328752e5e1248b96aa5b03ac293552b897239a2412c8ad104920c64098830aa070be407d94f31c5a0bf471b94ff87960c9aa79c08f0e560b4c15d54bf89de52fc7239495861a1aa2a3cd495019d50fe02982d9049209ba9fcc79b019d363672483711cc1303e049951497fb545c1e34ba1835606bca508d6a972f1cac04982cf05792d76a63820e919f0dc40c748b380c203c404e8079109753143c847f9822605023f0c5310b16158a388c72b0b2707e4294c30b077d0f363548e7a8677039ca8f425d81160aa20d2c25d14e214a44678b5d0b260cec038952906ce069459f82750d9a1cc436e85f70df61bb438888b11166231445a87f9109620645d083c308121cac1d38b97067a1b1c29c8c0e852f543c45b41a594e20f3412e85290b260ceca3486e10daa18ec6c588b711461f840d281f9052e0d920d2ca71119e01c429485932a520cec37682c128d2024403087350e661ca437086d50e5606949e995030236075c16c8bfd06ca0e84a6c932d05f238bc6f98e49047a4fe25fec529079a29c412e85930676362c45b88a30fc20a5e13d829697431cac5fe94f91741164ea3480910e6a1b8436a873103de510ca1f859306bd362e3769478919f14a453880911b1607bc9e99443005e233a6c5c25d1a1229c4a348dab0a5202441e6806100e21cd437086d50e620ceca948ded0df603d40ee8d8d06ca09eca8a82f529de362c01c810f0e22050445b87a9114622f43f08781052e196c03c4d8d8e6a1cc40fc94d906220c2c177452984ba29c40388d8d0a5254a41b394f303f253641858e12a9e751a437086d506ca384c04887350e661ca43958309063e035407d81a527934f4c08d81d68a5329c4a34825d1b1a024439486e10daa1cac0f781a5044a088c9e483650a52384a9e4d4311c2536365388b3f04de2d76a3486e10daa00bc123941d06c92cfe04887350e661ca4395801b00ae014c0d381a903de075a2c9c3652a2a0bcc08283d7152514a6184831e84bb164c37683cd052a29c4038872b28f222cc45a88190a520974a948367172e2e84401c3a7078514a61e682950b261bb4a3c88b3116a206412d8a7128d2024410281ef0a524f4ca21802f119e53d44018261078e2e84a7983d71c91200e538809104b607bca2193d3005e233c39594690a522d545ae880306ce2d8a2c9c3cd04b629c4a3480910e560cec10281ef27a6) (q (ReplayFast.packedGroup 6 0x361aa99c79d115a1eb41508dd307e60764030945f1cf61d4c73a81ff0ff236c2a45c061291553c627a94f0a81b03a406d80610e523b749ca84b91d960fa41fb940ca9e31ca4a7884fb09f207d4a335531a72a3b72a01c1d928061ca474e93951d3615140a3550187e6303c72682a1289603a406d80610e5200ec11b801505560fa433a95008ef31de476884f11dc154be75181ff1b6952ae3cc80cea8ef1f5474e43f381d2039c35483f2a8cb39e430c8e66a8071ca427984f71d3a1f769ca8e9a87e70fcc0fe87dd27e74fcc18183051c6d4fce72383011d511f76a0183f303e207f4a9882a103b2039c06d80610e561f747238de91c1a3aa477e93f30112033c3ce88ad0fb2519472e82bf04660924715828f04fd51961508de90112076403093f3019e1e6c45f87e50f6e03a406a80db0e520dc411e82a90582368c0c781930006157477084b50976525c6b7cd810faa3bba3eed40307e607f4a9882a10e521f747228ea31bce35bc72c837128ca13d427c9467a8ce3b72a32cd6f1cb208f41508de70112076407480db00c21ca4067879b0f3a22fc45687e510560abc33a8edd272a12e476583e907ee182ca06d5471d6935be1508de70112076407480e701c2036c03087290e560afc0198233049212e47138edd051e00ec27a8d07019e180430587991d9622f4a3247dda8061f746b794771c5e039ca55940d051e384aa55c0e7046a384aa06c4fb03b20184044940ca8ef0a846e94d6f8fba0a846b78dd28fbb13eca0182a103b203a406d80610e521f740d28dcf28ee512c6e894e9019e19d49ca84b90f3a52ac6ee83e907ee22b46ec882b2a8d51de15081d901d2039c07080db00c21cac15f94f3172e00cc1198d5d1b9a021c01b828f019e341c3cc86010c1622f46ee94658f0251da3eec4fb28060fcc0f881d900c20224067879d115a1f646b794651bde54ec14787dca8cb13eca0181d900c202240678d6f0f3222f43c683f303fa1d4c04480e701b61cac72682bb29e60b04a328d6ca99f1d4c7264d6f89f6500c0ec80610112033c3ce88ad0fb220ac3cd88bf10721e6445e878d07e607c40fe80e901b61ca4a979395096a12e425d83e92a660fdc3ea953d1c7635bc6b981af299d38ee0448e3b1aca00f40d7809e9adf0224030860b28fe110c039845f292e35baa9ec0611bde37fc6fd95358c16551aa99c3f303fa1d4c74f552f811213ec394872b0ea6343474e855d0e9b19d460f84a906e60fc63a683f08f531ca439587a91bed534e33a8c1ea8070fcc0f881fd2a620a8407387290e5603d40788dcb1bee38247068df31abe3814a7987d51be21ea670083710cea157460f43f3aa621ea415081d901ce036c030872b1b4a36b46e280892a5e54cc1f98daf057e00cc1248dab051e535c6e483032806341c07895351b61500e07480e10c02182c22c8dba9a0f500c14043f38f5203a407394d30f5236b417d95311b8a54cc1508da50112341c0ec80e700c21ca4395953d1b7a157433a8c1f0e9a1d4c1b98db5295e369c07a80cf0f3622fc41c84a907e30fc41f9933eaa7b54bc1508da50112076407480db00c21ca49ca84b91b760fa41fb860b1b7200f422f8443105220ac45f88ad0ed21e7400a80cf022203d46c18da702c636caa98c6e10daa08040ff8364aa5f039c06d872b046608f415f8daea9e31ca427a84f92a791ea63d494f0aa2719d472647a981ce04fc3d494af01aa039c6fa94ff1be552de0fa82011bed51de229845b00f522ae46288ab0d913abe1d083649c7f0b041544e118b8a349e23885268f53384469394f10f5208047228e3f296e51dc1508dcf01ea076407480e700c21fe4a9087af035e22646b2879f29e6033c71682ff2aa13846a788d270f5238ba6b5c3f508551ea615087a91ba637541e58eae8f53076407a80610112044c3fc95210f521ebc0d581af117a226475787810f3e1f6ca818e11079635aaa81c061051e00ec03b4d6b9ad6528470b54f1827e53f2a6bc0e901ce1aa2a5fc11301124f6c0c75417827e0a8410187291d3e166c2da8ea0a7b71ca43db88bf0f9a383ea8982109a4f0f0407a82a103b2035407380611a4e3abc6e780890ff21ea43d788bd11321e343cf9417019e52fc707803b1c5e38d418f950305824f6c6b254bf8542373c04483c101ea03540738e2f29420c7c6b282c128cb00dc9ed5417a97e38ba757c2a101aa039c75783271ba53abe0ec8eaf01ea018404487f90f521ebc45e88990f021e7c3ed833b1ad2384401b828f00ed4f6e0d7809ca6a739745cb8e2a9d5f03d40ec80d501ce018475780890ff21ea43d788bd11321e043cf87db26a60a3c1938e1183b203a40738e13047a0bec067828728de18046c3c6ad1cf5349e1e0820505421cd439981d31b0e3abc04487350e66081415081d300c2076475787f90f5222f43c087af11321f6c9a9828f0f5a22b43dc81130356039c6938191031e15747088e131cea0a741008d8c9c23039ca7993ed1c4e3844100952f1c314d4e07a81d901d2039c030878900ee0bec18180050076384c14194f30c021ab472e4eaf81ea0a840ec80e71d5e1e2417d8dd329e63742757c2a101ce0a3c9a94d27835603d415081d900c21ca469388990f5e1f443fc81450422377c2d393950b3637742a28de69a4f081407a87871d5e349a9a9d4d71ba5) (ReplayFast.packedGroup 6 0x303ca2583cd031a500c0ec80610f5e36cc10193f1279e0bfc067879d115a20ac3cd88bf0fca1ca42ae9501272a38046de81ad035e366c6ba94a127ea0b046ec55018aba03a46ff8ebd28d706bca5a53f187e60a841018347031a03a407395551d0936ce1f9818d2806303c3d782a128960764030872903fa203c1b882fd019e4fc43cd88bf0f6e1f94a6b818f001e0abc6d98ecb1dfa4e54aa94db3831a36caa01c0e901ce1ca4354953f1d96555ca9853f183560fcc607818d0f5e07f440782fd06e20a84a2581d900c21ca4067879b117e1f94a6b93f11d963bf46cece09272a06b40d78edd1b3a35f433a93f505820ab29f8c80f1b6715743a98da58e524fc2407c7291d363a8c9ca855d1d391ebea68855d1cb1063615083f3181e512c0ec806129ae550c0c68de91ba2369417f80ce831b203ca6b83f3181e1ca43959403031a1ebc60f8db304023934754955d1b7319d474e4db38e52500c0c6872b0f5e307ca3594d70542080c34693ce8f5f500c0c6946b101e07646d987af040252dca5f8db48f5f500ca35954329ae0a841f98c0f289607640308203279e36e406782ff0f5e044c6d74db3a80651acaa194d7030e540410087af1b65500ea35880f29ae0fcc6078729040a07cca9e8e4d1d5255746da85451d3a19d42ae8cd2831b500ca35880f2a86535c15083f3181e512c0ec8061031a54bc06795630e52080caa493ceaa5f51ac40782a107e6303ca2581d90f3622fc3db8191022654ec6da418da80651ac407954329ae0a841f98c0f28960764030818d2a5e033c3d795638402558672682ff1d511ebe1f98c0f0542076407480db00c21ca410193cf05fe36bc72c85450aba552c72987af097222641f483f7105a110422f8e4eaa5f203c0ec87290f3222f43e58db91c1e52da6dcc79d115a1eb40ec80610ff251acaa183f301d2039c07080db0e5237142ae8dbd09723ad41fb8db8a8d7203caa194d705420fcc607944b03b2018409f81fd2a5e393475482ff019e1e6c45f88392aba51ac74e555d85420fcc607944b2a860764030880f29ae3aa472682ff019e03a407380e101b61ca425c8eb507ee3a62a01c80f29ae0a841f98c0f28961ca40c481852aba08140f881f32a7a36d47268ea90a8a0bfc669867528055576a80820129ae54049e781fd07e6303c3948db32a930bfc6d78e590a8a1a7c6694db3aa0207f41f983472a860a84607944b03b20184067879d115a1eb46d9954b0a8a3a42a80c1ab101e550ca6b83cd05420fcc607944b03b201847268ea91bee0bfc0d681af019e364c6b6879b29424fd445f8e1905821da43f295009bb30a841f98c0f28960aa415682371c56389c33a9548901f0fcca6b82a1181e512caa181d900c25034067880f1b4b550ca6b83f3054203a407380e101b61ca4aad84b91d6a0fdc6ec480f9b4a0fcc6078e55101e0a841f98c0f2896550c0ec806129ae5034067879b117e1f943db83cd01aa039c1b8818f001e0aa41608322901f203c15083f3181e512caa181d900c2535ca0680cf0f3622fc3f287b72ac20dc40ca800f05520b04aae55619b4a0fccaa0cc0f1ca9203e1f98c0f0542512ca6b940d2a86076403080cf03120f343cf8899101e55026d5cdaf1ab636ac9fa8e3f846e38faaa5c061028555061f98c0f281a076406a80e72a81369615083f3181e512caa181d900c2535ca0680cf0f3a22b43d68da52a9639726d2d4d71b4a556c1b882a107e6303ca25954303b20184a0680cf0f3e226440783cd01aa039c607940d2a8355041d7555f81aa039c191555d85420fcc607944b2a86076403094d7281a033c3cf8899101e0f3406a80e7063e0f041d7553980c2033c3cf8899101e1e74456882b0f3622fc3f2845f07d6110c300828d04660aa4a9c83aeaab70fcc60782a12ab30694aa8d4e91bd1553633a84a8aa8f0a841f98c0f1ba207640309546aa970fcc60782a11ba2076403087531cb2551e0ff95458ff236baa06c2fd2a953696aa194d705420fcc607944b03b203a407380e101b601843948497096a12e426287d50976369472e8e4f060a3ad40674da58066550ca6b82a107e6303ca2581d901ce038403082fd019e369475a87531d753ad63ce88ad10560fa4019806108be55142214da585420fcc607944b2a86076403082fd019e1e74456882b01ce03846d281f52a8a50326d2c2a107e6303ca25954303b2018417e80cf0f3222f43c08da52a8e37ea6d2c2fd2a860a841f98c0f289601846d281ff1bce3ad4aa88d7c9b4b0bf4aa182a107e6303ca2580612a9a36e46ad8da52aa300f4a4b554d85420fcc607944b2a86076403082fd019e1e7445687ad0f3222f43c087f91bb2551e01e845f00f1550ea6b843507e6303c15081d909f213dc3bc8de91cba4f3c77e8eef0faa3aa40fa81ff1b020dc47068dc9035e52faa9ed4b71d4607cc704553b868e36ca1e6c3f3079a361ea1c8e60879b03a40738d8728de0f32a99c1af14e9361e1f98c0f1c920bf41508dd306e2342ca2581d901d2039c03087290e56033c3cd88bf0fca361c73393951cd2555473d8675183e0abc3a7855f2a570914121933e89430bf41b880110026065425082ae9b0f0a841f98c0f2896392417e81d900c2033c3ce88ad105603a406d87292a6639e42308d8708860fa41f7952a9b0f03a407386010c06)))) (q (q (ReplayFast.packedGroup 6 0x39c07486a9079a3bbc608858f1dee171460c47a987e60f340f983711d420f340f980e9031a0fcc1b88e9f0f523a6a1f9c0e701d20fcc35483cd03ea07cc6adcc0f1c1d233e02380f101d20634a5a88cf1db206341e680e9008e03c4a5a88cf1dae1ea475e48cf831a0f340fa855d1d963bcc0fa8ee901d21ea606a8e108eeb1714293418d879a07d40f981f1008e03c41f98c0f0e521caca6b818d1c1e1e141b88c1f18221ea433a877509311ea677e85451b911e163948ea31b6a3aa474f8d6d0a8a1f546dc8cd2831b535c1e681f503e6011c078849f0eea12642ae818d1ce91dd66b78753094f35f43ea8ee88933360c770418d87e6303c02380f1079a07d422881f3093e0dc40f884990226535c06082a12896039c1f7855d1dfa35f433a818d1c4e528410d93ec893f3a8c74f8d6d0aba51da24cc7851ab61f546e044519cb2359c72a855d0faa394a1f8c54518210f3602380f507e60f341a38df4879b011c07a80f11abe38143ea8e0107e6303c6f894d71c1a19d4394872b1bee0f341b883ed183e37ec24d84d918150f3602380f501e2357c70287d51c020fcc6078df129ae383433a8df301820a84a258df70f520dc470481ff1b4e044c0c68ded048e0b84a24418d80c200ec11b8775055d011e1f982a101d2039c394818d008e37749ca95552ab5011e0c682a107e6303ca2581d901d2039c0308047079a07c40f981f5119e500c067879b117e1edc3f28839093255543948499272a383c2288d99022606541b883731a1a3a8c74e83f12a9911466e484511d5112666dd8e511d361146089837103290f36023818d05420fcc607944b03b203a407380610e521cac228820103fe233ca6b83cd09324e5424f84a70f6e22fc3cd80cf1b3653dc1b88c1f297e1a7470644a78322064c08983711b69127e07380e907e6063410088cf0542303ca2581d900c2367424f80ce879b535c22881ff0402011c0c682a107e6303ca2581d901d2018439484a7079a364c9ca8d9b29ee044c1b8943b0329364e6ff946b0ef10f3625394d701ce03a41f9818d08a2080446781ff008e0f341508c0f2896076406a80610e52033c3cd88bf0f6e1f9441c8da31b264e546cc8113032a0dc4a0b4d999b6a36f4250954c9b273a6c1b88d98894f535c07380e907e606342288201119e07fc6078d9d1b6511461f98c0f08a2535c07380e9031a233c9e782ff1c391146a6b83f3079a0634a0180470542303ca2581d900c2033c2538347279e3b3c6c98729272a0a841f98c0f2896076403080cf0f3622fc41c8799117a1e0402384512a9a3a1a228c0e901c201841f4800708a2116c03c4ecf831a3a126c9c3f3181e392a253c79b117e20e43f287b72896076439484a7032606440088e0f06e23a6c75493952a9a3a72253c1d901aa036c39481ab1c1e368c7678e9b1bee4e540d681af1d3a364c6b6867500a2129c25d80b49d9f1ca439583711b32307c9ca8e3f8ea6554a6d1ce0d1d52368c1b882c1032a003c1544e0f9c9a39646ecc7531cb91e8e3d180ce808f063415083f3181e512c0ec80e901ce0184394804703e607d440788cf0f5e500c067879b117e1f94a6b80cd272a080c6888d838ea63b72688c3710cea15742af82af1a221d3ca9547859b8a15746de42039dfa15746d240cd9da21d4c7654047831a0fcc0ec80e901ce1ca4101820103fe011c46787851b0612649ca955529ee0dc46cd94bf0199366e6e484f51b7912660ff8201031a0a841f98c0f289607646ff93db0931360e6078e512aaa3672467c8cf05fa0bfc74d95551d51233e6078e4d1ca25554a064785808e080c0ff8201031a0a841f98c0f2896076407480e700c21ca4067879b117e1edc3f28499272a555424f8785031e003c08982af289a37223c2c203008e127c3cc88bd0f9608040ec872906e2383c6fb449f8f3a22b43d69546893336ec7288e9b0226233a023cd8329ae011c066d4f11c19011e1f98c0f031a36740668187031206ac1e682a1289603a406a80e100c206b40d7804709ea52d46cd8d751d7a52849fa8e23058200ec11b82a90fce22b43b68785002a01e41f4845b08a1011e0d780cd030e06243958da51b46360424f849905820b847778c0b055a38ac02387e7115a1db26ced4d109ea39726c1c20303fe08041f98c0f1b3a360c6d5d40d2ac1360e101820103fe36740c481ab031a0f3415083f3181e512c0ec80d501b6018439480cf0f361e7445f88ad0f6e1f9441c87ad1b6636649ca8d831c1a52dc70084a10cea129415684bb01360b0405c8d5e9b0706240d581ff079a0a841f98c0f2896076403081ad035e1fe46c18d5b294236aa6ccc1ab1bfe06b40d78d991ae652849fa8e3f1c4136ce15083f3181e512c0ec8061019e1e7445687ad2a8936760d5818d079a0a841f98c0f2896076407480e70d5a55546ff8dbb1ca23a6c0d782fd1ae65284767941b1c41080e0c682a107e6303ca2581d900c21ebca018db304064fc49e782ff019e1e7445687ad1b3a1fe46e24d9d9b3a0fcc607818d0f5e0a846d9820327e24f3c17f940328960764394855d1bb24e54700941f1b7937660c682a107e6303ca2581d91bfe507c6dd4d9d85420fcc607944b031a500c0ec80610f5e36cc10193f1279e0bfc067879b117e1f9439481ab031237646ce8eca9bb306240d582a107e6) (q (ReplayFast.packedGroup 6 0x2240f28061019e1e6c45f87b70fca20e46f6800f08a2140476b424381b203ac191400f86e20bf40f280890e56157c2508675094a0abc4cc82ad0976003c11b824504860b043a7818f0356026c99f8d051a12014c05d4e99862e1aa271dc50f292935ce280850f1ddd061e2288d73030d388624b94d109f239743d4830d1c9135ce39480472869061e22880471b0638ec22881871ac3303c74c449b808e51ea0c3cded060a07942288e99030e011c39485a50a0239b20c3c093011201840678451008e1cac1838b97119e0aec15f82c10466061ca4c8ebd0f3622fc3b48799117a1e3404480611c4235cc01d849a830f022403080cf0f3622fc3b48799117a1e346b0803b1c4639046b283ef030d388e030860b051e341a6b0c79b117e1da43cc88bd0f1a02240308e231ac20fbc01b8187830e027274cc0470e523954727c5010b4937b62288d831bd938eea4c87789bdb011c3948ef71dde376628085b50b4136ce3ce88ad0fb2397404995151c8e0e849f9806126a60a3c11a827e980f13c46034d9d860238ba6c1c729008e127a603ce5305423b5a24fc50f0b4911466c18451093e367425387af1d45129e253808903ca301a253c0f1094d301e73a8729272a3bf476584f905fe0184067879d115a1f646d980470612301a6d9cefd05fe3b2c03094cd1c893676228849f1cb239d40238307180f1dbc774449f9b06114477e80891dba127c07a80f11c1239d46be94311d46233c72c867506e2301c184935f1d21301e73a80f11afa233c72c8ee901823bf4722823d055e1f9c45687d91b361a4406080610dba1b54395947f185e01d43188473180d366e7228efd0dba1b543958ecb1b0f18e4688c60b185d233e18394f2893f114476e849f1d4611443d7ce75008e1cac1858d9b077d127e6c184511dfa13d4044806103ca0c14067879b117e1f9424f8c0f1a22396224fcd8308a23bf427a808903ca018418280cf0f3622fc3f28e45093e396433a8371047a0aba24fc4511b063bf427a808903ca018418280cf1cea024c3cd88bf0ed21e6445e878d08a20224030872b060e53cc15d82bf1afa0b041198037093738ac04e849b030f061c00a44519b0637b4228849f1b0e360c6f68451093e011c184876f1d3e0d1c746449f8f5e0c2472744519bda360c22888cf1b3a03c424f830b1d9d36766c18ded08a2233c71380950e5203ac25c83f707d20be49ca953f03ce022403080cf0f3a22b44158d9d0616399c6d9860b1c5d36766c18e2700c2203c71b95351d31233e04a872901d612e41fb83e905f24e54a9f81e70112018446780cf01e21d4c6b748cf8ea61e74456882b2a7e01847688ebb08be164422044519bda011c467845101ea03c424f8ecf182f1dbca188e0488a311446c188cf1c4e0bfc3948ded272a0254a9f81e70112011c03080cf0f321e7445e88ad0f1a1f646ec8e67182e1f549a784fd096a12e425d802707d203b46ce81070c1638ec6f74dd99b0654fc04481e708a2233c71382ff00c2033c3ce88ad0fb21ca46f69395008e1dbc60b8ec28edf0254394876e982f0bfc03094cd1c85233e6c18ded0f5f1d4c73d8729012a011c777876f89fa042446784b888a337b46c1953f03ce0224023872b1bb2389c3b78c0f0f5e393418a83bf287211441ab83c1286236bc6f881130a8a54840a381890d3e305a3b7cdd90ede3ad418883071cc13ad63b78d831bb2389c6f680470e56114475a93f306060efc71783cb1c693ad639480950e560afc01984b7097612e427e82bb05821b549ca86dd0c7254fc0f3808900c2033c3cc88bd0f1a38ac6bc80b11d531a34348949103122b12713d3cf1d511dbe6ec87291bda4e546c1953f03ce02240308e5d1c5a39341818eb508a21dbc7134eb59bb239341858e489c4f1eb4a318daf0692392a6ecce271bb20c1c75a4ecf9b461f547364eb59b06393e3a98e7a9bb3360c6ec4e279bda02546c1953f03ce0224030872908a2389c0368c0f0f5e50340679541269e13f47278eb50971114604a80470e5603bc0788451057e009407684fd1cda53cc6bc4e279b060e849f98ded2a7e079c0448061019e1e6445e878d0ea6389a715c0370141389e04a80890e521cac72e82bb057e0b040198249096e38ac25d9437007602846c04ded8aba37b47138e9d061639a2713cd830aba37ea70ed451019d364e07a8d931c0137b66c1855d008e1cac6fd8dec9c1f03641934dfb8ea63b826f6ce9d077e3a1c1e58e689b7353143f34d839b0636e41868e749b7353ac6c18ee89b370f2c7484d998c021a926c1cd991b060c3417c80eb01ba15740f380890e52366c9ca84b50faa131425c83e91b461a8c3008e671b67018427b876f1b39368e0788d689b3b0184415844308be39926cdc30d1cd136666c1830d1cd9364ea188e6887e71cac04982bf004a0fca6c1d4eb1b050fce39a87310e56024c15d82bf01da09241f94d838f52157476b48cf804e03b23d4c5090d510fce07e82f6879b1cac0498313057e00cc394850909710a86281818d86261aa2023c0e701d20a8402380f1031a35746f187d50d52556a0c6c04701e203a407387290e560f340f981f5031a52d446786a907e61ea47518edd1dfa0dc4a6947a987e6233c02380f101d20634a5a83cd03e61ca439587a9183e360c3a98db89b07233c39587290f52) (ReplayFast.packedGroup 6 0x1d42509c1170326011c1848357181e061c04480611b8236bc3b782ff1b7a1d460678e41283e1e6a34fc0890e52044c2a28cd30d3e051a08cc0890e661ca4397850f0a0619dc2e68e551b823584089854519a60a940a3411783260c2460781870112011c03081170d5236ac067879b117e20e408c8e85011201840c98c0f0612045c3548dab019e01b40c380470e521cac68784a786e226243a993eb01d9045e0c98c0f0112018408b86771b56033c2538e9f0a023a8a253c79b117e20e433b8193181e061c0448d0d094e14042838d731c823b5a33bc50f0a063ba208bc1930612303c0c38089008e01845098dab019e1e6c45f8839022e04667268e9f1c4e1dbc7208e9c822f022403080cf0f3622fc3db80d903260c2403681870e521cac6878371183e54e40ca87530ea23aec08c81171a263bbc9a78dfb0cee4cfa687c7531b65284e04487290e5614242818ed71d3e343c5098e549b4b369474e4ecb981e061c02387290b4a3b1e394872b1d96396477e939506e2534c76e4e858f3622fc41c8193181e011c39485a5094f061c0448efd1cb2129c7208edc9c871fe46dd4e4187de553270ecceb1beb163c6694d618e521cac60c858f182134366078d611cb1284e1b882fd183e033c33b87510f3622fc3db943b03291f760f281e71d45064e02381930fba13bca4a830b279e54fc27c84f529461dbc3bc94991db91f760c9872b0616011c1df83cb284a061c39487dd1426390c084876f292a03b472093cf0126286433a8e2c9427064c0c387dd292a4f3c395830b008e0efc1e594250e52284c7428e8d272a042474380ed0126286433a8e4a94271f740c9872b0616011c1df83cb284a061c39486dd0daa10d4a4a93cf0c72182c7468a13021203b23eec19328621f740ed874d0a0238123eec1930e560c2c02383bf07961f7474284ff1d192e86023830b0e560efc1e594311be91f763ee8193279e1cac1858047077e0f2c71a804703260c2c39583bf07960f04a18808900c20c0c30580cf1c3a1e6414788bd1bea385c3e58ba1041d1f76023819306161cac1df83cb0a063a323a6c1e703b63822250c2fb27f9064e0c3872903261284277949529ee1f943ee44a183263a7c02387290942393c75144a183263a7c0848d0d030e022402380610e521cac0f384a1292a4fcc71380cf0f3622fc41c87e51d3601bc9ca8e9d1b4a03b4183874d1c99369639480932a2628623f2ce271c6e1ca436e86d5086a4fd2250c1931d3e38dc0c387290dba1b5427f850328063a6a0c9c0470e52064c27785a509411f6639484ef008e168476185b51d8d128639484a12a7e3bf427c84f52a620332250c4ef2929064e0c9849b030e1ca436e86d50a02142c2878d731a0a4fd472141938fb25254a2481e5011201843ec949527e6033c0c387290e564d4c21a9395032612841b88e3f183d1286037804705531d4c7748e590212506a0c9c1e501120184067879b117e20e43f287b7030e1ca43958eef1b6636940848371047a1284251898903260aa425d809b03560b0405c8d80a6a7061c39486dd0daa18e406693f10f3622fc3db81e5030e0224394872b1dfa344c6d98371032a30743a88119022e182499f47d9a6a64fcc3ec80cd09fe5146774944d8ea63bba3ecc6dd0daa10d431c87d9289339143a98e468fb307940448061019e1e7445687d901d6037c0c387290e5651243058c1d06e21d4c72c9481050d51260f2808900c2033c3cd88bf0f6e061c394872b1dfa344c7778db309fa37ec1b88c1f032a19dc3a8943b8232045c99f535381d6079404480610a12140c2868ed71dd2390c7618301019e1e74456882b1b3251f46e093531dc550de414941f917e20e2a0dc093060e03b225ac0950969505e07d80ec9acb38b44678d64a807389c9fac63927e3182c9f6c68d19e54f6e6b688cf1c994d4e37086d502be0d72228d4e11c4d061e2288729008e061c2d24ef78e523a7c9a88df69de706040ed94b106ae37da76cc0fb1d69305e1858c169d9f1ca49a894311d3d37fe3948def812a12e26b7d42501d9061e22885011cda011c075872b030e11442808e9f077e0f2c7464d698d2252426afce012a4236f2602c3031c5d061e22880470e52061c07a8c051abe4d44a4c8dfe9abf1624a514d058a02142c7614c0588a2061c07a80f11abe023c7598e6506e203bc02380710e521b7436a872b086a35a42d08eb5292a37bc6b786390faa12d47028e4309a216e43058d05091e301275ac06d061203b26b4c4510a0e35a26afc7291af24d446af4def886a1ca436e86d50e56525431c8d0926a238047068def0cea3442684ced71dde19d46844eb38e5237cc9a88e6c9ccb1ca46f693511be2233c6af4ded9af2233c72a4d879cba233c6c04d69830e03c4061845100c214046b98ed71cda35e41f788cf1caa0dc433a800f117e20a46b48691088535a6395807515dd003e3db87e51072003a684c4350dba1b543958d871c85266604a87290a0e12e41fb80470b4212d41b894951cda1f549a885191331341622f8eb293331cd4399818103a61cac7328d691be6117ca9941878e5211440239435030d1d3e04a872909720fdc01384b50e620c243b780ed01f64dc20c3c451008e1ca40c384ef0b490ab618b9554848b01843008d07052651920c3c451008e1ca42d2818705fa))) (q (ReplayFast.packedGroup 6 0x19d401782bf1ca920ae15080eb008e20ac3b794509057033408b82a127e61b8436a882b130b51a41b2482b89de03ac06f80cd034a1cac6f48dcf1bbe53a40468b97119e0afc6e68d5d046603c4711419389de03340d280610326022c067879d115a1eb44158675028236f2415c061028237220c9c4ef01d6037c0308193011a033ca2994c88fb351a4a7e47b7860238b2150c3f305423a7a28bc091285206a4011811b0a2e03b2150c30d07e61de415086a88ef3033402380f501e238146bc94431bc50a86066850f022e143427780df05420bf404583f3008e0184394872b019e1e7445687ad0f6e378c33b946903521de46e047b7819a011c03087290e563774a3481a91b7604340a04779821a4fea150c3f32a820a8228bc0fb020a075a24dc8270f010fce28194948553033402387290e56375c72681878122061a150d49509360c3406680df0a12143c28682a10552064c08b830107e5126e0788dec87e70234277830d019a0184067879d115a20ac6f186771b3251a4a3e8dc08553033402387290e5637740c38e508543033402387290e56373c0c38e2c8327033402387290e56377c7298187a8ea06a208bc1e903da3714a348de6819b011c3948187022e03bc07a80cd0326368c6f98e6d011e1f546c982a1279e50e424d8e2f1cce13fc3db8e490cea2cdc03a82930ef231da150c3190a0650846b74193819a045c07a8ba0819b045c07a81930552061c08b80cd03260a8402383f3061201b468287af01e203d477b87851bee056475042a1808e061c08b80f103260a841f983090ede033407787290e560dc460f89891d6a140471f8047030e045c0788193054203bc1f9872b0e52262475a85011dfa2ba408b81870e521cac03a8c010a2e35821f9c0cd008e061c08b80f103260a8439483f31ada389c71b87d51d3a19d42538b37019a064c7138047030e045c07882a11ada1f5474e86750e5201d41498c7708e63a92253ce371c4e1ca436e86d50c723a6c3058cf287e7033414e8047030e045c0788193054203d4394872b06e2307c1f98435272a129c3a986751d8e4d4470044a78e520fcc3958187019a0dc40c98e4715d2011c0c3811701e2064c15087290e5601d41498c0108e63c021f9c72b0e52061c066837103261b7436a8639183a064c39481870e56307c34c811701ea383437086d51d2e055c1b240cd822e064c07a80cd05533acc3ec40cd822e03c40c980f51cca4f6c6ad811701e2359407a8e650326361c023818707e6129c066806f0551129e39486dd0daa10d4305863914220aa21f9c047030e045c078819305421b7436a84ff0c720334305872927d90a8639486dd0daa1cac7368e9f1dde37b41b88753183e3ba433a86991dae30749ca8507094e18e20c9c11701de061c02387290e56064c281949507e6368c730808f06e2261407683171c5e0a847338ae9022e061c394872b00ea0a4c600877988e639e2150c1930a06525402383f31cc20dc41504451a88220a2150c11701ea37cc75981870e521cac72f81570ef230420c9c11701e203bc0c380470e521cac7368e9f1af237b41868371011e2614076850f0cee2ba408b81870e661ca4397872b00ea30046b085510b91045e08b8193166a0a8422849999cd213cc73a44518326045c59a81171cc211440c980471332399c60284f3142526660c9811709e213dc73489991ce911460c9811708a22cd2603c72928cd2cd6a378e7a88a3064c2288b3529a213cc6c18e58966b3884603445189de06321f9ce6d1c920c4c1f943738976148a0c9c117030e011c394872b1cda342c0c984511cf650e4717849b1cce301427f87b71c9219d460f8b3706e60a4c1478e5f06d62f8467a833d0df64f1a3dbc31107e5126ea1c8e2f1cf61cd439486dd0daa1cc439584350c1618e46798c1d166a0a3c24d829d0cea0a8c7348b7d0faa0bca24dce490622384a228c19305430e8408b8e6d0d12140c2284193822e064c73687d90a02126a0c9c1171cda140c74c81171cc2079404480611b3a033c3cd88bf0f6e045c73081e51cda061c04482a11b1a0654088811303253016394946c9427526473a47d99cc239ec3a98e748ef339d42a28db08e9f4fcc602876a8d3b0bec71741939b6239c40a98d8e822f061c0238729032601b46078309022e13bc3a786a92a7e1de471384f5094e0424076869d14311de6a9f8187008e3b1ca4c87d88e9f13bc184843509e213dc253876f292a1de2253c7291dd23b5c3a785a0822f064c08b81e51de650c476787dc822f064c1848c0f00da061c0448181008e018439a87330e521cac08b84a728620efc1e083571a1a1aa49e78d0f05fe033c3ce88ad0f5a284c084876f01da023c50c81d30cea23fc70081af1ae9343e0238e551be236bc084811301da548404781af1acd343604480610d3e1d4417f80cf0f3a22b43d68a1309fe390a509c0610ff23702253c11703260c24607806d030e011c08c86a91a0a3b2c2538a129a0b3a7c71381090ede369407644a78e521cac2534a13a99e397208ccd0502321d443d787531d8d1ebe74f84ff1d351d4608c8eef09fe3b4234fce5509fe394208cc5030a1a3b0a08bc187008e1ca408b8119292a4f3c509869f0b4a1eba08cc11703260d5ca188c0f030e02240308119279e284c34f87af0a02141c72a8ed705fe) (q (ReplayFast.packedGroup 6 0x45c24c81e50fba3a7471b8e4d1c4e526433a86391d36129c305818b185d045e0d48dd71c76045a0d4ce3b0fb906960238d37086a01bc394880f1d3e11d4041804b0092503ca6d8aba82331b8436a8365035212e424c851702aa06a425c849902321444a4c84350a2e069439482031d3a37dc4078e270cea3a7c23a948f05522aec0d78d6c8407526421a84992896080c33b8753180d19de1b89499086a1ca439584f50cea265460f855d001e382445f879b019e03cc6be94a308ea0aa2101c371293210d4394872b1c1a080c7778475291e0aa453c81af1b01144628b81550daa1b7431c85170e6a1ccc39585111d3a38dc74d8e270fca182c33a8c2f0312513c56245118e52144477087530ef1144603587290b4a0dc428886750ea6366a288c6d50dba18e40808ed11dfa157434786771ddd1266aa88a70823306a425c85170232056c74341198daa12e436e806b0352145c08c94990c7214042c4872b093238dc74d8e270c1619d42538c2f0312523c562449986e23424a514119893210d427f8ed71dd2157408c449981b21b7436a86390a2219dc34e84991d391a7634e8ea31dfa0dc433a8d9a8d3b1b5436e86390aba046434784a70cea389a347c7290e560dc43a98c1d1c8e181c7804677891619ac9f280828a2f011c39486dd0daa1cac6958d371a86354c1b88675183e4d54a4c86391a2234fa25cc4b9020a0c3437086d526ba0d7225cc3f31bc652541f981a90a1e3a7c76b867706e21cbc39985cd0aba358224fc0471a8d0aa6024810100d6020a0d4c0471a5a057472b41a5834a0bf417d8e36834b1edc72641938aba3a42066c30d064d011e395804703261a3c0668315077e0f041ab81a5035250c4a58869d0a0e145a0d4c0cd2872064a0d2c0cd0d3e064a066c193008e1ca439580cd012a1d44a3481a9006212e40758507077e52bc1e0869c819b064c02387290e561d4404881a9005e51cc3a882a9019a06943b78193008e51a4394872b06320efca5783c1093e1a76394872b0122011c0d4810d285206aca34868f0d3a54840f58e088d3b369c0f08dc48d1f064c347869d0e9e50e40c9868f0d3a1d3c023872b062a0d5c1df83c1181e025439494310f1e50a40d487730a2e06ac086850914220bfc9e7478f8d1e064c34e87990e9d1a760c9804701ea1a7460b882a8e9f1a3c04a80470e521cac1548751035200c425c80eb09de14243a7878e8d1f064c347869f808e1cac18a8347077e303c39a872f0d3e50a43d68815844a0f9a3d6c69f032601c4a1895288d3f033434f8dd30f3b0fcc6f147738e521cac048804703520434a1481ab03260c541ab83bf0782303c03680612862145c50880d909de022ca1580cf0ee6369a3ccc347019a3752347c1930dc21b54347869d28d220ac388c71107960d8234ec0f503260334a8d8dca8d1f064c02387290dc21b54395868f05f20efc1e08799012251a4a1481a9295e0d840d5802f021a0f2c15f869d14211e663958193008e0be41df80cd102a374a347c799032603340d2879d0d1e4f3a3cec79909de53840c94799819a069415481930ea21e3c18883190edd1e3e394872b0122011c0d4810d005e50a40d59469032601841df94af057e0f04508808b019e1e643ce88bd115a1f2c3d6820f0282369a3a8c7510553064c06680470dc21b54395830b077e0f2ca848360854301843b980ce848b3bdc7514193832639840c980cd008e1ca412282a1181e0aa44c28729272a025406680470e561e3c6ee81a9006212e427e8ec28f1f1ca404a804700c21cac4c48751035220ac018810d097213bc27e850713321e3c067499980c21e7445687ad1b824fec7744989819a51a46e94985a86a045a3bcc5a51db91dce0308772848b09141508c0f032603340d2876f9cd2392433a8e7a8543064c3ec8750848b0a8474c82a1130a0a8402387290b4a064c717819305421dbc3a88091008e20ac394872b0352008c3548313006236740c98e691cce023422c8e49133208f4122476f85423a64150876f130a064c41586a906261de47344985819a011c39485a5022d20ae02380f528e2368a3bcc3ef09e202346ce87290e56024402381a9021a51a403080cf0f361e7445f88ad0ed21eb472487791b5a52f40a147798e521cac04880470352046c0868061047a005401c8d8e8edf064c3a8c0cd1ba50aa6a938e488543064c2818e6c832703340d280470e521cac15081931bae389c04881a900620aa433a8e9d097213f474f42a983260aa41838e4c83270a8402381930ea2303c184851710551d460c980470e52169436a82a10dc226140668de90ea6379a28bc7350e661ca439585168d3f0334aac4193854203340d280470e5203ac4c481170326303ca06876f0ea21a7c33a8a131d7a13fc76b476f81d60a84607882b28d21ca439580df008e06a408694290356262427786e10daa0d7c59a876f0ef23ba46e08e550a8a022c0a34b3581b203ac06681a526be0c9c1e08a11166a19d46af4b359b9254847064a119b5e54846f8482b819a06940238de31bd21dbca744193819a262408b80eb01be0a840d280470e521cac9f9882b0ea22844a3481a9005e043415f869f0cea064c509d3950ede3b0a0c9c1930ef213fc75e4a119bc613fc6ee498981d6037c06681a5008e1ca439585011ae6141c6f18ed70352) (ReplayFast.packedGroup 6 0x12de04a84b6851b01b414642bf81260afa15bc093056d0ae604982b88577024c15d483f81264cea15ec09305790e2e395838a8e431bd439045758e5215d22bbc7290aed15e639485788ae71ca42b9445380de114a05ac08f016902ce04780b28173023c05c45f78dee17da2ffc6f70bfd17ee37b85fa8bfb1bdc2fe408380d2020a391c6f50e451c9e37a87268e4b1bd439243918e560e421c6c72b07190e2639583889073024499241a38122068a0d0c0910341069e04881a68af71ca42bd445580de115222bc06f08ad055624b81549057011ca61481187fa4dfa407c04d26c52016081936c8ffb011c6a947f9808e35323f8c0471a851f960238d3e8fbb011c69d47d9808e34b23dbc0471a551ed60238d228f5b011c68f479d808e346a3c7c0471a2d1e160238d208edf011c69b476b8d021d2a3a7cb5d00ed1c46160826e8d3b136429144b98ffa129e45187f0839f13742e041cd839e1d240e644998d0a0bba22cc1e500ca1fe2225c5f30859106e037845887cb16e41eec1f50b450916434881083530f9439e83dc82ab003c37086d502aa51a438841938b1e2dc20aac00f28620e8439a87330d9a1ca437086d50e5e1a74a12836103fa1d3c08081550126233c0d481d3003a054404194db02ba1c946f2819314e22aec564855d294d064e12281931ba909163948a6d14a62af4379868d0cae4cb20aac74f001e1b54370869d06c207f4a1886dd048a055420d94991c7618e49e78a710e6a1ccc0e9872902a2536c7548aba883750c453887350e66074c394815129b6064c55d42458202003c36a86e106c25094a1887350e66091400781fd0616040404780ed009250c439a87330dc21b7436f82e102a2020c12c81d1029200d405a844b0836101a0aac00f0daa1b8434e836103fa5094a18830b0e6a1ccc39486dd0e62074c0aa94991c7618e49e784990cea38b46f88d671ca206bc3058901157219dc24e84e9153505560aa800f28621d3c18586d50dc21a741b084b90e6a1ccc0e98729094e157447f815129b5129e06f86a9094d12e60079431097237c433a876b07e638123a6c813107d12e600794310e9a1d3c36a86e10d3a0d840fe94250ede003c36a86e10d3a0d840fe830b284a1d3c08080ed0e6a1ccca1881d3011a1ca43958e4b0cea1dac1f9850d0972520c0a894db14f20a94a15476f86160404a18874d011a15747228e591afa019417d81af01e650aa3a7c1a50d3b003c395830b0796547c1df4117917a1ed2007c00f022e1b8436a946906bd045e08b82a902e6045c7384141821e050208bc00f28d21b8436a811706bd1a3e17a83f181f60c9a08bc11706120fc408082ac894f1d3c72c43f1822e0c2424f8109055b0d9c19341a98e5620120d2c0471a69045e3ec800f801e374c0078117181e05563ce8498801f055473e81550f1e003a0aac00f0dc21b540aa81a506e2003c08b8047055a06a469a42ad808e1ca46a9876f094d06a602382ad1a7e0c5c394872b069a539c68f935507e235320d2c00f022e303c3478e4a82ab05540b6835e819f0c24191400f801e39840078e69001e045c03682a90352040c3c28371034a1a7408b800f0552033c0d4878506e206943d647af848e09d23d6c371020601b436e86d50106122c3178d691cf51e7e12382728f0b303c72441a9822e003c1548c0f019e39541b881a50f0a06a4394879b81aa03642d241a98e5e1e1403687330e52020c0d487290aa2166a3c2d44d1ce9033e08b831729d6033a0d2c7330e521cc4395804b0092503c02794db09d629e453f849d14ed033e736800f822e011c00780cf1a6d003e08b8047001e033c6a1400f8f0a069408b8c0f2896003c067c10106121e7a007c1e5181e36ac02387290e56354c6968d2309ea19d41b88c1f132a003c45f879b1052033c077849f01e6345c3d68d3f008e303c69683710cea0c246b486211aa21cac36686dd0e622bbc191865105c217e461547ad89ea0fbc3958995008e1ca4348844308b64d5c2da8d4a8f0b069408b830929cd12e670280f31af1069608b8c0f2896011c39487dd097234dc74e8e4d1bee3a8c08084f30aba1ebc7138dab0cea28540d28e9b1c8220e445f879b019e03cc3d687848f5f0fcc74f47ad82ba3a8225cc11706121ebc3d684b88f5f045c18483f3093e1eb6080879f8f3e0c9a156c50d05591e7e39a872f2a191e66049933c8f1f011c0b68d368ef30c4c356477380d20134041476fa6a2127a2afc55f267d1d462858638894f011c253474f8cea3bf234fc0930e6a1cc4395943d05751a7623a80828d1f011ca5942038f3e033a08bc11704060aa60238d30848b513ca4941178dc21b541b2814b022d06a62e7859a831715442e741178dc21b541b28117008e34840ad8dd4822f1cac08b8093060e0afc0128047031634dc08080ed035210d43d741a9822e0a740c593db172e38640208e3700ca0aa4a7b8e271d3a02249f9872b01260c1c15f82331d360fbc30581a91b6a044c0f180150ed222fc3cd8829019e51f407982448353011c0d48d368a23042427f80ec83171b8436a83650daa1cac08b8093060e0afc01286e10a2219dc0c5849e8cef042428bc50101d9144615481a90973011c6a984a78ea63532154c3f3093e080ea7e81a98dc21b540c5c15b06b90466a3c80a0822f1b7436a872b0232))))) (q (q (q (ReplayFast.packedGroup 6 0x75a76ecedd15c619445f84edd8cae193456e4d4b9a960f9a6fdc3a11bf5352e6a585ce9daf17442f3486b90d621e2761c52d1d853b3e2c78ecba9f616ac763c87311b13b0ea7d853b109a235275ec5530b0a172a75dc75f0e953ace08d81a09d531a343ab4a3b911a19f24f5c08d011628ec33e888d13d63a9637888a89d4703f42924ea187fa114a74fc7c9036d10ce37988a8885310a400f84329d3b22a474dc77d0d693a5e44b87f5058d3a4607e80b69d0f01542688e8587ee10aa73ec851118d39ee2c685aa9cf3541c43d85e50d8614e273ac5910ad139c629695070a7139b61d383769cd3021c04582c89ccf15fc0588e65833a0752728ce510cf9398632b8d8a9cbf22a4446867e9cbb1b8c2fc85f700b60fe42154807900e4eaca82467d8d1a19f272cc22d07c1395e1d0838a9cab16047244e538f8e231a728c88510813936a83858f1c9721bc2d44e49833a15d2723c5db006939162c685649c87213429d4e418df64eca71fc311077d38eea85853b0d7e4eca71bc5db0bb200d2717c2050b5d38b61ca874a9c571bfc9d99517078908ae115821d01d9389e09881b69c4722344544e2187420f121bcc8c1065a52e41bc4e19865a0de2709c08d010e1302706c08d011637ca704d511276538060448087041606d26fbcdf710c137ee10283e09bef542c9d94df38ba619fa6f8c52f0acd37b642287c4905f019441794872816523400582809bcf006c1374de58b0e4e9c1cd80ed011e074a6f1c57f0af1375e1fa846b271d34ee1078d3b0139375602a80b49ba7015c13a4dcd87de11846e5c443093601ea6e4c3052091145e0fa81070a2d37160318545117e4e340a14dc1807e018c0798dbb028236f6a23878c9b7706cc04e4db58dee09d26d9c58503ad36c601e845f0886126c03c4dafa55636b622f92a29b57012405a4da7861a1a9e28186a69b4b07dc09081a09b471a14275456d8ada20e26cec30b0645366e04e8d3b04213666080804f26c1364e0f494c09b1f0684a1381290ae51236026848d0105363619180eb0a45361e3a986b29b0704241914d818ab21672313c5010b45188e31186270dd1100620083ff0dd135f62e2851e9af30c2c1e58d6c9aeb29fc2154d7387b60f543a54d6f8a0212242934c1d85ce3072696c58b0421307e11a8c1f2a050a0e69682829adb04241934d6988da114a6b2c06b03fa03b2600c0571802224a6b0c3d30e95357e425809e9abb511ca164d4d877e0e5c6a64d5b861a0c8a6a9c2ff2919354607585209a9b0cc49c94d4b8616080433b4d35840234d26a3c3eb0881350e02d842a9a7f084404f8d3ba95a1f3269bca7f085d0d661ac83530dd134d618c937a9a63142c22b4d2da90a111a695c7a70f21348ea6382109a4300cc13a4d1f89fe4e3a60bc5f3182d346e0a18d17a7160052689c4ff0a41073e07c81ce9a2321942b04d0fa8aa2662175c2eb05d21d2a686c6010cdd342ea5c88c09a130fd49c74d078a8a050a682c837285930be2da8526985700941374c1f8f02500413f4c1d89ba02da178c50d01d90bb6178874705d9305e1fa846d085d301e2f9842e980b0f04a904c01805e04f25d0c79128aa53025cbc3f5085d2d763f582aa966b1cb440f83c495df160c1184a7f87f60fe43744a7780a60bac27080b694e30b040594a5380ee50544cc4a158efe1d52509c8c710e616a2508c1070a410d8e42388c6839f149c0e7852286b70d6c36d8362850b0a14468d4850885233600f93728233021c08c48cb80ca341a350c3030d41232607994968ecf019c3b348c5811a3902461c067299922fe279947c9167021c45948bd8e564e5a45ac10526c905060ee81408a2301bc28848ad83ba552a451c0871c55226602393549127015c137407b80c201ea03bc06100ed01f6030807c80f3018403c407f80c201fa2f4c6ef0bd1063e044818e84ff019413f40a1810e0282155c08b055506460448190832b02240ca444580ce1112221c06708850276043809c894b0234252444180ce1102224c0670891111e033844685070194141428780ca0a1a140c06505010a1603282848287018c0a1414580c60512251c08d0945027e043809e86831bcc1a0433f8de60cfa1a1c6f3068514fe378853e8a7b1bc429e453b8de214ea19ec6f306790abe04582ae8953023425445398de214e22f5c6ef0bd5179637785e48bcf1bbc2f34887916a221a42cc8b510b121f645a887c911723144614843918a210a3f7c8c50fdd1f0646287c08edb22b43b64875915a222a3d3c8ad0f4d20de45e94aa8ecb22f43b24821917a20da40fc821103d2036410880c9003208440047f590421fd23e4c8210f9121ce43a887290cb21d4432485190ea2142423c875108d1f1e43a87c6911b228c449488991462222422c8a3108920d6451883490ff228c43f46c991a21b22442c8d1111921ae46888849027204c43547d191321f423b4c8bf0ed11f4e45f87d28e5b233439648c791961cb2461c8c30e5922a6464872c8ee3231c39646c991521b2200ac77100291db63b680148ed31da400a47658eca00523a7c0f500c21d3a250c0650941266608980632889265637994f89313024c9d0498581264e8a480c6f526e923fe037934c919f040c9a54869820e4da2258c095096102ee04780ba816f023c05b45f98dee17e2259c0950965) (ReplayFast.packedGroup 6 0x116c2938fc8ab4b175c2fc559f8046005c2c3813cab2f19c433785d70bf9564e07180d30ce21a0c19148c98112232231bc6372b2e05acac95597ab2e18ecacf939d1b15568ea0f87d6ab430c043c4559fab36117cacb863708b6552c07280d300da00942939263260a5674917828f126156762f98dd2ab37116c07280d300de5662acbc6372b26116c07280d300de565c0b595998a4e4c32acbc4610c6e564c22d80e501a605ac48dc527263918de22d80e501a6246c31b84612b2b149c87e463788b60394069806f2b2918ce31b86d70c65246e22d80e501a601bc48d95958a4e43aa48dc45b08be5524871806d216a552c60390a7051e246a6cac027002e1bdc2178d94a5ef4b8423092f6ab27116c07280d32b02149c9765591ab22118c22f92e4ab234b3c23092d8ab1f4b7caacc45f25a5301e0138017180d4a8eaab9558923724c4951891aab1b0724059558b8046005c0e0813caa9b17ccaa65163806e2e8404f4d2b836634aa806d00d22c606c480c500d836606b480655898df61d52ac3c2e5063d5616180932cab071a1405884ecab03116cabfd54b0aad55f61f784a2aaf7038401181a3268a4f42abcc8b12aef4f1419e4f09aaee3c240d88f4eaaef06cc0d68f069b97099c2f54d2b813e34ac09b4005802600146e5555d872e55729dfc52d277d55d601380170be210baa66c70906d25332ab9c6830e9536c61f58db0a47b01bc036923caae301b491f554b86d6552aab7cd6d257555b60348fceaa97552c97a80e501c2168aab4c2872832050aaa5d5690e3e039407085550b46552aab4c36b2ad155ae3548636aad3038c070806d00d60d6c3848361299a0cc41df55678d221d52ab2c3c32ac7207c46d5561802e0094340868504ed3b861ce8ee0aabb16040ce81d0aab7038c0698326a40316043a54f7580da01a4aad955d24020a4c7ba555d80da01a414882951f01556e03680691f9a49941479230aab301b491d5557851e4822aaac06f00da554e2eb8634aaa301bc0348fa7051e4872aa6c017004a09d2a7ed4fd1c95552e977954981ca034c293456b81ca009c263856b096151e63a194788ecf1d9c1405547866255161ca838aaa8716040eb554186060a02a9fc50d08a554f6310942aa68b0e5c9a2553b8aba0652a9cc1e30226050aa9ac4050dd154ce06980d107ee016401a553185f60a1aa97c0f701053ace0e08eb2aa57046c9e8422b8456544aa94c8a9111a19e2a93c88d10c53bbe1c98eeeaa4301ac034822f02ed547e036828d005603b2a8dc8b110f61792a8bc72b07261d2a9c8c761272154562e985e4a9071afc3609482aa2716142e6550983e64dd2a80c58d2a021b0c35f867928121d52a80c58d1dfa53caa7ec64f082639e2a7cc89d0d6953de3a3874503a6074402880b6a993175ca644e858bf217dc02d8e84898722a442284c2a9e716342b0436386c612faa78c39d0d0a02c417954ed883a109401a54e984b625a63798968a9cf3df4924845f2495536e91c924d0cea495aa69c87d113d534651f86491269533e38394cd8ebe1c8aa64c6610bed530e04a80910b0215daa5fd37b0b5552f668b8140a96f08bc0bc54b58a32173aa59d3290ead52c6096853ca95f214429c54ab8b0e13a284dc12d040a05e2848d09b212206bc7f354a3867e200445d93b29c7704b471d5499811e024c17982ed0d0651c2a47c39b011e0244a475497825a075274fce9f0e594126161904892d31fec4ca492792d20984133892692d324441318968a92b174c2f354938cae1c32a47c585045a074a71dc6ed118e1dc44288e3aa90b19442f354838a76520619f88539002214aa3fc651126951f601b80768c23184437454799b6a0bd2a3bc88d101151d645088a8a8e722a443f85e49b9b13c46e65471803200ac13a546f9c4619eaa36c8a928d71df4359546787de4da2a32c80f07cd518e29384e8a8b30cb49c054538b1a158aa28c037289f01e442588a2a89b08941f0544b811e02440a981590399512606e80d10645390e7218770a88b39f429c54438e920f9a387c6ed0e1d50f6187824f051950eeaa79439a82a5302a1ac30928552c465908b1108222c02a18c25504ae1ba2a16c73d0e6e1cbc19b86e904ae4e4aa15c247051950a6748839d016950962d1942181aa1492a06d4370951500e0848524a7fb019411a87649ad30fd46b453fb811a13cc41b5171a2ea12f48b853f5860207b4a4653f383f20e140d053f18e021d5a9f6c10503e603b29f5c50d08ad4f961838322a7b713fc29153c7860e0b3c12482b6a74714bc2b145e98ba617a269bc05b1a6d27769ba80ed01224e4a4e0d3a31382104c4ee53a3882a103c4e653a18efa22da9cbd4ed0ac54e362ae84a2a6ff1eec3c9809e831f078c089818ea6f721cc463537581260c440765373821e044c7ed536d824e4f429b4c7690f0536e66dc825ca6cb016c2f98274a6c7016c01a5361846e0b0c12e53558bba4d4e38586e8a69b17f4340868301754d2e27c860308854cf607580d9051a4cee00e80829d431414750532d83ba4c96a2c8144a54716a443788712a0e542c29f853b08ba1afc38652838cf63c061d0829d07113bf643288d910c6223434686791def1af43aa432981f602da190c32901ae0c8240cd3ab10313bce151868d25053bbe1d88ee986620e22770c5870162)) (q (ReplayFast.packedGroup 6 0xf4c3f1891b08c24af4168891b07a61f8c4498f29219a151422d85890b621c6c6d6491b87a601bc955489387a64a4a3f1c3d322051c6e03490fb20c61c6c154874a8e3718ec38d8a070c831ad42ddd3a11b1516c639e81630b950f4e03483d31e660f4c87c90e708b6038c06985b108be365487295491ada418c9c883228b6301bc87643d385a216c42dd92ed07a6556a2ddc7430e7a1d1c873858908b6039407180d30a4e172c6b98d6c8b6301a42d88fad25da439c22d80e501a601bc29392e125da116c035806908be36bc96a90630b8205f21cfc39f25fd16c616885b107b2556a2d8c58902c6172caad845b2a920f2cacd85b125fd16ce2a289f88b6313dc036806b00be47cc9319153260203d42a288e32b090e7e230931c85a3116c0718c2f123616c47cf85bb05a2117c2d9839f0c824bb49af85ce8c83116c22f85b31b5e16ec023806b00d21904831874b22c605f4071947a8c8336bc07280e301a64b546b6936b0a4516ce7e893090b664c121cfcc2f123616c42dd86410b623e7c168839f1b5918de11e88ca873f16c47cf82d108c24af4617891b0b623e7c168889300d644cc617891b0b623e7c8b1863708b603840368027002e009492091cf2b3a03d40ee921500760a3c11a95030f021e0c3c387e30fa61f44108821507820e7c160839504d23acc2f09189085a06bc26c9050873f06ac03692411f7e0e7c828836f035e46241bf927905f64d828b1c5bd02c64bd28a6c45b22c5224e22d845f1b5e16ec44986409b5f43ec7584893808e116c3a590631b59190695292ec85a316c4168806f26190b46617891b0b623e7cab785bb008e116c03785b30b7a4b848f68ec501ea36bc98984632606418c3a592ab00de00941e98893245600ec037806d24c20a4c07180d300ee1e043c194010fa60c9411a82c105a209a494386411ba70beca4d489385be224a6d7cf9f0b6201bc48d8c2f2ade16f48f680f51d8a01b493092e10b6616ec023863701c60094ac6914d2a0648ac4498dd31b5e1a0ca3d874aa29b01ac037914d0b7a47b40ee80f501c65602ac6c5b100d601bc8a6891b185e3e7cab785bd23da077407a806d24c218dc07180252b3a48aca8195818f0e1f4410a83c11ada4aaa831c0e501a6418a60fc28f183d4dae1e9936b064555d60118017027955be03793108b771d8407193590b765586aad92b2a6b355bc98d4f9f8b623e7c97fc0691f914a960b185ce9fa3009c00b858308553e7e2d880691f5a116c07280d31f3e148a7dbc39503413e7e48d8c2f0b6255b49528fb71f3d3efe06980172b193ede0348d489f3f4d642dd85b325fe116c07180d300de01a47df8fb708ba3f44ab0874b0d0a0c8c7cf55618e8e0dacacb547b87a635b29acd2ff0046005c0129561112636d49ac839d02794a9648d85b12ada135c22d90fb254a038c069832722054bfe07280e128f54a96034910526b20f4c7cf510580d2439c154510380d23e7a87dc027002e1bdc217506389ae148a2d8c91b185e01a42d890630b6a05ac7d750f581c6034c19150e781ca01b403480271bfe05560aa87f0a0c716c40349063185d27a60ce89d586620e2a4e0c9c113aa10444f4506382d63eaa2d8c91b185e418c2d850a981ca034c2648522a0c7117c204806f20c616d4854506380de05acac745b1808e246c617845b00de01b4035805f004e005c83185b50b7216c42db90e701ea05ac969842f21de1bdc3a5958b25be44fc8c9924f08c2022408992f1180e487c01d82352a061e04a238765086e22b2877c027002e10bc340842aa1cf05ac8ec5063a0c605ac0b291daa15305ac971506388b642a42df85c320c542f697f8d792549418e831816b25ad42d629186810ce1418e07a804700d6009c00b842f08561bdc34084bb09b21d2c0b5958b232a4504831811303c63c92854c16b25dd429e96985b525ad246eac0891aa11f116c2ab4f35851e487a48dc0692b4e18dc79a845b01ca034c23090a712360394069806d180e149c931908f245d429e22f845b01ca034c29393049e6b116c07280d300de5604acc4c2f985e01bc79a90eaa14322c4a83853ea12f009c00b842a9e6b01bc61790ef1e5216d48764f2988b65522617c45b01ca034c79a84611e52440c87e8c2f22093ca679a863708b63ca4aa4845f21c6425caa690a6a12f01b485a908f851e248a794c45b1e6a117c6ca80690f3a18dc069806d00d6009c00b8f29211e423485a90e321f216e42d885b7213e03d40ee8c072aea10bc853874b0bc200ec11a828f2a061e0c3c387d30fa209a41088215058206ac1e080b3073e3fc40d782c3212a0dfc85e508f80d601a42da85bd02ed3ca66ca80690f3a01b4035910121f642dc84790e70b8a170c85080f522c612ec26b84c51e5243d484b84f107de55ec2ac84a31076301ca6295032151458e07280d30a453ca608981dd01ea12ec26c8ff51e4b06bc8b1424180d201b479180e301a60c0479494ff1e4908fe120823f0d9156be3058303291a521c2248011028d56a638686c9115d3cd60348f271e6a3c840b88f329e6b01a479a806b040a05dcac085b51e6118de22d80e501a601a42d386372b5256b62938f30ab5720b4a43938b291a00240a155a98b4e56a27dac45d1f6956a631b845b01ca034c03495a90a4e3eaaad4c16b0c6e01a4ad3c0e501a6) (q (ReplayFast.packedGroup 6 0x90622d80e501a60904293871b00d23eac38d82d0923701a47b143d380de01a47de8fb51f990b4648d8f2484831c6c1e9824105a201a479785c502d63c822d8c5891b290b46120871b07a601a47af85c51f550906694871b0b620f4c168845b00de01a40f08241034a34cc7938fa71f4a13dc1f58fab0b7e3cac7988f111e3e0724aba4f318f2e0394069806900be008c04380f300861e8c18082fb0a463e8c7c484bb013e06ac0d793f31ea93cae034806f1f4e01ac7a0854509ee039407188310892180430586ab1f65090638d83d300de01a4120816b1e593c7e2e1874b01ca034c26e852284830b442c4820507a616c438d8f1f0482116c034891b1e56117479b85531b293a0e034805f1d061e8c0798f0e8ccf13dc102858901ca038c03488310892180430586670d563f5a78fc5bf1e5d346603580691e8d270622d89c0848316c438d83d31a320b4478f82410e96170c797c16b1e4b01a47984f1f8b120394070806b00d2009c01187290f5a37fc9e98545113227d268cc06902d634626cac7390e8a36542e64e8385f63e1a333c0e501a61ce43a285cd0a461a043334d9788b601ac03487ad1a3a3d0c22e8f471e9a16fc2e1871f1b2d090603580691d0609040b58f1e9d0701a422e816b1e5509062a284f703c23a0c792806900be05ac7818241010e03cc9924f25802e0094174826e9d071d1c22d8f2500d205ac79b4dad87b235b2694c71b07a601b40348f7d02d63c8a617c06900da34a43db8d968e370f4c037806d0e3630bc925816b2161365e6ca874a985f30bc01e871b008e0f4c168806f1b5a3cbc79985a70b7e17142e18f3903c2365c86b8e830e9655d407a8017004a06ac1ce8d2304de55426cbc5bf00de05ac7cf8d97008e0f648634f9f80de038c6b690c69e7301bc84e816b23ad3cce7948f2f8e360f4c03792df02d643aa691cd2300ed3c9638f95969b5b30bc231871b07a6116c6d6891b00de43ac878871f1b2936b638d85b108b6039407180d300de563c291868506464a326cac0e501a642d26b9c5c52a9130be03785b10e364b3c1e9816b21c1238e2eb85f68e37118422f82d10b620f4c22d80e501a601bc617871b2b1e149c03692490a8a07ac27b805f0b8a47542a980f511c6281cad7877b8ef6362a38dc45b07a616c422f84610e3605ac6ca90e91ae61c7c2c18f25218935ceaa490e2985f01ac89c816b21111f8e2e291d48e37116c1e985b108be1c6c0b585b108b60394069806f0a46563a38dc0e501a6148c87145b188b6009c00b842b0b620f4c0b5871a8f3b01ac03481e103d63cf238dc4bb05a21f8c27b85b108b643ec1e9858901c60384069806d00d2017c3ce8d730b0636b40f585451e6630bc23090fd2172418c26284d90b8a170c87b8ff721461d2c04680f10e36561484c90cf21be0df41ec83251dc2363a617c1eb09ee0394071806d00d2017c7988f23185e3cdc26284d90b8a181c7978f031e4222fc0799487291a0c0c3548f389e670b443f183d30b6235cc6d68545081218ec38f8f3308ce20d445b8d8b140d3cce1e985b10e3e0b443f18d730b06116c87d8f251e663f9426c90ca9e67116c87d85831b5a1c7c79290cb098a03c422d86710cde17cc300806d00be42b486490a5117e126ca814f2580d21e74759d5931ac136b62c180690f3a116c87d80e300d6423483185c30e9651ec8434d7380d21e7416887e30b62116c87d83d300d635cc2308dad2a9242340f58eb31fe2137c2708d6121953ace034879d08b643ecaa4871f2196564c7598d61aab60f661ec8d609d6701ac84684bb01c2008c2c3857f02e2068c84f871b212936b607280d32b2935ce03480e501a656b2617c087011a3c0c2688f2e8fc701bc3f190eb0b62246e0b583d28fc716c41e982d108b63ca40b585bf00de01a43f290fb20c6170c3a585c5004e005c84e87e30855224e070802327a20e5c0d147e380d201bc796806b211603d40f585a70b12038425d84c509b23fb401b871b21261f8c6c781ab1a7d1f8e03780e301a60e4c1ca8325218d1c6e07a871a8b63116c87d83d305a20394069806f00d6009c00b85b10fc6418c21584bb09b2224c86b913b20b607ac48d8526924320041a1491b80d201bc7d380f100d644ec0d285c50b86475c3a5958b0e36463a449c7e308b6009c00b842b098a418c2d88069034a43ec1e982d10b1201ac4498f271e823ea42a295490b861d2cac58f550aee15744fa489385a21f8c22d83d301ca034c03584611126450c2a2891b0a4d224e44984610fc6116c01380170856131483185b100d2069487d83d305a21624036806b180e55242e1891b0e961514ac5913d224a442c89085770aba0a3c490491b8812154c4f18a072142362a449c7e308b601a41e980e501a601ac29385c502e91f8e03483d305a2116c036806b0fc643647d5913f249e11840f5854525e2301c0b2921f23b200ec14780f500ee1e04a2381448fc701bc96f45b188b6009c00b842b0b0e1354011813d21b10f4e1e9845b004e008c00b85b10b061614215813d112516c62d883d308b60394069852109aa1f8c449c06f00d23ccc876845f21c91f8e1e9845b0b620394069959f0a411c6e0898f248b630b4403790f9261a0e7c036806b004a4bfc22f930524c6454cace8545245e0a3c48e43d387a64acc1e9806b2266) (ReplayFast.packedGroup 6 0x9041ed824508c204b4035806913f2362c0bb88b9040a1f8e43985ae8f2b0dac503469d8262278a1edc241025a01ac034817700d23f24122824108b6039406983db0a4d16561e385af10e620721edc10f01c2034c0348023002e169c2de8fcf03d613dc2a287890f66089c40988f90b2a15640d18f590362157478d8fc5099602d2050c06901421e547d5427d807e043c0ee8ba11a65073e07280d30d39028605080f501e2091422f8069034a116c13e92912516411c0e791c484fb028407a80f1048a117c22d80e501a609f4291852707b613643f192d487b7405c2e2906084fb01bcac780a101e2417c07a91d91d1601a40d2827c879f009c00b84df085509f607180d3002e0c9c191822507b60f5417380b509be1d2a050c24508c201bc03680a104fa563c92792f12a06553490f427d8142091422f8069034a116c07280e301a601b413e92d51cfe4924a81921b25160c8c6b682e30a4e16fc9c8427d848200e4050807700d2069422d827d075e553495143afa0c643ec07280e301a635b42918527064613549c8427d88b6091423080e501a609f497582e9898a148a13ec24508c20284120806d24aa4a5ca81922300d6450c087806f25ee00e403b845b00be023427883ef04fa1eac6b9814123b909f6035914300da495407180d300be1da469f827d2502515c16781dd03d20c7c8ee83cf259902861228461048200e422d80e501c6034c037806d00d6017c0128783295a0ba4ac892f724aa450c97888550b8a043c29084bb098a1364975906507de028469f82c105724a02174c781288e1e0c122824100d60ebc42a879525da44fc0878d9325921f9c17485b90f124bba174c24108b643eca568039004e005c21580e1004612ec26784cd09a2417c04f81ab03624dbc8c983d105d11f9e120824500d644fc087806d249e1e0401c845b25d202341f793fd180e487a3cac85508b60394069877500d20904096806b02f51e260f58d06875f1e04a23824508be090403592d525a644e408783af0b8a429c8ea854511590ebe122845f1e524b4a174d517034109161d7806f05d2091422d8d7325bd112e1d0835a875f01bc97082e9848a01bc17483af2555102e0138017098a10aa0e7d0fb01ca034c00b81cf09b250a21d7c17104890ba61eb955a85a30384069858715dd09762318eaa848b0b44120806f05d2475c8e5824521ea0b9c12e80d3002e02d40378dfd00d21f9422d80e51ac2161429091ea84bb43d4173806f1bfa01a43f28d6109b647aa122c06f00d64464087806d236e00e422d805f004e005c80c808701e2091412e8791013a027c16084bb185646aca8182350f061da4205842b23c90976037806b2232043ca2a8d9323c235e48f5424580de4064078806b2232043c03691b70072038c07080d3004606ac80681a106de112c8f081e90602364c3c487b1051e09148d583af07820c7c16082cf04ba4702225c02301c206841b780e301a601bc1e593f3238254dc12ec06d00de46dc11e82fb01e2021c22d805f004e005c12e87e70fd653143b6879500ee540c4518293235612ec20591ef08964792174c2e911ba365417482d1048201bc035914b021e3014aad4dad8e3e3aca6cac2e905a2090407a80e101a601bc0368023002e06ac0d981ad24be41cc8cf80b303420b041b788dd29420b4c91492852a0608d417d8db891bb01bc954437387b20dca42ac241025a196e035806902e9103607080d30046005c0e28fb701650ba617481dd00d601bc0f0914f048201a40968f290b6a05da174c45b01ca034c174852686e7038c069958685d30b4412080f5007204b422d80d300de005c6ed87cf298a01dc1b9840d0e8e50a426c865b10aa02cc2a982e505d21964acb92ac90ab038c069806f002e0094770832304de3caa32dc06b00d205da206d4c500de01a43f2845b00da103471e854d24c1103607a806f00d21f94096845b00d6540c20681770a9b16fc78f440d80de005c0128db51c3d0dce168824101ea00e43e794c500ee1f34a56812d00de01b4035806900be0dcc6d98d9511ba05dc2a988f511f22414378852d0dfe196c38688b7115e20d442a84650a9a103c206810f1a661da411f902c86e70b4412080f500721f34a56845b01ca034c7628dad06e6027a795d23d2a06483a615c01718553c9607180d31e430f6418f4dad8e921d0c3a3806f00d21f94071905b1b5a4132762c0e301c2034c0378023035606cc80681a107263b126edc5a705a2090407a80e301c2034c0378023042208540d581b30782376c80681a11b2a3b161ca831f2099365607081ab004601bc12082d11bb640340d1857d0366416c22d8ec520c641ac231907520ee16d438f8d949d8b01bc6b880690fca1d2c2e190749bb706b40d580e101a6008c00b80b50b0613642658f211bb6068c0698017016a132c2c1806f00d21f9479286d11d8a16d42b94f2581a6005c05a8583025a116c03580691e3e05da6edc06f00d21f9422d8ddb1e3e4682790c0d30356005c05981ad01ea00e4070806f00da01ac02f802305ba0ba41ca81a1233a45a48bf919b22e6443c1f69503021e34fc3c14d33836634ca69fc08b047a1da2699c0f3013d1e9e3d387b885a301a403782d11f7934ae0d98d3e9a53005c01282eb04dd1c6e01f80f31a550b46034806f1f4e038c1b38d6d1f31)))) (q (q (ReplayFast.packedGroup 6 0x15340228d2905ba1eac0a089991e9d0b76036806900be1da416e855b047a08dc7b4455b80da01a47bc82351ed50b76071802505ba0ae22a6c0691f2d10e63a4874702e2116c07280d300d213ac29085b51f2e1d1c3a484eb01c2008c00b8025138210e4449837d0ae60684371839d0a8f09bc2fe4439825a01a478481cd11ea103c4784437848a02841ed82d104720e7c140824108b610dcaa483db06fe05c403485bf0b6a170c2a9843903ba07ac7b2443988721d2c22d80e300d200948a684bb1b460ae42a3845d0a9a3d9c2d88f648a9b01b4034854d185e3e0a2a6c3ef09e201a413e8e831e3a1514333454780d23d8413e8f12887301a439f86f71a7213ac4e0443788b601a47948d2f0a990f6e07180e129b2003a1bfc0e500d2009c046837f1bfe1fc21bfc3db06fe023422d80e501a601a421b84cb1a821534293443786fe116c07280d300d2148446f854d11c2103c69c43db86fe0224046808708b6039406980691a2a1e3c7838f170ad642a429383d38b861d2a1bfc089010e022c07180e100d2008c01283d31e0e3c341bf82b7073a06821e9c089011a034c0348017081a50a42658f56873f08e40348f9d050308e416880a102e20914120845b00d20a0448d83d303ba1c7cac990f52ab6565c16083c105c23c6401f81b305d703cc69d428188b601a411d828104d3116c11d817101ca034c291852721ea16fc2da85c30aa61a1413442819a9e117469c4269a1ce038c07080d300d2008c1ec874b064a0e74172839503423c2448288f90a8a19547e9423ba1ce039407180d30e3e35b4ac985270ce20c8c2df86f7272108e616880a102e2091422d80e501a6005c023845f04d208e414081cf1bf2472460e823b1ac10a0611c8269048a117c02382d1014205c422d806d050246d41d791b0850308e4134824508c2117c02382d1014205c422d80e501c6034c14082eb1bf247a438f8d6d2b26149c2df83d885d7011c22d90fb20c6425c26a8d60850308e416880a102e2091412082eb050203c480a428182e2118401c810f00be40548e882812a9a46a2175c239048a117c16880a102e2472211cc26905a2116c07280d3047208ee2df8526847309a4122846108be090416880a108b6039406982390a4e077407a8039021e038c01380170b4e16d42e182eb047610ac25d8d2b073e1e246c990691af2414a1cfc0f501c6034ca2a938b0f9e1e1c10a950307820c9c82a8c07203d08ee0ee810f047651543e78211042a06cc1e08d6d20950bae2d381dd01ea011c07180d3002e073c11d945527161f3c3c38211042a540c0d583c101660c9c73182eb241908ee3c48d93217908e60ee80f504d20914230845f048200e4168810f08b601b4aa485b50b86154c11c823b0f12073c92d423b8b4e03d402380d300da005ca2a87cf042206ac05a80b309ba136492e8e3905d6565a11cc2d10b6a169c0ee8241021e091403682392056496c0d98d5d0f1108e616885b50b4e0774120810f048a116c036805f004e005c21584bb098a0e7c1ed8c071a56358c8179033203a13c41f785450f12281c3d587b31b16507c3b488311162128c11d8239117e156c37e88aa87b7043c81a926b1a6636f43c4439f810e02348174269848a118422f8241008e0b44050817108b601b41cf82690a8e10e41ed843724ca1c7c7599570886f03d422d845f073e011c3f387eb0e3e1f4c21b87108fa7011ca8187d2886f116c22f839f0072011c0878781288e22b484b843709c213446b092b1242602349fe47eb81ea118422f8039021e116c02f93071eea48c403b82350f021e0c84b944709a222b498c8437011a1da23f3c45b08be0e7c230804701a61f9c9838a77256e0b8479247e788b6117c1cf80470e3e5534388ceb325410f6e22f846107b61c44836954d21011c460d980f50072017c00b802502821eaca56871101390f6e07a84610072043c036805f0fce0f6c932828124611f9e07a80e501c201b481890212a061e04a2387890b4641fa3e9ceb324250a0604382808873116c22f839f08c200e4087806d00be479c8dd91f70872406c04380f12a9a46b4140c2350502540c21b93688873011c84b84e11ac24732140c235051e021c07895030f02511ca0093fd028610e406582808a8f090412280a105a209a4230845f007205c4087845b00da017c01380170a8e479c8dd91f7079e301c215901b235a133404380f12a0608d4a3391f08a8f091423082d10482043c22d8547079e1f4c3c4957e8fa7009c00b842b097603d401c806d0f564e2ca5687871a6601dc8189081051e301c810454785a20284122845f08c24c1c1edc71f211d09a62d3845b08be11840b883672ab600e4069806d004e005c8e692b7254248fc07a81dd085e301c2f09213051e540c11a8d230f0606ac0d987d3209e29c4134439fa1f63ab2168c241025a0b441cf95212ac10e7e120812d00d601a40bb8241025a0b44a9085bd040a09141ed84610142151c2a2839f13522ff46c5454781c64d62168c2450142151c168839f8a8a1e52168c24508b60f6c22f8daf0482011c050812d00d601a4aa581771e520e7c98287e705a23acc95947e787ae4aca168c027002e0b44215454788b603940698527048a0f6c22f930500da498c1cf846108b61f9c2a285470e1a22e44398c07245e0a3c2d489228fcf) (q (ReplayFast.packedGroup 6 0x1d4c86d4dfd826214b45584df98dda1bc45e64ded8d224fc26f4c42709d9377e031932c879f181c1e74ddd8c8a1a441e74ddb86ce0d6a6e8c3a72975255605089549b9f0c1c1934dc582f2120c0ba49c38142270a6dec6ef1b5936ee127830f057d36e608d813c9b6f2ec45f9930f17ad36be29d86c7067d36b62e98e5e9b571bc40988e9e9b371bec7044d978dfe382231fc0f31b3508e631f823884d303cc1344d958e7e51e26b9d0492415358603293f49a831404a124d3f83d6371269dc68d2a0134ce0f3953a9a5f089c75e4d2b82124f6a694c30b27d9348e01f8dba9a3b14c473a4d19872e399a462c4f11189230e17f88c2917f019c45f48b3806e22ca5d0c58117410dce0fd8372990700fc6994c818b0e560a60ec63d1dad292607e8c1c8283018c0a048a381e2228a1e6c0890e5202346ef93951bba022c6e88c0f1b9e0f346f486dd0daa292263ec7290e56069c018942701d237bc0fc800e848318541204c2f809254ba2b6c1fb0ad920fe187883e94bf297c60380b6985712d425980330806392415e4c07803a007c602c2b901d612ca5fec6c30acd2e860ce857695df067453bc5750dce4e4a538c0890116386252fc0d701b20ae401984b29493182c31c89ea9463142c6eb490b9216237a0dbc1b7026227b24fcce131bda38024e0c08d140a4c8c50b498984ce0b2a485c90b0de60234043896f91522114260490b8de60234045890b0d02277c4a4ce230cf924de99982c89217242c3798a311237388c48cc08d011619f2485c91b12161a144ef8e0d0ba6224443e88f11231246e045808704ce0b2c3fa890f8de61cb2485c9491c1a174c448887d11e2242a482c33106b923c6132948491bf25bc487868d11be23c449b48f5912e1fd416448f1811a021c04582c90fda2386442867c91bf1a0c4b3896f1c1a1944447889d0d61237632182631dad22b6017801b04e9224e373836090ab505403c483d809a53723b3c5090ef100160028766902708f4a9847eb80ae04f22f4c4150bd11a8e32786a28fcf193c323865519fd1f4e430886510fa23642f386bd0eb11eb6348868d19011e7638585d70c5d1da69c982cf11791c460988ec28d4b1a8c63f865716111a8e32c86551685199e20a841315fd16de31e864f0c9a320a2d8cc7f0c8a31f22b5d4d30d61156e024848b2a5d09fe11a830104fd153607b8daa899f1ba453f84378bbe00d21e7c6fb26561d521d7c6192a7d0e7e127898886e7141c2b785a084fb09f41b98a5f04ca298a1b9c26104c629ba13eca4714ae099c52442458d4603ac35242418dae1b3c36e86e304a608ee184828c84731bf42e8951b0e19073e30595408143028411c824500d6073c22f914708b601a43d69153075e44ca0e7c06b00d23d22050c2390142073c11d845b01ca034c293806b02e2446a11dc1cf00d601a411c87ad01420914120845b086e00e422f8461047615341e7827d2a920e7a13ec45b047601ac03487ad0e8a1cec2bf957b04fa1354267427d8976116c036806b06e6449c8aa90012222133460380871a6604448a8827d22450f3e2a6845b0ab60f3c26d83728ab7116c07280d30a4e116c22f823b00d601a43d6837309c23584898454d88b603940698027002e148421583728873161c0eb443780d208e403581cf1e523d1a206d5111b15073e11c80a1048a090421b81cf081908ee03590fb1b6d073e23085b50b8a116c03581cf087207848ad823b226910e60358438839f11842e2806b08b6073c21cd11d0476444a0e7c46108be116c0358439039e133e8a4823b225d073e03581cf200608ec7fe443981ea00e42d38d2b09764532206c4370b6a1714035806904721eb405082450482116c68e8f3d1e961e7421c837f081a133c782440d89ee01ac03480d3002e073ca14840d1e8612ec2658f3b07d63d1408881ad0aba128c41e8190899f01ac0348239086e091405084390b8a16d47a5879d1e7a16fc2d38241007e03cc0d984cf0582366a267c069047201ac68e87ad0142038c0698f211e7d10e622d874720c6365a21bc06b047201a47a3845b048a08e41b98fd121f601ac03487ad014211841cfd1550e3e3acc898437380d6346422f914485bb14ac29c42d18a5e14e2140d50710de16ba134c03f1a5508e616882410142091411c828105ba09a213ec78d07de4ff2134c17108b601a4013801706e609a47b1827d097610aa134c37308b643ec0b89097097609a41cf440ba6f616ba1cfc06904fa3d721b9c45b00d20dcc0e7839f1e1d0f6e2da8d80873f116c87d826886e70f6c22d90fb02e2043c03680691f863e047b18f1909e20fbc0ee83cf1f3a0dcc0a187b3106211243038dad1f990dce03483db0a8a3f2cabf83cf21f616dc87783730e950b76140845b004e005c215845b0502009c0728dff21f6028426684cf1ac20a0422d840b047201a47ce428184720b44050824105020e7c16e8171086e453425d84cb00d209f4787443780d23d721e9c52706ff16fc1e942dd848a0b4411c839f06fe0a040508171048201a416e843709e20fbc7cb80691eba0114087806d00d2017c0ee8f951ef6364c18087ab28ae1da469f80f3046a3e1c787943f1ed910de0348f9a85bb08e414080691f3602841ed824505a208e41cf837f050205c4120810f00d2017c1f784370e7a1d0c3a48439081a) (ReplayFast.packedGroup 6 0x125c206896f092e1bcc8198362881b2d8c55884090d0213342108ac1081a1bcc3b8884d0812418c6fe853e881b1bcc3958aa518ca231c4458873113a1034665904b0de6082c59a8d870b59103632a840c95831bcc65e903315812d8e55883f719161a048358b6307ee37bc28493950842324426884090de63b5c096901a9daf0e5c3798439040a102a688c88b102e0f1a648cc651e5e4e7c65a4b6395620fdc64586f316c5322e25b8581180a2bba5b1ccbd072e102424b8681099a13448358ceb0a5e1dc4460884d10ba3d8429e4ab19a221bcc24b8ed720a625bc82786f3092e231c4238b63156242248904ab1918e21cc8368ab096c71bcc445889d118e211c3e38771109a403424b8c8b02624f046488b6293ab0e844ea4b6396c641fc61c4c91841606e45bb809b192144865c78ca120ff026c2604c8b95921acc34486911e322b124b7cb6d19162a9404d896ea0a73b5c688904f20fe1bcc445889d11824ca43b8884d0d02414c47191212782338c891c6910d6544860988ac522423c82829cac90262414a83fc6810de6332c47188c1198e4ca483f8f20a097412c61e4ed79a221bcc65e8ac102621dc4426853b0a5a33626fbc8c110ba3b5a688cd111beb16045778c050d0241aa688cd11209e37dc25a85091be93cbe379877f224537d69ca84970de6230499491231e5e3c646fa512399963c6488d4df79a220e5c37b872b0d02161c6fb874aa1fb0e241cf90fc9bef125c891875f199637dc67a5123892e1d8c4718df58de62304994885d22363b2c6798df51e41446e65a911b198d34463798497153b344467544cf8e5600d419b84ce86c70d8c54e51218b1e2ac26c5cb8719ee099c32686fb1b1534466888cd8a23b0fdc25b511b8b1a3c8288cc85910c1344629888c70b223442888c6ff2039362e6c5933711621b14abb510f80a202ca881c3a121a53efe2c68fbea1fb0dac4824acf84ce099456750fb8e16177c37450f784ce09945694cdb8b22163466d4bed98562fb287ac39f071143be37186d921dd43c69c9838b06220ae2566c267159943be1448638a1db0e841c650e98dda366a873c26116753cc63608f30a1cb0cc41dd8388a1c7060472b4c2b8d3230aca0493f0a1c31bd439583310e121ba274fce9f0571437e1b38904a1bb1bcc4454b6b8a622daa869d3c30e19433e9918caca19b0cc41c850c98a6232b2440d515295e2202863c52f218b14b466a50bd8e9213b285cc587279542d6378888a9e4b071c17a4c99a70654525bfc6f116fe3c945c34c958de232647928c94a15b1bc46778f2519ed3a7e2ed8e9ea1531bc46cd8cf49bef1bc46fb8f2ea14f105483150a5882614e2851c72b2689428634c87010ea942762979062a13306041c6509784ce400284ac6cb0d9e18ba849c5451fe9423e14e8df2a11b520429f508ba0ee231a844c3311dde0ec43848369073e0d72840c58f0ea93cde2968f369c430814710507f8b1e32aa723c5ff0bf2109c723507790e641b283ac58f295141b62c785a8a0d70e5c2bf84ab033a2bbc2ba86e30dce22f41c585fd0622134415c81d320aa0094a8450698dca22f2831c6f1288941865f594fb17b14156053822303a5414e3788771109a4f0467350519e021d5a5f3c69917cd413e37d901c95df16041cb8aeea09b100ca9a492192421cb2825c3931d5930ae2ea86990cf130166028c0714be0e7c6158397033a074c25793870aea075412a86d9029e058c1b0504987260cc41d8838a980b00bc0188c04a06b04c46d7d4831b5d40ce09887fb918e1fec19f88510d8e14f2818c55724a140ae29a819f0ae9408627e84b2a03b1bcc704501b9cfa14fa80cc72b06624d5280ac58f297d40361fe85050965400e38194a8a003174c9c185e69fa7174ca944fd1880604a49c38dee9c5b1cac7164fcf89fa149a7e6c7070c713cfe06b80d91e7d3f2e381859129513f166f784fd09d93f0e0188dee9f7f163c6674fbd87323ab27dbc6ed0dde2fc27dac0a113a5268605089a09f3f02844e84f9b8dda1bcc4b84f97860e0afa7cac02f00620afc0758dee9f13039c0748f3e9f070c440fc83be9f03217c7254f75825a541270cc1811c313d7628d80ec804f009c7ae4f678dea1d743a54f65910a226a7b1c21901d93d866f8812d030207527aec0e51bdd3d662028dee9eaf175437e95a89e9f1bcca2c4f4d90a222027a4c50906263cfa5fecbfd0d721aec33f95270acd2ff64608e5f10ba2ff2124c257049217e279fc2bf006637ba78fcbc31e3e2f2a6fbc6fb1bee3b2a79ec42129913ce60fb8121034536be9d988b1278a541c6d74f3790a614ea424d32310924f02799c1070a4d3cc6abc8d8a9e5f3c9467a4f2b8c9a103278cc65f0bae3c62794c59119b1238e32f88e29e4b4d047654f218e02559a78fcd3b17893c762e988f09e370ef41af4f198e0e18ba78bc13121b53c4e3488cc69e1b4eac1a14f078b1a163c6514ed7a64632aa765c52f29e53b162978df1109214e275eccfd0b1a33d275dc01f04e93ace0f783e29d5b1bd475d47f79c321fdc4ca4eab8876183274fc2490bf93a2e2c783a704163b2a741c131278139fe209939a9ceb18e43188663271d0a06098820b05024f02733c5190a9e1722731c05b09d9392628d8e3d884613b271cc88d11ae1d5a711c42704da17f270fd0d321ba))) (q (ReplayFast.packedGroup 6 0x44d26cbd06b0662438445e852b0bfa10248314a778c7617ee3798e9c884b10942fd46bd8a8e422471d86f30a8e0e5c53b888b1182234c44290991b36162434687550eb61af41d08d96a1330e5c825c3310e1243c4019904a997b18ec8a24a77872e38ec83586f30a8e222c396877111a61fd4426919b197a366c2c48f2119f61c1c198838b21e20e8453b875a997b2e1c65e839720d61bcc675852f21320a7499a82c904b6025c2fc85fb0e8a1024a5881d4a1331bcc1c683a12131466e31d8e9c8497161c3408397192a10842139111049538ee0ce81810de6222c44e919b1c7546ee39c91a986d61c8a794c8e3083a14da71dc6f3118e219465e8ceb0a5e3ca253bc6890d2233ec32f82890c61297e379919d1979275644e889b111e4ca43aa875b0d7a4a0a2a3c547104627546fc8a7714be2faa53bce3b072e208c0ce89d51bf216046cd8589235229dca5f51b5872e450ca7b91ad81b2168a8d4d1ad179538ee4ea8df9235129de1028e3b03a1275637991b513a9297e445886f033a16041cb840b0b5208142c481d314ee297c2bb51b59046366c2c48a12980f227435949d5980e1bcc44588d3104633f40ce83971b36162434689d50eb546c628384b29d3f4e4c1c583111d3d44be207939a980f208c2a38d9b0b12301a6fac3a1294d301e0ce8581072e529c1d0838d07161b9c1958579180e437c096915a9b3706742c08df50aed365e1c6829d0cf5208e4118df91b362f8c6cb8bce9b37208c6cd8bcd0a8e2efc5f58df90a5e2fdc89793429b37208c6fc8d9aa35b1a3446093292b1146ae0c09341229146a66cb8bd0a3432fa45dc8cf7918e23044329329110a33da411c547209e208c67a919f8de64676454877d23371a3435950cf971e0cc41c583a10eb21b0419e82611691208e41186f3118e2144297853b025a427420488c1110a4ca44328397219e466c8a48181066244d28cdccf71935433e463887319fa16342d448238de6231c4328cbf1996323424e90ce88331d944118418a2d3175c2fd5135872e45a2794cf290ac5392e297840f23360b4424e9507226a392a8cdc40f0a7212fc422884ea3134d049d1517f872e14bc8a4909d0a760604204812d22d341ac45e90f10bfa00743a2915aa2c72ed45e18f1f9796127478f515b83a2075407c80b6a2a31a343574e9f9d3e0ae48a7c01d006610aa8a6d06b117a17e28a5c6f70bae4d4a704c72d10020cf43608e08a29314bca2943398bb6176419c424b872e41ac34085f70bf2107c12583389bd3161c34080ad1bd1451e2c38681003e02b42138fc4a28b1a34a3a506b8dca176c8784547872e151c0ce906b2286161c34085a301be0394255850b0a1e44f46f1841f0842109c36c86e30dce14d401a9393073e092431c866ea287036c63b513d8a0212ac271506b8d0241ac5d05111811e025406880df28c5274e4aa80a1138a44444e9513b8a5a418a267d04b0672008c29b84cea09700bc29b904aa1fb0cdc1c44df7804a096415a80ec899f1bdc82584cf270e01b403780e30d5218e22a3c6812276151c2108427083e0e5c1988eef22720e7c6fb870b21fa19bc12450fda1fa0ce289dc763183944e6048802b21e125969ec84e8804f034c01345478d02151c60e87630b0e1a047e2808f015a2594777402781ca009c29384e292cb3a7c07182b50671151e019801f0bb2151a4b1c96512c60ce289ac58d17c13e063f0858b1f0144c65f08bdf0d164ae2897c58b17b1449e28385a2a243163c2c68bce8ac312742b050fd81c60ae2876c38b071a024c19b4339872e0cdc01a819921e10cde19b83390069437e37993809f8b3f1427550ad89d642a607e852698a70f0c62950a1860e0ae284cd34918a541fe09b9413042141b6460885d265d41a61fb84b2a0a712745b1504b8dee1cac19b85db0dd140ce2c58f812645406e03194609ec3163c381868d0ea93cf634695889e63175434c928327e13cbe14e90989daf197c3934ecb8b1e310272bc181071537f6ab287569bef0ec486f4d8b84c20cf267bc68d093a4ce432a8679053a0e84361838d03024cba64ac5f720d217fa648d3292141322e31a86310a1a4e3a63bc0e704024eb2632c6811e79307637b868121452dfe1d08ac096db18ec3584b6391822174454888d0b1a3914a7981810d861afc33f94a9053a43b22b0c5310b223bf42b04b378b221d52560c70906620e5c87e4ab18d02238a32ac68d0cf21af43ab43418de61dc445493ab094e0d0432a82ca953b129c40d83c28cab025ca4b453f9e621c3a1b1c3630a7e19545588c8b080639541b18497153a42b420a8c949563161c1cb8ab1033a2bbc25585750dce0e2c8788311004a41541de89dc9563125c1b1853f0caa2a745bf86f3215a1dc44608267082621f442e8c1d1d9633cc8548c770cc60dac552c55512012a761b1849716fe125c37990ad1182099c42e93851d96194459b496f8dce395ca7d46558de62db4661826712de16045778655180925be24b8df7196919562c38b6d072e0674577857519560a74373838b074253ec46987ef058d14fe1b18cf71b1633f429f8c8b08061014870453f970e099c3798497153a161c1cb819d081a15d466c8cfb0dce1c0c3488c1d071621e41d094b2881b1c1c2c3819d15de12b42558575073e06343718e7486c72d8c55884090de6) (q (ReplayFast.packedGroup 6 0x1b9c89c838b272643c445e83a1053a0e7c82a87671bee12ac5d089898b12334a3b3c19d072e2d343739393073e0a741c583a1227216046cb85330dc61b640a880e9043231dc3b381d30aee025c24b8df3112e1fd44c48c2b1709365e0ce8151072e2d34373838b27260e8414e8bd10e062752566c2651599334e346875a998306040e8475b92de50243ad4c9984ce0b1a2afc8c110ba222c469870329f61f842af83a103020cac1c54c058b1a0e249c983a1030252a435f85628cf71634378888b0cf6234c77b467b8b1a222c46088d310ba22143ad91490cf60e847974bef8dde1cb43fa82c70cea51b20a8cc9902a230140c08cd3004e3efc5f78cdf17a61a343798cc097df1c0c3f0886511b2231c3aa86f30d1a2fba669c0271f7e33bc6678bdd0d1a1c0c3798a14993330140c08151193133063bf8cc099331bbc64c858d11162304469885d0fc245242b186bf0eaa1a346554c998dde222c4698d971932334c3468cc09b2f1bbc2c7919d19a533065bf875a99332dfca7d4c0582a20e5c37a8c04832716340c9434184ce0d02602c3310e1217aa5f6c6ef11152e362c68eca93ab1a3471c896f8ba619ea3b3c18d1ce9103637994a90d82437a1b1c5d30d1a19ea0a8c151029f16040ce8397169a1b6437390f1272600741cf915b16aa450c2d180d906d602dc1b0814f03a505460a88581033a009c1cb8cf70db21b9c29990f1272600741cf842f06c6450c2d1913d06d62e341b0815902a607421b1c397033a33dc37390f10b0241541c583a127260a74012852b02a2009c2bb8497081a12ac3b385272a120744096836312de16040ce8577092e36f24b7cbed0de6390c6158cc086c720441b18db682a325bc2c0819d004e0e5c5a686d90dce14cc89c90f127260e2c00e8025073e0c442aa915b08622d548a189d50b460dac285836102a2123a5aac581033a30142bb4b4d8b0206741cb8e550af2450c893496f969a0e5c0ce8cf70dce0e2c1d0896f0de6009c64c8b5516e532664b7855519ee2e345a68397033a1b9c1c5939306220a7487880250b02415489c86f319324dd428984ab09d2025c49b4c99833a0e5c67b86e727260e7c14e91390db214cc37186f30b02009c0748c77031a15dc73a849706c6397c36285d5068209845a04b8d8db21ce41b5872496ab1c0c83a4b4d872e067467b86e707164e4c18885550db2160482a83a1053a43c4012913912de2d349ba851306d612ac3938725174218ec33187390b1244f42748409012e2d543798c99171a1c04a544b5584ce372c16587f511052d360ce839719ee1b9c9c9829d227225bc379858118ee15dc24b8dad06c525be0138b4d178e1bc444588d3004e06741cb8bd312de33da5a6c397033a16042aa83310e120dac89c90f127260e2c3938725004a50b414e8311077a18ec39c90550a56144c07684ab09d2138c04b84091b2e2d544408b4c9b2f1bbc49b4cf7833a0e5c6f18e550956450c2d144cf8d6a133c1e14cbd895615da64ad1190a953246284904d1bdd144e2898f5c97e737c4a93867885e301bc1784be788264272168c49d082a0b44762884f03022234847939292c7105489d48238b1616aa2f5c72b21e24e4c01785ea8d7b100420d45eb806614dca1845e98dde40022a3cf4d0bd5092e37893830bd1009e4b18027033a1af42a389591796366c411858904961a3431d865f0d5e2f24648889a93ab3a4428b81d292c7009c0ce83970a8e258c3408d9692c7009c411ce3b2235133e3be881a867303a429040278672208c01386650d7a2f2c378946d0d22133c5f9433986721af44ea8bc28673009c35e833917ce451c4b18822983b1ac444e8bb11135258e34084210cca17dc2ed85d912c52f9e19c86bd072e2f1437891a08673009c35e8be70842451c3408823072e199464a85f701220ce4890954a97cf208c35e91630de246ac84c4be18a0e12d2013c02710452ec644793291e61009e84480270cbe18ec35e8bb1183a1c645f08be9178a2f9c378947497c30c841228cbd17c21a3495f4cbd864209142c68cbd17e61a4495f4cbd848a1a349909357263d2ec6013865f0c761af41cb8bb117d22f143788cbc9763147c190824522622ec45da86f11d39009e35e802717732fa45e289d58de24672013cbb9228e1a042c383972222009c20f86bd19ee2f2c5e189590d1a163419b89d50d6533de5dc86810b0e444401384090d7a1bc484e919d17c12ee667b86bd1c9a2ee278fc85d0ac5393667b86bd176a33dc35e8bb70de22304463885d10a20cc48bf4cf78d7a0e5c67b4e4b9c9a4e6a67bce4b17d22f145ed86f119ed392e8a68bb19e3e392c89a8bb0a29b2f0c37888c720ee2f3a89ac49d0de22d8a891c58f1e411af653b86bd223706741cb85470b02366c2c4954b04960cc438490f1229a007439c91b522b6058c391506b881e418a35ed19f0d79412ea7685f6804f451c2c38681004e0ce42fb4f2986d61c9a35eca770d7a151c83584cf8a8e1c1c2eb83970dee1cac19890e1099e412c0cc911b1e521ce43918ac10a6e0d1c2008634a237175c870870723763972267c397066244e42eb8681228e17dc20f84cea0d71bcc1cb904b1116231c0c0889d11a6219488d9149224633ca74fc6470d6938ee2a3836b072e06746cd85470cca0cc43848e9f0e7217c48da872502ca) (ReplayFast.packedGroup 6 0x508a652c1f927a1327e0178de6993744140e981d70122317408d94df00b2003c64cc3f70069325e25b85d907ee17f2649c10f028531de18882be855719d41554c5d806600bc39493d1283a03a4629cdff001d314620184b09857336c66a858f19d930163798df897e70d745f7c15f06c92fae18a828c878b0e9c1e245eb8b0217aa5f3d2cb25ea1d4c97c45eb8a6a066c2f591b10af117ae2c085eb0aea12cc0cd93868cf719ec8628cb697431b646454b7f8e162d543744b7984c226525bbc0d701aa0efa4eac9d525dd2d561998b548a3b01b4071851c96d71bb47ab4b55866a00d25a6c5010a412b0618b828c91eb3c1c47a4a9d833615e24eec3a70eb254941bb49d5a5e61d4c964498b82d207324c4c0b12955258e373835c86f31bcc1bc48f5994a164465748bda476555c7c948818b0a3d9a08ec11d023e1ba242dc2231ec51f4e91d82931f251d6e2c38da28bd716042b945e39316163c4c0455f8e3e4b4a28ec06b01c20efc1ad43b58dfe27121d9c5892a25053e4ee814e86831bfc86942d18e1618c210ec41512c5053e198814e837b1a2c755414f829e1d6c1cb81bd043a216c33d86ef06820b4445e43418682324a10ec1bd043a339c29688bc843b0e5c0ce9393053a0e2c1d0898916a906f63778397195a06f41a08cb6837b332c6568703072e06741c5939307420a744ea414f837a08741d986ef072e053c673834119e90ad678f88c084971c0c1258754843b1bbc1cb814f19ce315c1a08cf5171e009c2c28397033a0e2c878939307420ad414e8b4d043a074c04b8a9d0591053e1cb851d076a178c33d868d0abe1c0c0a7455f8abe2de22f1c39717023354381868d17c6099c615875707420e2414e8e9712dd157e66990630bc62dfa28eccad16de1c0c28e8cb70b22157a28ec0270b0a0e5c0ce838b27260a741888b4d0b3208745d081d3092e025c47a8df287771c1c5f543b5872e06741c583bb077a2d320decb6b037a1c241cb86ef076a156437a85eb030214743778be7068231c228ec0270b0a14bc3ae854f1cce1c842c48ac10c76158c1d08c430fa62ddc1338bd6876b0d0465541bd96d61c2428e852f180a174c2ac86f5004e0e5c2f58181032e06f43468bf317122d945f78b7f0bc642720dec75d0b0a153c28c8e67076a1c842d281bd0c76141c6288880980b104c327888097d71d742a786630e4114761cb8beb0df21c1c346814f0a3a32a20a7c59117121d540c088d3029e4e4a5f5c559004e1d7437a83970bd606043468b8916fe18ec32787210a9e317a5c4c7030b2214c49cb875496d742245b543b58eba153ca5a43b3872e06741c583b3076a2d325b5cac107420eec1de8b4d18ee2d8e6268cbd15e92d361cb9139004e067487893a9004a03b425585971741258e2098c5c917b332c8538ca090b733544b18c968eb70e5c01385850e561a1c7b3418b8a32062a35fc52f16d519ee29790c88a3b18f43458b7e8a2b147428a80ec868316441a046738812124a013d0e9004d10de2ee84368abf1a346158754868314c44638fcb10ca0e8472b85628497216c2a5414f853a223c4b740278662092c0a7802719f233143788d01072e222c469834119e22d8c33d86730abe33821a0c397033a0e2c1d094fb19c1092e198814f06822e245f5826719fa314c3778397049633b439688c10fea217435f424b829e0d045c48beb04ce33f4629875b0496326a29ec19d20910d060a786ef072e14f41a08b8f1702174c5b1855f16f10d06198814f0dde314c460885d0e5a200444588d30a7a0e5c1a08bf719ea16348a48181219d0d06377814f18a62304442885d1116234c29e83971e6222f41a08c97177e327c33d9149180a425c385868903020e7c31d863104ae43c21a0c397029e314c29e86ef1182222c469885d0e5a1fd41a0818122922f8c64c829d07120e84a7d8cd48683053c29e8340917b1bbc829824b04ce2f8a1a0c6ef072e4e4c14e888b11a60e2c1d094fb0b0e33542c694a90d820d0483046bf8d7e06045f78df08d7f4e4c14e8c988a7b053c3778397033a1afc1c5853d0742222c46994fb16f11afe3738b4c8a7b053c377872d0fea06741cb9393053a14f464c8bf68a7b06741cb939321e200741c583a1029e1bbc6298771109a16043ad8b5522b616240968ec319261054a5486bf0a791d6e0a78397227206741c59393053a43c40128257073e0e8445e85810dde41541de8df70956378c5d085891a6a142c3ad90ef0d32400c6724cbd8d1a32563288b7e98a7053c66585d3197e1bbc1cb8c53196e2d8c2af8cac98a7053c5e68397033a2dbc66586ef1116230484b88d3110a18ec198939321e23cc414e839f04ae33244b7870b1b85314620484e4970f20843c64b7f8dde51d24eec6ef1e55236e429853c82a314c464a8562829f42240a88027029e31445f286f316fe4d223b3d4b31135053e84481510ece053c6758cd90e06164456083a10eb2236c40f8c52829f053c0a8876719b216040ce8b8717d2099c510839719ee1c0c373939307160a7418883a120aa0b1c3f69329077a1d644ee85891979365e19890f51209334e3778bef1fa51d9e844876698871c0c2988591272e1d623b3c1510ece2b041d086ef188631de37793489887311c7e58c42985751ac46b4b85815a10e23b3c581033a0e5c5a6814f0dc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33fe328864919fd3c7e08981909e0f0e6c0e94ef183ba3d72767c55903453b0e2f988569d4713f42914e4183be44323c2cc7d0f0937b6234951c9b270fbc27884429a2f00dc03c4bef81aa03a429149f58116022480349e3835e010404f499b809a09d413786830bed2606081848b0a4e30bc28f84fd09d523e63ae85ce91cb175c32f85f89197040454948b98a0a0ff420d482f905e110c0068013119522aeab28dec84830904a1a85fc90af016c13b48558e72238a3f1c28904dd1f4e38487228f2b1bcc509478386ce08940d4475580b63262390c4cb1d451af63ae854f0e41182603885e38fa64a5a2d9c55d22dd152615880268a8707bc048810728b5112e0f781a0887f07cca17443d8126023c176890c87a300e408881ad01ea06443c1807887930d141a786bc875713c41f78440875304440ed8190865f0f441e4874a847f122408185b516990836a838832825f3cdca82405f80be04bc2d9813382664c9a0ddc0f5028200e442a41338b1e4e72097c05f209e257202fc05f0376281a02fc05f0b6601b4035820d025a05ac097954b06b60e84099412f80be16cc0978f2a841b017c08a85b3041a028411f954b0aaa3cba11fcf2b06ce1c0c9db89bb00da0e841d38bef0662266a106c5b300d601a40ba820503763cac036806b0b5621b4994844b29f506ee02f85b32a9604be2aa8f3080bf04bc02f806b00d205ea02fc05f0b6604bc72088b910e601ac0348e2f02ed017e09780e501c2168c3ca85b300de01b4035806900be163caa5956d2622499c8ab91011de2239401c810f02ee08144f785430e06163c2d5886f10da541c994823f273653ec1f58d171b2504be09680e501c2168c2d9806d0046005c012813d035604bc2c7956d2a96499c97a8163014247ec07a81bb0602307c95d923304de0b0417088b3210906ee2c794a702673b0c4f7412f8046005c09e85b3025a039407085a3022a25744f18133025e36bc795836b0b0201b4035806902fa06ec4498574826727d4097d54b1b5e281a08acf070fc62604aa58f9b0df204544f7852d0a92222c42b41159e0e2604aa587e30bc623e407280e10b4604543858a3d087e01b403591291e3e25c447285b300d227bc09983a107520eac1ad817102d646f485b820d025e2342099cecf1d864964102812d069605d208acf071302552c3f189711f3616cc4f7852d11ca1be402f870b147a10f430586090eaa092c46988d92a0e22ac43993c1022a0cbc2d5813329793c7e07280e10b46552c7ab85b29e0f1f8c4c0954b140d260638487e31e5616ca47cc5b3137623e4aa547e38bc61f8c78385b311f3163c4d447e39e0e27d478f8f070b661f8c2c088f9206a163c4f148f98b1e23e23f1c5b31e3e3c1c2c486d90aea06043f1820b0b66162437c93b31162548c2c786d91e9a0dd44c04f4d8db20e9c4c0c8f91caa26023f1c6f90b664ecc3f188b89e3f3c1c2d9858f12b93c1e2d986f9273a4eca6fac19d07170e5c1c54ddb89f208d40e745e38bc63c1c6fa806d00d6376a34ec1890fc1045608a810f0a750dd619683748bc73c7c7838f631f6e178c19686f900d601a4a51812d0d3a3d3447c4fb780da01ac1d88dda9ec7163c2d94f1f8b66257407280e10b46163c78f806f06ce4b8a78fc5b312ba163c07280e10b463c1c7b1806d00d644a44ae83671e3d3d8e1e7870b12d50f3e30583ce9ebb03d410794c700f13d5e037806d24ce4c449da86f90eaa182c3858a3c9e0f16cc3848f2b1e0d3d36112836702e93c1e9da86f900da01ac783875893eb16cc2c7858d13e93cc60508f2f8b1e2712795c58f140d3c7e037806d144f492c510c54524a5287e036806b12471b9436b83608d930cb436445b38b66248a4e5c06f00da01ac3858dcb0dca0d922d9c0e501c61aa42d980a1139628845138f1f143e192405089cb1e3e287c34893ef1bda0e84036806b06d20d6a78fc06f00da198c3194f078742376a77bc6570ef5288632b8a208b6716cc036806f0c6602844e58663144e18ec510c77b0d1a28822d9c0d301c60c9c50f86491dee3c7c2d98a270cde1bf4a4988b70efa3c1a2d9c06f00d6552c34892af0b6644da78fca1f01a6038c193806d248a1a2c5104f078c923bdc0378f072556121c9544f078c161ac277bc06f00da4b04956860b24853b463158ac08eb702c43ad4e238d0a388a697c75d1a5d34ae2398d2a9a4703cc6914db78d0636da765c6f31f6d31763958c5c9cbf1c243ae836b1cbd3abe3948ed1279e4e5400748d180c6515a273c0632b551396273874509c9073e30588d1039d3aae0ee8c929d2f0c7418d80ec9ccf04c4a824e5f8aa61c9272bc05908551c3e322870e9c9b0bdc17a831b057d38ee02a8059039938e6047809509d537e6279855d2af937de36c86db025537ce07b80b69bcf1b9436b835e8f0751043c146298c521ba26f1c39b045a36ca6e5c70b0c69370e71f81f303f2074a6dbc5db04d617e208fc11f03a9092612482be9b5b07bc9e84d9b833604e40ea4d7381d212d40074cf9806a06648764cf79d5e434a678c2a3058d33ae3a9921899cb0244049939299c31cf40eb4cdb9ae649ca64cc09519313366313857699ab034406e831e99a7034c071831e99930c1c15d4cbd8e964f240e94caf8b4615da15bc307056d0ce606a8338995b016c2fb4cab81ce) (ReplayFast.packedGroup 6 0x1cf44a94021885a245438480df01ba03440478019012600ac048863b219a244c1b587230e721cf401083a7064e1aa4146843d05e63c643cf443d917e10f22b1c0dd01a20064015831f04de0e92010c63b01be037406d802101a20254047802d0032024c04887390e761cf43ae86a921da168c193857705e6182406880dd064e24544898711121910b631d94cc874b0a4c14a91fc8307060c1d2839b085a254c4cf442d926a09cc14a896912e90e964df8183126a2914139829300c203740688095011e0214049802b0122158c866899f085a0c7c4a682a3246e49dc93a903724e60a3423084f107de03c41d283a30c025222216c0dd01a20c9c1ce842c8ac7060c06e80db012602446a6442d811e024c17982a78d063eea0c1c273126a0a5414980dd01a20064049802b0122060c4cf82a7219a250c18f826f23fa0d1c90442a7812241220c1c935148a09cc14a829301ba00ac31d8183051a249c7dd42a58a62158a0c2c20b1a21060e4848273085a06141528183011e024c048916b204606bc0d891af02c642aa152c095011e02448179175035e06c48dc8163216506160478091205a45cc0d781b1236e058c858418384e610b404780910c7611840c19025200a358c1b8902907964d244df418387de13c433a82a705460a940308085012203c401b818322f645b48b2944f012a024425d917122ee423c2f78dcb1b4d060e0c18185286510b60308095011e02140498091249a409c8b7924b247203c401b8183030a13c41f782a5054e50ca139c92b125e09cca688e5f0c7610b4a6680dd00560a3406d80d1011e00a400c8093131e25b46f98587046209bc09e891f11d2251a4b6c68112d9263e06f80d10a4a3e724b6d111084238e24a9c33119c924be495892e9287024c0488331071d24be06e80d10c760c9ca6694d0925709cc31d89279f321e72474c08f01260244493892b0c0e3e347b988e91e5924ae047809301223de47b48f2311d30b0c78488e8924f3c543038f0a923f023c0498f871e1e0b0c7b648bf811e024c66d4711874e024c779929d144a163450c427384e618ec7dd842d8e12034400c808304ef1554794427384e6037406d863b04ee10b451f8993299a0efc4da83a701ba0064015828d125609d47bf82911ee110b613b827319aa18ec303842d0c8624d406e80db005653341df828d122622fc7bf442d81ba036c0158a39131e53341df89b1074e0a347bf427784e6335406e8019012600ac0488331071e09dc21686070e22250c493828d1ed11c4666a8607003200ac13b82730c860374015828d122224341338f68885b0064015809301220cc41c782771dde03740688a2d12da251c133831f1ed909ce1398fc1085a180466a80951f321c444978fc70a8a247c32889fe925f024449786751faa254c7ad492f8126024484c8f528e2324bc3288a3284e709cc1d08095012218ec7828f3b0aee15eca61873b0db21b8c31a83470e46282c51589f312121c444ba4f3b9ea23c1604a80910c7615f42bc86d90dc63e64317442d84e6037c06d8095012218ec2168fc10b4615f42bc86d90dc61d5c3174431835e0842216c42d04e6037c06e863b0e160d5cab5442d8c02335404a802d0032024431d8f3b1e963d142ae84f707de10b4251883b290e110c22d845d085e3d0a216cf4b012a3d140488f3b0aba023c782802d003212ec25e8f471e863dac216843114393dae04a8f45011e3c1406f80d1005a006425d84bd1e8610b41dd852484e709cc7dd4f5181be036c2d14953822634fa139c70701be037406d80d1011e0064049802b012218eca6690cd06d61c8c39c873d0eba1aa42d1832705e609cc84b8f8b1f1e1d4c7c848bf803200ac13a809301220e9c4d88953122a09947a883711ed50e360498091072a0e32228c8bf08a234ca84cc1131a7e3e3a84bc08f01260bb484b86511466250c151898ea12f24bc21e82a312253eeea3f8a3888630254048857701be034401680190afa15fc29284310921335666a8fbb14893f0606f80db0b493eee0498f8d012a3eec33a8fc11f33037c06e86a899ab023c06e80d10032024c015863b299a09d466a832705d9335666a8f98a11f00b400c84309c8f1a0472350898d0217da29fc6530a7d42161ca9085056643f2842c035033e43b2451c3870dd1212e42588a2a0eb41d45e6507f82b20d7a83ac415177d34862b7937696a73ad43184adb95b62f941318b529707016c690842e959f2b3c8738b82a0c3099452e505584ca4e12829c6c5067940d637b86f50ce1126e24d83aa9d47132c07e8ea2a02f08b42e5500383c209a2800c49b00f9375626c8dd49fa704c452a4fbf8e160d927dbcea9294a52527b1c11d0069157e2af93049ebb1ba41a886388177014405d453f84ca14fa7abc6830bf106f632381bc9e9b3e84921828f242d3cde3a2874703a53cc6019802b004a00741cb90fc9e5f043c0ee907e9be71d143a482f2968f01246f9496398a60fdc00748d7a73614b49d747578a1e5382322c7570c8a2d1a3abc1b3168d1ade36c8962850b181c180828486270c4c15f46558d6e223433c86550d721dfa35bc8d711521adc3ab4f2b89fe115a67fcd1f003e020a5a3d017035a4022322c1b122bd18f63228cff168618f45a34bf196862b8c1338ad2968309841318bf08c8b195c32686451681)) (q (ReplayFast.packedGroup 6 0x3f7c7f28fe71b064d7c1678fdd1fc603d4045823d10261a84300935b1ff1004e0008fe101ce09fc2508fdf1fc63f94008c2cf1b0500360008fe10186003407a8fdd03e23f640fa8ff503e63fa40088fed01d203547088ff280230a4c30384610a8a0a140098282801b030c0008fe1052607640068fed0c0e118441783011fd20044a0a807e801b042c7f780011fc20a4c0708ff5018603a47f9800d2a9e375c7f5400d811a00047f08781298a511c6b0800d1fd1050ea1882be818700047f08293018603847fa84f71fda13cc7f7810b9a5a3fca070c0011fc207640ff82011fb256847f440db88e23caa008c1d903fa07e41008fd926e6341c7fa400783e207bc003400d83fa07e4003cce51fb100064c789351fb2001c0008ff2800f3f740f98fe903ea3fd40068011000e01de3a98ff880233f740f98fe903de3f6c00680e901ce038406d8d5504a2093c7f1839106e2216c5258e5303710006781800d01ea00047fc8007048e3f7c01d80770f02511c00884691ac500460ec81f902164dcc0a140019e0603d40ec8d4d00220004001803b11a23f7c17f8d0f1fca106c7f14011801a03d40ec801100ee0024a1c401180c200340ec80f514a64fdc7ed830503f23fa2006c93501ce3c0c006942b1fbe27847f28fd9079235b47f8400d888a3fdc78186010c36188430f8ff91fda13e40068fd903e23f7407a8db11fd6038406d8d591aae0a244f08355029a26fc7ef400d888a3fdc30d8ff90c423fb427c8f03001a3fd410081f500210f267f38fe507ae0f2c008c3c91fb900367f685451ff218040ec81450f6620c4223844900ea003400888d1125f0c1466d444581aa039c7f38fe5069a0d1c7ec846926ba3f72003c0e7051a186c7688fed1fe63fdc0a58fd9000e15147fa820103ea3f744978468800f039c0a58fd91fee0a3430081d9028a1ecc9c588310f0e24bc781846100fa001c2224d63a8be3fda6a6c4f909ea3fb47f88fef1a5b11c440844478a8a111a273c4870ee90f262348ff71e0603d47f480e91ab2355c7f3945f1ff2139c7f686210791139e0ec830509f2139c2a28ff503f63f6c9b9808911a1139e2738ddf011600347f184490c0250f2687c4691fee3c0c07a80e7048e54f4a158fed0c02186c7fc84f91b624d947f54ce593323f6a234c46929ae3fe2234cf0301ea11a47ed81fb1fd2267e3a98ff488d3267c78184691fda13e467244698226267c7818ce509ea3fc47f783fd03b203a4781943b1fd611a49c74ce5822602240ec82a0933f3c0c06082ff060a3f8c7f48fe503fa07e47ec8fdb08363f7c01d829514a5106e1de93c6821700ac012810b0c5628cc4cf8fec821700cc015802508363fb42a28ff51fe6143c69a820114560f944a3810a99ab008466a8cdb929a3fa266ac3051fca3fe408485031d690ab61568fe6995f0fbc2214a4588b6118c22983f51fd528fe004800b2ad128e614394192a7128b65168fd8946728ac7f24a2d86ae3fa2515c1091fe128967f788b91fd90d261a48fe6943b3fc450cc4711fe5282e034810101d927fe04582fd2919251e281894693e70ff447f49e1851e3f9c1a68fe0937f29fc9b149b593263f9a4d8c1591fe5267e69a909293270d347ec498f869a3f9a4a6c3471fcd18de0458636928f16d42d149359fe624be0b98fe6900f20447f7415b82b63f9a30bc80706e9184630b861088db11b41d7492ba60a117c7e449278c8a424248fc6f70f5d245607894509227014409e491180b204f2486c1e327161eec3e881431a5a064220dc50d08351106008844085230a449119255051e3ec2148c90d05260a447b7490da3fe0a547be490985220a4c7bb45a18b420a9c07648e9824e06821d2cf4d11d20e947b648e99e9a0a541488f7a917f1c248d4485786d60d6a3cfcd0f0f211dfe0808777809e020a388c5530b35182674284288ac710bc0198856887b0074192c033085d09de1d393488043008432b904f122109ce09890de804309dc1398021012a02444f98325087a158c50e857f0aed158e13b89f304ee09cc51586f11416162c509443d948a037c016841b13c228ac06f80d1012a00b40488525087a28742bd8577271e14ac3a2906308121054a648a38887b025424e93170b16282a192c27713e609cc2c48a2b0de2284a153c0df01b602540488cae84ef008406f802d0836037c0168021271e1c1c31d827685474f043788e7c84e7008406f802d04e64e3c1dd841a84e70a8c4a68a4504e60e64a47890901263bbc4cf8761004210d406f80dd011e006401586a90d1a3abc15382f51b6a1d2c2c1857d13e6278450e86f1218e062483642a3812609cc777899f148a523c48480df01ba023c049809105461a343549183208a06bc11791c284e7037c06e80db01a2023c0498091137e291413983a10d520efc6a6868d128624244ba83250de6415c8c581af166909ce4df809301224334139899e863f1a149a34273948a037c06e86a90d1a0e9c753877f1d521c0c50541838db61b94317402184e603740688183085a10f4010832729310086010842d01a2037418f829500c2025404780850032024c015809104de158c904921122ce483c80f9207051a0d341a384f107de11840788601223e482c22181e305fa1dda21ec7090c761cf48d44021885a18ec010836b0e12037406d8723077e) (q (ReplayFast.packedGroup 6 0x3bc075830d06120c1c7fc8fe11fc618141498dd30fbe20c40018fed02160fbc1f58fef1fd613147f985c508f61482001cf0301ea3f744d88fd91fca0c247f08293061a3fe430283071fc6374ca0087810fb64e2c7f880bf2982000c03e845b08c654747f5410b88c24d2a03bc1e127f500a6084810a800f00c41288fed02ae3f6c00384ef09ee13c413f8ff4800f06547f080771fea09447f680011fe6001c0c18ff11fca03ac2da830d060e16747fc8fe30c16204cad18234800f048c7ec8ff300ee3fd40118029000e07747ee824f0a2e3fc2127c0eb07c9001e0918fd9000e043446880771fea055c7ed8031011a3fbc283824e84ff3fbc127c56f1bdd06560ca83091fc908d60ab8fdb04a23fb42ac856f118a3fba0cfc5071a41065603b8ff50306055c7ed81231fb2001c0868023005200047f885170a023f7407681dd02063c0c7f985b50b3a15bc7f7808d0541060e0118029000203bc07685011fe101de0ca8fe100ee0c540918fd903d609447f6854502ae3f6c003810d0306051c0458fe3070a36ea0c1c02f030501de0ca8fe1005e01dc7f283090307093c300828c80ef3fa41288fed021a048c7ec878928aa06547f081eb0a8a018c003814713fe3f8c187818300ed06567f282511fda06547fc860b033e048c7ec81eb0a8a001c086824f147e051a0cfc2511fda048c7ec810d060e3f8c11a8788832b3f940918fd903d609447f68545000e043418682ab028e060e0ab8fdb006200bc045808d1fc63fbc28482bf033e37ba0abcfe502ae3fe4011802900020c340c18a2b01d9060e0ab827f1ff1055e7f282b901d609447f681831fc2048c7ec81e3021a0004183830b1fc63fa411e837102ae230c7fa8ff30fae51047f883db03290ae61288fed09f2060c7f0860b02463f640f18089000e0434468824f84a23fb40918fd9021a008c014800101de03b47f8850109fa3fd469f8fee830700bc0c1823b1fc9060e4a68123030237dc0c18ff11fca0c2449a8d6d066a0d7c78183d701ea3f720c1c1831fee186c1288fed1ff213e40918fd90112078c086800711a1060e0c082510246008c01480010c76060c18b824f09de28cc076424f824609440c0863b03060c5c15586251fb2078c0448fed00c6001c08680310036008c01480011ab2355c101938b0f123fd4287824f0b49060e6fb81830c5e1b8c09542af81b24e3a128c251050b13fc7f841fd83fa3fda128c0311fe228649c74235a832204a0adc001028b14447f84123846a048c7fc830d1fc9048e15c823502423f6c04481250246001c6ac8d571fca0c1c1848fe31fc20abc3eb81450c02374c0ad8f0305263fdc12893891fd909467f0806509f24fe407a8250828b0abc11a8fe506123f8403281211fb60ae40448007050a4fe40ad8fe71e0603d40a242af82423f6c11a8fe506163fa41838fe306e20c247f0823d057203ac003810d0062527ca2082af032a19d419b42b9846a03ac0908fdb004600a40ed81e51fba3fa46948fe4850735e47f34235846a0d247f4423582423f6c091810d005e0e8414182b90f7608d4287850905f63fd211ac2b90f760a0c15581211fb60e844c78fe1024a048c014802f1ab2355c17e86010c4618447f68ff7060208d40f28007021a00c41b88637032a13c419bc5591bde3fba180c00105263f945058f0285fb1ab414142fb9fde34cc1b88234857300c40918125050604847ed81e50112001c4c78fe100ca0aac10180290046000415c8ff51fe219dc7f242b99ab2355c27b8fed0c462874a9f42ab804600a400080ef04fe03b2141c023005200047fc828301de03b47f88501133d08d611a8fe2850b13e427a8a2485073fe40908fdb03ca0e844c78fe100ca02240918007021a00c401782351fc608f41b88283055e19d47f7828504061eec0ca855926fa267a142c031004600a400084ef09f212cc7f88fed0a26347a141c089000e04343f4949f0f764fe40ca84f909ea15647f693951fdd08d615f95450571001e0038235125e3fe211ac23504ff140c7f84235800e0be40178235057e3f8c17e8cda846b00a417c8023000e00c400d802f1ab2355c19b8235051a1894314423580620dbc00382f9021a0004092853502523f646f78fdb1fde1ab4300862b1fda11442d28ff4819355141cf8390800f0be47f083031ff21aa47f082fb1fc60be401782bf06063fe42848fef0a1a3fb41f7850f1fea008c17d8fe31fca0c047f480c9018e0434018801b00520dbc19b838506f63f6c69987b90ed23f7c11a876d0076001a128c9b11fb9093e29a8b7e83db07ac0f68a2c83fb11dc7f941ef8cd218f47fb41b9866643bc87d4157860615143058a38829b3fa40f48fd903be05160ab8fdc80230c1c008410b861a5392070c4410f11003617f82aa80033fc40008007926a3c0a000c0011fd23f9c6bc8fe4800300347fb80011fc2076407480d501ce0c040038fd903ee07fc0f88fdb1fea3f7404480f51fca042c0a287cb01c105160008fe100ca07649fd88371fde13ec27b8ff91fda11cc1fe83ae82170f046b640e1842a169c061c5270027121c7f9400780023f8418081d901d203540738d591aae004c22c8007028a3f6c7ee81fb01ea3fd460f8fe50a8a3f9c7ef8d8328f63fcc7f682e308e20f4a009c0011fc2076407480e70f624e2ca058013051e) (ReplayFast.packedGroup 6 0x13a2376c6ed0de62f8a218c0f308611d5e0fc93748e9f1b6444946af92564c32350c6d70dca1b7417846779f5a2014976459584161652273cbd709ce2fa41748bca8ccf163c9db4637804e18a634290a282831f3ca2a81408c471a44a3a446b8d2211aa30fc663299d0d261cd83488c2350f41c44259851209622dbc2270b0a16da0f6c36903d9170634893ef1e4116de2a988f88b631c0c1d388032ac61d622cfc7610b0a0e6c6a581ec81930d741af8f3901910ad60c482b48b3b16149d8456b825a33022b2c585202d139e5e586f10ee2542c72f84e717ed145e3428e2c8a231bdcab944e79cc22b82264c6631549128632f94cc88fb1a343488d0288f315fc34084ad083e13aa23bc09b26660b32239c6ef0de23182236c68d0ad65452235c7670d5d11a604594d488b31714508445380b210ba223c35f06c20c5412944458be219aa221c6f11c85110613284258de622a4396887f1002414c2f3441b83fe168a202d3e11f690f6e0ee8210875f07743a741a78342069c0fd857281f303e41d78b1487b310049c743d7805e00cc8a78e47085d0f265d28415174d0ebe58880f9081e2c2207cc667162102e607c80b8872313b42bf8def09c90dee3b0951686930d9ca26433789e64e32187c0e928410c060e9805103a10bf62fb85d91f89068e08d81a285f7014405a42f188021152003c7e7000d0ba6378908a8323010c07981af26fe0642171c6510d2215ac46e42b9880a12da156c6f326910aae155926f246a0a3c7eb42ab92123e1414a92048543155438487268533052c1988f1a852f195ca49829705310a4e2eb866108490a1639d84ec85070e740e84251873e3efa127c4fd099612d20fec39307c107be36c86e706bd07b63b0839b1cb1073e3428522833f127477e856483071d5c9e7415b82124d9a0abc2c509720cf20a6c6830bf9051609c8ee082471a14013410b81fa02ca066c6f1231101fe342898880f71b9436b835c80270e6c1f140118e763382006c4cb1d22007c81040078b6e16c2000c001000b03ec16993e480033f945158000800716e40cf40019fe23f9400080031fee004427f80131fc2001c037941b1fc608f423981831ff2001419082c110261f5ca4f800d100d004e18486212a3d001e0018ff7002213fc23981831ff20004037941b1fc6048c69584bb000a001c26484d71fde3fac27a867507da129403f883a802300140018ff71ab2355c7f6807b1fe2060c7fc80110026148c09180cd02ae12ec27c89351e060c1c7f180070992135c7f78feb0cea117c2529437088503361f783eb1fde05147f540c38a46048c29386852721004606680031fee3fc403d8fed126a3c0c0858fef028a3fac22f8fed00063fdc03d8ff102163fbc0a28feb07d6060c7fc84f9000a24d4781806108860044a43828301860c9c7f48fdd060e03d4127414588fa0ba2061c0031fe23fdc03d89351e0635646ab828f06423f7c17182df0b82030a085cfed00063fc40c18ff909f201ec00289351e060fbc08580f51fba05142218829293e0c9c190830705823f8c11e800c802313e40e78ddb047a3f7c0088fe2828b116c29385c51fe5042e04680031fe2060c7fc83031fda13e449a8f0300c20a0c19383211fce0c1c160814d1fc61e8433a823d16b903365498fe080ff532c409407b81d60ab2003cd591aae0f647f34005800a3f8430080031fee001c0668ff90c163fb403d8ea11fe234ac2cf84ff0642048c6d14007800a3f8430080031fee001c6ad83231ff203ac3058fed1ad201ec3358ea11fe234ac091868109d501ee00181fc800f0c6c00180051fc23fc43008ff70002060c7fc860b1fda13fc2888473005a114a002c60100063fdc1849435287a3fc46b6832307320bd4341866b03de121c9dd4003926a3c0c01080030c020a840028fe104a250d415c8fdf00760a147f6860308c23fe403d85090a1e1e047f78ff5104e0eac7f38545132500160018021000218143038ff91fda0c341784003926a3c0c001806d1fc20a4c4948fe70006001407194fe800b18ec4e54003804224d47818007000235646ab82ab00060a4c14a8fe11fbe3f9c75a8247069e0d1c2778345021626fc7f580051b623fb2002cfe91ff2142c4cf400385563fe4010863b126a3c0c0008005028a3f8431982fb283603b47f180030616022c6e98fe9299650043c0807f126a3c0c2318feb1fe628c46a68d611fe9051601080011d6a13bc0a28fed1fe213f42808cd51fde3fd449a8f03011a11840f6810b29150516184802102b500160108001000a3f841288309286a3f7c15c82fd0289094e129828c85fb24d47818461007613bc6e6807b1fde1e0428388271fea111c4da400585563fe401089351e06000418182fb283603b47f180031ba650043c082fd1fda13e400242fd926a3c0c52289351e0601ec01e8feb1fe60fd4235845285f70c0c01089351e06000407584ef057200140a2c1451fd900162308004857324d40858f028557008400080291fe10a8649a8f0305260a547f094351fbd09fe23c8621267a115a128c00114563ad2127cfe303be27fa0c1c1831fc908d6083850309cd06561fa846c83073fdc2818d591aae042418680130a46048c0abcfe7021235b41ec86850645048e29185830a4d042e07a8fdd1fe605c47f340039e0603d47ee8fe51fe2)))) (q (q (ReplayFast.packedGroup 6 0x36406a880f01fe30bc0b482750be6197c2ab8db326e220e4628853506de1694865810f08a110761828dc9238e4a6c6e081692185032e04082c10196203c20e830509160d5c0ae929a89170134040808301ae50ac123879d101e03fc617913322263ff40b48275210e197c01f81b30aae169c31f441d8102203c89b834d25310bae1608081101e03fc617848b05d610741a6815d25f1122e24582ff237e40dc93c8dc102d242ea245d2bf20ae474c0b48dc121a11076040880f226e0bae040880f060a0bfc895835724e507a60ee81e923c508ee043808d201d0376044901a819f022c0449182810302040268247282203740b38081048e08ec2459290810303740b38081027e033c123841d17d61892095d19725b2477483281e302550a5e34686548257010c0d782ea81bb020409f80cf048e17241468beb01ae037424681730c4904361ca838881bb1ebc12385c915820134146827501ba2fac11d8081027e033c12d807100d2262408682a10c4a0d144cd86e31c6e04ac0c092bf04f60a5a4c4c2470b9208ec24592b28f5f091c2e48ac1051a03ac0738beb0476020409f80cf06ce06a4312816f045e122c2d1931f26021d4c98d479f9632194464e4769882a130a2e4c247009a504420e4081819e091c04085c9069e091c0268069051a052413a80dd1c6e266a2e4c0cf01021724123823b17d618940b99132852f11f437d8691052e2be45768dd115bd18966f3899a8b93020420e41e580ce13e4a444081848e079411d8081091a17241a692928b930794123823b0102123489941e5809a079229acdbb05e5120e39486e9087f14d421f4283844e1614141443f8a6600d220ec0cf048e0d3e02682750bae266a0f2c247282104361238beb287a013451c826e819f091c06793d90476120c95940cf890a1e7c24193d9021a059c067410d83ca091c034848514a600843d794ed021a0134237879d051617d420e8421145a2d54312870b0c021e7c040848327b2247c1af8d351d1a292c50c834f02f210fc95892a91a7e4ad2228d12d251a46149478451252910fe3b4843e819f033c87c41e5a7b20134123806909061214529802101021e7c385846f0f3a1ebc20e94ed16aa09bc1cc873d0e920e74312891f0e6a28642e4816d0842292c1a381e5051617d4516810d0c02116c35484ef069e53043d98831019e43ac65790f2869f1e7c1a745c986be05e469a85c903e608c23cec2470f3a09d23cfc48514a60084123804d00d209d40a494ec869f120c9ec9152819f033c24193d9150647ca067c34f0102120c9ec9153234a033c83e8a6f256505060a0820e819f06b4079803f0f3e027416080cf25650d3e123806914a60084026827529da049c09485ef131228fc24193d9123e0d3c541c16d25d90d3e7028179069e1ba24c4c205147e294c0108483009a01a454183a1123e091c13a81790bde17d4210898929da0d3c09486e90e5244740074a83840a28fc24193d926020d1c6e24a3f94a60084123804d00d2048451f4a6f85c2033a516ca2d0a1237fa529c48327b24c72516c0950a1212c44c48a2c9497107404894ed02522dfa522c2c1107928fea7682748f5f01343d74a39872a3ba2519cd6d01d627d20c1c183001d1c9e3f589110bf9092e72f8a8d06d61c245448a870496155454187271522392c2048413081e28ca393ce5f151a2a242d5d07711b2448a125c52d0e4e163c51c8a9122461a4446988d90496541c439813f2782426c2d54a398992197c54194fd151d28ce5478ab1150907960f281e303ba07a48b041e59466076c0f29116946739048844a2d80da00d41468535229528ae06a80e90a4d28962c88bd0943b0e4c1c44a1980d2012c7b149ff93fe0732508c1cd03ae160465249e388be278a505c321252127feaa188c293eb042429349e39a8e00f480049e18116021c81e481b83f6141c9e980311bfd1ad605886851f89174e1ce85d315320e6454a83951502297432c88031d36206a2e9c39d0d6a2a7c5398ab30ba61c145638c6513c5174e1ce8ab3154e14b4539839515020cb437989e11586174c99f49e1873a2acc553852d14e60e54540832d0de64cfc1ce86b5153e319456385d515911ad61ce8a730de6278456388a90efa297432486b493c30e745538ab314e61bcc4638851225e2a644f089e39586110452e49e1872a0e745408a730e8e53a44da498187b218e22e9c39d0ba62b22220c65108811dce9ec898081ff03fc3b949bf8dfa192c38649b58cc256924cfc319077d008e00b802300d2267a18ac1ef062a1d3a4d8c05b182d267e09e817a93274e64488498f81e251f2223c6e5088d26263728335209525365f28a6f04162e7a369c6db0da61b8437381428863076c21843d183b60f424a3c201128d24d63819080925f03cc4f145eb805e17aa3efc6e30fbd1f5e39587d6829f17840a7492b89e255f2350c6cf0d4115963b0856485430dac1504909811e3b6247cc0f11a2d10fe185843e8e4313f439048dd8a1206321d4c1ad0751231604389f4918707dc9ff4893a7a6046c39a8c7d0e664414048803118a634a40eb830b282d20be07e8dd490270e5c67c4807873239323f4c6f31c111f9e3838e748bd7006c2f547df8a662e823ebc7351935062e2c1818a8f6315c47e840a3814639223d0cc690b1e31d23b3c8112a3a) (q (ReplayFast.packedGroup 6 0x5c4988925125219a43398238802f009400b834d00d609d4155836b01c6034c0368069064e19a41d2406b86820a3c07182ab01ca028408a85510d5601ac494891d1bba1a44188406b86820a3c37c82eb292622ec40f88b1278a0d3405081150aa2038c069832706961b6c155806b00d2005c19e880312d626441e3820502ee04b41a1825b04c225143419545072a36e40df82f6868302841a6828f022a1544155836b147a0cf615580e301a60c9c1b7428f869a0dac175806b00d20a3c19e87ff278a214440b83c7040a281c19f817713de04b49e0433f86a2028219ec28f01420cfc1a8833c867f0aac1a6836b147a0bac036806b06560d941d088aa867b0bac1a6836b051e25c47cd806b00d20cfc0968177040a3442147c3b501420a3c31d82ab05d601b40358069068225ac24583cf116222ec40f83c7078608141d083650dca4f1419f833d025a12040bb433d867a362c12d814d12890f3e38686ff14010ed6155834d06d60ed2147c2ab069a0dac14783b5926224a41a0c6fd0e1d0a3e036806b051e0d041b283a105d60d341b58f9b26910d061a6836b12e227bc00b802506561b941e78a0704b609bc19e86830ffe17dc428840927350a3e036806b051e0e841b2832b0dca0d041e7825b067a200445d89bf07690f3e0368069074a3d5c66943b58556038c069806d00d2280437f93b311624f1419e832704b60e921a0c06d00d60a3c1d0836506560aac4b5895912ba192c2968b6b09cd0a3e17582ab051e25ac9e189be851f0bac1e18817278a0bac07180d300da01a432b83271f42490c245828f06790aae050870b05561984aaa42ab869a0aac1b582eb068228d4492865721a61bfc4fe4341876a0d34155836b05d60d044b882650786205c43d93c520a623c21a0c06d00d2038c0698327004a005c13a83b5074a18ec17583b5055614fc1a0895c876b0d341b58931055619349f0868d12590aae385834d06d601bc036806b07423efc4e586e50c7618e434483b512620aac48e43b580da1c2c037806b07423efc37286390d12272c31d834d06d60ed44b882ab12b90ed6036870b00de01ac1d08fbf0dca18e4344834d0142272c330863b06d60ed4520853f145d0ed6358889d10f63c7451a89fd05571bfc9f140a1869a0dac050806f00da3ed448b8955055609944e683cf0c76101438585d70c721a241da93e2880b0d341b58fb50142245c4aa82ab0cde0f3e0508265139a098449e868304b60bac036806b1eae569437286d7139e0d9432586fd22050aae1a6895506d63ed40508917002e0094249851d139e192c4df86fd116222dc9e28889067a2654362832b12f20aac13784050c1a0f3c30744058d3227421e7c0a1139e3ed4072806b0c160f3c20283a1021a27143bc854522b90aae07280e300de01b4034922d2406182c35682aa8a3b02843859555139a3e7c32985e8892718ec175834d12aa0dac7da80a10cde1c2c245833d100222ec1da870c891701b4035832b0d8233da237c39d01621a1417b4451873a1a0c440441d817e01e21b7c0e501c61a4435592be869b017c1a6817d8aa2008e0358069004605f21a8c55100bd0d361a8865b025a0d347da89551b5e270a1a8c06b00da0d6c1d0820505d60d347da80a11c562712011c22700450d36036806b0e9e287c870851c862301bc035836e85d7017c4d489a10aa20c444dd86fb276622c4a8380e501c601bc03582eb06a20d3430086910d560dbe98a854522b10d3637d89b327c61a241a64351934201bc034863b092610249cd89a4869b01bc03686330c761dec34689b685d70c444dd86fb276622bc99482ea8623268407280e300de01b403583bb0a9e26cc355869113524c548ac92690a8a181c2e042eb9e7a26da16dc3110da5091e2ed82470bf10b5e5678ada84ff2ad42c88aaa825737048ec40cb85ae18b404080cb04fe45a4617828905160b6c08088cb0646020c1e094cd05820e6400d804b055e0bac0ae816f271e03a427f834d076228440d0812b22a90d3e8908a2517b50d361cc83e106be1ce4198880685d74e3c13f84ff26390b6e16b8d1f25210b5e0b9836b0102032c13f9169055e23fc98e42af855e193435242af8d461a943288b0e83d313ec27a931681df10bc21586812b49032e027846f01060fd423782ae8103013412380810106035c06c942b019609fc684834e8197020402680830196036474c40cb81960b5c02680810106040c07f8c2f20e64c348f5816921d629146e040cb85ae01340408c2f048e020c06b942b0f3a040c07f834d019605cc8f9907d21f209bc1608dc0819701340408083185e040c82f804d0102020c06b942b00d20344123879d123e03fc07781030e16185406582d7069a021c16d909f23f2043c27c88d103d607a417591f485b7021c04080ff009a020c08180ef185e0d4427c8a4505b50d460ee88d1021e43621a6c07102ce05a433b42eb86a2120c3cd42d7809a020404180d728561e74175817305ae040c89f42eb85ae013404080830206454a16bc071069a057433b40cb907a01340408083020603fc61782c101960b5c16dd31f23f2420c0b48dc121fd0b5e065804d0102020c1608103101e03fc617841d25660134040808301a2091c03480d728561e741758c0f0c2a1c2c48f8f5d06a2120c1a380cb027e0b6c16b86010206) (ReplayFast.packedGroup 6 0x292e027842e948b161c0568e628e03161c0568e3c8a37146c85c41e79f864f420f1c1e30e02442a0f1c1e303ce45023d4d4d700521ea403f4a419a9222cc6bd46c182762e122b5c0331d750dd6a82856b06e908ae0fd822a8d4b1a9436093d0815f02bc2174a3f8b1e2aa251ec131194d25961b18f6522a10aae1ce82aa84b3177c12c47698e621ccc4b24423803e108a333c6f10ed1194e1ce8652822b024c08a40dd83c603720edc7030ccd06460ed8190947314d4173879a946b399c6434a2f86ce07f2516cdfb1cf5272e04880950aed25be1cd89ca92630e74498475786a21d5a334c13b0cd1173e4b785ce944b03ac9e6481587360d9c40a44478dc61b742234a1f8bfa12142fc46c18d8214d250cc00f07960692352c22d0b0a0e6c352498f823a1c9a189cdbb062618e212cc33304b122ee64b800e8a6b08b42c288bb0a69212e425898e940f30bc6cc82ec94031d2417b46d38ec21b4a4fecd6d0ae201fa4f7d4e310d5167e2cf949493d319445c549d3964a1944662432980a60ca24e8caf10ca230b24b2c96509d51ad62c386b4939f193c2f249c5869a4de20bec9c502f92286450884e90d71d243a384ed09d628ac081848a846308c4799460d9f9e13aa2f3c5d10c1a21ac2f349cd8d1a3c4a4e5c72924011aae06b80d90d5527164e289cb1989101e37286e71022101c22a49cb881e104c64e49c58822104c64649c38afa40aa4dfc75d0e491b4e39486d2937733f42c78ce692c711f497e470183d64652235c70108d512d639987290e62003c4b184b4936f090c4fa49b38b9e172c08489a98a02148a04dc09b05992696018842e9343163c583499f89fe149a4cdc5870851047e08f87a2932317543fc46059322181430392e69323492c3019256931313546ba45638be6158a4c0d1ff204e0b0c91c483d9bae20f225ac4ed096925e627f89f492e303d410a4407880e15ea4b7c5010b9525ae0848d8c907b20f4978495da5be55647d54959a5e64ba433a927c92ab030c19149458cbe533a0ded4d7037924f6083852490ff0584a3245478826151c73f44079a62101a2f2c6f1115221fc20985e50d86418a498c7290b021442496d355086e1012494c19b006924966178f7c923f30bc6cc82f6923b17cc64049179dc22436237806f042d23fe17a8f9705ed1f5e640835100fd08ae073822a8d931bcc36440e5a98603920a7c587029d0f5e01583d6867f0e0419f459d8ec2167202fc5df00bd05de2c081768bd700c42f547af8e661f5a1c0c5d90f5d08ee044823a85b70e0416d404ba81e006c63e87350e661cac39480490096038a2e0c1131219109632885c085fb1a0417e43d7803a0f5a1c6c38d0849034e38280d28a2b1b6428a48db803e02bc02c8fc480bb02b402e48d1814e10e245dc22d0b0a378c08d8f068e1f1c3ca75432985c20ca215ac5310b220ad245bc5510ec25462458c22f02fd22be29686f890b704c4846483d9f56118496f481982ca05ac1f04813873a14423d7c41f2111093664f93dd04de14dc1264125824a0d7a3d0c05300ae075a3cec5d72aa60fd464546fb8d021bea3cdc5850ec24e923abc43f0ae51d5634193908e1f035c07585248e1b0d141aa817a8dff0d9c1dc814b06b51bf60fc899e8df7008431d85ff083e0cfa07fc17b01fe05e2118c0d901d208c237cc1310885193632680688da715f43a546c1803602da356c1ef04a51a9618080b71e0d1a8e10d83e08d333f4c58f468f8736550a33bcacd15b119ce06a91ac8cd301540eb425186620ec48248eef1e720942330c1550551196e73888d28caf05c40ac8360884712dc21180af1f8919562d181fb0af1194e00d80ab1421080610080ec8c9b3884aae41fd876207f2325c9951032200a319c3670aa2124a316c2891b9518960a480348c2b0ee407642ab8b0e0aaa307c52f11b654122f4c5830b9d17563d0858d0b2231aa2e4c39d0acb02c42c381d280271d841168012892708b4a4784930ac91696a1882bc8b431bbca39459f90f222144b745439b3a0f8229fd05f25d212f496940e381c6075228ec51d15a914d69e88f068a3b099c5654217873a085a177c68f05dd145637186e71301120e1d082ac802f005c241443f802e10fa289c0170ead124e00b859e87af005c1eb4437802e10da245c01728b9120600b87548053005c0144425802e4212202c01716fd0f3e00b8e36876b005c2d043a5802e3a5a1b7c0170a850d9600b885a86a3005c64c434d802e14521a5c01716a90d0600b8512867f005c723433d802e506a193c0171bc903b600b80ec806b005c01a43119756110458342eb84160f1a0a7c517029d0b4663686ff203a2eb2097c131025d08ae00b80e917de08aa155c01701623b84640875b0a860752147c6851f7908e61338424843b0e849a442178d0a02c417a421387320f9a0dec50f0b4505f6633821d18fd05de1cb8e64823f1d3425441158566161c058811507f2100c6d14115802e0e5c4098035070a047a072c01715de3954159843e81c736b40eb406f820a373a02fc28905a1008e0848eb4802f005c037836900de008c02f40d38baa06f205fc761045e0f82050c76107365272037c9d300be05f41b3801680db085c05f821280d7153c9dd40238aa6008a034c39713d1009638486bc802f0d34037806906d60284155806b067e))) (q (ReplayFast.packedGroup 6 0x161c1ce86830432037c6f48c8129562e8420f80c303aa24341358bad0332066c04a8f9501d63614a7840c38d06037c640841f0b0e2e8409c80c281bf089c07f807f01be146c06f822701fe36dc0718b0881ff161c4b640e381be05ec10c807f0162161c1ce86830dee04e40ea8121033204a40cd812711fe14a435a934f001e10842f7876b0dd2038c38a80fe82f7037c11380b10b0e0e74071817b02c207542c3896d00fe02c4341890d0ee64f645d6819b05f9038e113858712da01fc058839d0d06058c0ea890d175a038c0cd81990d6a10847998a3301d60924a78417b81be1bfc113858712da02c41ce8b09027207540cd81210d6a05ec21085568dff01fc113858712da037c28dc90d01c702c42c3839d0be62eb46cd86b481bf089c03f80b10b0e0e7437b80310702107c2ec84790eb6053427e880501c61dac06f876281c71cac07181630349037e03f86651e66247448640c380fe2eb4486407f844a01fa04ac1e708f224a203fc0df00fe0e742b280950be63204402875b09fa161c34180c30cca3ef43d482a8818702c406f807f1dc20e742b2811b175a11e4136826b012a17cc3ad8c8109fa1bdc34180c318ca146c3c182410dfe0e923c1c39d0aca53c4289878281871d6c1ce85650f623b8408d8c8109fa19bc3d494f10ff6030c4a98f3e8ff71cac7c493d28f530e944fa81f9028b1d841a440df812a01fc2c386f701620e74341821708de0c1c3d482251dc2159408d86c1079e17f4210841f0f5e00d4147866f0b0e2a1c0dc4095828a01fe04a80d101be523c03f875b0842149a0a2c22502890a5e24e82968e031bc43fd43418d0a0d0438087d696170d0403f4b0397ea1ace86e86b2858f098416346c58de651bc36290de95671c0c3468b36952f03d468249358dee17f439886e8853f163c9da893484bf1e4c279808d01e6348c101825f053e4cd24e3c03701e2271a533c3ed097a271e19b8b87013d08062808200938b1bbc55948838116354a43dc5590b351e865338b568ef708a4076460f84e238a42cfc59f17e109be3d0826e8b3f167c5a090f716ad16eeaaf8eb28b3f2d0c5a08b8a8833106458344778e0e3b5a1e2c2b10566451c1a687d683fb1c243af836903fa4eea1dec707161504565d48b0318e20454637868b0de61924a3a4115822a31b45d484411605045608a863b0cbe31cc2dd859f0d122db408acba90e16175c37b859f138e11dc5b286831eae36dc2fb825b04da10243ce828b0ef631641c08ac11612317c00b8c69078a2ffc3958405023a04a4aa3838f068e0ef464882d9022a271454b85d50b363c5a1e2c9950c1e4f140968131102e2a5c7708205044a0f14619477b897643a463984a118661dec3258bfe8ef71c2c37b872b066235d223bcb0305822ea4379859f0d12098477b8c73094230cc3258bff06621dec62c8477152e0e5c3f1d3491e024cd23bdc70b0bae0e04844842719161f8c077459f960621ec6388bb518662ea4346859f18da12843bd8c728b3f099478e859f11060a744008eef132a2ffa5dac87b186618ec8748c7306d2533a43dcc71175243a4639887b0c76194463685d7176a2ffc32584b904b63d5c5b24bb598e21a348748c7310f619446368f19086a3abc38386f507820cc41ec8b6b06d64a6243dc7070dea1a345d483c10d622274453887b103e3c744018c6d17fe3c6432f872b06620f645b592c08973098467884b916f12eb6136826b006916c62c785b09757019c04684f129190a1639c8284974b197c7ab4a8380b6015447f49538e56254c5414a9f804e0aea28eca9f0a392e86047809509d12e7e7d48b7f9f5e15747aa4b6f8a5a41aa5a8c6f716a12486379892092ab18649f5465d81d203540738d6d090e255227bc4610cb903de08180f709c90e0e1c1936c81c3511c413854509ee03825b5c0eb1c1d269600d89a496bb0c2c0864b5581ae35425a8c681266126fe38489be969701840338fa689f713ec27c92e2962b1ceca214963848a166c61589628ea3143c3a84b11a49613dc92945299c7e14a41794b0b8cbe1c8a51fcd6d29e1196e159825880df0bd403782f688332c2c5808b030d22196a0a2c381028a2c2211ec39d0d0a02c42c38cbc819f166c122847d1856033c9859107234e4a2493680450222019411e84188b1b163451f4b099b6e00d4136833e95e31994a664aef8d06176c13585fc95c31ca42bf828e95b71a2ca3a4125824a1ba2359c89d08fa1aca05dc35902e902e6a7180b901750d3e1a78f2095a319243114acf8cca0a82566c6f10de62e9a565c5a91d8e3c82563c5870d0232f23b5c5870ed52b0620f842706952ace37886f3178d02ee05d817e9563194452e4aab959204c46654aa582622c92533cb6f0262299a54fc26504c62d2a54cc68d0b3d151e13285468b43418c36185a09527163c38190151bf652a233bc677159a098c5a8460d8c1a147a133c4e704ce2b42356c7090dea1ab41ad4a91a09a12da546c7390e8e0f9a351c39b07721a8a544c41317692a163818591142907f619883b120fe07f2360c39b044a1b0232dc65b1269042e38286911509014e029810a950f20443b384ea950b163c50a4a83866224b2312c68d09cd0a26385834b17e60d7c1448624915b0acc79847eb915a1faa537c0910126023c79b82f494a70064016842f1c71) (q (ReplayFast.packedGroup 6 0x1e2208ec07d05b6493a021c04301e203cc0b08f7c808701f49288247224a05a402184090356169c0bd8f7d249e17148d983db0f9e1f34a6294ad11f2553c04f94e724aa12ec27f8afa80fb047422d924f037e492403e8165035607a425d84cb204e010c0ca833991f203c46af41e9a49e0fcc03e416580fa493c0bd816509960bea0b2c165032b0afc7be4165823a409c927807d09fa059408e845b249e01f427e817b0a4a12ec48a82c11801059622d902702f6149425d89150582260491d955f067901f6123924f023a01f4243925080fb44949269251037e4924927811d08b605a42388f7d249613c403e833f0756278c813882d0bc60a449c58195294101f6927811d08e2492c27881691efa495404681bf2492116c2a2925300fa06ac0b2818f8a0200f4925802100c605ec07a81dd1de2553c6d887810c0a045c41b894705f2491c07683a303f6063c8b7407da49e0474238924b037e49240b48f7d007a495422d807d0f02209c6c986010c0a369c91d407d9efa01f447c85e30522528481341bfa49e047423d9250832b06fc1c3411da4a204740b2c165236504760ca817b24a205a47be80f5023a492401e9031119a054c89281dd249e347c92594e700f204543c08545022e20849298b4d0976189c38881fb0ab245bc78f892b035e49342659026832b493c928817b02d23df407a833922de07a40ca878110424d9c28f85270e42494c27f924d249612ec6fc4195823a492492881691efa00f40ca807883d30474924925102d23df401e81ab03d10ce608e924924a205a47be803d035606fc0f4d02703d2027c3c894c5032a23e20f4c17b097612f419c8b55091649320cac11d02f6539c4cf924e823b49440ca924b03d2493c262924d07de136481384d709aa12ec0a9912502d23df42ab811d00b238cc71a83cf24a6151408a846124aa1c643a5813d035607044e3916e879f493c0bd936683d3147c92741e39efa136481384c5249a0cfc230925509e20fbc0f18d0d0891078e7be80f1006e12ec02c8829295a027c0d581af1b7245ba08ec9a503c6065492584091c6638d4928855702d23df40f4811d0bda17bc92a829108c210620f4c71724aa11843d6824524ad078e7198e3503c5065602c8e331c6a2e5c0ca891127be078e2eb811d0e0e40c20cac05907ea10ac5cb858712da04e402c83f5006a494402c8b9707ea10ac03f81ab079e45bc518816902a6059492981e31efa44948d980f50b8206544d893df0aae1c1c3ce41958f2603d40308089097605ec8ff83d7125e0654813923b24ae1364743832303d20be410143cf80b22e5c1fa842b0d02024408d83cf0e4e01645cb83f508561a042c381bf0ecd0fce0bd84fd0a490f162808524870f54e48b7433f893623e217ecded249505860b091b285ef05bc92842f38912494216dc5c524a10b663499256859f491c16d9238857f05a4928424987a245ba123c15324a10886a6288f882f705ec92741f383663574755419b82ba44920bdc109247505c60f081df24a6251c923416d81c2054c8924155870a48e20a6c6ef1181049e6d08d9f0e9502a632f80a881ff1bdc3b540e383aa0a7470c40df887e2a7401a40cf95de36dc332914e818707fc31340a98d021c2437a872911c631942eb842715821ba400b82470fbd02569948ab280471b747118683004617dc210809509b230bc24f40958e6a0254041877f01ae1a7c17940958152003c33083470349008e39986830046025416785f305b2033c27640958e56008c6dd87350dc21b7436a86df0d0624d4210891f012a0bdc0aa80a9898a127a04ac4d9093d008e36e8e230e6a01fc341802305ea4d3424c84d91b32127a011c7350e661ca436e86d500fe1a0c2f98e39012a02a41798da309da0fcc9ca84fd021220143fe87e501da008c3c287d906161edc31c876f0c160dc4a4840a980fe02a4061849f091a3b8a061d4a1019d025634187330be601fc39480e9012a00c47e28def2942033c27140958d061ccc2f98e3900fe2eb404a94a10186033e40282a8818717cc06183e901be31f42f9863b0e5212ec2f0849f185e020422d8acf18ca244c32080ce81bf03542f4848d093d030e39481f303ea07c4007824f04421b5400783fd0dc20d7c394817102da1abc2478990812b039c2f987350e6601fc25d868305e6368c27683f3092e20143fe878f10561f743c287d900ce13e402182ff11921ed49af81a480ff1bdc1ce80b100fe025477085650236030c314831f12622b1c6528c5d01ce03a425a82bf147d030e04a8ee1073a159408d809100fe02c4061821729e209b41358bad0fae0cec23c8d6d21ca4f42061c0c30e5e0254770839d0aca046c04880b10dee037c5d6841f08f21d6c82683871f124db206fc0951dc20e742b2811b012201fc23780e3228e0f3c0a6841f006a0acc06f40e388de0c1c1ce80950aca030c397807f0dee06744fe814281871cbc04a8ee1073a159408d80910dee1b6436b8e2301860cfc0a687130842107c202866e81bf0cec9e840c381860254770839d0aca046c04880b1175a107c23c875b01be3e249e840df812a3b841ce8565023602445d683810e2602c423c80c300fe065c1e2876281871b5c71186db012a3b841ce85650236024403f80b1042e53c41358bad06761f5c23c8d6d16ba4f4204ac07f0162) (ReplayFast.packedGroup 6 0x42bc0279249008a000c9268015224a018c7be8091022e492ca738190822f0be40bd84ff1a3e115c08a802d08c6359492a92470c320c1492b4091808642bc0279249008a000c926813509e6116c03c8781104e351c925807d88e24942031c07d002b000c926804f2492010c85781351d56018c7be8015204e30bc02190af021e000c92684f308b611d40df924a80c74e2c3c394550f9e030417c8043215e013c9248045026a07840bd807100f2539c22d84ff0a4e169c0318214809f04d40f08043215e05c40489125022e3aaca2a87cf009e0be40608178809f04d40489125022e010c857810f009e116c001924d09e60784046814701ea48ec3bf8f7c822f151417e4091809e116c0b88003249a04d427981e1011a38cc9ec8f7d00c203d408b916f03ee06bc92a92511bda0484925855907de3ce44618091152e2eac2d3858b290e1124300866f0e3218dc28f4091812205ec17c80ed0a06495c18282ff02aa491a090cded24964f6408b916f040a0484001924d009e4f647be80f500c2116c0b8813509e607840468a9727f2169ca0f892b0976147a090c12103ee0244021817b05f203b42819257060a0bfc91d9247247235b41c293f3073600144ff41af88c20bf208bcf7d01ea010c857806102e2000c926813509e60784046855d07521eec08b82030f960be40bcc20f00c70f046b6923a809f05c4928817922de024402781f700c6063e0ae8f7c80c7000c926813509e6078402190af02f6018401c80f500f21e043c38827104201dc3e882f9042203b428184ff24ae492c1f783ab1b26162c34d84a8809f04d402190af224a013c7be803901ea01e43c080e105f9013e0bc925108f60814001924d00c6409c26c804f022905e692881350006493402190af022215741e883a91efa1ee4a2a815d224a1e2417e4171808642bc0d581b3105e409a0b6c4bd0e3504d6928813524a5059607980f5124a409a09ac17b249e140409a81650a4d04d60d7813482cb16d4927413588b6000c9268135249613c4033808d008642bc0bd9249249e140424484871efa495407a8db12a9e0084302878102e220dc17c80ed03f607fc8b79125035a063a09ac17b026a493a0b0c6550b3504d628585b51a4d000e928924f1a5a04d481380032366010c85781b3249e05e4924804524a2059425d81611efa539c19c4135826a132c9274135a49e000c8d9816524a1000e928817b0006409c92784fd099604d2028c5591bdd000e0bc925102de000c22d881129cd000e021925102f242bc001916f036205bc7be9249008a0ce425d816c8007021c9288043215e0564892810f0006494c0f5924f06de0be40e0924b162215140a380f100a107066969250837f1e242a287b31062351a0bcd24f24a213f423d8178835f11ec92741a38b7a14920cdc043215e07c40fb82492365064624d807882f313140b28459236505b60bd924f24a213f409ac5c50a49018e02190af224a077400a80630976320c134878d0b4e20847c0892b119e492a031d125002a077402190af040a013c92484bd04d249442d38489007d013e89280431bda05e4925823f144100fe0bd8d13169a289a00ac1dd008642bc0878063036603cc01f808d02f638c475581f30f564e2c2d394ad0f4a320c09a84bb097a4924027847f08562d341f4925304be00520b0c4bb092e131426581612492409c3c88793295a021c07994550fa206448b789f302d9064602190af022210c40c890332a72066a0b6c16d03f615bc6ec41959d5644920b6d24b00ce010c857817b24a62c440f0811327f2324c17c912503ee122a0b2c4fd02f605947be84890a45059627e8043215e05ec07a81650f0e1f440b681ab0366409c05a801f096505b627e817b0a4a169c2da821103c2494a0b2c0f5008642bc01c84fd02f601e422d852282c3010c85784bb0996320c813411d89c210a2089c54500fb066c928405182de3df2021d25100fa044c08e80510086492402c83f5172e395c2c18681150d010e0b0817b00fa05a47be811d204e00dc078808700c2044c2d38e331c6a493c2e285b509fe46cc92981e102ca493427983ed097a05b48b78091035e25c4021883b0e9a53140ca87a280870f049268043094615640d18cab247506be078803702da45bc04881e100c205ec7198e350f9e1f2ca6293fb032b553c17c925501da197491d416d835e299a0b2c11300a220420b0d24f058205ec03e804302d23df408e9027006e044c2d38e330b8a16fc2da85c309fe11c48d99253039e078431f8e2d035e45bc4088d1f02360ffc0d3411d82f601f40218e331c6a443c17d8685249e0dfc172923a8227493c028924b00fa010c0b485c50b6a46cc92981132492054c2a991250a8a078c4c9411380fa17148d985b524a605a47be80f52496117c01e807902da1e02028c55100f9010e02190270392014403e924f1c6638d491d925114920dfa021d24f022645bc0e0811d23660afc7be80f10086492403e81ab0b4e05ec7198e3524a211ec2da837f24a6135c0f08ded0852084492585e10be217d43e7852324aa43a414888750a06181427b4113823a46cc15f8f7d006e03c40219249012e01f42c281ab0b4e05ec0c0843103a61f3c3e6873d298a5154a5688f9013e116c25d924f022626a42e5411380fa16d472b925302a60fd4892924b0226))))) (q (q (q (ReplayFast.packedGroup 6 0x31e203ec07d033a065c72741af8efa45420d6c65f117d068e4e780b28337418c05941918ada228a0c7c68305e905ee1c08b08817743a461480bb159e05ea05dc18f017630a43f48b94817706440d1819b02f61c1c32f80bb06420dac94b41a382f61a0c0c888e311ca197c383819b180602ec1b58477252e28cc5b5880f107906460c8819b8336300a0c7cc03031e066e32c8aea831f2e5412d817b031e30942eb8aeb04c22d6c5d290e91851065686c871f21f10646612818f984e02cc3788ada82f7308c5ca844115d502ee9dc8c1306da1554601817b01763094427888901a6309a05dc0b30a5a14ec09680ba82f72e5460180b302f62baa05dcc13277615546018aeb06da02cc5ca817b184a10ec382818f077202ec2c486731a62189c46b90d70812103c209813112ba30246118a7b1bd2020a05dc18f076e0ee4384875f18264eec2aa8c0315d60db40598b9502f6309421d86f50322089440a80bb25c6164460c896f0d1e0b9ca0240bb88ae115435080d9003e0ffc04181a5017506466098c03184a10ec53d81311b22435c86d93df05e2164447484071831063e60993bb0aaa300c575836d01662e540bd8c2508761d7c1a488bf14f604c486b89551a62387a0bdc75f077a533c611863b0a8d05e6766845f1d6d05c6346829e82db189414f41658b06145a0aac5d72b4a04d4126414782621c0209bc40f022904d665685f882430b7c0118510822f1a842fe41138bb217f2088cceb244103c62cf8e1480fb074c18080fd00f9038e2b8883881c31bdc3aa40c182622afa05ac587073a02c407182168167297c5e24091816632e43798091299a128431d8623197502ce2208b1e812343a465f4079874e1a34031c7031bf9012656b8263169d010e024804313d22b4a021c59f00923b74765872d266a25a4021881f0fea200414e89d126920f1c166834306620e840d98389072e013e5588ac280933b2c74e404395fa2e8c2208c54807f1d1c39c8543151900e6348868d1689005606b830d16a5000e9288015000611c49274015a49e00e400a91b302f61dd49284039800613fc9274003802a46cc001815924a1000e01f8002805b0e1463b4003a24a492c001924d008642bc7be8039009e00b402483aa805b013c02190af1efa00e40169125021e000c926924b07de13c403380152366023422d924f08c2494492a823524ae018c92981eb0f12346c3d587b30466507c41884a50892536c34d814701e248ec81382d32141018e00a88692365013e0318f7d005a44949258015236615149299251009e116c434924e809f493c92580152366000c9269351009e156426c892b204e088441d4063808642bc892810f0006493492584f1002a46cc92494e7037e494c0fa92510b72189c927404f802a46cc2dc817b078900b602190af224a043c001924d249613c400a91b302f612ec927802d249200fca7381bf24a614040d14049905a20c49c5878b083a324a01fc01505ee46ca016d24f097600548d9925108f635f200ad24f026a0784001924d008642bc0279249008a0054928802d08b612242388f7d249603d403c94c5175500b69288015009e492409a81e10006493402190af005a00fc81380f3097a320c08987910f1a162ca2a80771d5601840c79124807f494400a804f026a0784001924d008642bc01f924b02ca2eac0249455012100fe01f80b324a1012600a8043215e013c9248045026a0784001924d02ca2eaca4394c500c500b601f802d24a20054001924d009e49241f68043215e011409a84f303c202d481380b3249605945d58049290e5314a0f84a3081e018e03c83ab00c63df2059c00302f638cc71a80b2816b0fb425e8c83170e128a059cd1f07fe007c01884ff00fa4f6c26d83d30e7a07140d38e2d016501f626e81cf1d21012600a8003249a04d427981e1011a019c0b293f8807f00b49288003249a013c92483ed026a010c857916f0aba0ea43dc87bd28aa1d3419b84bb097a103c81383d11efa05742a68b47224a0a0c01f9538805b010c857804f2492011409a8003249a01248b78111035a15740168136809349440279249026a0784001924d008642bc7198e350182169c0899027016a03d47be923b009229241bf82e500f902d60609251016a44940ae80e0822712f413440e1a4a216fc2d38015008642bc0279249008a000c926813509e607842c4808d1efa018454b948d0356531479c80790ae6539c2998d1e816b494406085bf0b86169c00a8043215e013c92480450006493409a84f303c202340bd8e33021e3cbc0b681470356409c2a2924b1a3e00c400f83ff034e02d428b80b28183494400a8003249a013c92483ed008642bc022813509e60784046817b0a3e149c25d84ff2496019c0b2948d28aa209420b8091a9ce0574089819480fb0714a71402d8f4e0ea200ac17b002a00b47be82f300c633fc9254063822604d2016c0c1008642bc0279249008a000c926813509e600b422d80790f0201f49258db101c24944892848700c6495491d802100521812016c071009e49247198e35005a118ca73925509fe115c30c861d24ae0f6418282ff059d00b6027807105f2010c9248135040a05ec048924b09fe347c01680ed00c605d2048c0c105f2000c92684f31b62180435382d880c7000c92681f70b66066a00ac0c10086) (ReplayFast.packedGroup 6 0x1604133819d02ee08ec0e9900705660ac413485eb06ca04ec257938684d316041ce819d03a612ac1b2426784ce01fc4e2891b0112022c4cb837909cd099e2c0819f073a0224043808b050609a48038dc32016099c15f4269850609a4044808b017602cc73686f11a1509be4d583a71305097e4bb8a7112a1067e12f80b104de28340cf859113f509be046826f13b234ec4ef425f84be02c42c0829105690afe1d3897c856b0224045918105a6461a148c721061e3362141c089011625dc1bc895084bf0224046808b0506067412f89af144602ec33e94771cd9097e0ce80b104ce097a0cfc08913b6288c0cf8a0c850702241418a23141a1a345c489fa850702c412f826f811a021c2608247108221744e0426984be0674133c089011a021c04584c1108252e412389971cda26e212fc089011a022c4d189df0cfa34ec44b89d9101a0674736897c84933e247ca93d0847f021c04589368283202425382c8800300040a081f18aa64eea0abcc7d079905060a0823f120d050652189730282055c51b8e0d112e203453883b11339055e0ab80010ec20224046808b12622ff450d41579296290c4998973010e022c13081570fda0b2a0abc08d011623820a0c973000216140458141133a1cac0ab80e1126628dc32882651532290a0abc141133a0004009822d0ec2022404680870116252c4998261058a055c3f686c70656217450e8df5060e286c6c183b30ad105065388809026f2234045808d0cfa290a05ecdf113e10006124825f0002282412f8249000204dc0468089143627c46f8885f10de219c3e483c1017a031404387031092208c0a889731c4e050209bc24904be000450d858b14110006485813712c24eec4f38555139227dc1b6875f0dea021c045859b03e2163c83b89d91016236453894fb130e0e841c990a307be206447e8131000242fa09bd3bb121615541b6875f0dea0224046808704ce219c3e4880d04d229c4137828313ca3b147138137214623ea141c36d0ebe4eec2aa826710ce2034538826f0726217c4378089145a310a134c26710c22164426895f12ae256c298858b214a4efc134896684df099c4308859109a25fc4c1897b0a5e162c85293bf131a09a61de89ea84cf02240468df12646279212fc249145228344fd8531011202342b38bb910ce203453881fd0175092612f8248826f04dc4eb425f83fa1d7c37a825f12fe253c04480871b56242c4b788ec84bf1d7c37a826304be2ee2131c08901160de212fc8df12be25bc04c88ea849302340458973148609244ce8a71049b28ec4044249847e14f44834247811a021c0458e51098108fe4b989f10112021c6d54227876e185208fc11f17710846058860d1901083e084851f0d0a1832104c1a527ce020a103c8111a3e13920f2c0d72a5904ce132826116d10126099804917a504ce1328132837b135c28f413384c22dca08fd505017500a619d802881bb3cd47d540998b1e284c09984bb053e1a5c34a85a70e06163c0de81e50b3635042ac80990412081c08f85a303f607fc6f080dd1b7d047e283850b1da63afc046806707de047a04cc5a703ca166c2ac81330976350435d829f0d2e1a54381858f037a16b4701886f10e221b41ee87c11086216499485070a16384c3ac8ed31d7e0eb403383ef095220ec3a694550f4602644cc854a83cb04cc25d829f0d2e1a5434885a70e06163c0de8ee50a3e116c0f28e070b5a24f443784ff09fa217c7648edb0d3a0fbca068d9283cb169c28f845b0412081c10784ff09fa3b2476d83ef011a0792107d4031ce506f63468a15041e35040de8eec841f3bec3878ee48267084411381330422271415a82e9196904ce11f86ef0b1e1c0c50a868d0266083c1748cca841f08fc377872d1002163c3818a150d1a52a41d3820f09ce0ba461e8ae10882099c4ca423f8422089c661852d0df2139a113c58f0e061a344e28a148443110403e4211841e04cc2c785ab02e216a443793c504221a042738e67132a096c4728cc684234f142738e671995083e1088e8b041d08562aa93ba8423163c2d4886f278a2fb451a8bba841f08440d5820f02e230e2107c4a1041d084609982e91919083e107858f0b5616a443793c5177a399c644420f8b562a6a101c39d0e8a3c920dac68d19f5026604c8209036907de1b481a483eb09844b441618b0a204a037c50f02c1004639c806f0021073e36881ce83e70fe421741f1881e392a0e4c6d7039107ae2ef862c83d30e7453741e383f20e0a090c6cd18fa1cc439a87330e5e317413782e1197a07e43948b3f04ea04846b941dd82ce21fa0e7c6df0a29072636784468383272c3ab414f890a281a0a6c05b0ac502561b68553092501f60e48b07022a2b5403e8ae50de6073c0e089a10e06025457983a7295102563af839b06da2a4a03ec1cf03821cac1cb80950b0a22042db8d2f044e140403e4095822a268438181cf15aa1bcc0e081fd06d607742cd809506424a5204ac1cf15aa1bcc08a87031342053c57f81dd160a01fc0d8814d012a2c320a7cad5022a268438186f3039e053c58281dd80d20e84a54414f83820dac08a89a10ab2166c25d851f25dd03fe1cb872b029e03fc0d841cf949a2c0408a88af15a9072672f81c1a1d22c3a011c72f004506fe379877104c23c320d8c2d118fe318472f811505d2)) (q (ReplayFast.packedGroup 6 0x4de00093f88247000441b411b80021db2074c683004622ea072c38513fd031e1e484111511031637986591d39026e130809a817b0ef439c88e4816b33b40c28c4e814b0e5c440408da4e20b0c904408b954a2b8a044c7091e51021e58e8441196102161cc818e80b308b42c287611e0e08ac29a402d8162378a008c2730d8e1be2006c12d0169002e3248c1c801351ac7524001a1d2002c0088001001600243e1884d12a2269c74189aa80170024006800b005a250470087c7103a0baa005c0090016021c04582c90fe61f1c70080570de608fa02bce5f17710026006800911ce23dc378823e802300240008089010e23bc0088950805b397c005400d805a015c02c800d01662834044808d010e37c443387c91c4e2ee202bc00d011202340458057112a219404280a517fa0034046808b1b7a283a052c00d00161d7402b8895108e225c406800902ae0004044808b014a26b47368e13130e27641ca8b50814b015c44a8865110a022404685670d76230202bc00d011a022c02b867d010b02240468a171a3a281202bc85d1232015c4f6405980120234045805910c6223433e890280b3003400488fd0112023468e88fa805b002402c89030012003401688fc80b30034044808d00b238043df87c910ba3914487896080b300340008089011a021c4a889ad1c8a219c3e48010805b023469d40119c4e269a006c00d001202340458011005a240c1268058805b0224046808b005a38043e287bf111a52e433e8e6d132d00b6000828280230034016801080b300240008089011623b473688ee805b0234045867d112e2034016800104bd00b6046808b0cfa225c406800b011239b472f80ba8023000400680090112021c0458903132e26e4736880b0f8e06dc273400d801600240ab8395001a00440168059144615f44858f6680b30234045867d112a211c709800b1cbe276a016c059048e00b44794059920627e44ef402d811a022c70087c50f9222340164011801a00044dc824713450036000808d011600344dc867d111a10cc4a8400d801615fc0048157072a1a147b38011001a240c511820b1c021f2443b85ac802315fc005800902ae0e543428f67001a288c2c78a04801b0234045867d0d1a223c603400b9486023404589490de625ca004c00b094e002475289f0801700240058e691295002e0048089010e022c0068011033a290c0059007047623743469012801700240068011001606ac2e980850156029407285970b3203b415890e48023002450d8011026e218a006c009001a267202bc6f1118100460048089011a02f2005c00912e628a40058a1b0de64d0404487e11411002e004808d0116290c0058817111e19f2005c009001a267403483a10016252c00089bd12e61934096813b01ca1624206400d8012098c4b9400b801202240458973001626743fb82611265002e16080268013000472f800b0012009a005c70900160024046808b001a0e841b5927b107e0d7412a82b7251d0036044808d001a0dac8c8400d811a022c00685931f0649da006c08d06d64b1a005c00d0b12002414180570012002c41f800d0a0e016440b801107850166043808b0fde0b22008c3a10836215a005c00d06e60224045800a801b022c006801106d649fa02bc089011624ec49c89dd0e0624fa008c009002225042c7893e8023004405d858f13050046008808901160ddc40484a71cd100b633f86b90e590046004826f0b1e0042006c00d00121bd4a7a82490ae21c242d2400d801200b43cc8009005a20fc0448087153e0af4075803304ae1f9c4f588b900ae031c02c80c50c16003480240c7999202248c540c5907e022402c860b22ed016613c80890ea6466202bd1a722f2182c8d1402d8112022c4628721230100460448087011626bc05d8941028239b2005c36b22f9002602c819f00ae08ec043808d011640fc008800920ce2ddc2894009811a015c043819f001241ec01682688013067c043808d00ae004411d86fd20ce01640bb88c31ffe00b483c826f0a8a41c40048087011a022c3bc903e8013021c046800b0012031406386010c5640bc14387db2716530202cc1770022067c02b823b011a021c045903f01d603a40c34057802205dc02b80eb01d214241df80590245015e016801102ee067c02b8123118a058c043808b0dfa40ec0cb94f10676046a0cbc08b010e23144618ffb2086171c4f0854504dd046e9e880310236361477084b082c7039c0f34123833e2314043808b1ace00440bb86f50246164c0f194f10e122a42091c087033e022c822802d20861d4c81d4057802205dc7a480571c7e0166124802d033e0224043901120261d4c8054057802205dc7c4402d82ee166a008c2670022065c10c85c88023067c133839d0b0e00442e481d50112021c0b190088023099c37a8637033e021c0458011070a40e438e9040802322b40cc819f02ee099c016807f0b0e048c00880d70a92085c240827508460842008c199033e05dc133839d0dea18dc091805719021f5c52280590021015e0428199068200b42c384c509fa0aac107846f00ae3d643d890e0805b048c042808d010e022ca55903f04760acc1588197005a53ac585906720f64d5c134c75320f1099e0cf808d010e099c1b5905c84cf05dc15c84b7080643820bbc19f073a021404480870116) (q (ReplayFast.packedGroup 6 0x32c465189450b5632ca003c1030b6a35ba000c0011cd6001c00a86f70dea0abc2388019003e0c5ca75401f88e2005431d86f70d9e1b2c37a862f0c79006600a863b0dee1b3c36586f501a900560038001002a121c73b4015a06a000473b4007800239ba002cb25082a2c62000c04300561bdc37a86710002006403e80291dd50006000802b0dee1bd4002866d000e353c77a81731d250016027800100561bdc36786cb0dea18c484a8005055e353a002c1010106007c065400180de00ac047810909fe148c015806f011e40d427f8f2b0212006436786cb00020c8caaf801480031bdc037802b011e347c2b590350dea20440058ded0126155c1578e290e821cfc54380051cb608dc2e28e0b01ea16d477c81e11dbe13cc01e83e9003e00c427f80610e861cdc3ad813d024e396c749815f1b8e043c08d800111060be43548efe811f013c01586f70dea0abc775406f80de3b04037802b00161bdc37a84610ce23baa037c0710056002c3a086f70e861cdc37a873f206a023c21484d9097601bc0218e931dea155c2da85c50b4e05ac77c8e0b2006049a047c071011e05e2049ceb108c63bd201ec03d0076386a047c08f04ba34f2047c45d08c234e2037cd7f1ae2118468a404f805640d2021c02b0dee1bd4157402b8086006600c80930056023c6ca94488087010c31d86eb1d39010e22d87410dee1d0c37a873f008643a404d80d90202041408480fb092a124420480a900de0b0407480f120d2274c31e8edd07ee028c380814703d637bc6da812d009e346447f406f8dee1bd4138859f014a34946f5816b02be01ba074c7410e861cdc39f8d4f1c1635fc74988b302d606cc09340d58c6a18f204dc0d500fa035487480430e821bdc37a86d10c7a425404d85030a12143c45b857318563b9a04dc0d521d2026a06ad0e901d1026e3a1873706ce029418e83a5044e087c1f0407d86ce3a4a021d0e900861bdc37a844d00f9010e02180a90135013e37b86f5009d026e04d831b01da0ee410f87430e6e543204dc6f70d9e1b2c37a955f04860c8c04d80150c7902a637b86f501aa0364084831d0152167c712404388b61bdc37a873f16d603a4080810901f603c480683fd09760e442048dd7008603fc1608d4f122a35fa07fc6f50dee010c76e89d30582051c52040f18e821cfc27486f50dee010c1608eeb1dba274c0788d451daa35dc25e8147116503c637b86f50f3d03a65b5833b0dee1b3c36586f501da005403ec63d00f902a637b9471074a09c2052c6f70dea09c4078409b8dee1bd4307407d8dea091423e8efe80df36a40dd8d8880b70e9c59a405782d205bc6178926801703a472f800b03620c44005805701362e9a02bc2210361002e02b80e900b61c2400584a111c6197c1b580890e221e742ea828b252a2dac68486a91e31016e074836b01d201f4005805711c6239432f85d7077a016c39d82a70152453c6b593991cba182478c806f0381015e02b8c7b18c6026e174811480fb03fc03e81b104422ee45cd820b014901f607f81b101d207f403e84411772026c5c840ff836201f4566800b01d21bd42208a6901fe1d7c4b740ff8ca22e6c13b8b9106620e5c0ce9393053a259427340c78852031c28f855e814b0f1c5f688168137026408a40798e5602940134057959a2b4403e400b8016044404d8b9b00f21ce407486f50d0203fc2398a69030a015a005c09b00161a0c27381b108e61a340db9474801701e4198809b0e8e1ce407484e70d0e1a3403e800b035a2eba03cc09b02222e6c5c884e700f2045204dc2210362044404d8c370e8e1ce439887450a222d7c074868d00fa12e45fc8331001606b461a409b81d208840d887390d021bcc396881f00fa09dc1e383c3040a0e840ea8ad1013606b462d41d581d21c243a387390e621d142888b5906d6365a04dc6f30e8e1d143b893ab1152129c1308d8b058e026c166892106560a7404b812d0712075c53a41b78ca201f2088c1110d0611cc074819fa3365332088c0e9299a18ec1b4873902220ef43d682451d2a51d2088c0e9299a18ec1b493bb0e8e1ce40d882710a3a04540cf83df07c2090c08283e51ab60444912419f87421c0c7db84e704722d9a074d0e901d1058644888d520a20d8a074cbb3233e3212009c0230ec224c40b08013065203a2046c08d208d06661cd8229274e029ca958438831f163413f40df8e662622067c19706d6063c067825b17aa06646228969182a0e5415683a10e1224141988610819f2f5437981b7191e063c0cf8cdd0d06280c65480cf03aa2abc1ce836b03c617fc7ab84090dba1b5c2ec84510e463a944458cd70e76211443785af213a12fc1028cd1092e19a406f41e394ee2f520eac1b7191e32a45ea819f19ba04c40ea8665022a103c38041d597aa063c0cf8cdd0d0617fc2048146836f2f540cf8cdd031e01fc55780111951067e5ea84411659063e5ea818f19ba2dd411c818f033e33720d7c6650d79063e5ba81af031e2c0a0d7cb2d159e04540628bd48333065c2168198833f194459641999952338c0d78ea4831f063c5ea4197a1d22c0a0c7c7e904c22cb20c3c17121d230fa0b8ce5f016630f40b88c3a82ef437c363844282c709ac32d40238b06008c07040178662250c1c68033002d055e37b898e80030004a19414180021d9209dc0010f45) (ReplayFast.packedGroup 6 0x1bc467e8ebd1425046e8748b48822b43a41c983b106ce365c38581139606139c5a486f315a104462208b48821b07d45a440f38d02107c08940c58e560cc401640b1947a2ab2057c68d093a4cbc3618678813b399c2734095985e1d2400b88ff02024cea047c68509d202bc271406d818a002202cc5730011013e8308a728033103c00540058e5e2054027872900120e6c11280590162001403680191132093c24f406d87360894399800503a2059c0b48e8e800b0e6c027822500b202c436e8731002653bca34806d185e085450f83671c2e37140028e8080db51a4a778729003205d43fc836d21d230aa02cc7330e621cac47f8c5d03a5013e399839b044a013c3978814809f0b8409081d28083523c11340198e522f8450c4013812a18cc0098019008243a40be4041802618cc00c84290ec2025411685850b4e0b041cd81ab07820abc33891e91d7201b402787cd295a01646f1906f01e602740208037244e07747dc405985ce4a9a009c6330ec2523c2c2868301c201fc498808f00b2004c05583670411001687480f520ea09940024105aaba002207fc6f3118103d6680868d180e42d466240f18262185a076c39521ca0bba074d2d725a215748c640178e8a2802006c9952a0a096c00640018002005a06fc00101bd0356000819081a7000409240cb800234da064c001158d031e0008252818b00044b740b580021b4a054c00127110296000892c814700043cd40a180020d6204dc0010285024e0008636812300041ec408f80020dea043c001037101f6000832e80df000480c4063800238b2027c0012721012e00084008087000453f403180021d2a016c0010dd1009e54384ff2151007e2bf8008803300042c2822d0ec20e643428019005a0c7c05885c90da6236c62e827511fd00564ae800a8013005437980090062009ca66863b0c45005600a8009003e009c1cd875f0062533431d8369001611ac74f83a1114a07b41f088731c5e2ee2018c009004e533431d80310cbe17ec5ef4031804e00240188bdd0de6067a018c001002a002400f80270086533431d83690ebe1a8c0fe839b001600c401e804b07ce28e406385e5010d012e01382250029010e1b4875f27760e6c0fb804b02de4fa41f0403d80020da43af86a3044a08f2018c2710cee00c4013800906d200543af86a303fa00f4050853501f61a9201ec009004e0da400f851f243d00c633b8009004e0da470b81fd002a1d7c351839b0b0e06647568225007d009e01380091cbe311c0188c4b0b563102018c027003e002c00480311892197c57a86591cbe0dac0448c470e222e3497d4031804e2d8a00fc00900622bc40138c41003e311c14f80270d1a313200fc009003e00c600480430a9e4eec0138c41007a2bd4004854f2776009c5ce83bb18961744381801504ca190c348842505c623c42f38b6110f221f42a0839d0d9200c2021c03d004e002410a836b1882311c2648af50b1e1094625403d804e002410a8c48804f00f4013800917ba013c0378027007a2f740048bc300c6010c5ef840f0cbe175c8448bb680df1024021c027007a2f74004804f0086009c346803d17ba018c5ef85d700122f0c56c86590d6222744539507103e200c5c982dd21c1018e0138043007a2f7456c80090e12192434586b1113e226c443932900c6034c5e740638012002c0d7834e8087009c273403d804e2b6464a8625004f009c004803d0c76193c150800a807b009c5f694f88053191c00540278012397c013803d008600a4005801500fe147c004836b002a01fc379800900c618ec32f9145048a33cc34892f280c74bc432c8b1d16262dbc593404f959e002a021c04300021cbc39c800906d62dec384859b16e2064c2d592f516fa1c640aa404380120dac5bd83bd16e216ac5be403d99d21bcc460932919de3d8466740278086009c00a8b3304c2192c60d8397066200f2013c027001600a65678008804f009c32c86f31662422c59340278de6087401482c107820054190929f074e009c02740298582002431d86650016133c01483a7009f031457440439cbe002201ec2610de61f8a018cc49189a2fec346833102c100268748008805752b409b400999ea1a340048cb68053009c00ad0e900522af400a8cb70cf61be200ad0e9002a397c5f140299cbe0052012c4130015007e3328024802b00ac00f801500522fec54580991881007e0158029006229b400f8b92806300a4015803114f216c455440318de60612015cbb9005202ec1968ab504e602ca014d0e9005200ac55e870906d60cc4064402b80520e8455d80150d1a2a2c0318aa8805343a400a802917722e740c286f1178500a600a86f3016a1bcc0148185002202ca014c015002205c200cc00102c9005600a90e9003100560fe8e5f002a29b45c98bb9003f02645e740158de6397c10a800b299a18ec0fe801f002a00a455a80bb025e3332014c2150016397c0fe94cd0c761bcc00f8015228a00a443793c500562b2c0188ab909422ada018d507278a04c473393c1182100ae0c7858f1cce3042014ce5f1c3a16a200ac0150121007e44585e5034621bc47a85a880332f8c00c8c21065a2af41398cb68033007c1d88cf517c62af4198810d053a1a3400c86c4803f2ce45c086ed0ee24eac5f18ad116f22c0c1288c20803304c465b401586da)))) (q (q (ReplayFast.packedGroup 6 0x10f42ee806f062601a44d283511706085c0d38911029e18ec4e280790e123f3402d8347068a003c021405b87f203fc342887b00b61364027401788521a141b58e5f1706269438487330e92161c00f84d5099a01a426f801701722dac04340b988521a140fe880701a60c92043c87b1a12063404388ff05323b3c0274089a5c6463c2ae92dc80bf017c9ec802080bf18ec4e28e9c80b7397c1fb84e90e120dac0d2804306620fd41fc85dd0042197c4e284090c76017c38c803101120814434823500b60f5402c863907320e7c04686bf0816066a044c5dd06d605d41aa8fcd00f31a24a3a405b8cbe27141028231122e102c02d405f86d6397c386817f1f9a140c799402186d6397ca66802100be4b9405b8a33252d017e45f873b0e720dac72f802725e100861b581a500f202dc7d58021117e1cec39c836b01125334384812525a64b7c6eb83f508aa2044286805f017213a402a8b9706964e1c14480ef0bae00b40948a25287e0e3c64f40b99a8623942144079917e1cec39c8e5f06d6533403c8027017203ac6b6928c817327d49464027804e147a03cce5f117e147c25d836b1456189c39d87390112049c0978fa51f5e13642628f111f5201e406580cf017215144958f410e9a054c0ac87971e4e320c7af40cb8c06181c7d98003062e1a9a05cc591019d01e628f84c51f5228aca6681a50e1202e437186e50bae177402c80cb08a626945bf81111d9e245c03c40b9886a18d4317828b29d502de978812f1f55006e00d90d4816b4b0c09a92c4815f035402c409da7ba03ca035c21b0ef5013e0a392e880831a445624023a5b604d4973401b9e4e04d486b400d815e1d84117818b0aa201ac011801b001a04b41b38a2f296e22c46d2854d0c89008e3b0822f145e02bc3b0822f03161544011804106ce08bc00d812d296e02e46d289268083006c057806b0082008c0b0809d03ea02d2011c0af00d6008c02786f10ee1013e09886f1275602bc035801b008208bc3b080b704b6013c07a8683136a2b440cb40b7932a28bc05a40af83e2006c020811b0199022e0a0878c803300648314041811604fa00dc12d0ec216146f1822d0736523c00981d10082173407e80af01f61f549e9800f003602dc1a68519061630bc15440fb825a378c3b08585045a0e6c1b3803e808304b41168585073607440208de3028a03ec2a88013073608b42c28761185e054401f83cb10290546a7a881b03061f643f88675000103ee02085b50b6d01061168585073607440fd8de30ec2173c2ce804107c6224c05184dd0c6626ca020cde30b3a03f43b08585045a173c020403f87ce00c407d82e7007d051e977855d2325050e5568a7d157e16c4547400b88ca002a09ec467001504d622f800a80e701cc005407580ea002a097c4610015049e22e800a824b118c00541218876002a08dc659001504562ac853682271564a1341118ab24f42004c575001104362bb800881ff15e400440f18af60022070c4ad00110356299800881a7007454140bf849602fa057c1f90b75025e19a80d28047008c0008ecb1dba4512011c1510d06008c0a180af012e175c000862501e2058c09280d5001210fc13681350526051c31d800b114244ba06ac561028d025e05783950002025c0cb864922a2227444d8331176102be0578729024e301406a857d01c203fa057c125180a008c0a18009024e3a94463888d10ca02ba07fc277025d02be0008625052e02bc1b893388047189406a80230012301454281468047008c0978151180a222c44e81470e064f5c50a83a70b12049c4e18b6d02f503c62eb870b018903560928bb9000242d44698f61028d03366028e9c8177193c00540698e92137c5c182f480b72ee405d82d712d10006089800109ce057c0bb400180b6139c000811501aa0e9c156405b8002016c00484e7022a120c034405b8226016c2ac812080b7139c000811502261bc402d810d111603c41d380d506622274066815f037e046a066c3a1071606046c380cc81e3000408a81130de24d2202dc05b01aa0cc41ca81130de2139c07f885d022216447e590e30549016e08986f1000204541d380f1027a05542c288c10e5a016ca5c8801040a0dd427340f18226000408a83a7031203c4273404fa1d2013a07ad0e901e9022e874808a82c343a43d0415fa1d22aaa0aad0e90ba505468748974828f43a45ec4143a1d22efa09fd0e914b904f68748ac8825f43a45d14127a1d22e62092d0e9179904568748c56822743a46654111a1d2339a086d0e9171d03568748c30817f43a454a40b5a1d22a0204ed0e914e5025e8748ae2801b43a45534001a1d2332c874800d1862000456486f10ee24eac04e400189ce43a4000810d002633f475e8794801b43a4824818107620cc40008009021a0e641b380bf19ce26ec4b187030e160d7c09f81508003139c8748111001a14f4874810d07321a0c05a800d0e52025c2eb84e71dde41241d8870b000203540ab8aab04da0a4c4dd85572201025e8748112801b43a400684e715563d3c618400da1d2332c3788c31012e0434273877111824eaca5c800c812f43a4086858119961bc46188ca1044a139c3b893ab022a025c2618667081203d400c90e90d06139ca6486b2822b04341cc8f7503ad044608880f4821b43a42738b8f022a04346184121a1d2) (q (ReplayFast.packedGroup 6 0x140538009003a009c016801b001a487c000894501961bcc3af827107322a4a006c00d019600d606080b2805b110406540278002007430f80a700120004a678945000a487c3f58194803b000430f80a70012096c00e8001299e251430f800527760654466816908a6037400a86210005007600080cb04ca029c4a28005001a006c00e813101660264606401d800200140658265128a003400d86f321162afa00dc0b10195004600680050d32032a004c0012776002400280cb0022171410286f3081602cc59488af14a9004600093bb001200440b781a500024eec00485c5020e001443485270a3e28ac27f84fd051e135400f811300f1004600093bb0012171408380050022251443485270a3e26dc0b780eb09fe13f4340801b193e014ca15844b0bc605342758079003d006e00093bb0b8a05bc0d2851f0d02041c29380eb02b2251445e828d0e120724356801d066617f406f807c802300049dd80090b8a041c10280cb0de609c40b7852709fe017c01a840b05ad002600081f10002147c00481bd09aa444426c8a2b000a1c24a66801103ee0a3c01e89f50352006c2f68ac1005a09e401381290341006e0d48005134a10f40d08985003500f600080050a3e002426a801103ee0a3ca668709098a13640de8a2b01d6140415d8d8f136e009e000863b000a032c379801b0be617b40468157124e188c4a28a64803718ec2048005134a10f44888ec3124e023453185a114c100469ec80098002147c002875f0012040c29380eb00360f9c00894cc80370e644f740118002203c081852709fa147c2ad8769136e0a3c34280948013000428f8009136e25e41cc8685008207dc7564009800200244a2800501961d7c10981a904e20e8400d803505ae09f40ed804900222c6a00dca8d162a009a004c00909fe25e47508b15151a02a2004c0010e120004020803d1456147c002875f0e4619ac34084eb0c1a13f408486ab04260274028801b0bfa1b8c0e48da50c4e002200dc001000a1d7c1098c01193e006c0d08645007d0106515851f000a131c00f8b150226056c03c403f80824a6201eca2b0a3e001426d84dd0e4203f4054936709fe363c01bc079021900d690e921b026a3dba002c2250009004e21480f925a5001601a80cd01b2147c06c800107361d7c1f38035000a0ca4066880f03564eec1e0803d1f56476482f8037075e004c89f403d800203341cd875f07ce00144078fab00e601d403080350652417c8ec83e1061606ac01e801525a6204405c853f25d254f44aa809f07da000c979878d060613d4410812300ee128c0ec92ef0a16360201ec001006a001406684290be65332009c15303fa27fa002c001011e033401a80550026147c1cd875f07ce0c740f4800507c20c2c04282e7015600fc03681c7039605d404d814900020d4ca668015009600f204dc42b07f60fe405040858002023c066803500aa0e6c3af83e7000a0f84051812d0272029c04282d51f7a070c04d914f100d026e000839b0ebe0f9c02a82d500da023c06680350026147c18e81e9000a0f8418593bb002a533401e871700961b9c04d40858002023c066803500aa004c28f81e907361d7c1f383e10742032c17a80851e6e10a40c081f9074a005430b850d0a0a14fc4ac8c0a814f07f400040a383ae07340ba80e50405023e000839b0ebe0f9c02a831d019a0f849dd8169185e020c06881d70ca60e14101405580021d7c1cd83e107ce0c2c9ea8001019a00d402a842907361d7c1f3896b07c2501c065801525a6204407c853f0266487a02ac0010ebe0e6c1f083e7280e0154000839b0ebe0f9caaf8035019a25ac1f0830b0646251400080cd006a4e648a787af0ebe0e6c1f081fd299a28442229533014601b43398111009d0156000894500020e6c3af83e7048600d4066896b011d00f600a80d31d42013a01ac001042a00043af839b07c20f9c185803d03e22a7c04986c10b0e090c191955f28920c9c02a80a7027203240888271299a19ac2d18259006a038405740d39a62080400a406d80021d7c03640d1985e262a01ec03d0001032e06880cb01a62f4c06c816d177103660f8800081a7128400040d1800203445e08bc90b5607c45dc40d18de2034456f8ad70a5a042c221800d1771034600080d103e20ba45dc40d18de22b4406740cb8002085406540cd842a0002065c0010dde07c45dc805b21162f0205fc13d1cf220ca05cd4cd000101063468040815342b428f408f88ae005203cc07901d1022622a8014810f0004383865f077a1e7442a407b830e082c527404b80021c1c0258115015101e65cf8135011101be2d1805880d7039c9de405b804a016a000c001180a4672034c53b10a6047a005d39b041a0484014800a80b702ec2d0405581b2035c068839b00d62342021c811004e138a007c05b08521a145298707134a01bc007872500f20e741cc89c51222010c02a8e5f00d218e4372892300f6195c6d283a1124e4d2405f407988521a140698042801f2694214868500de1cf43ae80d3001d01be38387230c5e1cf4069843680d336ec214868505162e0c03494cd0fa61cf41774069934a36ec2148b83042e2444342843d081218ec0218055100e0bb445a833b0342249c0a1846d09ce415452d405b885220446f683f5011d010e72f800f885e0fe421486850e12) (ReplayFast.packedGroup 6 0xa2c0288011002a21a428f848b0b0e016408880368037019410c800d00820014010801d012600ec0164007801a01040028021034a002400581750292001c1a980130036147c00a804b0122041403b401b802600140ba800706ae00341a9944b0292052c0048041004200a400e81a51dc2024c138802d00ee017418c81cf0149004e002800d0012010401080290021001e00281750292052c004800d00820084014801d000e073400d8e3b133610a426881f301fe024c26c8012803700240068041000a008401480030a3e1c840618587015a13740218036800f00140ba8149029600240068041004200a400e81a50016001c0e381c50062047400d851f002a20443108613120a1adc088805900d619cc3a883b4803700340208009000a00840148007038e069400e81c5006204740ba944b0292052c5c2809309ba134c1448111002a113c06a806e800f0014004800d00820084014800700230004001400780ca00340ba944b0292052c0208021005200742c38ee10872024c13887470222017427580e1051100160068005000e0214001400780820032002c00d00820024006802f0006233c003810300da149c281800500360044031817700f600d484580b0802300348ef868d02ba022c66f400580e21bbc05d80250166102c059801108820012012c025017d00be03c8081010d009e82c813520b5007e25d804700e204d482c8ea309b613749688037006224ac0e28ece802721ec0094009801a010402680090006036c00f81e51456019c3538627004e00e494c4027801a01040f286a70042147c02f84bb00ce2d2c31d81a5001622f494c943d051a031c27d92710466176c2958027139a0bfc2fe8409098a136429c808d109e541c41a886f027a16a42d7807500e6078423481190cea417200fc009001a010404a4013809e3694088858700b10026026800d0082002c038815d02de30bc0b481c900a61cac198829900a20d841af852b062a09ec99e943d17d60e84a8f802f0066040408a82ed011a0414032801f0026102452583d70d021bec00e8009006214e41be884f00ae543c14d8a468027040c07b801301c64e4a032c00d008201fa029c00d02ba0104005805306be1b8401d806480a70134006804100a601dc0448527001a0104617815d03921ddc04182850cd601f2044c00d0082014c03b85210005020e00680410bfa1a0403f404d801a0104005804d0112057404180810392023c1ad80c500a502260068041011101360068041009a0226010863b01123a7204ac66b0041023e18a942b0e9d022e8eb91db0a8a4452027c04f01e1022612286f1139a3a52021cb97008502160f2851f02de30bc0b493d901090116022928c810b21ac21c407f8a3e000a007cad715ba14b40074049816a3e8a022c1352515009e34881b4801b00349498049008a009c03f40499d1e012497a92ed0ce601ac7a88627040207fc03240498b120914949800300920c2c5f3407f80ce000a01dc0d701d6149c0014009807600244558aa280f71bc4379801080bf1a043354005800a01ea000c05f00010086010800080fb1f4c0004079817a000203bc005144901b6002823080d300145b54067800a28ca032c6ad0001018e002894c80ab215c0004053800a2dda028d0e1000101260028d6c808b240400040418aaa000201fc553000100f60028af6807700140c3402d800a0efa014c65f0001009e3318000803b1c64000401b80122a8200cc009149d005e1b5800080271d1c85e4011801229aa007c02520c5002e384800080070004001855525d9000e002800316d64a42001c00f0016000c043845725be004400a85f3016d004600892908007003c001806500164bb45c1856b04e24b4c9c782c125be00541f5815d02d230bc0b7804d227e436482f91d904ea043c0228d230466022a007c00b001e000404080210cbe18845c18014801f00040408021285603ac22b866b0be60052005c001000a003c05e800b25222dac22b92df0022037405b8013000500460028321058230bc008905e80270004002800f017a4a445b5845725be019c9ad92f309f20c84341833b243e232c184943d048224247d58d8505de0a3493e80ed20be00ec8ec839d005e453c17f81a1097623248c9400b8002003c05e8e890016033c0148adb165d002e000800f017a004c34192ed0aa6005c0598b3d0242002c96f8409022d005e00280130b562b7c57c8b23050214b452c807f00322c5a009c0051415003e0028a0b2522003c82f800500024bb42a983f100d60c2c18689d4801f0004160921f25da00447d58013052a037497880030e3219ac310861b002a10a400b868500c6003a009c0130976212a008d2ed02ba05a40b7913f02564362006c9bf000100260028001030e397c2ca80b2800b00041b48001003607c40048005002202cc29681fd00d10016004801b001a00142d58b22800b000400d801d03fa003400280cb0b5629647338aec803b200448780ca8013000400d8215000a032c5288b1b026207f40048ae72a0a1ffc428853b01961b1c42d840921b2000410a800d000a4eec46681690111006e0008215023617ec065400d8002187c06586f3001a006c00e805b21162c6a00ec001001a00440f88b29054602ca00dc00101960014006894514ae2c8409882a31655003600089450c3e))) (q (ReplayFast.packedGroup 3 0x147c29388bd01fa15ac5c182070089002e03488bd17064a2c09a800309fe4a32000c00d008201d400584ef00d2000c004800d0082001401086210c360d5c0a4814b00ea0184014801d0a3e030c25d8001004601240ef8305027604dc3a694ad1906007c946400b8012003402080050042188430d83570296018401485a30006147c29384bb01fa00040118049004e13ec0ef83050056320a003c005001a0104010801d000e000c28f81e51456024c0164007801a002c003815300120104002802100aa1884009801500ce01147c9400b801200340208005004200a40d2800b02b20864111801b00aa07bc6f380970c42) (q (ReplayFast.packedGroup 2 0x16c0078b2b14ae00f41408b3a800300340208007000201b40014001801a0104000800300ce4712000c00d00820014000800300ce3e4a000c009001a010400280210052001c005862100022334229801500ce0112000c00d0082001401080090052002c0ba80010006019c860400b801a0104001800b00ce) (ReplayFast.packedGroup 0 0x17000200fc0064001801a002400280070082008401480010032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38618 : (runProg 6 (evenMask 217) (s38618,get4 s38618 0) p38618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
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
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h40 h44 h46 h54 h56 h63 h64 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38618 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R Z6912 u40 40),(R u1 Z4 1)⟩,⟨(R u71 Z751 71),(R Z4602 u107 107),(R Z7496 u40 40),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z5524,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6328,Z2613,Z2613⟩⟩,⟨⟨(R u76 Z185 76),Z3782,(R Z7029 u40 40),(R u76 Z185 76)⟩,⟨Z940,Z4977,(R Z7650 u28 28),Z940⟩,⟨Z1858,(R Z5698 u117 117),Z1858,Z1858⟩,⟨(R u126 Z2815 126),(R Z6540 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4104,(R Z7167 u44 44),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R (R Z5128 u84 84) u106 106),(R (R Z7787 u40 40) u44 44),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),(R Z5858 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6712,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z599,(R Z4386 u107 107),(R Z7338 u40 40),Z599⟩,⟨Z1484,Z5290,Z1484,Z1484⟩,⟨(R u126 Z2384 126),Z6100,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3351,(R Z6813 u40 40),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3620,(R Z6954 u40 40),(R u65 Z24 65)⟩,⟨(R u76 Z791 76),(R Z4658 u117 117),(R Z7528 u28 28),(R u76 Z791 76)⟩,⟨Z1750,Z5564,Z1750,Z1750⟩,⟨Z2649,Z6376,Z2649,Z2649⟩⟩,⟨⟨Z270,Z3829,Z7079,Z270⟩,⟨Z1027,(R Z5015 u106 106),(R (R Z7707 u24 24) u40 40),Z1027⟩,⟨Z1888,(R Z5748 u117 117),Z1888,Z1888⟩,⟨(R u63 Z2842 63),(R Z6588 u44 44),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4158 u84 84),(R Z7205 u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5151 u84 84) u106 106),(R Z7850 u44 44),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2078,Z5968,Z2078,Z2078⟩,⟨Z3118,Z6733,Z3118,Z3118⟩⟩,⟨⟨Z646,Z4422,(R Z7379 u44 44),Z646⟩,⟨Z1553,(R (R Z5348 u90 90) u117 117),Z1553,Z1553⟩,⟨(R Z2451 u127 127),Z6164,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3388,(R Z6837 u24 24),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3671,(R Z6978 u44 44),(R u1 Z41 1)⟩,⟨(R u1 Z827 1),(R Z4714 u117 117),(R (R Z7584 u24 24) u44 44),(R u1 Z827 1)⟩,⟨Z1787,(R Z5617 u107 107),Z1787,Z1787⟩,⟨Z2669,Z6428,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z305 7),Z3873,(R (R Z7118 u24 24) u28 28),(R u7 Z305 7)⟩,⟨Z1076,(R Z5038 u117 117),(R Z7732 u24 24),Z1076⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5774 u106 106),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R Z6634 u40 40),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4227,(R Z7254 u28 28),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1312 u28 28),(R Z5178 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2200,Z6006,Z2200,Z2200⟩,⟨(R u126 Z3205 126),(R Z6754 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z684,Z4470,Z7427,Z684⟩,⟨Z1606,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1606,Z1606⟩,⟨Z2495,(R Z6216 u40 40),Z2495,Z2495⟩,⟨Z3452,Z6868,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3737,(R (R Z6997 u28 28) u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨Z875,(R Z4927 u106 106),(R Z7614 u44 44),Z875⟩,⟨Z1828,(R Z5666 u106 106),Z1828,Z1828⟩,⟨Z2695,(R Z6500 u24 24),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z327 71),(R Z3935 u106 106),Z7145,(R u71 Z327 71)⟩,⟨Z1114,(R (R (R Z5084 u84 84) u90 90) u117 117),(R (R Z7750 u28 28) u44 44),Z1114⟩,⟨Z1969,(R Z5805 u107 107),Z1969,Z1969⟩,⟨(R u121 Z2960 121),Z6672,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4283 u90 90),Z7298,(R u76 Z583 76)⟩,⟨(R u91 Z1391 91),Z5239,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6048,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3306 126),Z6785,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4548,Z7454,(R u7 Z714 7)⟩,⟨Z1655,(R (R Z5393 u90 90) u117 117),Z1655,Z1655⟩,⟨Z2560,(R Z6273 u40 40),Z2560,Z2560⟩,⟨Z3512,Z6888,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,(R Z6922 u28 28),(R u1 Z12 1)⟩,⟨Z773,(R Z4615 u107 107),(R (R Z7512 u24 24) u28 28),Z773⟩,⟨Z1712,Z5535,Z1712,Z1712⟩,⟨Z2629,Z6340,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3789,Z7045,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z958 91),(R Z4982 u107 107),Z7686,(R u91 Z958 91)⟩,⟨Z1862,(R Z5712 u106 106),Z1862,Z1862⟩,⟨Z2825,(R (R Z6549 u28 28) u40 40),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z370 71),Z4116,Z7173,(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),(R Z5132 u84 84),(R Z7812 u44 44),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),Z5898,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6716,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z609,Z4392,(R (R Z7349 u24 24) u44 44),Z609⟩,⟨Z1495,Z5296,Z1495,Z1495⟩,⟨Z2401,Z6114,Z2401,Z2401⟩,⟨Z3357,(R Z6819 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,Z6962,(R u65 Z28 65)⟩,⟨Z798,Z4667,(R Z7547 u40 40),Z798⟩,⟨(R Z1759 u106 106),Z5570,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2657,Z6394,Z2657,Z2657⟩⟩,⟨⟨Z289,Z3833,Z7092,Z289⟩,⟨Z1044,(R Z5021 u107 107),(R (R Z7713 u24 24) u40 40),Z1044⟩,⟨Z1897,(R (R Z5756 u106 106) u107 107),Z1897,Z1897⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6600,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4170 u84 84),Z7224,(R u65 Z431 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5158 u84 84) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),Z5978,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6739,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z651,(R Z4434 u107 107),(R Z7400 u24 24),Z651⟩,⟨(R u63 Z1562 63),(R (R Z5354 u90 90) u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6178,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3422,(R Z6842 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R Z6983 u24 24),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),(R (R Z4905 u84 84) u90 90),(R Z7589 u28 28),(R u65 Z843 65)⟩,⟨Z1791,Z5626,Z1791,Z1791⟩,⟨(R u56 Z2673 56),(R Z6452 u24 24),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u7 Z312 7),Z3877,(R Z7122 u24 24),(R u7 Z312 7)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5052 u117 117),(R (R Z7736 u28 28) u40 40),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z1953,(R Z5781 u106 106),Z1953,Z1953⟩,⟨(R (R u57 Z2948 57) u61 61),Z6641,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z4239 u117 117),Z7270,(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1373 91),(R (R Z5188 u84 84) u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2210 u44 44),(R Z6014 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3209 126),(R Z6760 u44 44),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z695,Z4483,(R Z7436 u24 24),Z695⟩,⟨Z1635,(R (R Z5377 u90 90) u106 106),Z1635,Z1635⟩,⟨Z2501,Z6232,Z2501,Z2501⟩,⟨Z3458,(R (R Z6874 u40 40) u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,Z7006,(R u71 (R u65 Z115 65) 71)⟩,⟨Z887,(R Z4940 u90 90),(R Z7629 u44 44),Z887⟩,⟨Z1845,(R Z5672 u107 107),Z1845,Z1845⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6512 u24 24),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4056,Z7150,(R u71 Z331 71)⟩,⟨Z1119,(R Z5107 u84 84),(R (R Z7754 u28 28) u40 40),Z1119⟩,⟨Z1974,Z5817,Z1974,Z1974⟩,⟨(R u121 Z2964 121),(R Z6680 u40 40),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4292 u90 90),Z7313,(R u76 Z587 76)⟩,⟨(R u91 Z1427 91),Z5262,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2321 u61 61),(R Z6060 u24 24),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3319,Z6793,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z722 7),(R Z4566 u106 106),Z7466,(R u7 Z722 7)⟩,⟨Z1659,(R (R Z5399 u90 90) u117 117),Z1659,Z1659⟩,⟨(R Z2585 u54 54),Z6292,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3522,Z6892,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,Z6929,(R u1 Z16 1)⟩,⟨(R Z780 u12 12),Z4630,(R Z7516 u24 24),(R Z780 u12 12)⟩,⟨Z1724,(R Z5551 u107 107),Z1724,Z1724⟩,⟨Z2640,Z6356,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3805,(R Z7058 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z974,Z4986,(R (R (R Z7692 u24 24) u28 28) u40 40),Z974⟩,⟨Z1867,(R (R Z5721 u107 107) u117 117),Z1867,Z1867⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6560 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4128 u84 84) u90 90),(R Z7183 u40 40),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),(R (R Z5138 u84 84) u106 106),(R Z7827 u44 44),(R u71 Z1169 71)⟩,⟨Z2024,Z5942,Z2024,Z2024⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6721 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z621,Z4402,(R Z7356 u28 28),Z621⟩,⟨Z1499,(R Z5328 u90 90),Z1499,Z1499⟩,⟨(R u63 Z2413 63),(R Z6132 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3375,Z6828,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R Z6966 u40 40),(R u65 Z32 65)⟩,⟨Z808,(R Z4679 u117 117),(R Z7559 u40 40),Z808⟩,⟨(R Z1763 u106 106),(R Z5582 u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2661,(R Z6409 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z293,Z3859,Z7100,Z293⟩,⟨Z1051,(R (R Z5025 u107 107) u117 117),(R (R Z7718 u24 24) u40 40),Z1051⟩,⟨Z1919,(R Z5762 u106 106),Z1919,Z1919⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R Z6614 u44 44),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z459,(R Z4182 u84 84),(R (R Z7243 u24 24) u40 40),Z459⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5165 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2095 57),(R Z5988 u24 24),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3197 126),(R Z6743 u40 40),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z657,Z4448,(R Z7412 u24 24),Z657⟩,⟨(R u91 Z1580 91),(R (R Z5359 u90 90) u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2481,(R Z6192 u24 24),Z2481,Z2481⟩,⟨Z3428,(R Z6846 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R (R Z6988 u24 24) u44 44),(R u65 Z66 65)⟩,⟨(R u65 Z851 65),(R (R Z4912 u84 84) u107 107),(R (R Z7593 u28 28) u44 44),(R u65 Z851 65)⟩,⟨(R Z1813 u107 107),Z5632,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2679 56),Z6468,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u71 Z318 71),Z3881,(R Z7127 u24 24),(R u71 Z318 71)⟩,⟨Z1104,(R (R Z5069 u84 84) u117 117),(R Z7742 u28 28),Z1104⟩,⟨Z1957,(R Z5791 u107 107),Z1957,Z1957⟩,⟨(R u121 Z2952 121),Z6652,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4263 u90 90),(R Z7278 u40 40),(R u76 Z574 76)⟩,⟨(R u91 Z1378 91),(R Z5200 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u76 Z2286 76),Z6024,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 Z3230 63),Z6765,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z701,(R Z4498 u117 117),(R Z7442 u24 24),Z701⟩,⟨Z1642,(R (R Z5383 u90 90) u107 107),Z1642,Z1642⟩,⟨(R u57 Z2509 57),Z6248,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3472,(R Z6879 u44 44),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7016,Z141⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4948 u90 90) u117 117),(R (R Z7633 u24 24) u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨Z1849,(R (R Z5676 u107 107) u117 117),Z1849,Z1849⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6520 u24 24) u44 44),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4078,Z7156,(R u7 Z335 7)⟩,⟨Z1125,(R Z5113 u84 84),(R (R Z7761 u28 28) u40 40),Z1125⟩,⟨(R u7 Z1990 7),Z5826,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6689 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4306 u90 90),Z7324,(R u76 Z591 76)⟩,⟨Z1461,(R Z5277 u107 107),Z1461,Z1461⟩,⟨Z2339,Z6074,Z2339,Z2339⟩,⟨Z3323,Z6797,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z736 71),(R Z4583 u106 106),(R Z7474 u40 40),(R u71 Z736 71)⟩,⟨(R u1 Z1677 1),(R Z5406 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2598,Z6304,Z2598,Z2598⟩,⟨Z3531,(R Z6896 u40 40),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,Z6939,(R u65 Z20 65)⟩,⟨(R u76 Z785 76),(R Z4636 u117 117),(R Z7522 u28 28),(R u76 Z785 76)⟩,⟨Z1735,Z5559,Z1735,Z1735⟩,⟨Z2645,Z6368,Z2645,Z2645⟩⟩,⟨⟨Z262,Z3823,Z7066,Z262⟩,⟨(R Z994 u28 28),Z5000,(R (R Z7696 u24 24) u28 28),(R Z994 u28 28)⟩,⟨Z1873,(R Z5734 u117 117),Z1873,Z1873⟩,⟨(R u63 Z2836 63),Z6572,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4147 u84 84),Z7195,(R u1 Z405 1)⟩,⟨(R u71 Z1175 71),(R Z5146 u84 84),(R Z7835 u40 40),(R u71 Z1175 71)⟩,⟨Z2067,Z5958,Z2067,Z2067⟩,⟨Z3114,(R Z6726 u40 40),Z3114,Z3114⟩⟩,⟨⟨Z631,(R Z4408 u117 117),Z7363,Z631⟩,⟨(R u126 Z1541 126),(R Z5338 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2431,Z6144,Z2431,Z2431⟩,⟨Z3382,(R Z6832 u24 24),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R Z6972 u28 28),(R u1 Z37 1)⟩,⟨(R u1 Z819 1),Z4688,(R Z7568 u28 28),(R u1 Z819 1)⟩,⟨Z1768,(R Z5604 u117 117),Z1768,Z1768⟩,⟨Z2665,Z6418,Z2665,Z2665⟩⟩,⟨⟨Z297,Z3863,Z7105,Z297⟩,⟨(R Z1072 u117 117),Z5031,(R (R Z7726 u24 24) u40 40),(R Z1072 u117 117)⟩,⟨(R Z1923 u117 117),(R Z5768 u106 106),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2935 57),Z6624,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4199,(R Z7249 u28 28),(R u76 Z467 76)⟩,⟨(R u121 Z1280 121),(R Z5170 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5998,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3201 126),Z6747,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4455 u117 117),Z7417,(R (R Z678 u30 30) u46 46)⟩,⟨(R u91 Z1585 91),(R Z5366 u90 90),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2487,Z6204,Z2487,Z2487⟩,⟨Z3445,Z6861,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R Z6993 u28 28),(R u65 Z70 65)⟩,⟨Z859,(R Z4916 u84 84),Z7602,Z859⟩,⟨(R Z1817 u107 107),(R Z5654 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2685 56),Z6484,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z322 71),Z3885,(R (R Z7132 u28 28) u40 40),(R u71 Z322 71)⟩,⟨Z1108,(R (R Z5080 u84 84) u90 90),(R Z7746 u28 28),Z1108⟩,⟨Z1963,(R (R Z5798 u107 107) u117 117),Z1963,Z1963⟩,⟨(R u121 Z2956 121),(R Z6660 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4274 u90 90) u106 106),(R Z7289 u44 44),(R u76 Z579 76)⟩,⟨(R u91 Z1386 91),Z5223,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2295,Z6032,Z2295,Z2295⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6775 u44 44),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z705,Z4523,(R (R Z7448 u28 28) u40 40),Z705⟩,⟨Z1650,(R (R Z5388 u90 90) u107 107),Z1650,Z1650⟩,⟨(R u121 Z2541 121),Z6264,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3501,Z6884,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3775,Z7024,(R Z163 u12 12)⟩,⟨(R (R Z916 u84 84) u90 90),Z4971,(R (R Z7639 u24 24) u44 44),(R (R Z916 u84 84) u90 90)⟩,⟨Z1854,Z5687,Z1854,Z1854⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6528 u24 24),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4086 u107 107),(R (R Z7163 u40 40) u44 44),(R u71 Z362 71)⟩,⟨Z1129,(R Z5122 u84 84),(R (R Z7765 u28 28) u44 44),Z1129⟩,⟨(R u7 Z1996 7),Z5841,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,Z6702,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z595 76),Z4374,Z7329,(R u76 Z595 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5283 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2346,(R Z6084 u40 40),Z2346,Z2346⟩,⟨Z3328,Z6806,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z745 71),(R Z4594 u107 107),(R Z7482 u40 40),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z5509,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,Z6318,Z2608,Z2608⟩,⟨Z3564,Z6900,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z6915,(R u1 Z5 1)⟩,⟨Z754,(R Z4604 u107 107),Z7499,Z754⟩,⟨(R u65 Z1703 65),Z5525,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R Z6329 u40 40),Z2619,Z2619⟩⟩,⟨⟨(R Z190 u84 84),Z3783,(R Z7030 u40 40),(R Z190 u84 84)⟩,⟨(R Z941 u27 27),Z4979,Z7659,(R Z941 u27 27)⟩,⟨Z1859,Z5700,Z1859,Z1859⟩,⟨(R u126 Z2816 126),(R Z6542 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4107 u117 117),(R Z7168 u44 44),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),(R (R Z5129 u84 84) u107 107),(R Z7799 u44 44),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),(R Z5864 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6713,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z602,(R Z4387 u107 107),Z7342,Z602⟩,⟨Z1485,Z5292,Z1485,Z1485⟩,⟨(R u126 Z2388 126),Z6104,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3352,Z6816,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3632,Z6959,(R u65 Z25 65)⟩,⟨(R u76 Z795 76),(R Z4659 u117 117),(R Z7529 u28 28),(R u76 Z795 76)⟩,⟨Z1751,Z5566,Z1751,Z1751⟩,⟨Z2651,Z6380,Z2651,Z2651⟩⟩,⟨⟨Z286,Z3830,Z7080,Z286⟩,⟨Z1032,(R Z5016 u106 106),(R (R Z7708 u24 24) u44 44),Z1032⟩,⟨Z1893,(R (R Z5753 u106 106) u107 107),Z1893,Z1893⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6592,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4162 u84 84),(R Z7210 u40 40),(R u65 Z427 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5152 u84 84) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),Z5972,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3119,Z6735,Z3119,Z3119⟩⟩,⟨⟨Z647,Z4427,Z7380,Z647⟩,⟨Z1555,(R Z5350 u90 90),Z1555,Z1555⟩,⟨(R (R Z2452 u107 107) u127 127),Z6168,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3390,(R Z6839 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,Z6979,(R u1 Z42 1)⟩,⟨(R u1 Z828 1),(R Z4715 u117 117),(R Z7586 u24 24),(R u1 Z828 1)⟩,⟨Z1788,(R Z5618 u107 107),Z1788,Z1788⟩,⟨Z2670,(R Z6432 u40 40),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z306 7),Z3874,(R Z7119 u24 24),(R u7 Z306 7)⟩,⟨Z1082,Z5045,(R Z7733 u28 28),Z1082⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5775 u106 106) u117 117),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z6636 u40 40),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4232,(R Z7255 u28 28),(R Z515 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5181 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2204,Z6008,Z2204,Z2204⟩,⟨(R u126 Z3206 126),Z6756,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z685,(R Z4474 u106 106),Z7433,Z685⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5374 u90 90) u106 106),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2497,(R Z6220 u44 44),Z2497,Z2497⟩,⟨Z3454,(R Z6869 u40 40),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3738,(R Z6998 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z877,Z4931,(R (R Z7623 u40 40) u44 44),Z877⟩,⟨Z1834,(R Z5667 u106 106),Z1834,Z1834⟩,⟨Z2700,(R Z6502 u24 24),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z328 71),(R Z3939 u107 107),(R Z7147 u40 40),(R u71 Z328 71)⟩,⟨Z1115,(R (R Z5086 u84 84) u90 90),(R Z7751 u28 28),Z1115⟩,⟨Z1971,(R (R Z5807 u107 107) u117 117),Z1971,Z1971⟩,⟨(R u121 Z2961 121),(R (R Z6676 u40 40) u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4286 u90 90),Z7300,(R u76 Z584 76)⟩,⟨(R u91 Z1392 91),(R Z5243 u117 117),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6049,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6788 u40 40),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4554 u106 106) u107 107),(R Z7456 u40 40),(R u7 Z716 7)⟩,⟨Z1656,(R Z5395 u90 90),Z1656,Z1656⟩,⟨Z2576,(R Z6276 u40 40),Z2576,Z2576⟩,⟨Z3517,Z6889,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,Z6923,(R u1 Z13 1)⟩,⟨Z774,(R Z4616 u107 107),(R Z7513 u24 24),Z774⟩,⟨Z1713,(R Z5538 u117 117),Z1713,Z1713⟩,⟨Z2632,Z6342,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3795,Z7046,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z961 91),Z4983,(R (R Z7689 u24 24) u28 28),(R u91 Z961 91)⟩,⟨Z1863,(R (R Z5713 u106 106) u117 117),Z1863,Z1863⟩,⟨(R u56 Z2826 56),(R (R Z6550 u28 28) u40 40),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z386,(R Z4123 u84 84),(R Z7178 u28 28),Z386⟩,⟨(R u71 Z1163 71),(R Z5133 u84 84),Z7816,(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),(R Z5910 u24 24),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6718,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z615,Z4394,(R Z7352 u24 24),Z615⟩,⟨Z1496,Z5301,Z1496,Z1496⟩,⟨Z2402,Z6116,Z2402,Z2402⟩,⟨Z3359,Z6820,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,Z6963,(R u65 Z29 65)⟩,⟨Z799,Z4668,(R Z7548 u44 44),Z799⟩,⟨(R Z1760 u106 106),(R Z5573 u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2658,Z6400,Z2658,Z2658⟩⟩,⟨⟨Z290,Z3835,Z7095,Z290⟩,⟨Z1046,(R Z5022 u107 107),(R (R Z7714 u24 24) u44 44),Z1046⟩,⟨Z1899,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1899,Z1899⟩,⟨(R (R Z2876 u120 120) u127 127),Z6602,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z436,(R Z4172 u84 84),(R Z7227 u24 24),Z436⟩,⟨Z1235,(R (R Z5159 u84 84) u107 107),Z1235,Z1235⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6740,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z652,(R Z4435 u107 107),Z7404,Z652⟩,⟨(R u63 Z1563 63),(R Z5356 u90 90),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6180,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3424,(R (R Z6843 u28 28) u40 40),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R Z6984 u24 24),(R u65 Z63 65)⟩,⟨(R u65 Z845 65),(R Z4907 u84 84),(R Z7590 u28 28),(R u65 Z845 65)⟩,⟨Z1792,Z5627,Z1792,Z1792⟩,⟨Z2675,(R Z6456 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z314 7),Z3878,(R (R Z7123 u24 24) u40 40),(R u7 Z314 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5061 u84 84),(R (R Z7737 u28 28) u44 44),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1954,(R (R Z5784 u106 106) u117 117),Z1954,Z1954⟩,⟨(R u121 Z2949 121),Z6644,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z4247,(R Z7273 u40 40),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1374 91),(R Z5196 u90 90),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2212 u44 44),(R Z6016 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3210 126),Z6761,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z696,Z4486,(R Z7437 u24 24),Z696⟩,⟨Z1637,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1637,Z1637⟩,⟨Z2503,Z6236,Z2503,Z2503⟩,⟨Z3469,(R Z6875 u40 40),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,Z7009,(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,(R (R Z4942 u90 90) u106 106),Z7630,Z897⟩,⟨Z1846,(R Z5673 u107 107),Z1846,Z1846⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6514 u24 24) u40 40),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4059 u90 90),(R Z7153 u40 40),(R u71 Z332 71)⟩,⟨Z1121,(R Z5108 u84 84),(R Z7757 u28 28),Z1121⟩,⟨Z1975,(R Z5819 u117 117),Z1975,Z1975⟩,⟨Z2965,(R Z6682 u40 40),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z588 76),(R Z4294 u90 90),Z7320,(R u76 Z588 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R Z5268 u106 106) u107 107),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2330,(R Z6064 u28 28),Z2330,Z2330⟩,⟨Z3320,Z6794,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z723 7),(R Z4571 u106 106),(R Z7469 u40 40),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z5401 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2586 u54 54),Z6294,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3524,Z6893,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,Z6931,(R u1 Z17 1)⟩,⟨(R Z781 u12 12),Z4632,(R (R Z7517 u24 24) u40 40),(R Z781 u12 12)⟩,⟨Z1726,(R Z5552 u107 107),Z1726,Z1726⟩,⟨Z2642,(R Z6360 u24 24),Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3806,Z7061,(R u71 (R u65 Z232 65) 71)⟩,⟨Z980,(R Z4987 u117 117),(R (R (R Z7693 u24 24) u28 28) u44 44),Z980⟩,⟨Z1868,(R Z5723 u107 107),Z1868,Z1868⟩,⟨(R u56 Z2832 56),(R Z6562 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4136 u84 84),(R Z7191 u24 24),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R Z5140 u84 84),(R Z7828 u44 44),(R u71 Z1171 71)⟩,⟨Z2057,Z5950,Z2057,Z2057⟩,⟨Z3102,Z6723,Z3102,Z3102⟩⟩,⟨⟨Z623,Z4404,(R (R Z7357 u28 28) u40 40),Z623⟩,⟨(R u126 Z1530 126),(R Z5332 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u63 Z2415 63),Z6136,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3376,(R (R Z6829 u24 24) u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3653,Z6968,(R u65 Z33 65)⟩,⟨Z811,(R Z4680 u117 117),(R Z7561 u44 44),Z811⟩,⟨(R Z1764 u106 106),(R Z5589 u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2662,(R Z6410 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z294,Z3860,Z7101,Z294⟩,⟨Z1054,(R Z5027 u107 107),(R (R (R Z7723 u24 24) u40 40) u44 44),Z1054⟩,⟨(R Z1920 u117 117),(R Z5763 u106 106),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u56 (R (R (R Z2902 u24 24) u40 40) u54 54) 56) u64 64),(R Z6616 u44 44),(R (R u56 (R (R (R Z2902 u24 24) u40 40) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2902 u24 24) u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨Z460,(R Z4183 u84 84),(R (R Z7244 u24 24) u44 44),Z460⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5166 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2126 121),(R Z5990 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3198 126),(R Z6744 u44 44),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z663,Z4450,(R Z7413 u28 28),Z663⟩,⟨Z1581,(R Z5361 u90 90),Z1581,Z1581⟩,⟨Z2482,(R Z6196 u28 28),Z2482,Z2482⟩,⟨Z3430,(R Z6847 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R Z6989 u24 24),(R u65 Z67 65)⟩,⟨(R u65 Z853 65),(R Z4913 u84 84),(R Z7594 u28 28),(R u65 Z853 65)⟩,⟨Z1814,(R Z5634 u117 117),Z1814,Z1814⟩,⟨Z2681,Z6472,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z319 71),Z3882,(R Z7128 u28 28),(R u71 Z319 71)⟩,⟨Z1105,(R Z5071 u84 84),(R (R Z7743 u28 28) u40 40),Z1105⟩,⟨Z1960,(R (R Z5792 u107 107) u117 117),Z1960,Z1960⟩,⟨(R u121 Z2953 121),(R Z6653 u40 40),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4264 u90 90),(R (R Z7283 u40 40) u44 44),(R u76 Z576 76)⟩,⟨(R u91 Z1379 91),(R Z5201 u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u76 Z2287 76),Z6028,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3231 63),Z6767,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z702,Z4506,(R Z7443 u24 24),Z702⟩,⟨Z1643,(R (R Z5384 u90 90) u107 107),Z1643,Z1643⟩,⟨(R u57 Z2512 57),(R Z6252 u24 24),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3489,Z6881,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z157,Z3762,(R Z7017 u40 40),Z157⟩,⟨(R Z913 u84 84),(R Z4950 u90 90),(R Z7634 u24 24),(R Z913 u84 84)⟩,⟨Z1850,(R Z5678 u107 107),Z1850,Z1850⟩,⟨Z2731,(R Z6521 u24 24),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z336 7),Z4079,(R Z7158 u40 40),(R u7 Z336 7)⟩,⟨Z1126,(R Z5115 u84 84),(R (R Z7762 u28 28) u40 40),Z1126⟩,⟨(R u7 Z1992 7),(R Z5828 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6692 u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4307 u90 90),Z7325,(R u76 Z592 76)⟩,⟨Z1464,(R Z5279 u107 107),Z1464,Z1464⟩,⟨Z2342,Z6076,Z2342,Z2342⟩,⟨Z3324,Z6799,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z739 71),(R Z4584 u106 106),(R (R Z7479 u40 40) u44 44),(R u71 Z739 71)⟩,⟨(R u1 Z1678 1),(R (R Z5408 u90 90) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2602,(R Z6308 u24 24),Z2602,Z2602⟩,⟨Z3533,(R Z6897 u44 44),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R Z6941 u40 40),(R u65 Z21 65)⟩,⟨Z787,Z4643,(R Z7523 u28 28),Z787⟩,⟨Z1739,Z5560,Z1739,Z1739⟩,⟨Z2646,Z6370,Z2646,Z2646⟩⟩,⟨⟨Z267,Z3826,(R Z7072 u28 28),Z267⟩,⟨(R (R Z995 u24 24) u28 28),Z5007,(R (R Z7701 u24 24) u44 44),(R (R Z995 u24 24) u28 28)⟩,⟨Z1876,Z5736,Z1876,Z1876⟩,⟨Z2838,Z6576,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4150 u84 84) u106 106),(R Z7197 u40 40),(R u65 Z418 65)⟩,⟨Z1210,(R (R (R Z5148 u84 84) u106 106) u107 107),(R (R Z7843 u40 40) u44 44),Z1210⟩,⟨Z2069,Z5960,Z2069,Z2069⟩,⟨Z3115,(R Z6727 u44 44),Z3115,Z3115⟩⟩,⟨⟨Z632,Z4414,Z7370,Z632⟩,⟨(R u126 Z1542 126),(R Z5340 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6148,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3384,(R Z6833 u24 24),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,Z6973,(R u1 Z38 1)⟩,⟨(R u1 Z821 1),(R Z4695 u117 117),(R (R Z7578 u24 24) u28 28),(R u1 Z821 1)⟩,⟨Z1773,(R (R Z5608 u106 106) u107 107),Z1773,Z1773⟩,⟨Z2666,Z6420,Z2666,Z2666⟩⟩,⟨⟨Z298,Z3864,(R Z7107 u24 24),Z298⟩,⟨(R Z1073 u117 117),(R Z5032 u117 117),(R (R Z7727 u24 24) u44 44),(R Z1073 u117 117)⟩,⟨Z1924,(R Z5769 u106 106),Z1924,Z1924⟩,⟨(R u57 Z2936 57),Z6628,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4203,(R Z7250 u28 28),(R u76 Z477 76)⟩,⟨Z1296,(R Z5172 u84 84),Z1296,Z1296⟩,⟨(R (R Z2159 u44 44) u46 46),Z6000,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3202 126),Z6748,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z679,Z4462,(R Z7418 u40 40),Z679⟩,⟨(R u91 Z1590 91),(R Z5367 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2488,Z6208,Z2488,Z2488⟩,⟨Z3446,Z6863,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R Z6994 u28 28),(R u65 Z71 65)⟩,⟨Z864,(R (R Z4917 u84 84) u117 117),Z7609,Z864⟩,⟨Z1818,Z5658,Z1818,Z1818⟩,⟨Z2686,Z6486,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z324 71),Z3886,(R Z7134 u28 28),(R u71 Z324 71)⟩,⟨Z1109,(R (R Z5081 u84 84) u90 90),(R Z7747 u28 28),Z1109⟩,⟨Z1965,(R Z5800 u107 107),Z1965,Z1965⟩,⟨(R u121 Z2957 121),Z6661,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4275 u90 90) u106 106),Z7290,(R u76 Z580 76)⟩,⟨(R u91 Z1388 91),Z5228,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2306,Z6036,Z2306,Z2306⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6778,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4527,(R Z7450 u28 28),(R u7 Z707 7)⟩,⟨Z1652,(R Z5390 u90 90),Z1652,Z1652⟩,⟨(R u121 Z2542 121),Z6266,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3503,Z6885,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z164,Z3776,Z7026,Z164⟩,⟨Z917,Z4972,(R Z7646 u28 28),Z917⟩,⟨Z1855,Z5688,Z1855,Z1855⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6532 u24 24),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4087 u107 107),(R Z7164 u40 40),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R (R Z5123 u84 84) u117 117),(R Z7766 u28 28),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R Z5843 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6705,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z596 76),Z4375,Z7331,(R u76 Z596 76)⟩,⟨Z1475,Z5285,Z1475,Z1475⟩,⟨Z2347,(R Z6086 u44 44),Z2347,Z2347⟩,⟨Z3333,(R Z6807 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z746 71),(R Z4595 u107 107),(R Z7483 u44 44),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z5513,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2610,Z6320,Z2610,Z2610⟩,⟨Z3566,Z6905,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,Z6919,(R u1 Z6 1)⟩,⟨Z758,(R (R Z4607 u107 107) u117 117),Z7500,Z758⟩,⟨(R u65 Z1704 65),Z5527,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R Z6332 u40 40),Z2620,Z2620⟩⟩,⟨⟨Z194,Z3784,(R Z7031 u44 44),Z194⟩,⟨(R Z942 u27 27),Z4980,(R Z7668 u40 40),(R Z942 u27 27)⟩,⟨Z1860,(R Z5703 u117 117),Z1860,Z1860⟩,⟨(R u126 Z2818 126),(R Z6544 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4114,Z7170,(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),(R Z5130 u84 84),(R (R Z7808 u40 40) u44 44),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),Z5878,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),Z6714,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z605,Z4390,(R (R Z7343 u24 24) u28 28),Z605⟩,⟨Z1487,Z5293,Z1487,Z1487⟩,⟨(R u126 Z2390 126),Z6108,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3353,Z6817,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,(R Z6960 u24 24),(R u65 Z26 65)⟩,⟨(R u76 Z796 76),(R Z4660 u117 117),(R Z7530 u28 28),(R u76 Z796 76)⟩,⟨Z1754,Z5567,Z1754,Z1754⟩,⟨Z2652,(R Z6382 u40 40),Z2652,Z2652⟩⟩,⟨⟨Z287,Z3831,(R Z7084 u24 24),Z287⟩,⟨Z1038,(R (R Z5017 u106 106) u117 117),(R Z7709 u24 24),Z1038⟩,⟨Z1894,(R (R Z5754 u106 106) u107 107),Z1894,Z1894⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6596,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4166 u84 84),(R Z7217 u28 28),(R u65 Z428 65)⟩,⟨(R Z1232 u120 120),(R (R Z5155 u84 84) u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2080 u120 120),Z5974,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3120,(R Z6737 u24 24),Z3120,Z3120⟩⟩,⟨⟨Z649,(R Z4430 u106 106),(R (R Z7388 u40 40) u44 44),Z649⟩,⟨Z1556,(R Z5352 u90 90),Z1556,Z1556⟩,⟨(R (R Z2453 u107 107) u127 127),Z6172,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3413,(R Z6840 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,Z6981,(R u1 Z44 1)⟩,⟨(R u1 Z830 1),(R Z4716 u117 117),(R Z7587 u24 24),(R u1 Z830 1)⟩,⟨Z1789,(R Z5620 u107 107),Z1789,Z1789⟩,⟨(R u56 Z2671 56),Z6440,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z308 7),Z3875,(R Z7120 u24 24),(R u7 Z308 7)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5047 u117 117),(R Z7734 u28 28),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1951,(R Z5777 u106 106),Z1951,Z1951⟩,⟨(R u57 Z2946 57),(R Z6638 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4234,(R Z7267 u40 40),(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1369 91),(R (R Z5183 u84 84) u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2207,(R Z6010 u40 40),Z2207,Z2207⟩,⟨(R u126 Z3207 126),Z6758,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z686,(R Z4478 u107 107),(R (R Z7434 u24 24) u28 28),Z686⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5375 u90 90) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2498,Z6224,Z2498,Z2498⟩,⟨Z3455,(R Z6870 u44 44),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R Z6999 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z879,Z4932,(R Z7625 u40 40),Z879⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5668 u106 106) u117 117),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2706,(R Z6504 u24 24),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z329 71),Z3967,(R Z7148 u44 44),(R u71 Z329 71)⟩,⟨Z1116,(R Z5103 u84 84),(R Z7752 u28 28),Z1116⟩,⟨Z1972,(R Z5809 u107 107),Z1972,Z1972⟩,⟨(R u121 Z2962 121),(R Z6677 u40 40),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4288 u90 90),Z7307,(R u76 Z585 76)⟩,⟨(R u91 Z1393 91),(R Z5249 u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6052,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3317,Z6790,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4555 u106 106) u107 107),Z7461,(R u7 Z719 7)⟩,⟨Z1657,(R Z5397 u90 90),Z1657,Z1657⟩,⟨(R Z2581 u54 54),(R Z6280 u44 44),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3519,(R Z6890 u24 24),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,Z6925,(R u1 Z14 1)⟩,⟨Z778,Z4623,(R Z7514 u24 24),Z778⟩,⟨Z1714,(R Z5545 u106 106),Z1714,Z1714⟩,⟨Z2634,Z6348,Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3801,(R Z7048 u40 40),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z966 u84 84),Z4984,(R (R Z7690 u24 24) u28 28),(R Z966 u84 84)⟩,⟨Z1864,(R Z5715 u106 106),Z1864,Z1864⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z6552 u28 28) u40 40),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z387,(R Z4124 u84 84),Z7179,Z387⟩,⟨(R u71 Z1165 71),(R (R Z5134 u84 84) u117 117),(R (R Z7823 u40 40) u44 44),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),Z5918,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6719,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z618,Z4399,(R Z7354 u28 28),Z618⟩,⟨Z1497,(R Z5303 u117 117),Z1497,Z1497⟩,⟨(R u63 Z2404 63),Z6124,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3372,Z6822,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,Z6964,(R u65 Z30 65)⟩,⟨Z800,Z4676,Z7550,Z800⟩,⟨Z1761,Z5575,Z1761,Z1761⟩,⟨Z2659,Z6404,Z2659,Z2659⟩⟩,⟨⟨Z291,Z3854,(R Z7096 u24 24),Z291⟩,⟨Z1047,(R Z5023 u107 107),(R Z7716 u24 24),Z1047⟩,⟨Z1902,(R (R Z5759 u106 106) u107 107),Z1902,Z1902⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6610 u40 40),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z440,(R (R Z4174 u84 84) u117 117),(R (R Z7238 u24 24) u28 28),Z440⟩,⟨(R u57 Z1242 57),(R (R Z5160 u84 84) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z5984,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6741,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z653,Z4439,(R Z7406 u40 40),Z653⟩,⟨(R u63 Z1569 63),(R Z5357 u90 90),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6184,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3425,(R (R Z6844 u28 28) u44 44),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R Z6985 u24 24),(R u65 Z64 65)⟩,⟨(R u65 Z847 65),(R Z4909 u84 84),(R Z7591 u28 28),(R u65 Z847 65)⟩,⟨Z1797,(R Z5628 u117 117),Z1797,Z1797⟩,⟨(R u56 Z2677 56),Z6460,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z316 7),Z3879,(R (R Z7124 u24 24) u44 44),(R u7 Z316 7)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5065 u84 84),(R Z7739 u28 28),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z1955,(R Z5789 u107 107),Z1955,Z1955⟩,⟨(R u121 Z2950 121),Z6646,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4248,(R Z7274 u44 44),(R u91 Z531 91)⟩,⟨(R u91 Z1375 91),(R (R Z5198 u90 90) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2213 u44 44),Z6020,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u63 Z3228 63),Z6762,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z699,Z4490,(R (R Z7439 u24 24) u40 40),Z699⟩,⟨Z1638,(R (R Z5380 u90 90) u106 106),Z1638,Z1638⟩,⟨Z2504,Z6240,Z2504,Z2504⟩,⟨Z3470,(R Z6876 u40 40),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,(R Z7011 u40 40),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R Z4944 u90 90),Z7631,Z909⟩,⟨Z1847,(R Z5674 u107 107),Z1847,Z1847⟩,⟨(R Z2716 u84 84),(R (R Z6516 u24 24) u40 40),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z333 71),Z4067,(R Z7154 u44 44),(R u71 Z333 71)⟩,⟨Z1123,(R Z5110 u84 84),(R (R (R Z7759 u28 28) u40 40) u44 44),Z1123⟩,⟨Z1976,Z5821,Z1976,Z1976⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6685 u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4296 u90 90),(R Z7321 u24 24),(R u76 Z589 76)⟩,⟨(R u76 Z1439 76),(R (R Z5273 u106 106) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2334,Z6068,Z2334,Z2334⟩,⟨Z3321,(R Z6795 u24 24),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4575 u106 106) u117 117),(R Z7470 u44 44),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R Z5403 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2589,Z6296,Z2589,Z2589⟩,⟨Z3527,Z6894,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R Z6935 u24 24),(R u1 Z18 1)⟩,⟨(R Z783 u12 12),(R Z4633 u117 117),(R (R Z7518 u24 24) u44 44),(R Z783 u12 12)⟩,⟨Z1729,(R Z5554 u107 107),Z1729,Z1729⟩,⟨Z2643,(R Z6362 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3808,(R Z7063 u40 40),(R u71 (R u65 Z233 65) 71)⟩,⟨Z986,Z4989,(R (R Z7694 u24 24) u28 28),Z986⟩,⟨Z1869,(R Z5728 u117 117),Z1869,Z1869⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6565 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4140 u84 84),(R Z7192 u28 28),(R u1 Z402 1)⟩,⟨(R u71 Z1172 71),(R Z5142 u84 84),(R Z7829 u44 44),(R u71 Z1172 71)⟩,⟨Z2058,Z5954,Z2058,Z2058⟩,⟨Z3103,Z6724,Z3103,Z3103⟩⟩,⟨⟨Z625,(R Z4405 u117 117),(R Z7359 u28 28),Z625⟩,⟨(R u126 Z1535 126),(R Z5333 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2423,Z6138,Z2423,Z2423⟩,⟨Z3378,(R Z6830 u24 24),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,Z6969,(R u65 Z34 65)⟩,⟨(R u1 Z814 1),Z4686,Z7566,(R u1 Z814 1)⟩,⟨Z1765,Z5593,Z1765,Z1765⟩,⟨Z2663,(R Z6412 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z295,Z3861,(R Z7102 u40 40),Z295⟩,⟨Z1060,Z5029,(R (R Z7724 u24 24) u40 40),Z1060⟩,⟨(R Z1921 u117 117),(R (R Z5764 u106 106) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u40 40) u54 54) 56) u64 64),Z6620,(R (R u56 (R (R (R Z2904 u24 24) u40 40) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4184 u84 84),(R Z7245 u24 24),(R Z461 u12 12)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5167 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2128 121),(R Z5992 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3199 126),Z6745,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4452,Z7415,(R (R Z676 u30 30) u46 46)⟩,⟨Z1582,(R (R Z5363 u90 90) u106 106),Z1582,Z1582⟩,⟨Z2485,Z6200,Z2485,Z2485⟩,⟨Z3441,(R Z6858 u40 40),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R Z6990 u24 24),(R u65 Z68 65)⟩,⟨(R u65 Z854 65),(R Z4914 u84 84),(R Z7595 u28 28),(R u65 Z854 65)⟩,⟨(R Z1815 u107 107),Z5641,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2683 56),(R Z6476 u40 40),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z320 71),Z3883,(R Z7129 u28 28),(R u71 Z320 71)⟩,⟨Z1106,(R (R Z5076 u84 84) u90 90),(R (R Z7744 u28 28) u44 44),Z1106⟩,⟨Z1961,(R Z5794 u107 107),Z1961,Z1961⟩,⟨(R u121 Z2954 121),(R Z6654 u40 40),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4266 u90 90),(R Z7285 u40 40),(R u76 Z577 76)⟩,⟨(R u91 Z1381 91),(R (R Z5204 u90 90) u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u76 Z2288 76),Z6029,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6769 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z703,(R Z4514 u106 106),(R Z7445 u28 28),Z703⟩,⟨Z1646,(R (R Z5385 u90 90) u107 107),Z1646,Z1646⟩,⟨(R u57 Z2518 57),(R Z6256 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3498,Z6882,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z160,Z3763,(R Z7018 u44 44),Z160⟩,⟨(R (R Z914 u84 84) u90 90),Z4967,(R Z7636 u24 24),(R (R Z914 u84 84) u90 90)⟩,⟨Z1851,Z5680,Z1851,Z1851⟩,⟨Z2735,(R Z6524 u24 24),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z339 7),(R Z4082 u106 106),Z7160,(R u7 Z339 7)⟩,⟨Z1127,(R Z5119 u84 84),(R (R Z7763 u28 28) u44 44),Z1127⟩,⟨(R u7 Z1993 7),(R Z5833 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6694 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4308 u90 90),Z7326,(R u76 Z593 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5280 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2344,Z6080,Z2344,Z2344⟩,⟨Z3325,(R Z6801 u40 40),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z740 71),(R Z4590 u107 107),(R Z7480 u40 40),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R Z5410 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,(R Z6312 u28 28),Z2605,Z2605⟩,⟨Z3534,Z6898,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,Z6946,(R u65 Z22 65)⟩,⟨Z788,Z4644,(R Z7524 u28 28),Z788⟩,⟨Z1741,Z5561,Z1741,Z1741⟩,⟨Z2647,Z6372,Z2647,Z2647⟩⟩,⟨⟨Z268,Z3827,Z7075,Z268⟩,⟨Z1023,(R Z5008 u117 117),(R Z7702 u24 24),Z1023⟩,⟨Z1879,Z5741,Z1879,Z1879⟩,⟨(R u63 Z2839 63),Z6580,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4154 u84 84) u107 107),Z7200,(R u65 Z421 65)⟩,⟨Z1222,(R (R Z5149 u84 84) u106 106),(R (R Z7844 u40 40) u44 44),Z1222⟩,⟨Z2071,Z5962,Z2071,Z2071⟩,⟨Z3116,Z6728,Z3116,Z3116⟩⟩,⟨⟨Z635,Z4415,Z7377,Z635⟩,⟨(R u126 Z1546 126),(R Z5344 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2449 u107 107),Z6160,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3385,(R (R Z6834 u24 24) u40 40),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,Z6975,(R u1 Z39 1)⟩,⟨(R u1 Z823 1),Z4702,(R Z7581 u24 24),(R u1 Z823 1)⟩,⟨Z1779,(R (R Z5613 u106 106) u117 117),Z1779,Z1779⟩,⟨(R u56 Z2667 56),Z6422,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z302 7),Z3866,(R Z7113 u40 40),(R u7 Z302 7)⟩,⟨(R Z1074 u117 117),Z5034,(R (R Z7728 u24 24) u44 44),(R Z1074 u117 117)⟩,⟨Z1931,(R (R Z5770 u106 106) u117 117),Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z6632,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4206,(R Z7251 u28 28),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5173 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2161 u46 46),Z6002,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3203 126),Z6749,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z680,Z4463,Z7420,Z680⟩,⟨(R u91 Z1591 91),(R Z5368 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2489,Z6212,Z2489,Z2489⟩,⟨Z3449,(R Z6864 u40 40),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z87,Z3733,(R Z6995 u28 28),Z87⟩,⟨Z866,(R Z4919 u84 84),Z7610,Z866⟩,⟨Z1821,Z5661,Z1821,Z1821⟩,⟨Z2690,Z6492,Z2690,Z2690⟩⟩,⟨⟨(R u71 Z325 71),Z3899,(R Z7136 u28 28),(R u71 Z325 71)⟩,⟨Z1110,(R (R Z5082 u84 84) u90 90),(R Z7748 u28 28),Z1110⟩,⟨Z1966,(R Z5802 u107 107),Z1966,Z1966⟩,⟨(R u121 Z2958 121),Z6664,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4278 u90 90) u107 107),Z7292,(R u76 Z581 76)⟩,⟨(R u91 Z1389 91),(R Z5231 u117 117),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2310,Z6040,Z2310,Z2310⟩,⟨(R u126 Z3302 126),(R Z6782 u24 24),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4530,(R Z7451 u28 28),(R u7 Z710 7)⟩,⟨Z1653,(R Z5391 u90 90),Z1653,Z1653⟩,⟨(R u121 Z2547 121),Z6268,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3505,Z6886,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3778,(R (R Z7027 u40 40) u44 44),(R Z165 u12 12)⟩,⟨Z918,Z4973,(R (R Z7647 u28 28) u40 40),Z918⟩,⟨Z1856,Z5693,Z1856,Z1856⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6536 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4091,(R Z7165 u40 40),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),(R Z5125 u84 84),(R Z7767 u28 28),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),(R Z5848 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),Z6708,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z597 76),Z4379,(R Z7333 u28 28),(R u76 Z597 76)⟩,⟨Z1476,Z5287,Z1476,Z1476⟩,⟨(R u126 Z2377 126),Z6092,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3335,(R Z6808 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z748 71),(R Z4598 u107 107),(R Z7490 u24 24),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z5517 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z6322,Z2611,Z2611⟩,⟨Z3568,(R Z6906 u24 24),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,Z6920,(R u1 Z7 1)⟩,⟨Z762,(R Z4614 u107 107),(R Z7501 u24 24),Z762⟩,⟨Z1706,(R Z5528 u117 117),Z1706,Z1706⟩,⟨Z2623,Z6337,Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3787,(R Z7042 u24 24),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z943 u27 27),(R Z4981 u106 106),(R Z7669 u44 44),(R Z943 u27 27)⟩,⟨Z1861,(R Z5711 u106 106),Z1861,Z1861⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6548 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4115,Z7171,(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),(R Z5131 u84 84),(R Z7810 u40 40),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),Z5886,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),Z6715,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z606,Z4391,(R (R Z7348 u24 24) u40 40),Z606⟩,⟨Z1490,(R Z5294 u117 117),Z1490,Z1490⟩,⟨(R u126 Z2394 126),Z6112,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3355,(R Z6818 u24 24),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R Z6961 u28 28),(R u65 Z27 65)⟩,⟨(R u76 Z797 76),Z4666,Z7544,(R u76 Z797 76)⟩,⟨Z1757,(R Z5568 u117 117),Z1757,Z1757⟩,⟨Z2656,Z6392,Z2656,Z2656⟩⟩,⟨⟨Z288,Z3832,(R Z7090 u40 40),Z288⟩,⟨Z1041,(R Z5019 u106 106),(R Z7710 u24 24),Z1041⟩,⟨Z1895,(R (R Z5755 u106 106) u107 107),Z1895,Z1895⟩,⟨(R (R Z2874 u117 117) u120 120),Z6597,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4168 u84 84),(R Z7222 u40 40),(R u65 Z430 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5157 u84 84) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),Z5976,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3121,(R Z6738 u28 28),Z3121,Z3121⟩⟩,⟨⟨Z650,(R Z4431 u106 106),Z7396,Z650⟩,⟨(R u63 Z1557 63),(R (R Z5353 u90 90) u106 106),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2454,Z6176,Z2454,Z2454⟩,⟨Z3415,(R Z6841 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R (R Z6982 u24 24) u28 28),(R u1 Z45 1)⟩,⟨(R u65 Z840 65),(R Z4904 u84 84),(R Z7588 u28 28),(R u65 Z840 65)⟩,⟨Z1790,Z5625,Z1790,Z1790⟩,⟨(R u56 Z2672 56),Z6448,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z309 7),Z3876,(R Z7121 u24 24),(R u7 Z309 7)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z5049,(R Z7735 u28 28),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z1952,(R (R Z5779 u106 106) u117 117),Z1952,Z1952⟩,⟨(R u57 Z2947 57),(R Z6640 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z519 u27 27),Z4236,(R Z7268 u44 44),(R Z519 u27 27)⟩,⟨(R u91 Z1372 91),(R Z5185 u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2209,(R Z6012 u40 40),Z2209,Z2209⟩,⟨(R u126 Z3208 126),(R Z6759 u40 40),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z687,(R Z4480 u107 107),(R Z7435 u24 24),Z687⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5376 u90 90) u106 106),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2500,Z6226,Z2500,Z2500⟩,⟨Z3456,Z6871,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3741,Z7003,(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z4935,(R Z7627 u44 44),Z882⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5670 u106 106),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2713 u120 120),(R Z6508 u24 24),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4055,Z7149,(R u71 Z330 71)⟩,⟨Z1118,(R (R Z5106 u84 84) u107 107),(R Z7753 u28 28),Z1118⟩,⟨Z1973,(R (R Z5812 u107 107) u117 117),Z1973,Z1973⟩,⟨(R u121 Z2963 121),(R Z6678 u40 40),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4291 u90 90),(R Z7309 u24 24),(R u76 Z586 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5254 u117 117),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6056,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3318,Z6791,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z720 7),(R Z4559 u106 106),(R Z7463 u40 40),(R u7 Z720 7)⟩,⟨Z1658,(R Z5398 u90 90),Z1658,Z1658⟩,⟨(R Z2582 u54 54),Z6284,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3521,(R Z6891 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3610,Z6926,(R u1 Z15 1)⟩,⟨(R Z779 u12 12),Z4627,(R Z7515 u24 24),(R Z779 u12 12)⟩,⟨Z1723,(R (R Z5547 u106 106) u117 117),Z1723,Z1723⟩,⟨Z2635,Z6352,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3803,Z7050,(R u71 (R u65 Z221 65) 71)⟩,⟨Z973,Z4985,(R (R Z7691 u24 24) u28 28),Z973⟩,⟨Z1866,(R Z5720 u107 107),Z1866,Z1866⟩,⟨(R u56 Z2828 56),(R (R Z6556 u28 28) u44 44),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4127 u84 84) u90 90),Z7181,(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R Z5136 u84 84),(R Z7826 u40 40),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R Z5934 u40 40),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6720 u24 24),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z620,Z4400,(R Z7355 u28 28),Z620⟩,⟨Z1498,(R Z5308 u117 117),Z1498,Z1498⟩,⟨(R u63 Z2407 63),(R Z6128 u24 24),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3373,Z6826,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,Z6965,(R u65 Z31 65)⟩,⟨(R u76 Z803 76),(R Z4678 u117 117),(R (R Z7557 u40 40) u44 44),(R u76 Z803 76)⟩,⟨(R Z1762 u106 106),(R Z5577 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2660,(R Z6408 u24 24),Z2660,Z2660⟩⟩,⟨⟨Z292,Z3858,(R Z7097 u28 28),Z292⟩,⟨Z1049,(R Z5024 u107 107),(R Z7717 u24 24),Z1049⟩,⟨Z1908,(R Z5761 u106 106),Z1908,Z1908⟩,⟨(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R Z6612 u40 40),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨Z450,(R (R Z4176 u84 84) u117 117),(R Z7240 u24 24),Z450⟩,⟨(R u57 Z1244 57),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),(R Z5986 u24 24),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3195 126),Z6742,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z654,Z4443,Z7411,Z654⟩,⟨(R Z1574 u27 27),(R Z5358 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z6188,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3427,(R Z6845 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R (R Z6987 u24 24) u40 40),(R u65 Z65 65)⟩,⟨(R u65 Z849 65),(R (R Z4911 u84 84) u106 106),(R (R Z7592 u28 28) u40 40),(R u65 Z849 65)⟩,⟨Z1803,Z5630,Z1803,Z1803⟩,⟨(R u56 Z2678 56),Z6464,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z317 7),Z3880,(R Z7126 u24 24),(R u7 Z317 7)⟩,⟨Z1103,(R Z5066 u84 84),(R Z7741 u28 28),Z1103⟩,⟨Z1956,(R Z5790 u107 107),Z1956,Z1956⟩,⟨(R u121 Z2951 121),Z6648,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4259 u90 90),Z7275,(R u76 Z573 76)⟩,⟨(R u91 Z1376 91),(R (R Z5199 u90 90) u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2285,Z6022,Z2285,Z2285⟩,⟨(R u63 Z3229 63),Z6764,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z700,Z4494,(R (R Z7440 u24 24) u44 44),Z700⟩,⟨Z1640,(R (R Z5382 u90 90) u107 107),Z1640,Z1640⟩,⟨Z2506,Z6244,Z2506,Z2506⟩,⟨Z3471,(R Z6878 u44 44),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,Z7014,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4946 u90 90),Z7632,(R (R Z911 u84 84) u90 90)⟩,⟨Z1848,(R Z5675 u107 107),Z1848,Z1848⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6518 u24 24) u44 44),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z334,Z4071,Z7155,Z334⟩,⟨Z1124,(R (R Z5111 u84 84) u117 117),(R (R Z7760 u28 28) u40 40),Z1124⟩,⟨Z1977,(R Z5824 u117 117),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6688 u40 40),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4299 u90 90) u117 117),(R Z7322 u28 28),(R u76 Z590 76)⟩,⟨Z1447,(R Z5275 u106 106),Z1447,Z1447⟩,⟨Z2336,Z6072,Z2336,Z2336⟩,⟨Z3322,(R Z6796 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z733 71),(R Z4582 u106 106),Z7472,(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R (R Z5404 u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z6300,Z2596,Z2596⟩,⟨Z3528,Z6895,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R Z6936 u28 28),(R u65 Z19 65)⟩,⟨(R Z784 u12 12),(R Z4635 u117 117),(R Z7520 u24 24),(R Z784 u12 12)⟩,⟨Z1734,(R (R Z5555 u107 107) u117 117),Z1734,Z1734⟩,⟨Z2644,(R Z6364 u28 28),Z2644,Z2644⟩⟩,⟨⟨Z247,Z3809,Z7065,Z247⟩,⟨(R (R Z992 u24 24) u28 28),(R Z4993 u107 107),(R (R Z7695 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z1871,Z5730,Z1871,Z1871⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6568 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4142 u84 84),Z7193,(R u1 Z404 1)⟩,⟨(R u71 Z1174 71),(R Z5143 u84 84),(R Z7834 u40 40),(R u71 Z1174 71)⟩,⟨Z2061,Z5956,Z2061,Z2061⟩,⟨Z3105,Z6725,Z3105,Z3105⟩⟩,⟨⟨Z628,(R Z4407 u117 117),(R Z7360 u28 28),Z628⟩,⟨(R u126 Z1536 126),(R (R Z5336 u90 90) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2429,Z6142,Z2429,Z2429⟩,⟨Z3380,(R Z6831 u24 24),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,(R Z6971 u24 24),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),Z4687,(R Z7567 u24 24),(R u1 Z817 1)⟩,⟨Z1767,(R Z5594 u117 117),Z1767,Z1767⟩,⟨Z2664,Z6416,Z2664,Z2664⟩⟩,⟨⟨Z296,Z3862,Z7104,Z296⟩,⟨Z1070,Z5030,(R (R Z7725 u24 24) u40 40),Z1070⟩,⟨(R Z1922 u117 117),(R Z5766 u106 106),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2933 57),Z6622,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4191 u90 90),(R Z7247 u24 24),(R Z462 u12 12)⟩,⟨(R u121 Z1279 121),(R (R Z5168 u84 84) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5996,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3200 126),Z6746,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4454 u117 117),Z7416,(R (R Z677 u30 30) u46 46)⟩,⟨(R u91 Z1584 91),(R Z5365 u90 90),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2486,Z6202,Z2486,Z2486⟩,⟨Z3443,(R Z6859 u44 44),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R Z6991 u24 24),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),(R Z4915 u84 84),(R Z7596 u28 28),(R u65 Z856 65)⟩,⟨(R Z1816 u107 107),(R Z5648 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2684 56),(R Z6480 u44 44),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z321 71),Z3884,(R Z7130 u28 28),(R u71 Z321 71)⟩,⟨Z1107,(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z7745 u28 28),Z1107⟩,⟨Z1962,(R Z5797 u107 107),Z1962,Z1962⟩,⟨(R u121 Z2955 121),(R Z6656 u40 40),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4267 u90 90),(R Z7287 u44 44),(R u76 Z578 76)⟩,⟨(R u91 Z1384 91),(R Z5206 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6030,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6773,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z704,(R Z4519 u107 107),(R Z7446 u28 28),Z704⟩,⟨Z1649,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1649,Z1649⟩,⟨(R u121 Z2535 121),Z6260,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3500,Z6883,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3764,Z7020,(R Z162 u12 12)⟩,⟨(R Z915 u90 90),Z4968,(R Z7637 u24 24),(R Z915 u90 90)⟩,⟨Z1852,(R Z5683 u117 117),Z1852,Z1852⟩,⟨Z2738,(R Z6526 u24 24),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z361 71),(R Z4083 u106 106),Z7161,(R u71 Z361 71)⟩,⟨Z1128,(R Z5121 u84 84),(R (R Z7764 u28 28) u44 44),Z1128⟩,⟨(R u7 Z1995 7),(R Z5839 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6700 u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z594 76),Z4371,(R Z7327 u40 40),(R u76 Z594 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5281 u107 107) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2345,(R Z6082 u40 40),Z2345,Z2345⟩,⟨Z3326,Z6805,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z742 71),(R Z4591 u107 107),(R Z7481 u40 40),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R (R Z5413 u90 90) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,Z6316,Z2607,Z2607⟩,⟨Z3563,Z6899,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R Z6948 u24 24),(R u65 Z23 65)⟩,⟨(R u76 Z790 76),Z4654,(R (R Z7526 u28 28) u40 40),(R u76 Z790 76)⟩,⟨Z1744,(R Z5562 u117 117),Z1744,Z1744⟩,⟨Z2648,Z6374,Z2648,Z2648⟩⟩,⟨⟨Z269,Z3828,(R Z7077 u40 40),Z269⟩,⟨Z1024,Z5010,(R Z7703 u24 24),Z1024⟩,⟨Z1885,Z5745,Z1885,Z1885⟩,⟨(R u63 Z2840 63),(R Z6584 u40 40),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4156 u84 84) u107 107),(R Z7204 u24 24),(R u65 Z422 65)⟩,⟨(R Z1229 u84 84),(R (R Z5150 u84 84) u106 106),(R (R Z7845 u40 40) u44 44),(R Z1229 u84 84)⟩,⟨(R Z2077 u120 120),Z5964,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3117,Z6731,Z3117,Z3117⟩⟩,⟨⟨Z644,Z4416,(R Z7378 u40 40),Z644⟩,⟨(R Z1547 u90 90),(R Z5346 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6162,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3386,(R (R Z6835 u24 24) u44 44),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,Z6976,(R u1 Z40 1)⟩,⟨(R u1 Z825 1),Z4704,(R (R Z7583 u24 24) u40 40),(R u1 Z825 1)⟩,⟨Z1782,(R Z5615 u106 106),Z1782,Z1782⟩,⟨Z2668,Z6424,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z304 7),Z3868,Z7115,(R u7 Z304 7)⟩,⟨(R Z1075 u117 117),Z5036,(R (R Z7729 u24 24) u44 44),(R Z1075 u117 117)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5772 u106 106),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z6633 u40 40),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z493,(R Z4219 u107 107),(R (R Z7252 u28 28) u40 40),Z493⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5174 u84 84) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6004,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3204 126),(R Z6753 u24 24),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z683,Z4464,(R Z7423 u24 24),Z683⟩,⟨(R Z1603 u127 127),(R Z5371 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2491,(R Z6213 u40 40),Z2491,Z2491⟩,⟨Z3451,(R Z6865 u44 44),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R (R Z6996 u28 28) u40 40),Z88⟩,⟨Z869,(R Z4921 u90 90),(R Z7613 u40 40),Z869⟩,⟨Z1822,(R (R Z5663 u106 106) u107 107),Z1822,Z1822⟩,⟨Z2694,(R (R Z6496 u24 24) u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z326 71),Z3931,Z7143,(R u71 Z326 71)⟩,⟨Z1113,(R (R Z5083 u84 84) u90 90),(R (R Z7749 u28 28) u40 40),Z1113⟩,⟨Z1968,(R (R Z5803 u107 107) u117 117),Z1968,Z1968⟩,⟨(R u121 Z2959 121),Z6666,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4279 u90 90) u107 107),(R Z7297 u28 28),(R u76 Z582 76)⟩,⟨(R u91 Z1390 91),Z5235,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2313,Z6044,Z2313,Z2313⟩,⟨(R u126 Z3303 126),(R Z6783 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4539 u117 117),(R Z7452 u28 28),(R u7 Z713 7)⟩,⟨Z1654,(R Z5392 u90 90),Z1654,Z1654⟩,⟨(R u121 Z2548 121),Z6272,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3506,Z6887,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3780,(R Z7028 u40 40),(R Z166 u12 12)⟩,⟨(R Z938 u27 27),(R Z4975 u117 117),(R Z7649 u28 28),(R Z938 u27 27)⟩,⟨Z1857,Z5696,Z1857,Z1857⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6538 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),Z4092,(R Z7166 u40 40),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R Z5127 u84 84),Z7773,(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),Z5855,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),Z6710,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4383 u106 106),Z7336,(R u76 Z598 76)⟩,⟨Z1481,(R Z5288 u117 117),Z1481,Z1481⟩,⟨(R u126 Z2382 126),Z6094,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3341,Z6809,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z749 71),(R Z4600 u107 107),(R Z7491 u28 28),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R Z5523 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2612,Z6324,Z2612,Z2612⟩,⟨Z3569,Z6911,Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38618 ok38618)
