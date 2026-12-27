import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s32690 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026915279751708679) (lf 999881586957139990) (lf 90117)) (node (lf 100066766635142) (lf 8265006130714777223212) (lf 100066766635142) (lf 100066766635142)) (node (lf 119860593524939) (lf 15033172052) (lf 119860593524939) (lf 119860593524939)) (node (lf 16040902862) (lf 828739306377019400) (lf 16040902862) (lf 16040902862))) (node (node (lf 614411) (lf 126450683002891) (lf 855774093852000292) (lf 614411)) (node (lf 3557187603) (lf 125351037141044) (lf 3557187603) (lf 3557187603)) (node (lf 5839151123) (lf 1103500665089097736) (lf 5839151123) (lf 5839151123)) (node (lf 17249018081) (lf 882806691161735176) (lf 17249018081) (lf 17249018081))) (node (node (lf 46732801187861) (lf 8412634117704157593628) (lf 114361021104198) (lf 46732801187861)) (node (lf 34638576148527) (lf 105565599039546) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393488019486) (lf 137999715434528) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309867) (lf 7453232280287582666764) (lf 3309867) (lf 3309867))) (node (node (lf 1564831) (lf 105560230330408) (lf 1564831) (lf 1564831)) (node (lf 1026932878448541828) (lf 1008916274136907848) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798918) (lf 138002266718282) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359079) (lf 7674611227969055965204) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335431) (lf 1026920779659116598) (lf 93463186325536) (lf 1335431)) (node (lf 102815948431523) (lf 94565114216492) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323589) (lf 15301640278) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 7674512142180183867400) (lf 2023651) (lf 2023651))) (node (node (lf 918828891648401540) (lf 16644104312) (lf 1044931881714122790) (lf 918828891648401540)) (node (lf 11437512784544503578662) (lf 15033172020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106488855) (lf 1130507969470382092) (lf 48934106488855) (lf 48934106488855)) (node (lf 3449251) (lf 936823494653034504) (lf 3449251) (lf 3449251))) (node (node (lf 819742003734659206) (lf 119857237147676) (lf 107764488126532) (lf 819742003734659206)) (node (lf 21475368992) (lf 12482936890) (lf 21475368992) (lf 21475368992)) (node (lf 6510223393) (lf 134705073340448) (lf 6510223393) (lf 6510223393)) (node (lf 3244351) (lf 999895883695505420) (lf 3244351) (lf 3244351))) (node (node (lf 3422855203) (lf 13690830888) (lf 3422855203) (lf 3422855203)) (node (lf 48933703852103) (lf 125357748158536) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273498697) (lf 138004682702958) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359091) (lf 8560172037099036901396) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630814725) (lf 109960223162440) (lf 936856480001851424) (lf 4630814725)) (node (lf 95119232770189) (lf 100061195714612) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 136354475212896) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 882780298318970888) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695903) (lf 819740897712701468) (lf 7969930279830390702118) (lf 1695903)) (node (lf 9076653869361651925158) (lf 109963377180726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 1103489670777962516) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 666609712812425228) (lf 3162383) (lf 3162383))) (node (node (lf 118759605043336) (lf 11543085096) (lf 1044957171689521246) (lf 118759605043336)) (node (lf 5570601027) (lf 8412634137495366893632) (lf 5570601027) (lf 5570601027)) (node (lf 7181459491) (lf 1130496976098770982) (lf 7181459491) (lf 7181459491)) (node (lf 3227975) (lf 972854491232124940) (lf 3227975) (lf 3227975))) (node (node (lf 55528088969251) (lf 1026943867054456872) (lf 55528088969251) (lf 55528088969251)) (node (lf 99135754527527676485877768) (lf 8265123241897275113548) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835916005) (lf 1130534361507938372) (lf 136904835916005) (lf 136904835916005)) (node (lf 100064618266635) (lf 8560289130689348747284) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 581639) (lf 1026932871938015243) (lf 792724804888477732) (lf 581639)) (node (lf 3154468903) (lf 1035933474257109044) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 1130493675550572552) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9445854497302812360920) (lf 8781397851398063046664) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1543675923) (lf 837755298369716252) (lf 12349472838) (lf 1543675923)) (node (lf 12819325099) (lf 12214517814) (lf 12819325099) (lf 12819325099)) (node (lf 14698569931) (lf 138001058545686) (lf 14698569931) (lf 14698569931)) (node (lf 3211553) (lf 7674521151578461880332) (lf 3211553) (lf 3211553))) (node (node (lf 2214830101) (lf 1026920777309929512) (lf 8781587035567761784900) (lf 2214830101)) (node (lf 55531042054213) (lf 8486511185782886891584) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 134701986955306) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408215) (lf 999880487445200916) (lf 3408215) (lf 3408215))) (node (node (lf 1026915284114751620) (lf 1008900880973856812) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874766045320) (lf 119852807929940) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15906676909) (lf 1103503968455868496) (lf 15906676909) (lf 15906676909)) (node (lf 10469212171) (lf 972874286602321942) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 155659) (lf 11543085067) (lf 8560226081394077073430) (lf 155659)) (node (lf 1035927981061849222) (lf 900814489111822380) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921925) (lf 15435874388) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317522337872) (lf 7674476113383164837896) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 81000833945388945089052676) (lf 119853881704459) (lf 936838887815823396) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 688180) (lf 12282388627) (lf 12282388627)) (node (lf 119860928987282) (lf 1130531058946473992) (lf 119860928987282) (lf 119860928987282)) (node (lf 3162371) (lf 972878683709308936) (lf 3162371) (lf 3162371))) (node (node (lf 10537312389) (lf 85767679016988) (lf 130853695766598) (lf 10537312389)) (node (lf 106115691405495) (lf 918836584202731578) (lf 106115691405495) (lf 106115691405495)) (node (lf 1008928926708908190) (lf 16845766688) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457325) (lf 792727002301153292) (lf 3457325) (lf 3457325))) (node (node (lf 14966841503) (lf 109956800512040) (lf 14966841503) (lf 14966841503)) (node (lf 47834058006599) (lf 13422461000) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805324288167) (lf 138003206242392) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359083) (lf 909823891684802580) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597603) (lf 12214255623) (lf 11811733536) (lf 1597603)) (node (lf 12483649698) (lf 8265123224305089069100) (lf 12483649698) (lf 12483649698)) (node (lf 1062963875027697860) (lf 8412724223781565628506) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056403) (lf 675614713043927048) (lf 2056403) (lf 2056403))) (node (node (lf 647185) (lf 85767544438812) (lf 909828290939273254) (lf 647185)) (node (lf 105015777091751) (lf 868404) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 1130517865075179532) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178761) (lf 1071931485487415304) (lf 3178761) (lf 3178761))) (node (node (lf 12416376969) (lf 125354795368476) (lf 1044942878038360132) (lf 12416376969)) (node (lf 141300197744817) (lf 9150593969139103825978) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490641) (lf 1130494776941264932) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375425) (lf 101164465569804) (lf 3375425) (lf 3375425))) (node (node (lf 6644097059) (lf 125351037141032) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964745) (lf 13422641224) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274537) (lf 1130517868430622782) (lf 7047274537) (lf 7047274537)) (node (lf 3375481) (lf 972858889278636052) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221568645) (lf 981894675969933323) (lf 1071964470836232224) (lf 13221568645)) (node (lf 97318390243469) (lf 100062672109620) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 15301689444) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 999873890375434248) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731789) (lf 1008892084880834588) (lf 8781695105466144456742) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 8486421108292781178934) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900407449987481672) (lf 1103500665894404116) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3293455) (lf 792714907673067532) (lf 3293455) (lf 3293455))) (node (node (lf 12550643859) (lf 112155286732840) (lf 8191237178713918963774) (lf 12550643859)) (node (lf 13624713411) (lf 105558888316992) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 138001058676774) (lf 15504007363) (lf 15504007363)) (node (lf 3457353) (lf 8560199054298754662412) (lf 3457353) (lf 3457353))) (node (node (lf 55528357437477) (lf 1035953265466703912) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455598217) (lf 9150566957436944203852) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425608) (lf 134704670638150) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 136348502523915) (lf 1044917583901622294) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1122313) (lf 119852807913483) (lf 101166882258980) (lf 1122313)) (node (lf 7449468967) (lf 109956800512052) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556937) (lf 134701986676744) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056411) (lf 7453250292487068925960) (lf 2056411) (lf 2056411))) (node (node (lf 10134659219) (lf 8486367050803601473564) (lf 130854233178222) (lf 10134659219)) (node (lf 12685107373) (lf 1008906379203444790) (lf 12685107373) (lf 12685107373)) (node (lf 745549) (lf 134700241305622) (lf 745549) (lf 745549)) (node (lf 3309861) (lf 76970511826956) (lf 3309861) (lf 3309861))) (node (node (lf 12684861589) (lf 918836583665713192) (lf 1044949469739221062) (lf 12684861589)) (node (lf 97926681115941660810297348) (lf 1035933474525855808) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307497435301) (lf 1130514568553513002) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277145) (lf 738671707447132180) (lf 3277145) (lf 3277145))) (node (node (lf 1368103) (lf 819749695819005996) (lf 1368103) (lf 1368103)) (node (lf 58829040083011) (lf 136347495612500) (lf 58829040083011) (lf 58829040083011)) (node (lf 7449960551) (lf 1103503968992739416) (lf 7449960551) (lf 7449960551)) (node (lf 9060384808) (lf 855785094336987158) (lf 9060384808) (lf 9060384808))))) (node (node (node (node (lf 548883) (lf 125351036878855) (lf 90164651393056) (lf 548883)) (node (lf 57727112224777) (lf 8043699245025388494892) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167996941) (lf 1026940568519524438) (lf 5167996941) (lf 5167996941)) (node (lf 811059) (lf 6051198663690790535176) (lf 811059) (lf 811059))) (node (node (lf 112710479126669) (lf 15301927012) (lf 8781695104366632828964) (lf 112710479126669)) (node (lf 169328347856932) (lf 704564) (lf 169328347856932) (lf 169328347856932)) (node (lf 46734814781461) (lf 1130485979237498892) (lf 46734814781461) (lf 46734814781461)) (node (lf 3252619) (lf 7231979435594699227144) (lf 3252619) (lf 3252619))) (node (node (lf 47832446984211) (lf 1035913683047972892) (lf 999917876343980120) (lf 47832446984211)) (node (lf 864796144299327646) (lf 112162668904506) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 122610177917086) (lf 138001863180320) (lf 122610177917086) (lf 122610177917086)) (node (lf 3424565) (lf 7674611223571009454092) (lf 3424565) (lf 3424565))) (node (node (lf 10625756950164884652048) (lf 1117002666804314152) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821732469624815622) (lf 109958277021768) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 134706147754094) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3285391) (lf 101165002440724) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 918836583665713163) (lf 130853695766560) (lf 1409359877)) (node (lf 164929764409356) (lf 8412724198492798189612) (lf 164929764409356) (lf 164929764409356)) (node (lf 1695823) (lf 126458467762266) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 675614715594063880) (lf 1728691) (lf 1728691))) (node (node (lf 647199) (lf 1035913683047612444) (lf 1044936279760633894) (lf 647199)) (node (lf 135802102669479) (lf 8264979114614571089974) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 1130485979774369812) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 7969930263337716285448) (lf 3293449) (lf 3293449))) (node (node (lf 14563844233) (lf 819749693805658152) (lf 127555697705030) (lf 14563844233)) (node (lf 9445602264933595545776) (lf 12483117114) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589668568) (lf 138001058660388) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522881) (lf 8191210129628363997196) (lf 3522881) (lf 3522881))) (node (node (lf 15235063971) (lf 688168) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 1008918473160163404) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 1130531062570352702) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473785) (lf 8191264177221939052564) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074183301) (lf 1117002667811340360) (lf 127550328717344) (lf 11074183301)) (node (lf 103915460010125) (lf 1008908577555300404) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 16643981418) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264484952) (lf 7674584199774221926408) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5436088337) (lf 7379517370382741323804) (lf 1044931881982558250) (lf 5436088337)) (node (lf 16711688377) (lf 1008906378532257846) (lf 16711688377) (lf 16711688377)) (node (lf 16711885001) (lf 1130534358286712852) (lf 16711885001) (lf 16711885001)) (node (lf 3277077) (lf 666609715362562060) (lf 3277077) (lf 3277077))) (node (node (lf 14698373267) (lf 125351036878888) (lf 7969930293024530235454) (lf 14698373267)) (node (lf 15235375299) (lf 1035933474257272896) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 134701315047462) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178833) (lf 8781587004781436207116) (lf 3178833) (lf 3178833))) (node (node (lf 29140078338053) (lf 15435874344) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107668971721) (lf 1008918473831350348) (lf 128107668971721) (lf 128107668971721)) (node (lf 136355080093896) (lf 138004279394374) (lf 136355080093896) (lf 136355080093896)) (node (lf 900805696441352220) (lf 828753600967917590) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 79791760605864921497911300) (lf 7114227723) (lf 936845490522816548) (lf 79791760605864921497911300)) (node (lf 12886352044) (lf 13422362676) (lf 12886352044) (lf 12886352044)) (node (lf 1008921229322191048) (lf 1130507969201946632) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056381) (lf 96766150623240) (lf 2056381) (lf 2056381))) (node (node (lf 1237139) (lf 900805693153017884) (lf 972881984928546878) (lf 1237139)) (node (lf 12684992669) (lf 12214681654) (lf 12684992669) (lf 12684992669)) (node (lf 794653) (lf 1103500666028621846) (lf 794653) (lf 794653)) (node (lf 3260711) (lf 1044912086343483404) (lf 3260711) (lf 3260711))) (node (node (lf 1302559) (lf 1026922976333217832) (lf 8560226109981379395658) (lf 1302559)) (node (lf 125907840311491) (lf 918844280784126024) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 1130534359763107882) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3318163) (lf 828753600833699860) (lf 3318163) (lf 3318163))) (node (node (lf 30239724199971) (lf 100067101294636) (lf 30239724199971) (lf 30239724199971)) (node (lf 99739700883462732043010058) (lf 1035947767908483156) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927727) (lf 1103509466953613406) (lf 7449927727) (lf 7449927727)) (node (lf 125353386082344) (lf 1044936278686892054) (lf 125353386082344) (lf 125353386082344))))) (node (node (node (node (lf 1204357) (lf 425995) (lf 882796790993436704) (lf 1204357)) (node (lf 58827026571307) (lf 981879282807242796) (lf 58827026571307) (lf 58827026571307)) (node (lf 130306155323595) (lf 123152416637014) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007267) (lf 7010429355525432049672) (lf 2007267) (lf 2007267))) (node (node (lf 112711552835717) (lf 15435874315) (lf 882802295128490022) (lf 112711552835717)) (node (lf 1499191) (lf 14630469684) (lf 1499191) (lf 1499191)) (node (lf 5704818709) (lf 1130494775330652172) (lf 5704818709) (lf 5704818709)) (node (lf 3318163) (lf 7453367386077380771848) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044239291965446) (lf 981870486714236956) (lf 104465953243198) (lf 10256777044239291965446)) (node (lf 105015844192414) (lf 1026922976333430842) (lf 105015844192414) (lf 105015844192414)) (node (lf 53332690018337) (lf 134704133701664) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408183) (lf 96766419058700) (lf 3408183) (lf 3408183))) (node (node (lf 10625756967207516209168) (lf 1008918473160097832) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 44535120453701) (lf 9150593976835685220424) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720846502) (lf 138002266783818) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3441009) (lf 8560145015501272629268) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483134469) (lf 12482723851) (lf 127555697704992) (lf 2483134469)) (node (lf 103915728511147) (lf 125355869110316) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449747535) (lf 9150612004428334268512) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 8559964864919107715080) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 7527046286976412385308) (lf 8560172046994641551398) (lf 1302673)) (node (lf 105015642742935) (lf 105565330604086) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769431) (lf 1130496974890811412) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 8560262102494514708488) (lf 3244301) (lf 3244301))) (node (node (lf 118757323341960) (lf 981879282806915112) (lf 999913478834339920) (lf 118757323341960)) (node (lf 1153027620096901296) (lf 900825484362317888) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6913040483) (lf 1130514568150859812) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 8560172032700990390284) (lf 3227973) (lf 3227973))) (node (node (lf 12013887651) (lf 704552) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852041) (lf 1117004865827668044) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121032745) (lf 1103500669115629636) (lf 8121032745) (lf 8121032745)) (node (lf 3219847) (lf 8560226080294565445652) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 112159246417996) (lf 1044949469739221024) (lf 1105927)) (node (lf 8707655931444491223180) (lf 105558753935412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436448841) (lf 1130484879457419272) (lf 5436448841) (lf 5436448841)) (node (lf 141303956300009) (lf 7231871349203642138632) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11879456905) (lf 8264961085922410414108) (lf 7674755355251759988778) (lf 11879456905)) (node (lf 172627486793778) (lf 1116992771199762486) (lf 172627486793778) (lf 172627486793778)) (node (lf 52232909905995) (lf 1130494776001740822) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277079) (lf 8191020978444014092300) (lf 3277079) (lf 3277079))) (node (node (lf 119859250954386) (lf 900819985864507432) (lf 1044942872669372484) (lf 119859250954386)) (node (lf 46734143692867) (lf 1026926274868330560) (lf 46734143692867) (lf 46734143692867)) (node (lf 1603336999258325028) (lf 1103500667102363686) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342673) (lf 675621312663830548) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565667) (lf 837764092583641132) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044953874766045380) (lf 125358016593996) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1630363545429098570) (lf 1130525565817438282) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 1008892087498440732) (lf 855780696290476054) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 13490069641) (lf 123154362794070) (lf 101166076182564) (lf 13490069641)) (node (lf 1466419) (lf 13690830900) (lf 1466419) (lf 1466419)) (node (lf 1008921229322158224) (lf 137997836664840) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007277) (lf 999895883427069960) (lf 2007277) (lf 2007277))) (node (node (lf 1728659) (lf 109961632350236) (lf 972885283463430212) (lf 1728659)) (node (lf 35738356244527) (lf 864793388674187322) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 1103509462121775126) (lf 1826911) (lf 1826911)) (node (lf 3522857) (lf 8560027917512914272268) (lf 3522857) (lf 3522857))) (node (node (lf 4228112407) (lf 105558753935400) (lf 8781650092559614853200) (lf 4228112407)) (node (lf 1026932878649893058) (lf 9150503904843137646664) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 61029942616103) (lf 134703329181764) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391845) (lf 8560036929110215540756) (lf 3391845) (lf 3391845))) (node (node (lf 88859811120682653817520134) (lf 8412553061706957799468) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416455883) (lf 1026943867054456916) (lf 120410416455883) (lf 120410416455883)) (node (lf 1958118) (lf 5460866824533992112136) (lf 1958118) (lf 1958118)) (node (lf 819749699241558060) (lf 7674728322658879438870) (lf 819749699241558060) (lf 819749699241558060)))))) (node (node (node (node (node (lf 155653) (lf 1026915279751708683) (lf 1044917583901933590) (lf 155653)) (node (lf 126455045701766) (lf 8412580083304722071596) (lf 126455045701766) (lf 126455045701766)) (node (lf 119860459299010) (lf 125351439925332) (lf 119860459299010) (lf 119860459299010)) (node (lf 7449944145) (lf 7231754255613330292744) (lf 7449944145) (lf 7449944145))) (node (node (lf 1155085) (lf 136348502523990) (lf 882795691616272420) (lf 1155085)) (node (lf 3959873587) (lf 126450682986548) (lf 3959873587) (lf 3959873587)) (node (lf 102157552558725185994768402) (lf 1130522262853320712) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17249018049) (lf 101164197134344) (lf 17249018049) (lf 17249018049))) (node (node (lf 10182836931262867980292) (lf 8486421093999130017820) (lf 118759067680838) (lf 10182836931262867980292)) (node (lf 96111964126363120197550110) (lf 7527172404258653405242) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195727) (lf 137999849668640) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375405) (lf 7674593209172499939340) (lf 3375405) (lf 3375405))) (node (node (lf 1826975) (lf 1116998268757737512) (lf 1826975) (lf 1826975)) (node (lf 1026932878649892996) (lf 1026930672914825288) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563847118798886) (lf 134704134488144) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408231) (lf 855780696156258324) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597575) (lf 1035927978913873974) (lf 909820588183601184) (lf 1597575)) (node (lf 11544125602) (lf 11543412780) (lf 11544125602) (lf 11544125602)) (node (lf 114912724033677) (lf 15435874390) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 8191020976244990836744) (lf 2023635) (lf 2023635))) (node (node (lf 139275) (lf 16643981323) (lf 855785095410728998) (lf 139275)) (node (lf 11437512784544503578646) (lf 1117018059967332404) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 47834326425623) (lf 134699570216972) (lf 47834326425623) (lf 47834326425623)) (node (lf 3482023) (lf 972852292208869384) (lf 3482023) (lf 3482023))) (node (node (lf 10134659209) (lf 8412724189696705167388) (lf 936856486981271620) (lf 10134659209)) (node (lf 106115691421881) (lf 12482953274) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332287299617) (lf 138003608223776) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277119) (lf 1044931879969292300) (lf 3277119) (lf 3277119))) (node (node (lf 6644080675) (lf 5772050472) (lf 6644080675) (lf 6644080675)) (node (lf 57729796874311) (lf 9150620998433449492552) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498665) (lf 134702925660222) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391859) (lf 8781532965983954173972) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9463472261) (lf 109956800512011) (lf 972885277557686304) (lf 9463472261)) (node (lf 130303739125925) (lf 100061329932340) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731143) (lf 1035953265735155812) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 74771488571400) (lf 7986798647) (lf 7986798647))) (node (node (lf 113260302041222) (lf 900805692213329948) (lf 8560226090190170095654) (lf 113260302041222)) (node (lf 9076653869361651925142) (lf 918834385179476022) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 134700107087892) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 6051198665889813790732) (lf 3211535) (lf 3211535))) (node (node (lf 10671595667) (lf 100059182432296) (lf 1071978769453793374) (lf 10671595667)) (node (lf 5033746499) (lf 8486421113790339317824) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 134701986922534) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 1044912086343794700) (lf 3260743) (lf 3260743))) (node (node (lf 55528894275619) (lf 1035951066443415592) (lf 55528894275619) (lf 55528894275619)) (node (lf 99135754527527676485861384) (lf 8412697194487219961932) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608659657) (lf 138002265882694) (lf 128108608659657) (lf 128108608659657)) (node (lf 112159246352395) (lf 96767089836054) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 1122439) (lf 1035940073541779532) (lf 828753601907441700) (lf 1122439)) (node (lf 4228243499) (lf 1116998268757737524) (lf 4228243499) (lf 4228243499)) (node (lf 114912858317001) (lf 1103473177297993736) (lf 114912858317001) (lf 114912858317001)) (node (lf 9445854497302812360888) (lf 792727002032717832) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3422724115) (lf 102265050841116) (lf 114361558761552) (lf 3422724115)) (node (lf 12550824107) (lf 119858981978166) (lf 12550824107) (lf 12550824107)) (node (lf 1126021967331868874) (lf 1130507970141470742) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244321) (lf 8559964867118130970636) (lf 3244321) (lf 3244321))) (node (node (lf 2214830093) (lf 1035927976698888232) (lf 8191327254005001420868) (lf 2214830093)) (node (lf 55531042086981) (lf 123158187999296) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 138000521838634) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490135) (lf 1044916484389994516) (lf 3490135) (lf 3490135))) (node (node (lf 125355399856260) (lf 1026915279751774252) (lf 125355399856260) (lf 125355399856260)) (node (lf 8560262142083443753096) (lf 123151745466452) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906480301) (lf 1130525566220091472) (lf 15906480301) (lf 15906480301)) (node (lf 9060122664) (lf 999895884366594070) (lf 9060122664) (lf 9060122664))))) (node (node (node (node (lf 286731) (lf 100064618266676) (lf 8781587010278994346006) (lf 286731)) (node (lf 22542605918217) (lf 8043681230626878980140) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448843) (lf 136347495776340) (lf 5436448843) (lf 5436448843)) (node (lf 24696914000) (lf 8190984947447971807240) (lf 24696914000) (lf 24696914000))) (node (node (lf 81000834017446539126980612) (lf 14630469643) (lf 972867685371658276) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 123151745466420) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369429) (lf 1130534357481406472) (lf 48933972369429) (lf 48933972369429)) (node (lf 3187075) (lf 999900281473581064) (lf 3187075) (lf 3187075))) (node (node (lf 85771907383428) (lf 981870486714220572) (lf 936859784979284042) (lf 85771907383428)) (node (lf 106115691405471) (lf 8265060181606887161914) (lf 106115691405471) (lf 106115691405471)) (node (lf 123160269373598) (lf 16845832224) (lf 123160269373598) (lf 123160269373598)) (node (lf 3522861) (lf 7231889365801174908940) (lf 3522861) (lf 3522861))) (node (node (lf 53330676293661) (lf 109956934729768) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 981894675970048072) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526567) (lf 138003608895582) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391851) (lf 936845489449074708) (lf 3391851) (lf 3391851)))) (node (node (node (lf 873787397950718084) (lf 12214919222) (lf 114361021104160) (lf 873787397950718084)) (node (lf 1417261) (lf 8412697176895033917484) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 9150593986731289870426) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056371) (lf 792716006916276232) (lf 2056371) (lf 2056371))) (node (node (lf 253963) (lf 981870486713860124) (lf 936849888703545382) (lf 253963)) (node (lf 105015777091735) (lf 16643981364) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 1103500665357533196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211529) (lf 7674755336560062316552) (lf 3211529) (lf 3211529))) (node (node (lf 14563860617) (lf 126454307012636) (lf 114361557975110) (lf 14563860617)) (node (lf 106115557171377) (lf 123157785346106) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345441489) (lf 1130496975964553252) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408193) (lf 936849886958714892) (lf 3408193) (lf 3408193))) (node (node (lf 11208532131) (lf 126450682986536) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 136352864600136) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032805) (lf 1103500668712976446) (lf 8121032805) (lf 8121032805)) (node (lf 3408249) (lf 999880487445512212) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000375941) (lf 1008916276754251848) (lf 114354578571296) (lf 10000375941)) (node (lf 130304007577765) (lf 12214255668) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040730831) (lf 136354743648356) (lf 16040730831) (lf 16040730831)) (node (lf 16577781943) (lf 1044909887320227848) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 1116978477548339228) (lf 855780697632653354) (lf 5435957261)) (node (lf 12953526455) (lf 112162400469046) (lf 12953526455) (lf 12953526455)) (node (lf 136904298930377) (lf 1130525562193559572) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326223) (lf 828743704692031500) (lf 3326223) (lf 3326223))) (node (node (lf 14698127507) (lf 5637570600) (lf 936853181466984510) (lf 14698127507)) (node (lf 14161584323) (lf 981890277923520576) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 1130507971215212582) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 7969930265536739541004) (lf 3162443) (lf 3162443))) (node (node (lf 29139809902597) (lf 1117018059967332392) (lf 29139809902597) (lf 29139809902597)) (node (lf 128107668906181) (lf 119860458373196) (lf 128107668906181) (lf 128107668906181)) (node (lf 136355080093924) (lf 134705073340486) (lf 136355080093924) (lf 136355080093924)) (node (lf 85764591550475) (lf 792723704437309462) (lf 85764591550475) (lf 85764591550475)))) (node (node (node (lf 40134925950981) (lf 125353386082388) (lf 855780697230000164) (lf 40134925950981)) (node (lf 7449600047) (lf 109956934729780) (lf 7449600047) (lf 7449600047)) (node (lf 114912724066449) (lf 138000521560072) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056379) (lf 101166882029576) (lf 2056379) (lf 2056379))) (node (node (lf 1220755) (lf 105563585773596) (lf 882809992380973118) (lf 1220755)) (node (lf 12685107357) (lf 9150593966940080570422) (lf 12685107357) (lf 12685107357)) (node (lf 745501) (lf 137998776188950) (lf 745501) (lf 745501)) (node (lf 3162407) (lf 909804095509102604) (lf 3162407) (lf 3162407))) (node (node (lf 12684861581) (lf 102260219002920) (lf 1071971067906097222) (lf 12684861581)) (node (lf 97926681115943859833552900) (lf 126456722931776) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041039229124) (lf 1130517867088445482) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293529) (lf 7674584206371291693076) (lf 3293529) (lf 3293529))) (node (node (lf 30239321546787) (lf 819749695953223724) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979623499) (lf 704596) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960527) (lf 1130525566756962392) (lf 7449960527) (lf 7449960527)) (node (lf 9060401192) (lf 882806692101259286) (lf 9060401192) (lf 9060401192))))) (node (node (node (node (lf 548899) (lf 125351036878859) (lf 936838887815544864) (lf 548899)) (node (lf 1333122667058085924) (lf 8265060173910305767468) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 44535388872717) (lf 119853881704534) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 6124985639985762959368) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112711552868493) (lf 15301640203) (lf 828755801064947750) (lf 112711552868493)) (node (lf 169328347856916) (lf 1008926169741606964) (lf 169328347856916) (lf 169328347856916)) (node (lf 5973385285) (lf 137998104789004) (lf 5973385285) (lf 5973385285)) (node (lf 3260675) (lf 855758700689211400) (lf 3260675) (lf 3260675))) (node (node (lf 47832447049751) (lf 85769021194268) (lf 1044953872617767000) (lf 47832447049751)) (node (lf 105565935583414) (lf 102260353433658) (lf 105565935583414) (lf 105565935583414)) (node (lf 1843297) (lf 16442245152) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 101166882062348) (lf 3473717) (lf 3473717))) (node (node (lf 10625756967207516225564) (lf 13422362664) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 98531217821735768226848774) (lf 1117002666804428872) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071984270166999206) (lf 138004682637422) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3309935) (lf 936849887495585812) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483101701) (lf 102260219002891) (lf 107764488110112) (lf 2483101701)) (node (lf 1351104630041640972) (lf 1008900881645305900) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465227) (lf 1117012562409242714) (lf 5436465227) (lf 5436465227)) (node (lf 9224480056518695862450) (lf 7674521149379438624776) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647215) (lf 85769020833820) (lf 1071957877524906022) (lf 647215)) (node (lf 105015642841255) (lf 102266795671606) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106603593) (lf 137998641659924) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 8191291192222633558024) (lf 3326217) (lf 3326217))) (node (node (lf 14564139157) (lf 837764092583575592) (lf 130854232637510) (lf 14564139157)) (node (lf 1153027620231151800) (lf 136351925076026) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668560) (lf 1130507971080994852) (lf 140752589668560) (lf 140752589668560)) (node (lf 3547567) (lf 882782497476739084) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 123151745466408) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 1026932871938080844) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738601) (lf 1130534361105285182) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506553) (lf 8560199058696801173524) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221666949) (lf 13422362631) (lf 130849266253856) (lf 13221666949)) (node (lf 130303739076749) (lf 1026922976333217844) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065200842) (lf 1103458883646619656) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 206716307161192) (lf 8781388844198808289288) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 9731940489) (lf 7527091322972686172188) (lf 7453367404769078444074) (lf 9731940489)) (node (lf 136352328261814) (lf 1026920777310175286) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354476007624) (lf 137998775877654) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162391) (lf 7453151215494289850380) (lf 3162391) (lf 3162391))) (node (node (lf 102265185861778) (lf 126450682724392) (lf 8560262132181328658494) (lf 102265185861778)) (node (lf 1017928978064244931) (lf 105560230494272) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1603338648727339076) (lf 137999849930790) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211601) (lf 8560262104693537964044) (lf 3211601) (lf 3211601))) (node (node (lf 55528894341157) (lf 868392) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311039013001) (lf 9150593979034708475980) (lf 119311039013001) (lf 119311039013001)) (node (lf 136355080077512) (lf 138004682096710) (lf 136355080077512) (lf 136355080077512)) (node (lf 85770967351324) (lf 747680006213517334) (lf 85770967351324) (lf 85770967351324)))) (node (node (node (lf 9740205152082650513412) (lf 1106004) (lf 972874287541846052) (lf 9740205152082650513412)) (node (lf 11879678096) (lf 112155823800372) (lf 11879678096) (lf 11879678096)) (node (lf 8265082710607389065360) (lf 1103489669972656136) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105589) (lf 909823890879496200) (lf 2105589) (lf 2105589))) (node (node (lf 12013723795) (lf 8043681221830785957916) (lf 1044939578966605886) (lf 12013723795)) (node (lf 864795044787617948) (lf 136351656640566) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 696397) (lf 1130522263792844822) (lf 696397) (lf 696397)) (node (lf 3309863) (lf 6125057699778824273932) (lf 3309863) (lf 3309863))) (node (node (lf 2214846487) (lf 1035930175722176552) (lf 8781587038866296668234) (lf 2214846487)) (node (lf 125907840344261) (lf 918844280918343752) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041038983332) (lf 16443179184) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342687) (lf 747678906701889556) (lf 3342687) (lf 3342687))) (node (node (lf 56628540203047) (lf 7084387488397454164012) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 119853881704532) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833871) (lf 1130531064717836382) (lf 61030076833871) (lf 61030076833871)) (node (lf 136348502523944) (lf 1071957876451164182) (lf 136348502523944) (lf 136348502523944))))) (node (node (node (node (lf 1335429) (lf 900819990092513334) (lf 91264163037216) (lf 1335429)) (node (lf 58827831877675) (lf 1008900880974118956) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 1117015860944044118) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 7231790284410349322248) (lf 2007251) (lf 2007251))) (node (node (lf 112711552966797) (lf 868359) (lf 96768163889190) (lf 112711552966797)) (node (lf 30239992635415) (lf 1026943867054456884) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544182333624451366932) (lf 1130496974353940492) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326211) (lf 7674728314962298044424) (lf 3326211) (lf 3326211))) (node (node (lf 84023517546408279781031942) (lf 1008892084881113116) (lf 972881985465417790) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 1035930175722389562) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 138002668584992) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 909823891147931660) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 1026932871938015272) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 123158724870216) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 138003206307928) (lf 1908841) (lf 1908841)) (node (lf 3457393) (lf 882786895523250196) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630618117) (lf 12886007872) (lf 104458302767136) (lf 4630618117)) (node (lf 97318390292621) (lf 126455380754476) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 125359358771296) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 747672307484590088) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695889) (lf 774704903452196892) (lf 936839987327451174) (lf 1695889)) (node (lf 135802505322647) (lf 900819986669961270) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882121) (lf 134701986775060) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 8781623031379431981064) (lf 3260685) (lf 3260685))) (node (node (lf 118759605059732) (lf 1008900880973791272) (lf 1044949475108126800) (lf 118759605059732)) (node (lf 1597507) (lf 109964048269376) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1103500666968145956) (lf 7181475939) (lf 7181475939)) (node (lf 3342661) (lf 8781532961585907662860) (lf 3342661) (lf 3342661))) (node (node (lf 15235113123) (lf 1008926169741606952) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874249) (lf 13690896460) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 1130525565414785092) (lf 7047028777) (lf 7047028777)) (node (lf 3416479) (lf 8781587009179482718228) (lf 3416479) (lf 3416479)))) (node (node (node (lf 73735) (lf 112155823800331) (lf 1071971067906097184) (lf 73735)) (node (lf 8707709976289488486540) (lf 105558888153140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223437) (lf 1103464381204840456) (lf 6510223437) (lf 6510223437)) (node (lf 136905775456441) (lf 747672309632122888) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14026940553) (lf 100066027552796) (lf 7969903260431649685546) (lf 14026940553)) (node (lf 172627285393450) (lf 12214501430) (lf 172627285393450) (lf 172627285393450)) (node (lf 122610245066955) (lf 1130496975025029142) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 8559955859918876213260) (lf 3293463) (lf 3293463))) (node (node (lf 119859250970770) (lf 918834384642424872) (lf 1071964470836248644) (lf 119859250970770)) (node (lf 55531042021443) (lf 12885606464) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603338648727093284) (lf 1130522264866586662) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3277139) (lf 7674521155976508391444) (lf 3277139) (lf 3277139))) (node (node (lf 125905692565637) (lf 864785690750517292) (lf 125905692565637) (lf 125905692565637)) (node (lf 972891882211803272) (lf 126457528238156) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1630363545429098538) (lf 1130531063375659082) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 1008892084880637963) (lf 882802294054748182) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 900799099506311300) (lf 123151745466379) (lf 936849888569327652) (lf 900799099506311300)) (node (lf 3691421747) (lf 5772050484) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229187940496) (lf 1103492968507588616) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007229) (lf 1044931879700856840) (lf 2007229) (lf 2007229))) (node (node (lf 1220629) (lf 918820091528314908) (lf 999906881227702340) (lf 1220629)) (node (lf 35738356244511) (lf 8265006138411358617658) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690034775) (lf 1130531059885998102) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 828753600296828940) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 1008911876090232872) (lf 6375596055) (lf 6375596055)) (node (lf 918844288368394372) (lf 112163608428616) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273252903) (lf 16443113542) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424613) (lf 792727002838024212) (lf 3424613) (lf 3424613))) (node (node (lf 88859811120685952419553286) (lf 102266124582956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410282221763) (lf 1035951066443415636) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040902862) (lf 5534653800828964536328) (lf 16040902862) (lf 16040902862)) (node (lf 900814492534374444) (lf 8560172038198548529174) (lf 900814492534374444) (lf 900814492534374444)))))) (node (node (node (node (node (lf 286725) (lf 1116987274648551468) (lf 7969930271034297679894) (lf 286725)) (node (lf 1035927981061849222) (lf 864785693569187884) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119860593516738) (lf 1117018059967332436) (lf 119860593516738) (lf 119860593516738)) (node (lf 202317522337872) (lf 630578719320277000) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 42334217805837) (lf 1106006) (lf 7453367401470543560740) (lf 42334217805837)) (node (lf 12550856883) (lf 7114227764) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 1130525561388253192) (lf 14698569923) (lf 14698569923)) (node (lf 17248821441) (lf 909828288926007304) (lf 17248821441) (lf 17248821441))) (node (node (lf 10182981046450943836164) (lf 918820093004709916) (lf 122057602613318) (lf 10182981046450943836164)) (node (lf 11732417495893667069982) (lf 900822185693216826) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025195679) (lf 138000118136864) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391789) (lf 8191102043237306908684) (lf 3391789) (lf 3391789))) (node (node (lf 12819095703) (lf 12885426216) (lf 12819095703) (lf 12819095703)) (node (lf 47833655337027) (lf 109958277005384) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108608643239) (lf 138002669371472) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457383) (lf 882802293920530452) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335443) (lf 100064618692662) (lf 104465416306720) (lf 1335443)) (node (lf 12483657899) (lf 981879282807259180) (lf 12483657899) (lf 12483657899)) (node (lf 130306155323533) (lf 136347495776342) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 8559955857719852957704) (lf 2023603) (lf 2023603))) (node (node (lf 253969) (lf 900805692213231644) (lf 882806693175001126) (lf 253969)) (node (lf 11437512780695877238806) (lf 15301640244) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 137998105100300) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 999873890375745544) (lf 3514795) (lf 3514795))) (node (node (lf 12416376981) (lf 8486511165991677591580) (lf 972885284000301124) (lf 12416376981)) (node (lf 106115691421873) (lf 119859250413626) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025179345) (lf 134705744511008) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309887) (lf 1071953477733564428) (lf 3309887) (lf 3309887))) (node (node (lf 2886000675) (lf 119852807913512) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 126457259802696) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032807) (lf 138001460543550) (lf 8121032807) (lf 8121032807)) (node (lf 3506547) (lf 909808493555925012) (lf 3506547) (lf 3506547)))) (node (node (node (lf 10000343173) (lf 109960223178824) (lf 999906875724562464) (lf 10000343173)) (node (lf 130303739125901) (lf 1008906378532012084) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 9150621013826612281444) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 936823494652723208) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 918820090991247388) (lf 8560262118987189125158) (lf 1187857)) (node (lf 9076626847213796245654) (lf 8043699250522946633782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210438565960) (lf 137998641971220) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3244303) (lf 6124985642184786214924) (lf 3244303) (lf 3244303))) (node (node (lf 12550660253) (lf 105557411659816) (lf 882809985267433534) (lf 12550660253)) (node (lf 5570617411) (lf 918839884214009920) (lf 5570617411) (lf 5570617411)) (node (lf 15369789635) (lf 138000521805862) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 1071933684510670860) (lf 3293511) (lf 3293511))) (node (node (lf 29140078370853) (lf 1117015860944044072) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311039013061) (lf 8486484170782192386124) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835915977) (lf 134704133701702) (lf 136904835915977) (lf 136904835915977)) (node (lf 9060384779) (lf 82468069965846) (lf 9060384779) (lf 9060384779)))) (node (node (node (lf 1237127) (lf 112157300195339) (lf 7674593222366639472676) (lf 1237127)) (node (lf 7449468971) (lf 12885426228) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 1130494775062216712) (lf 123709085573325) (lf 123709085573325)) (node (lf 9445854497302812229816) (lf 828755799051681800) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5570207763) (lf 7527136358968959959068) (lf 118759605272664) (lf 5570207763)) (node (lf 9224227824150620029098) (lf 8412724203990356328502) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794715) (lf 1103489670912180246) (lf 794715) (lf 794715)) (node (lf 3277089) (lf 96766418747404) (lf 3277089) (lf 3277089))) (node (node (lf 1946329101) (lf 1116992771199516712) (lf 8560262135479863541828) (lf 1946329101)) (node (lf 97926090784102505085681668) (lf 8486529200181396406336) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132901) (lf 1130507971483648042) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178841) (lf 1071938082556870676) (lf 3178841) (lf 3178841))) (node (node (lf 1026915284114751620) (lf 1116987273641361452) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 125351037157460) (lf 1663051) (lf 1663051)) (node (lf 130307430383788) (lf 1103509466014089296) (lf 130307430383788) (lf 130307430383788)) (node (lf 100064618266664) (lf 1044931880640380950) (lf 100064618266664) (lf 100064618266664))))) (node (node (node (node (lf 548875) (lf 109960223064116) (lf 8560289131788860375062) (lf 548875)) (node (lf 57727112241189) (lf 109962706092076) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 868436) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 5534689829625983565832) (lf 974947) (lf 974947))) (node (node (lf 81000834017453136398098442) (lf 15033491552) (lf 1044925280483328036) (lf 81000834017453136398098442)) (node (lf 12550824083) (lf 125351037157428) (lf 12550824083) (lf 12550824083)) (node (lf 5704933445) (lf 1103463281961631756) (lf 5704933445) (lf 5704933445)) (node (lf 3195139) (lf 1044936277747367944) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 1008892084881096732) (lf 972891880533196880) (lf 1237015)) (node (lf 106115691372703) (lf 8412634134196832010298) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708908190) (lf 138001460477984) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375413) (lf 765688907164893196) (lf 3375413) (lf 3375413))) (node (node (lf 53330676293649) (lf 1026930672914726952) (lf 53330676293649) (lf 53330676293649)) (node (lf 98530627489893313900199942) (lf 1008916274136924232) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941351) (lf 134705745100904) (lf 135805726941351) (lf 135805726941351)) (node (lf 3441003) (lf 1044931880506163220) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1089541) (lf 900822189115768890) (lf 118759067680800) (lf 1089541)) (node (lf 24741897609229) (lf 981879283881033772) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 123159932829786) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859795) (lf 828744803935240200) (lf 1859795) (lf 1859795))) (node (node (lf 385035) (lf 1008892084880736284) (lf 972878685722574886) (lf 385035)) (node (lf 135802505339063) (lf 837769591886659638) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511405016791359471638) (lf 1130525561656688652) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227913) (lf 8191264170624869285896) (lf 3227913) (lf 3227913))) (node (node (lf 14564139159) (lf 10469851164) (lf 118759604551750) (lf 14564139159)) (node (lf 141300197695665) (lf 125356808634426) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564909264) (lf 134701986906148) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3440961) (lf 972878683977744396) (lf 3440961) (lf 3440961))) (node (node (lf 11476967587) (lf 7114227752) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852101) (lf 112155958083660) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258185) (lf 1130522266477199422) (lf 7047258185) (lf 7047258185)) (node (lf 3424633) (lf 1044916484390305812) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074117765) (lf 1026930675263766600) (lf 118753161953312) (lf 11074117765)) (node (lf 103915728511117) (lf 864793387331960884) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 15435907174) (lf 14966972619) (lf 14966972619)) (node (lf 136356019617974) (lf 792723703497785352) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 2214731785) (lf 10469408796) (lf 96768432324650) (lf 2214731785)) (node (lf 136902151184567) (lf 100061330178102) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272265) (lf 1103509461987557396) (lf 15101272265) (lf 15101272265)) (node (lf 3195157) (lf 7010429357724455305228) (lf 3195157) (lf 3195157))) (node (node (lf 14698373277) (lf 5771788328) (lf 972881979022819390) (lf 14698373277)) (node (lf 15235326147) (lf 1008911876090396736) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 1103489671985922086) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195211) (lf 8191291194421656813580) (lf 3195211) (lf 3195211))) (node (node (lf 55528894308389) (lf 15301640232) (lf 55528894308389) (lf 55528894308389)) (node (lf 119310502109321) (lf 8412724216084984234060) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108541542600) (lf 138003608223814) (lf 128108541542600) (lf 128108541542600)) (node (lf 819740897712504839) (lf 828752501456273430) (lf 819740897712504839) (lf 819740897712504839)))) (node (node (node (lf 9740061023700435124228) (lf 125351037141003) (lf 882802294994272292) (lf 9740061023700435124228)) (node (lf 106114751766673) (lf 981894675969933364) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556881) (lf 134702523547656) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105595) (lf 855780695350951944) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 7527172387765978988572) (lf 104465416372286) (lf 12013707411)) (node (lf 12953559213) (lf 125356540198966) (lf 12953559213) (lf 12953559213)) (node (lf 794709) (lf 1130514567211335702) (lf 794709) (lf 794709)) (node (lf 3211559) (lf 936825693675978764) (lf 3211559) (lf 3211559))) (node (node (lf 103914386137229) (lf 981886979388424232) (lf 999917870841004102) (lf 103914386137229)) (node (lf 112713432342723) (lf 12885770304) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074085041039229092) (lf 1130525563669954602) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342681) (lf 8191093040436098662420) (lf 3342681) (lf 3342681))) (node (node (lf 30239724216359) (lf 8264961094718503436332) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 1008926169741606996) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960495) (lf 1103509466550960216) (lf 7449960495) (lf 7449960495)) (node (lf 123154362794024) (lf 101165136658454) (lf 123154362794024) (lf 123154362794024))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523956) (lf 96768163627040) (lf 77978150488493595035746308)) (node (lf 1333122667058069512) (lf 112161729380396) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 5436448781) (lf 14630469718) (lf 5436448781) (lf 5436448781)) (node (lf 2023669) (lf 792714907404632072) (lf 2023669) (lf 2023669))) (node (node (lf 95118293049477) (lf 1117019160485757030) (lf 101166882275366) (lf 95118293049477)) (node (lf 1387137825643986964) (lf 119853881704500) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973385237) (lf 1103472078054785036) (lf 5973385237) (lf 5973385237)) (node (lf 3285391) (lf 7969849198544423469064) (lf 3285391) (lf 3285391))) (node (node (lf 10256632915856606773254) (lf 1116978477548601372) (lf 1071975470382039128) (lf 10256632915856606773254)) (node (lf 105565935583390) (lf 981886979388637242) (lf 105565935583390) (lf 105565935583390)) (node (lf 6510338081) (lf 16844898336) (lf 6510338081) (lf 6510338081)) (node (lf 3522869) (lf 855780695619387404) (lf 3522869) (lf 3522869))) (node (node (lf 87046201075363972919820304) (lf 112155823800360) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217821735768159698950) (lf 13422477384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108013067185963174) (lf 138001461477438) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3375473) (lf 1044936278552674324) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630585349) (lf 102260353220619) (lf 12348604448) (lf 4630585349)) (node (lf 164929764360204) (lf 123156845821996) (lf 164929764360204) (lf 164929764360204)) (node (lf 5436465223) (lf 14630600794) (lf 5436465223) (lf 5436465223)) (node (lf 2040053) (lf 7969669054559328321544) (lf 2040053) (lf 2040053))) (node (node (lf 81605370723245044590002182) (lf 10469310492) (lf 7674728331454972461094) (lf 81605370723245044590002182)) (node (lf 105015642841239) (lf 7379562420672666271798) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882133) (lf 1103472078591655956) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 8560226073697495678984) (lf 3178765) (lf 3178765))) (node (node (lf 14564139145) (lf 864785690750451752) (lf 1044946176573243466) (lf 14564139145)) (node (lf 1153027620231151792) (lf 7527172407557188288576) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589619408) (lf 134701180829732) (lf 140752589619408) (lf 140752589619408)) (node (lf 3178821) (lf 7453367388276404027404) (lf 3178821) (lf 3178821))) (node (node (lf 12013854883) (lf 125351037157416) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 1035940071327039564) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731139051561) (lf 134703328313412) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539321) (lf 7969930269934786052116) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221798021) (lf 13422878792) (lf 972891874627551264) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 12482723892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 1130480481410842632) (lf 1712209) (lf 1712209)) (node (lf 206716307161176) (lf 792724803009429512) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11879456909) (lf 819740899725983772) (lf 936842186350706730) (lf 11879456909)) (node (lf 1531963) (lf 1035927976699134006) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1103472078725873686) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 7674512144379207122956) (lf 3211543) (lf 3211543))) (node (node (lf 119857371906194) (lf 136347495333928) (lf 936856480001867844) (lf 119857371906194)) (node (lf 1613893) (lf 12885590080) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339044) (lf 1130514568285077542) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244369) (lf 792716007721582612) (lf 3244369) (lf 3244369))) (node (node (lf 88253503491431971867082756) (lf 16643981352) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107132035209) (lf 123158993305676) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030076801067) (lf 1130517869235929162) (lf 61030076801067) (lf 61030076801067)) (node (lf 85767544340491) (lf 792727002972241942) (lf 85767544340491) (lf 85767544340491)))) (node (node (node (lf 9740205152083120300038) (lf 688139) (lf 1044931881579905060) (lf 9740205152083120300038)) (node (lf 105564995944592) (lf 1008918473160097844) (lf 105564995944592) (lf 105564995944592)) (node (lf 941365585509941392) (lf 1130511267736879112) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105581) (lf 936845488643768328) (lf 2105581) (lf 2105581))) (node (node (lf 14161207443) (lf 8265042150715703230492) (lf 107763951255620) (lf 14161207443)) (node (lf 1564735) (lf 7379562422871689527354) (lf 1564735) (lf 1564735)) (node (lf 696349) (lf 1103503964563554326) (lf 696349) (lf 696349)) (node (lf 3408169) (lf 792723703766220812) (lf 3408169) (lf 3408169))) (node (node (lf 4228128799) (lf 102261695397928) (lf 8191327260602071187536) (lf 4228128799)) (node (lf 125907571875973) (lf 8043699260418551283784) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 134702926528574) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 7674593213570546450452) (lf 3514795) (lf 3514795))) (node (node (lf 88858040197222780681601030) (lf 837764094328520748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 1117012562409111636) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833839) (lf 1130534363252768862) (lf 61030076833839) (lf 61030076833839)) (node (lf 327687) (lf 855766397270605846) (lf 327687) (lf 327687))))) (node (node (node (node (lf 1597573) (lf 1008906378532012039) (lf 936839987327189024) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 1026915279752036396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 15033172054) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007219) (lf 666607516339306504) (lf 2007219) (lf 2007219))) (node (node (lf 774704907479523460) (lf 1106026) (lf 936845490657034278) (lf 774704907479523460)) (node (lf 34638307581975) (lf 1035951066443415604) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 134701986709516) (lf 52232775721031) (lf 52232775721031)) (node (lf 3350935) (lf 7969876220142187741192) (lf 3350935) (lf 3350935))) (node (node (lf 12282159251) (lf 10469687324) (lf 999903583229689918) (lf 12282159251)) (node (lf 21475369022) (lf 102261695610938) (lf 21475369022) (lf 21475369022)) (node (lf 6510288977) (lf 134704670638112) (lf 6510288977) (lf 6510288977)) (node (lf 3391803) (lf 936845488912203788) (lf 3391803) (lf 3391803))) (node (node (lf 2617548835) (lf 1035940071326973992) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 8486529204579442917448) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274597) (lf 134705745166440) (lf 7047274597) (lf 7047274597)) (node (lf 3482023) (lf 7674728321559367811092) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 918844284206678088) (lf 936853181466918944) (lf 2483200005)) (node (lf 130304007577771) (lf 11543593004) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 126458870415456) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 96766150311944) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302663) (lf 8043555121041219354652) (lf 972868784883286054) (lf 1302663)) (node (lf 135801968320663) (lf 8265042165009354391606) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 138000521658388) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293453) (lf 8781695088973470040072) (lf 3293453) (lf 3293453))) (node (node (lf 972878684649324680) (lf 1026915279751708712) (lf 1044953873154637912) (lf 972878684649324680)) (node (lf 4765294659) (lf 918839882737614912) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 1130525563267301412) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 909804095509413900) (lf 3162439) (lf 3162439))) (node (node (lf 8338730055520019054755) (lf 1026940568519524392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745161) (lf 1008918473160179788) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 1103509465208782916) (lf 66527500509225) (lf 66527500509225)) (node (lf 3383707) (lf 8191327227616722354196) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 112159246434380) (lf 1044953867785797664) (lf 188423)) (node (lf 8707709974640019669132) (lf 1008911876090232884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 1130485978969063432) (lf 6510223433) (lf 6510223433)) (node (lf 141303956185273) (lf 7674593206973476683784) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14027202705) (lf 7527109337371195686940) (lf 104465954111550) (lf 14027202705)) (node (lf 12819341499) (lf 981884780365398070) (lf 12819341499) (lf 12819341499)) (node (lf 14967070931) (lf 134701986791446) (lf 14967070931) (lf 14967070931)) (node (lf 3326231) (lf 8781316788803793485836) (lf 3326231) (lf 3326231))) (node (node (lf 1286173) (lf 100061195714600) (lf 7969930296323065118788) (lf 1286173)) (node (lf 46734412161093) (lf 119859653066816) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474425541) (lf 1130525563401519142) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490133) (lf 81368558338068) (lf 3490133) (lf 3490133))) (node (node (lf 94569074278532) (lf 94563637559340) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249731208) (lf 13691076684) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1630361895557480490) (lf 1130534361910591562) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1116978478555529244) (lf 96767090147350) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 106507) (lf 125353386082390) (lf 972878685588357156) (lf 106507)) (node (lf 3959857203) (lf 119852807913524) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 1130514566271811592) (lf 5839167571) (lf 5839167571)) (node (lf 1941693) (lf 1071953477465128968) (lf 1941693) (lf 1941693))) (node (node (lf 29139004465171) (lf 8043699236229295472668) (lf 1044942877501489220) (lf 29139004465171)) (node (lf 35738356211759) (lf 8486367067296275890234) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909938767) (lf 1130534358420930582) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195179) (lf 7231871351402665394188) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 1026926274868150312) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 109956934828104) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808365639) (lf 16845766726) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457381) (lf 765693305211404308) (lf 3457381) (lf 3457381))) (node (node (lf 88859811120685952352403462) (lf 864785692092792876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982156300482) (lf 123152416637012) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1958094) (lf 6272523563778688778248) (lf 1958094) (lf 1958094)) (node (lf 918828887084204043) (lf 936831191234428950) (lf 918828887084204043) (lf 918828887084204043)))))) (node (node (node (node (node (lf 548869) (lf 11543830572) (lf 8191291199919214952470) (lf 548869)) (node (lf 126456052375686) (lf 105564659515436) (lf 126456052375686) (lf 126456052375686)) (node (lf 1679437) (lf 15301640276) (lf 1679437) (lf 1679437)) (node (lf 24696963176) (lf 7453115184498247565320) (lf 24696963176) (lf 24696963176))) (node (node (lf 80999653353768227677749252) (lf 704523) (lf 8560172045895129923620) (lf 80999653353768227677749252)) (node (lf 12282388643) (lf 136347495596084) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 1103509461182251016) (lf 14698569875) (lf 14698569875)) (node (lf 141303889002688) (lf 936849886690279432) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10537312403) (lf 112160655638556) (lf 127555160834118) (lf 10537312403)) (node (lf 11732412989545260630046) (lf 109963645616186) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123160269373646) (lf 16443113504) (lf 123160269373646) (lf 123160269373646)) (node (lf 3440941) (lf 8560036924712169029644) (lf 3440941) (lf 3440941))) (node (node (lf 14966579351) (lf 918844280247222312) (lf 14966579351) (lf 14966579351)) (node (lf 56629748359235) (lf 1117002666804412488) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407277777063) (lf 134704671359064) (lf 131407277777063) (lf 131407277777063)) (node (lf 3228009) (lf 96766955929620) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1597587) (lf 1116992772206690358) (lf 107763951239200) (lf 1597587)) (node (lf 102266125508770) (lf 11543429164) (lf 102266125508770) (lf 102266125508770)) (node (lf 130305886822541) (lf 868438) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056419) (lf 8781316786604770230280) (lf 2056419) (lf 2056419))) (node (node (lf 385041) (lf 918820090991149084) (lf 101166210400294) (lf 385041)) (node (lf 101717107957927) (lf 15435874356) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 1130514566540247052) (lf 65426780905495) (lf 65426780905495)) (node (lf 3383707) (lf 1044909887320539144) (lf 3383707) (lf 3383707))) (node (node (lf 14563860629) (lf 123155772080156) (lf 999906881764573252) (lf 14563860629)) (node (lf 106115691389105) (lf 8412724206189379584058) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490649) (lf 138004682096672) (lf 141302345490649) (lf 141302345490649)) (node (lf 3350935) (lf 855785093665898508) (lf 3350935) (lf 3350935))) (node (node (lf 3422871587) (lf 123151745450024) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745223) (lf 1117002666804592712) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274569) (lf 1130514569895690302) (lf 7047274569) (lf 7047274569)) (node (lf 3252619) (lf 936830091722801172) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 981894678989979720) (lf 1044942872669356064) (lf 11074084997)) (node (lf 103915728511141) (lf 1026920777309929524) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448523) (lf 126459138850916) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 972852292208558088) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 85767544537116) (lf 8560289140584953397286) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 8265060179407863906358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900407449987498056) (lf 1130514567077117972) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260687) (lf 6272559594774731063308) (lf 3260687) (lf 3260687))) (node (node (lf 14698143901) (lf 109955995041832) (lf 7969876249829001691198) (lf 14698143901)) (node (lf 6644359235) (lf 112163071557696) (lf 6644359235) (lf 6644359235)) (node (lf 15369789603) (lf 134702523793446) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 7969903243938975268876) (lf 3342663) (lf 3342663))) (node (node (lf 24741763391493) (lf 15033172008) (lf 24741763391493) (lf 24741763391493)) (node (lf 128107132035269) (lf 981896876067078220) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 138002668585030) (lf 136904835899593) (lf 136904835899593)) (node (lf 9060401163) (lf 936831191234117654) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1368199) (lf 9060401236) (lf 8781397866791225835556) (lf 1368199)) (node (lf 4228243495) (lf 918844280247222324) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573321) (lf 1130496974085505032) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445854496202495295672) (lf 765686708141637640) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3422740499) (lf 864776895999770652) (lf 127555698294888) (lf 3422740499)) (node (lf 12953559227) (lf 8486511180285328752694) (lf 12953559227) (lf 12953559227)) (node (lf 745557) (lf 1130511268676403222) (lf 745557) (lf 745557)) (node (lf 3195173) (lf 882782497342226444) (lf 3195173) (lf 3195173))) (node (node (lf 10537312397) (lf 12214255656) (lf 972891874627551302) (lf 10537312397)) (node (lf 97926681079912863791333380) (lf 125357211287616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 138000118366250) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227993) (lf 792723704303091732) (lf 3227993) (lf 3227993))) (node (node (lf 125355869642884) (lf 11543150636) (lf 125355869642884) (lf 125355869642884)) (node (lf 50033081294923) (lf 7114244180) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 1130534362313244752) (lf 1957999) (lf 1957999)) (node (lf 112159246352424) (lf 1071953478404653078) (lf 112159246352424) (lf 112159246352424))))) (node (node (node (node (lf 286739) (lf 9060401204) (lf 96768029392928) (lf 286739)) (node (lf 57727112241161) (lf 918828887621337132) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 16643981396) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 666607513789169672) (lf 974899) (lf 974899))) (node (node (lf 95118293082253) (lf 1117018060974129252) (lf 8560226089090658467876) (lf 95118293082253)) (node (lf 837769598262853778) (lf 136347495612468) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704933397) (lf 1130484879725854732) (lf 5704933397) (lf 5704933397)) (node (lf 3227907) (lf 1071957875511640072) (lf 3227907) (lf 3227907))) (node (node (lf 47830836371475) (lf 1026906483659014172) (lf 1044949474571255888) (lf 47830836371475)) (node (lf 105015911309471) (lf 918836585679126586) (lf 105015911309471) (lf 105015911309471)) (node (lf 123160269275294) (lf 134703328296992) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391797) (lf 7453250294686092181516) (lf 3391797) (lf 3391797))) (node (node (lf 10625612834976808796176) (lf 1035937872303685672) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217785703672605851654) (lf 1026930672914841672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365787996386) (lf 138004279984232) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3211631) (lf 1071953478270435348) (lf 3211631) (lf 3211631)))) (node (node (node (lf 872488965) (lf 900822184887795723) (lf 127555160834080) (lf 872488965)) (node (lf 164929764409380) (lf 119858310889516) (lf 164929764409380) (lf 164929764409380)) (node (lf 1062963875027648652) (lf 125358956118106) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859763) (lf 7231799291609604079624) (lf 1859763) (lf 1859763))) (node (node (lf 385055) (lf 1026906483658653724) (lf 999900283486847014) (lf 385055)) (node (lf 101717107859607) (lf 837769592020877366) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1103509461450686476) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 8560199052099731406856) (lf 3260681) (lf 3260681))) (node (node (lf 12416360585) (lf 136349911810076) (lf 122058139484230) (lf 12416360585)) (node (lf 869299194305118384) (lf 126456320278586) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958062288) (lf 138000521789476) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473729) (lf 1044936278015803404) (lf 3473729) (lf 3473729))) (node (node (lf 12013838499) (lf 136347495596072) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874309) (lf 981896874993287244) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258153) (lf 1130525565012131902) (lf 7047258153) (lf 7047258153)) (node (lf 3449251) (lf 1071938082557181972) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 1026930672914726923) (lf 122052099489824) (lf 13221601413)) (node (lf 130304007577741) (lf 102260219002932) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 136354877866086) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 828752500516749320) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 7084369465202851627036) (lf 972874287944499242) (lf 5435957257)) (node (lf 16711622839) (lf 981884780365381686) (lf 16711622839) (lf 16711622839)) (node (lf 16711950553) (lf 1130531059751780372) (lf 16711950553) (lf 16711950553)) (node (lf 3227925) (lf 7231790286609372577804) (lf 3227925) (lf 3227925))) (node (node (lf 14698373279) (lf 123151745187880) (lf 1044939574134489150) (lf 14698373279)) (node (lf 14161633475) (lf 1026926274868314176) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1130511269750145062) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 8560226075896518934540) (lf 3244363) (lf 3244363))) (node (node (lf 55528088969221) (lf 1117019159478976552) (lf 55528088969221) (lf 55528088969221)) (node (lf 128106595131529) (lf 8486511192379956658252) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425608) (lf 134705744511046) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 819740903148535836) (lf 792724803948953622) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 9740205138888510980100) (lf 126452897726548) (lf 96768029671460) (lf 9740205138888510980100)) (node (lf 105564995944592) (lf 1008916274136809524) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085524113) (lf 138001058430984) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056429) (lf 882802293115224072) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 900805693018800156) (lf 936853187909517374) (lf 14161191059)) (node (lf 12953559197) (lf 126456051843126) (lf 12953559197) (lf 12953559197)) (node (lf 794701) (lf 1130517865746268182) (lf 794701) (lf 794701)) (node (lf 3227943) (lf 999876089398689804) (lf 3227943) (lf 3227943))) (node (node (lf 103364630315148) (lf 1008908577555300392) (lf 1044953867785797702) (lf 103364630315148)) (node (lf 125907571876035) (lf 136352327729216) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003056068993060733092) (lf 1130531061228175402) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277151) (lf 792724803814735892) (lf 3277151) (lf 3277151))) (node (node (lf 56628540153895) (lf 8412535047308448284716) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979607107) (lf 1026940568519524436) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449927759) (lf 1130534362850115672) (lf 7449927759) (lf 7449927759)) (node (lf 125351036780551) (lf 936849887629803542) (lf 125351036780551) (lf 125351036780551))))) (node (node (node (node (lf 1106053) (lf 425991) (lf 101166210138144) (lf 1106053)) (node (lf 1400875) (lf 94563772039212) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1026943867054456918) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056437) (lf 828743704423596040) (lf 2056437) (lf 2056437))) (node (node (lf 112710479093893) (lf 15436144742) (lf 855780697364217894) (lf 112710479093893)) (node (lf 169328347742228) (lf 1117012562409111604) (lf 169328347742228) (lf 169328347742228)) (node (lf 48933972254741) (lf 1130493675819008012) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293443) (lf 882780298453483528) (lf 3293443) (lf 3293443))) (node (node (lf 10256777031044682629126) (lf 10469670940) (lf 1071984266475061352) (lf 10256777031044682629126)) (node (lf 105565935550622) (lf 1008908577555513402) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690018385) (lf 138002265882656) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359031) (lf 882802293383659532) (lf 3359031) (lf 3359031))) (node (node (lf 10625756967207516225552) (lf 112155958018088) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1646665) (lf 119860189937736) (lf 1646665) (lf 1646665)) (node (lf 1108016365787996326) (lf 16443179078) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3408241) (lf 855765297758978068) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1409392645) (lf 1026922976333217803) (lf 114361557975072) (lf 1409392645)) (node (lf 97318390292645) (lf 9150611975841031946284) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 136354072559706) (lf 6376005711) (lf 6376005711)) (node (lf 2007269) (lf 8191029983444245594120) (lf 2007269) (lf 2007269))) (node (node (lf 1187975) (lf 7084324429206577840156) (lf 8191237165519779430438) (lf 1187975)) (node (lf 100617327796375) (lf 8265006136212335362102) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348809) (lf 1130494775867523092) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 8191327221019652587528) (lf 3195149) (lf 3195149))) (node (node (lf 101165137297544) (lf 94563637493800) (lf 972891881070067792) (lf 101165137297544)) (node (lf 1153027620231119024) (lf 900825484228100160) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1859683) (lf 137999715713060) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 7674728317161321299980) (lf 3195205) (lf 3195205))) (node (node (lf 15235080355) (lf 136347495612456) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 112157300260940) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032777) (lf 1103496271069052996) (lf 8121032777) (lf 8121032777)) (node (lf 3187075) (lf 8191291198819703324692) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 13422362635) (lf 999913472794427424) (lf 7231862348606289805445)) (node (lf 8707709976289488486564) (lf 918839882200645684) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465225) (lf 1103463281693196296) (lf 5436465225) (lf 5436465225)) (node (lf 206716307046488) (lf 828753600028393480) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14026940557) (lf 819740899860201500) (lf 972870983906541610) (lf 14026940557)) (node (lf 1414164371814629418) (lf 100062672355382) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6107586635) (lf 1130493676490096662) (lf 6107586635) (lf 6107586635)) (node (lf 3227927) (lf 7969660049559096819724) (lf 3227927) (lf 3227927))) (node (node (lf 119859250970780) (lf 426024) (lf 972885277557702724) (lf 119859250970780)) (node (lf 42336097181763) (lf 1008911876090413120) (lf 42336097181763) (lf 42336097181763)) (node (lf 13134550210374361710628) (lf 1130517866820010022) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3260753) (lf 7231799298206673846292) (lf 3260753) (lf 3260753))) (node (node (lf 88255274378863047984037892) (lf 819749693805723692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906121) (lf 9150611993433217990732) (lf 128107668906121) (lf 128107668906121)) (node (lf 61030076604459) (lf 1130522267282505802) (lf 61030076604459) (lf 61030076604459)) (node (lf 85770967367708) (lf 101166882144278) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 13490004101) (lf 119852807929867) (lf 855785095276511268) (lf 13490004101)) (node (lf 12886352016) (lf 1117004865827602484) (lf 12886352016) (lf 12886352016)) (node (lf 1008921229322190992) (lf 134699301781512) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105533) (lf 972874285662797832) (lf 2105533) (lf 2105533))) (node (node (lf 1466515) (lf 9150485866255372320796) (lf 936856486444400708) (lf 1466515)) (node (lf 35738356244535) (lf 7527136375461634375738) (lf 35738356244535) (lf 35738356244535)) (node (lf 630813) (lf 1130525562327777302) (lf 630813) (lf 630813)) (node (lf 3457321) (lf 7674584201973245181964) (lf 3457321) (lf 3457321))) (node (node (lf 6375612447) (lf 12482723880) (lf 8781623070961850581072) (lf 6375612447)) (node (lf 125907840311429) (lf 8265060189303468556360) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616135) (lf 138001461411902) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375461) (lf 8191102047635353419796) (lf 3375461) (lf 3375461))) (node (node (lf 88859811084653856798556166) (lf 8264979109117012951084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813212455107) (lf 14630469716) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503516619794991923246) (lf 1130534363923857512) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 1105960) (lf 7674701301061115166742) (lf 1105960) (lf 1105960))))) (node (node (node (node (lf 1204359) (lf 1008906378532012043) (lf 96768432095264) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 1035922479140995116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 1117018059967332438) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 7453151213295266594824) (lf 2056439) (lf 2056439))) (node (node (lf 918820095555379332) (lf 868363) (lf 972874287676063782) (lf 918820095555379332)) (node (lf 65424633159703) (lf 1117015860944044084) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775720983) (lf 138000521592844) (lf 52232775720983) (lf 52232775720983)) (node (lf 3416479) (lf 8560172030501967134728) (lf 3416479) (lf 3416479))) (node (node (lf 12282224791) (lf 8265123215508996046876) (lf 1044939579503476798) (lf 12282224791)) (node (lf 175926223028256) (lf 1116994970223018042) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510288929) (lf 138003205521440) (lf 6510288929) (lf 6510288929)) (node (lf 3473723) (lf 972874285931233292) (lf 3473723) (lf 3473723))) (node (node (lf 2885984291) (lf 1117004865827602472) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 9150611991234194735176) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755045) (lf 138004280049768) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539313) (lf 8191237155624174780436) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4630683653) (lf 918844280247222283) (lf 107756837699616) (lf 4630683653)) (node (lf 103915460059301) (lf 136350985551916) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 15033253984) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 101164196823048) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 94568469331996) (lf 1044926379994955814) (lf 1695879)) (node (lf 7010591510958326464662) (lf 9150485880549023481910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 1130507970007253012) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326221) (lf 5534689831825006821388) (lf 3326221) (lf 3326221))) (node (node (lf 118759605059720) (lf 1116987273641295912) (lf 1071975470918910040) (lf 118759605059720)) (node (lf 5033730115) (lf 8265060184905422045248) (lf 5033730115) (lf 5033730115)) (node (lf 7181459523) (lf 1130534359360454692) (lf 7181459523) (lf 7181459523)) (node (lf 3211591) (lf 936825693676290060) (lf 3211591) (lf 3211591))) (node (node (lf 1351717) (lf 14630469672) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 13690912844) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751456828358694338600) (lf 1130531062973005892) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 85770966892555) (lf 8560262109091584475156) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 319495) (lf 1026932874287022156) (lf 1071975465952673824) (lf 319495)) (node (lf 8707709976289488437388) (lf 1026926274868150324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416017) (lf 137997836353544) (lf 5436416017) (lf 5436416017)) (node (lf 136904835801273) (lf 8560036922513145774088) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1204243) (lf 837755298235498524) (lf 107764488994884) (lf 1204243)) (node (lf 12685107371) (lf 1026920777310191670) (lf 12685107371) (lf 12685107371)) (node (lf 14967070923) (lf 138000521674774) (lf 14967070923) (lf 14967070923)) (node (lf 3178785) (lf 792716007184711692) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 1008906378532012072) (lf 8560226106682844512324) (lf 18143888187405)) (node (lf 55530505183301) (lf 8412724209487914467392) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425509) (lf 1130534359494672422) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359063) (lf 936830091722489876) (lf 3359063) (lf 3359063))) (node (node (lf 125355869642914) (lf 94563771777068) (lf 125355869642914) (lf 125355869642914)) (node (lf 1044953874296242312) (lf 136353133035596) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906676941) (lf 1103500669920936016) (lf 15906676941) (lf 15906676941)) (node (lf 10469212167) (lf 936845489583292438) (lf 10469212167) (lf 10469212167)))) (node (node (node (lf 352267) (lf 126452897726550) (lf 1044936279626416164) (lf 352267)) (node (lf 3557187619) (lf 123151745450036) (lf 3557187619) (lf 3557187619)) (node (lf 5839151171) (lf 1130517864806744072) (lf 5839151171) (lf 5839151171)) (node (lf 1153058959936815292) (lf 855785093397463048) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 46732801122323) (lf 8265060165114212745244) (lf 111062486171718) (lf 46732801122323)) (node (lf 35738356211743) (lf 864793390150582330) (lf 35738356211743) (lf 35738356211743)) (node (lf 105784551419033653416149022) (lf 134701180551200) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 747674508655378444) (lf 3244331) (lf 3244331))) (node (node (lf 1302679) (lf 1035933474257109032) (lf 1302679) (lf 1302679)) (node (lf 1026930679425286276) (lf 981894675970031688) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029808136231) (lf 134703731834954) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539301) (lf 7453250299084138692628) (lf 3539301) (lf 3539301))) (node (node (lf 127005875298467) (lf 864785692227010604) (lf 127005875298467) (lf 127005875298467)) (node (lf 113263389532354) (lf 1117015860944044116) (lf 113263389532354) (lf 113263389532354)) (node (lf 16040902862) (lf 792710509358055432) (lf 16040902862) (lf 16040902862)) (node (lf 981879282806915083) (lf 972859988790263830) (lf 981879282806915083) (lf 981879282806915083)))))))
set_option maxRecDepth 524288 in
private def p32690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6c10085751a0a3404012802903362aa40e2815902b628f410f816f0182026c37e84050bfa2f743dc8d171a4e0f9c3c7c78f0bed4a2e5549289820230328eac0b523aa01ba8fcc019008637ae0b7815889fb1a7c07586a7030637aa0cac669060230d427d84fd23f206526f5c67124fa2bfc33682f5066619a416881330a6230d46068c51184e30fc25a84fb1bd53066336853119b2340c6ae8d5b093e146460c475d8ce219b409783328d4b1a943ae469f8d3e4672394c67101721ca413752878cd60c9c189469f8d3e2bc25b6c6690cd6056c0ab8671004a0064075872903b9292628c849f09f214c460c4729849205ba34fc28313a61ca4628863f0d3e2aa2394c72916da19ac16892171b291ca652482830e512926524827d0e514a1616582c28f5b1ebc3d65283a3ba338a940c2cb066549fe13e8292a4fb0c6c93e919c95ff19ac57f927d95e20bdc5b6472985b21c6e18e87290e3549ee13e82908b3f167c8c551dd82fe477293bc6690cd649da93cc6690cd600bc0188ca1197e49de075816702b149d622585fca39702e48e5527388a217f2938c44b018549be9328318a4db11046a9522981a648a2935c0eb23e549a60d581dca4c719ac93152678cd60b441678312a4cb03042fe526386320b2c18a52619a2e05cc676525f82e234140b991dd19b51bee3db86faa4bb06242884ca5888610e42188ca50d39496e3348401194a101c0178088a4b31e9c3775257822a336a92ac6e30d5b1e9c35652538bae3552348c691243d494602e80b52422046a927c669094a14446ae524d8f7a1c6a925c0c1063132963348401194a106c6e352498522491e8e086528e1f1c3c14852459aaa15fc6e152438f721ada8f5c5550eef184c8f58776a48317a461a523f809a0272915c07f00be0694915821f0dda48f63dc86fca41f483c377523b80be48aa91cc6c10f6e1ad2914c04301391bae22392288d3b10fc2218dc28d331d1c05a869d0d951a2e37586f30d161a643548745241148de36280b4a46b02d436086c50d161a443548741241348240385233816a0e3c36292318f4e1d02917c6f30ee21d12916c19b045148ae0d281f6a45319a48f15227868648962528394a44719a42885221804a08a290fc6d70229487603680030229486e02391a2a433111c061521783020c6290ad21101691a5634a80b4a4271e9c36b52118dae483e3d386c48d2b1a543635209800e0e3a0e7c7b70da5072e0e381cf0396278a901c05d006603348fac06d23d302d48ead1d50d51476e03382a904014746338866d0cd60c5418c82a9067137063358dee9b4319c4337866b23ea483c6e08da104ae37be0d982289b4337046f78da09bef0c6c0c74def8cd60c9c15483129b83483c69f92092406357c8e8820b041a322c6d08df700c6010c03d83cf07ae04a409783d51a4e37046e98def19fa33446f391970942148c24b8be2a3a3476c9078d3f1abe067402f9209240647d43358d93047635c403f8261242247a418c831505320c9c0fa86ef0f4e474436280c3086202d28f4d1f5241208ec6b8826100fe017c33581891bea474c05a86c50d221bbc8ec829923d148468fa92091b2608ec90786270c5606f46939203019a03446458de70086060490851e9a3d20c4a34ac6950db20452908c0630cd618ac31486270c3e0c6418a80c3064e111c8ca82c506a604748d5520fa41247d41248d92a3db47b4375520d8b86078a905c7b70dd548260c091f5241219ac8f48314a41319c4337866b04b6481e12f9205835a08a2901d1f50cd602e418a826d1b2548063db873ca3ff1ee436151f5a3ea36828fec6df0321472e338866d0cd6472a8fdc18f23f302d48ea86dea3ef19ac3348156a3a318ac30f806500ce0b148e851f58cd6364c1938315017209ba8f9c1810d4d47c636c87910de147be08a806d0da647b63db86a88d9b1ee436651eb8f7a1e828f4c3271b41479e3358224a3cb03446f351e3883610028f0c6990de51e2e3dd878aa3bf1bcc05a86990d914776335866923ad077e0ef801b03cd476e69381710cd619a40b991d719f947660d281f4a3af03c40ad51d58f6e1b028e9c4411ba5474633580bd0631473e05c8318a39b019c3cdc1ab04011a8e351879aa397036419c8314a3931944350c7ad0d421e6430351c7803a00a40ee471980924652353c66b0cd2056a34fc2d90e361c74353869f0e1a1ea438c82910ca6083415051c5836a06dc31946a58d4a1eca048c091085d46d68da871aa3870a4c8e0c7ab237f1eec38751bd8f5a1a84396831c8ebf1d7c35387a90ca946ee32486350d060b3433247298d4e1ca28dcc7290e2f1ef438b51b7946213b450e51b58f7a1ea2388c7bd0ebd11ee3d7871088e311c405d847aa3670064013837a8ccf1a0433351b185da19fa8d7c743235b1e4436c51ab817e00aa8d4c1af036218ca8d3c44d0809469622880c2a347018c1ea807aa34318d4333519f889211e28cec66b1661466e03180d900f5466603183cf00f5465e3368534a32714a433f450b8692464a283c50b0182141a8cac06301b60f2403d5193882e111c1fe51918bc618a430d918f85e219fa8c6c2ef0cfd462e329855523131eac3bcc7bb0ef1461e314861b230b178c33f518388ce11bc06151818b7a130c32b517f8c7e19528bec28305ee0b5a8bdc1ef0425) (ReplayFast.packedGroup 6 0xe3a648c0c100b618041f4857519d633ec1d592088e53477466f91dd030633dc369818119c602b466c8dc119b6098c66980cd02e2016c03f80b50d8e1e4439186c982e202e418285f3863609da1f4c0c10b0e18020f4d1dd015a33646e08cdb2516030405e86690f3608041038cd7005208442028cfb19da161c2eb8cfc815b4a2c0c1818123ba05c402d86690c56187c33581e9059202b42f98cd319c633dc06682670da61b246508729016a324436086c30d8a00bc3db87b90f4e1ad434686ef23b2082c66b92a319b606941f4815902ba021c10d8ab2a3b319ac8ec81f5245a336a364d1dd19be17ce36485f323df033468445f38d9202b48ee81810c56187c0f482c92516060c0b880c100b647bc1058d8b1a124ae42f98791192e496a8f7c0ad02e24b0c13386f380b648743b886f303ea003c00291eea43b016c35886db24391b2636480ad23ba0604315861f03d20b244b3520fa41e07ea961c0ad23ba0604315861f03d20b240c1805b0cd249e46868daf019a01b43578791192e2b8a92dc66915c5325e37286d902e2016c334866b022a046406f84fb02b205740c846c9817209dc10592c5015a060c0b880c100b619ac18d925b04ce4b0c9648d2b1a7a4acc1148c97033601f43648304a593060c9518d6d254605c406080b904e617f41248d711936111403e80b5060a1b1c963c7910e454b1605c80cd018e340460c8c92a587099c056928b030605c4060805b0be61e443918304a44b05c402d86690cd6489292dc0ad2516060c0c081710182016c334866b1a1a34cc06692a31aca17cc3c886d90dca489608a818f01be496a056d28b030606040b880c100b619a4961829d015a34346d7820b03da07bc0668d771a664a8c6b2807f0bfa36cc22285d7016a369c36284050f4e369419d874124494b0e0c091dd1bee47743948c91005e060c67b86d30302338c1338cd3019a05c402d8ca1016a1b0c3dc868d0d821edc36f86a90d6a4a2c05c86690cd601b40f583e902b205740c7808725830c6c95fc22b04dd0fa68ee8cd3018219a401380df01d6101400a8cb119da0fa40af80888e5347740c18cf70da60604671826719a603340b8805b194202d436087b70dbe1aa493b8cb1006201b41058cd70e520c02650c07f00fa336c9598c908da7110467540ad8302016c334866b053a49e468680cd00da1aa435587b70f721b0436986b7197e02b41308d771aca479c959822904563284012808724b705740ac4cbf8302060c6d7817100b6496c65f80e1022e12946d2525b8302343406681831b5e05c4060805b0cd219ac93b80eb1942056403e815d016a10f421b844124b6369a6fbcd77053a337a394c15d23ba05c466b8cd31bee1ca295ec171017219c4337825d1a0237dc13745f384c2069403f86c70de202d40fe85750be618048e98df4a57719ac90b51ff802a02d48ff868c8e031dc438052b98cd634bc9028d628d931c8439287a70ee21bbc36481fd016a15d4222860123a54a8e0d692a28e731e9c39c52b7835a096a3a3c7270e8d4ad61938276a56719ac11d8224a56317f46af52afa38249ea91cd23901694ab60268241255706b40ee52a98d8602d2953c0cd1a054a960ca8320a54719ac11b8226a54349540c7529f85520cd28edc1ab23b54a76313861f0b294a6e02d80c7010e01bc94cc6ad0d714a5e33581810629087603f821c8e1f1eec38752958ce219a4335826f017203540ab92938d4e03ac0b7528d8ce219a4335801900a201346f5528b8cd230d42738c0ca4fb095c91fc25d01aa09da8ced1dd0c56187c09b926b058534a62fe8d268e3b1eec38e4aff80b603340b9818f022a292690986e2913f02e413b489b84fa470a3c7c6690cda141c28884670a691bde3368a488d3f035460c44fd8e021dc435e43e781aa0924137430181aa092491f41958f5a1cb20a1c9d30d3e467427e83e715e2477444e86690602227c0ca889b0182060c67b814319b2081c6e0879b040215d466d8cd70052066c55481c5080a087c67686fd087a17f43dc878f19f9050e8ee8195113602e4336867124fa2bfc17a8335113a19a433581ef189a050c0ac816f1a52335c37b820b00863172694c66d0ce249f457f82f5066a30661248272828702e48ee8cb10032050c37b892d02be3244124809c913747740ca866d0ce249f457f82f5066a2274334866b02ae1a9c0b78025003203541008cd903de31345b686f799ae2aa410581cd041a31746248cfb0b8601ea0cac66d0ce249f457f82f5066a227414e81950d4e009410086710cd219ac0ab816f186a2aa45b68d29038a28f404d84e917b9065614e889d0ce219a4335819502de24b40ac8025040232dc0af8c98832b060c06080b9053a477444e86690cd606544968159004a08049458cb6832b0a7444d889f0ce249f457f866d05ea0ccc0ba815d0dee32dc60c8d5d01c204d463280cd031e06543719213022d1bde14e82830cda19c493e8aff05ea0ccc44e86170c4e19bc103879b15524a3451e81c505221c4c1688c510f3a1bdc109859b0b6615b4624528d913a1e6c14e828301364a3462481cd0b5e0a4410992918e264a3e3ce86f6a51b2f7430b86270cde15b42e18ba908ea11646138de3094a371a1f3c4fd0d3e467444e89d30ce219a43358af1060230d444f91dd19a60a7468182071b82)) (q (ReplayFast.packedGroup 6 0x7a40885253a4a6357a971c40708e94b866c584a519bd4b7e1308d44a30310c421a84332302370a6e9cdd30896371a96ec4510896378a96dca49032d4b662528116a41f483c05a52d7886217f296ac73f25a71ee43a64d0180b63402966c05b25994b4605a9211022d4b3e05a86c10d8a1edc3d386a90e824b36037800707194b2e15c8318a59319a420252c59a2e2bfc67652c380ce030a95ecca9256635aa95cc3b108c1460633484050692008c200866f1be6460406152b188a2374a953c0bb04e54a3622484511bcd49b62248510a46b1124292850ca45b0a74379522584ce351290fc4510a21482614e9250a3b334041c751d38bd2332e1d2805b0cd236c41c9833b09f6332c2014df38cd237ca8c0c0d5085d37ce22380dd1a6f34dc2024db39b4236ca6e8c02f0115373605d82769b771ab437f4d3f8866016c1a18d3e9b63016c69fc3a5071d34f62ba85f89a6f008c0614c979ace35ac66d8441074a325a699c44f0bf9338e3348ce2992319ac6484d01800e01ba365c6cb016933ee6568d6504ca36ca671ccdb1ada335e2528c149997101c2304cbf80b6045a656c2631a01328614c820099331ab43aa4c9780b6129408b91af07251e8e02d92348e7b1294928469d8d3a374c21d8ddc8da71b0405a46bb8d7609a41358d4a8d77357c1338db28d6f477c0fb42098f761e8c30941e98cd219ac92d82f7164904463348b5c81cf016c105803300d902b606086690c56187c33591dd0302060c05681e90222039c16492a71aba340c66b8cbf1a82479c114822b004a00a40ac840502ba3554040925b1a8a325c959879119321aec04340e783d2060c0608dc10412086465080e6843319b403f807d0102341464d8d691ace1bac25285331ad6146c43d40e79b8204440f4818102e2016c10c8d651a0a033435b80b50d8a039c3d38003243d1ade6e080c104d617f46b840e783d2370468280cd041204440b880b900b619a433586c10d8a1edc3d386b50dbe1b5c08a922501be0c6c0ac8d6302ba09bc073822b010d086635b811103d206040b8805b0432000c93c811504c6485210cc6b7041204440f4818102e2030405e805b0cd219ac10c8159004a009c06f8405022a1b643c886c70e8602d413182031b4e15d49138da48d6f031c3694219843247bc0c082190e5205741048111251605c402d80b50d8e039c3c886b70e46086c1838d768e53098c6bb421982ba08240c081710182016c10c86d301ce02d413182650bfa36ca073c11103d206048ee817100b619a4315861f0d821b1436387b70f4e1e4435486df0dae01b4037811501c2039c3948c9703222b8c16182cf153230dc14991c123011ca6649927719651b4e94580c1019a033c68d8c930dd6338c68b421982ba3704945817100b6020c06386b70456086411680b50d821edc36f92bd03564a340ee46b7818e082408881e9030205c402d80870d721adc3d387b90dae1b0c08c80b5094a098c6d242099b8204440f48183030205c405c805b0cd219ac6d78d231ada033403f8263041202d436086c50f6e1e9c35a86df0dae489408a831b01be000c0708d8b02b2332c137815d24ee08ac0438cac8413060c0608dcd088617f46fa411183d202b40c1818102e2030405e805b0cd20a643698d5d1b5e348c6e080cd1ada01fc13187291a7a00cc0cf8cfb240601b435487b70e7a1a246948dd9080a3734014833b0692082400a8dbb0aea04441cf83909a5310ec6e64cfb8da6060c14c80ad1aba1ca469e8dc11ada4a2c06080bd0cd208441008df300520fa42028df50bae3762369c0ad030205c4060805b0cd219ac36992a71a96340c9368cd7197e35048f38229045600940148159080a05746aa808119f61ee435b808719324acc6a24cfb8d861b8405a82fd031d32fe056926d0302352c953928b02e2030402d807f04c602d436287a70e8232fc6aa85d72561335e0178031193249dc65b4cbf815a49b40f480c100b619a42028d5306760d24252838d073e353a369c0c10da6328622285fd23a51b4e6e081e90302016c369873d0e821d0c3db87a70f221ad435486c50db2335c0198ca11a1a359465f80cd04ca01b46d9821107d236c2650ccd700661b4c3a087a70d8a1cf43db86a91b8205c402d8cfb1a0a03340368211194235bc04083e9016a34061358d7099f71b4c3a087a70d8a4a2c0b880c100b601fc13180b5019a3284671c5d71a51335e36987410f4e1b1414c818102e2016c3948cd71a66340403f8263019a02d266bcdc10e5234aa369c6d31943370414c81e9030205c406080bd00b619a43358201004a00a40ac840502ba345c6d38d69019a01fc13180b50d821edc36f818f1b860bdc648c4a516451b4e6e0829903d24a2c05e805b0da6175c1038575244e359a394c0bd0f351b4e14c81e9017a016c3698729192215d4913879b1a6d324606080bd041218040d58d3e8e5302046e081e9030205c40608c910c0202046e0805b0aea489c6d28d150e52359a648cdb31a4e35c4394c26324051b4e05e805b0402081c0d58575244e374c1f48d37042237420f4c0ad2516060c0c091dd02e2016c66c8cd319c633dc6e080cd0da6336c03f8263016a1b0436287b70f4e1aa43a087290532328467685d719fa07a46484ca1818202f402d8669080a33ac014833b069208246738575073e) (ReplayFast.packedGroup 6 0x16c44080b50d8a1e9c36b8c970e820fbc35d91dd0cd219ac056815b01be47bc34e8cea9103187c3138599010237746768dd9248a12944404ceb9b0237dc66f92e101024942650c66b045232823a0c7410bf932e605686690a224ba264bccd9249e045a3a0c3ef1afa0fbc3358669015a056c01282290e5203ac22892e9089602fc3a082030aea325a394c7291ac5325e64b8d848e830fbc2258d851b0210c41f7922508a24ba422592bc87df4a2c056805b0cd219ac1f78741250636cc0ad9279004e33ac03f82650bae369c2028da50862111c2268cb91b5236bc1d2817b23a933ae3a092f299af175c6b54cc5804e1a9a3a0c741015a32b633886690cd646023a0c3ef251602b43a08ccb25d233146e08cad19d6335c6e94ceb817e0fbc6e091dd0cd219ac056815b004a037c8fb815d199610c4100829919d637cc65c8de319de35ac252807f24a133ae05d928b04ee0c6c6718ceb0bae4b12675ccfd15fe349a671ccdb15fe3412662c74119964a2c05686690cd633146e9815b004a08a466bcd670bae370c6f98dc699974a2c05686690cd61124946844d1baa056c2eb8025045235aa662c61f07de189c2cc8741015a33146f98de71aae378c2bf91dd19de12946114cc5a5d20fbc35d928b015a19a4315861f0cd647740ad82c9004a037c1148ca1019a33149728d26998b187c313859919ae33123a0c431017e0fbc056805b0cd219ac067874119c64ba46658dc1195a47740ad802501be359c675807f016a1a4610086c505321a42665c74119c64ba41f786bb1995338e94592b1089a4bbc2eb8dc29997033c21880ad00b619a433591dd02b6009406f82291ace354c675807f053a1a52650c4312516016c650807f016a1b143d386d71996175c6aa8d5d19d9332e02d8cfd1aba357a650c43100b64bac6a08cdb01020a7405a921124ad1d0605f83ef251602b4334866b23ba056c01280eb045232b439e82030aea1d0422691d3192f0e94067843100b61a649758cc700fe00c48ea474187de477439e80bf0cd219ac056815b004a080c10082990aea08a465683a5019e10c402d92e9192e338c03f80b50d821b143db87a70d521d048ec4c9788aa114c974866b0cd202b40ad8025045232b406f91dd019e10c402d8c9700fe02d436086c50f6e1e9c3a887410dae332c08a8cf6992f19ac33480ad02b6009411492e923ba115406f8c971ad91cf63358669015a056c012822901be4774945862b0c3e0b2439e844d1942474e0bc8cfd19da37d62eb8cda994332b406784312516016c6508cd700fe02d436287a70dae494c02d857f19fa357614e81149943187c3138599019e10c434c8d55194233b239ed1dd0c56187c16486270b3219ac33480ad02b600941148cad01be009c1d280cf08aa10c4945805b25d2114c20184071aba1cf4671807f016a1b043db875108c2146c6fa85e91a4d37d63348c309abb187c31385991bea357467b857f19411cf665683a5019e4a2c02d873d19ae01fc05a86c10d8a1edc3d387510e8211848e984fb19fa48246af4cd79ae215fc6a0473d8c3e189c2cc8cad019e016c662807f0e7933166a08cdb19430a74577473d816a1b0436287b70f4e1d443a08cca87df02b433886690cd649d465c83ef1b5247dc0ad801f01d63314941927900b610c422784511b4e36bc6d2834325ed0fbe2fe83ef24ea19a4650873d25ba477466b8cee994311449748431017e49d465c80ad00b619a433592ef00fe098c8ee815b016a33ac06f86c50f4e1b5c08a8ca1053a354a39ec451089e0fbc334873d1bb2477466b8cec8e7b1cf46e0845125d210c405f9275197202b402d86690cd647740ad802501be080c2ba8d3f0d321d0c13187911ada336c36c92d88e7b1144974844f086249d465c80ad0cd219ac9738d5525d63764133807f0e794b9e22892e9086202b4334866b02b6009411492e704c64bb61338d40a5cf49d495eccb925cd0fbe93a8cb9015a19c4334866b07de36a48fb815b003e03ac662928324f24a2c02d8431089e11446d38daf25f236928c0d1f702b6007c0758cc5a5f6030a1f7d27519720fbc2fe4cb9819a033c68d43ef88a24ba42278431017e32e4131807f24ea02b402d86690cd602d436287a70dae0fbc650918125ba47740ad8cc519dd3286056805b0cd219ac8ee815b19d6009406f8ca102294606056805b0cd219ac9738dd923ba056c6768cc581be4b621f7ccb900fe098c22892e90862016c05a86c30f721a34227927507de46049788dd487df01fc94580ad00b619a43358d531b86056c0d283ef01be03ac00a80311989460622892e9089e10c405686690cd64b9c6ec8d550e7b47740ad8ced01be0a7439e4cb9a4ea02b433886690cd64af49768dc11ad646048fb815b01d632e496192fb81aa05ba65cd1dd19b619a433580ad02b603ac65c80312516016c227845125d635b497792f987de4bde1d284a500de0e3497ad2010d514bce05686690cd648846b252ed8bfa4af4227845125da4bbc97592e904ce4bc295ec0c7019e4af2978c0810862016c05a86c50f4e1d0497392dd1a7a47749138ceea5df02b4334866b2442359a976c0ad0cd219ac9108d40a5d702b4334866b1ad24886910815aa5d305e40be91dd19ed4b9e69e869980b6020434c8d3ea5cb175c68b41e98f3e1ccc39883208223))) (q (q (ReplayFast.packedGroup 6 0x146424f8c1c8d3b05746e091dd0bfa33ec64b805d04ee0c6c3608d6301021a748fd460183ce37040568c7d18ce18042eb8c8a87cf0f9c361c0d9087d1b0668285d71a4d1a7665480d119ad0f9e0f380ad18fa180464583e701ba10fe165827687e7060c65c43e7815a370463385d7087e098c8ee8c5d00ba317c0ba808118fe1a7405a86c30f721bf43a686c1252a08ac10f8013033e0fcc630840d07ce3152360c6c70f221c8c13180ad18be05d414c830586360c12300c0ad18be05d40408dc100ce19a433592751b4a354c2ba86010406030435dc02502b50fbe0568c6e83cf079c6d380ad18e219c4334866b07de4acc114802502b205bc0978d9487df02b46388b6d00c6036403d839701023434941817323ba3364315861f0592050c1f78d650bae36cc93a8da90e7a10cc05a86c10f6e1d446ca8433015a31c409a8dad0a46102c23043eb87d604420f3d1dd0c56187c1648d3d01b219c4334866b03ce4acc114802502b205bc3ae827683cf4774315861f059232c435d86710cda079c1998d3d1833036413b4b6d808a30620f3cd3d01b2018c30b861f0cda04bc09a8b6d183201ec1ea866103ce0b4a60cc6710cd219ac8fc41e79a7a0c6c313862b16da079c0de80d900c6477466c81430c52352c021919506a600ac06f8c911aaa33b414e8c189923336464b8cb7183305e408a86d70f4e1c8418241e79a7a04bc06c86170c4e19bc023921b232a15ac33886690cd6078c0f38025049237aa5b6cd3d025e03640a18b6d192209dc09791dd05a23062648c67102de324c8fb4c1999b2020c0218c19194e35549308d691922377469c8ddb034a01fc65285791989329e66c8081192e358c0bc8ca70bae334465480e119a5329e0bc8d411a0a35c46b58d2b1ade0a740688579041a483a60cc0d900c601ec30b86270c3e19bc1e785990ae2172a5b6cd3d025e03645b68c19192705c40a191dd0ce219a43358c9302de056406f8cd31aaa345c6768cc7194e0a740af88da99a733640408c971ac602d436287a70dae045465bc29d1a82175c6af4cb1a4ea4774315861f059234f40a186710cd219bc3358cb1256608a4215802502b205bc3ae812f022236641f5c3eb19c232dc5654cb1a3ba18ac30f82c91a7a0364338866d1b5e32c46714cb7853a3522658cd3d01b209dc69e8135025e49d48ee8cd9063632c46aa92611a2e32446768dd5198e375c14e80e10a464b6c08a4cb19a7a03646e1827301b2018c021807b026a04bc93a814323ba17f42fc80c1253a47dc1e7809b196232dc1f5925b053a355c2048d4e996f19b429a8acb053a355c65b8d5b1a9e125c5d885231a0532c6336853519de334c6588cf319ce148c24b84091761370e69e80d91a9719c43378d4a99b3017402f8cd89b5f49945b64d3d82864774056866918ca31f462f8c5d00be099c0408175053a34f4645843f0bae319c8f392a3256608ac6308c55019200e465683eb15c534f6040805f015a19ac93a8c7f0d3a10cc05a86c50f4e1bbc69e81fd033606941148c669b4b161c2fc4d938356078a6b3c1ab03c1358e219843f1bcd357605c80bb0a2132a68f28d26992732a468d80cb192532a606880c91951354e0568c670d3a31fc63c8c8904c610cc0308343074648ca6a5c25d04e53516031804700f53426289819699fb19c4337866b240e089267bc6c7016933ae6c28433016a03446844c6b815a31aa671c33304ed332e2668534998b083435b4cb981ba11240614cada472022a648cdd501a2345a39ecda901a2343234ec0ad18be034463f43ef87de098c1308d4a87df4bb46b240ad8cd602b41f7831506320c6c14c873d0d3a32e42268cac8d3b1cf4648869c8e7b1a741f7873d015a474239ec3ef0d3a02b4335831905720a6418a831b1b8232b439e8cb908a2368234ec3ef015a19a4335869d02b6009c202844d062a0c6418d829919711a7605686690cd6056c01282290d3a4a2c66288808da31e44368473d8e7a4a2c92f85d724c133161f780ad0cd219ac18a831906360a6490f8cb98cd219ac056815b01be47dc0ae91dd0e7a32e457f817b1a4532e6669817719ed1cf61f7873d015a19ac18c82a90cd602b41f7831900d2467239ec3ef0c56187c39e91dd23de327e94b92bb064e0b1239ec3ef015a19a4315861f0cd61cf418a831906360a648ee91f702b60b140ae802501be0c9c11492df19c51cf639e83ef2516327c2f58da0993f4b5c39ec6690cd602b40ad80df004a47dc0ae91dd07de016c18a831904520c6c14c8ce300fe02d436086c50f6e1e9c36f86d7031e0454669469d87de02b4315861f0cd60c5418c832723ba0b121f7c3ef0d3a35da348c05b016a016c348469d87de1a7439e8c919b8235f433480ad0cd647748fb815b004e03ac2028403088e11340ae928b1b16337c9708cbd1ac63614648803100fe0e9410d929b144e026c64f473d87de35f434e8cb90cd202b4315861f0cd647740ad82c9004e101439e8447089a33bc6ab8de3053a12945704cb9815a113c650ccc525911a761f7869d1af91d066ae8d448d3b1d041f7928b0d3a37044404c979bea33f2440cd811ac6175c6c9469d8e821a749748cb90e7a332a34ec3ef0e821aec334866b015a056c06f802523ba47bc65085110e821aec1f791dd23de19a433580ad02b6009406f8ca10d3a) (ReplayFast.packedGroup 6 0x17ea691c17f01e2054a68fc5e30859345e266852e9a2b021c65681909a230364686c0492331342e0bc829d0229022e065803b0826022a682c15302ae03e427142c787a20b1a681c0dd04e533ee019807099e71ba434b4cefa3da07da676c32719c533ae1a6837a84b3093c12c4ce7864a09d20fac19d01ce47b40fa4ce381ba09da670c22b04e1337e195867e99b300bc1d8841300de335e94c808899a746e418e4cd1839e47f2663c0dd08e90c2e18580c2998b062465c4cbf8312469265ec52308c132de19e838c996703a40904cb183220224656d2430dc132a622885fe994f0aec15a8632994b1b3c35c4c9fa4aa06425b6c6ad0d9e484c5b6806e85af09f416b4c9788260222649c0db2345324679e857b1e91322e1488c89a37e1cac18e4c858a460642641c11723e207f2129c25304a219fa63fc5750ba131f639b840706cd31e6252811a98eb1b4c8fe4c718a4a11e2637c4970209319e0ae810a98cb0414368c6d10d25318601081dc98bf0cf41c74259884a028212ac2590cfa095262ec56706fd184e3b186128f73021c3dc86b898b3159c0ef4c5581ae108c0504b6d820a12cc08b434d869a0d2c31947bd809a094c21380a08f7708ac04e47b98d5a01b2163c65f0ba10afe15f8625058d1ede917838e8d23019c34847af80fa32b235bc05f0d6d1e9e02f920e8d3310ec34c468b80c21a2a3d2c17324051e8606792b8843313e410c479d887a489a3c9c07d25350f9e0b983e68f2305cc65f4789886a36c23c3c07d1ba11e16130922a8ef701440ee407180b601c2036c05b00d901ce02d807280df016c037407580b601d20fac05f03e9022e03e808a843f01fc10f439180c20e421c7c061071d021e03e8086871b01841c6439580c20e521c9c061072507e602f81f883fb017c0fe41f780be07da0fdc05f03f5046e02e811a822f017408b411980ba046208ac05d02290fc604083f0811301f4044408d80fa02321fac08107e91dd63d7877a8e0b1eec382468f8f4e1a3a3b3c7a70f0d1d2e3d387668d9f1e9c36746d38f6e1b4a344c7b70d111cce3db874a8e631ccc39847158e661c52385c7330e151be639986f88ec71dd43b147818f3a1e123a4c79d0e911df63ce877c8d371ef434d47738f7a1e223b8c7bd0f011c9e39387728edb1c9c3b647598e4e1d6239dc7270e751dbe3b887928dd31dc437444838f22120a3b4c7910edd1d6e3c887688dcb1e44372468d8f721a3239bc7b90e6d1b9e3dc86e68c271e94309469b8f42184a241c75b0905005634d80148d2f1a5c00a46938d260052347c68f00291a3634680148d131a2400a46d7819a016c36b46678c6a199a2b6c6370ad908060338200840b019c102420380ce080a103c067040d198631a866089c719a4271412180ca04822b5c6370ad515ce31b85728adf18dc2b745718c6e15c203dc06300f5198e31a86628ccb18d433242e58cd60b920f3c3e503cd2206023919a8f37036c90d478f815a322a3aec0ad19091d360568c828e8302b463f473d815a31f2394c0ad18f11c960568c748e4702b46324721815a317a384c0ad18b91bf60568c588def02b462a46ef815a322236cc5df0cfd1b5e950806c8d8f08ac0ee46c5884611d2360c7130d3b1e7438443ed8d0a0bb48c243eb8bc610a21bec56706f90cde3b88724865f1bbc3d3872085870cdc33b832e83cf02d4315861f23ba327a088d1df03f902d605a8d99016a36540f380b507de0fb45b680630c56187c8ee82c3028619b433883310cd219bc33583eb1b821b0435381590172060c10081ab04ae02840b7813102221a7468546c180c6009410043ed96da018c05a91dd0cde1b0405c807b0d8a49dc1f6813a8d8b19bc215919508591b065b68063016a477433886690cde19ac8fb815b01d605bc09d80d300f60fb61e983cd085102d60f38d7703ce36040f380b51b821ca40338c6b16da04bc09a811100ba05e41f680b9030601ec1cb86c10d3a32cc68f8d2301c2127c362469d8cda14c434e46c1887a34a234ecd890d82362a1f6c1e70ce237043948c6b022205e402e8b6d00ce19a433591f702b605bc06f80d300f60e5c30b83ed0d3a1b1608b86d90f221b1c3a186c5232a344468a833f07191a7668f849f0f1e348a30bc0670c0310c406143ed83ce31ac088817900ce2db433891f702de034c03d86690cd6056c06f80250102079c6e0872923ba36241f688810dee1e3c6c543ed80ce030c1008d7d0896114414c92e11b0a0344928411183ce180205ac1e71aee079c6c091dd0c56187c164866d0ce2079c19a8111244a050c66c808107da18040bc86170172031436b80b48c2f079c8ee862b0c3e0b243368671066a31ac097813516da018c30b807b0d3a0f5433082d28d3b477466c92250c0205e4362869d01c232f236bd1dd19b219a4335815b01be1a72362c08119d51a760bc86c50f4e1b5c3a04601a3ba337a1f3c0e10229079e0f383e71b4e36540568c7100ce03646e08d65087e050c10085d7004a36cc93286a687cf079c6e0806723ba19c4315861f0cda19bc1f3833305864a543cd923e87cf079c03386270c3e0f9c0a18201040e006c01286a70172180403d869d24ea0f542c7469d83ce019c1f38201004a1a9c0c191dd0286180405c813502e20304335866902b219b4299869d1a2e33b46eb8dd90d83)) (q (ReplayFast.packedGroup 6 0x1fb23a7c39702220e7c66083a9074a018c37e92f3016e019c0328023002e1d3c43f8f5b1eea3e747da85271ebe03340b98c5d260e0dfc7b5867f0a9e00cc0ce820b01ce1aac35786e70dca075c0c881970456057418d809d05e63b5411682df1f0121fe032806310df149409c474f9982018c37e80671f7a3edc7bb8f9f0a563d8406687c1080e108420b8fb108760d0c98f84d507e21d3c62e86ad01ce3db23e0c0bf016e11d22aec06300ce384c05b82671c324ad470a44a38352069c34d43458afe09a491b9231072a00441a3834524a20a7c14d86510d361ea2088c0631c1e018c0338e131c4601947068c571c2e1bf41cb80590046005c0b98139095e22342928527099e38849869313086a0e8c1cc80d106fe3174983855d1c2219fc0ce886f1c4e15fc13484a30b32192c98e8e19053a1f04088486f817e17f2251c89510de21fc25184a709361a94328534188f2388299fc743246246b491b8009022d3a6e1ce8e9aa67b150c2b6533b8ba617442a18570a67302dc2e985e104e54cde133922ca66b159c6b2533388f23ee22cbd1bf052d164e2cb86210b25330601180170c6e0dfc6605331a2560e7c8914c5d8046005c62e532f801a0e52996c16d01394cae00f801702d2042a972c56725c932960af8ca4a653073c08a5327849a09ba992c29d04ce37ca991c5e3013610ba990c34307e14c7e05e801f02aa4acc0ad531d817a0c8e1918316a6371c3c3d5489b9136195a98cc1d30ab532960448ca502093a16031807d01021f0c700841f1d094c5e13b8e6aa62b197c05b806304ee39ac1d290e0a627018c71283a31c39356e00980051ab54c4603280631c720e8c718530f80c6019409b530da61a0e941d88f9aa61b018c70e83991c354c2e1d283b122414c266b18088a60f008c00b856306fd198e32482cd0cc54c1607386a903e61b4a645c27b191534f619e8d3ca607019c84d530180ce018c1d083b91cb54bfe033909ca5fb082c73b52fb9bae4be69178290a22345d46719110a20b338c88252f78b8e078a446c88d25e713b4439471f8cd61c7a978c31b20c9079600b80210bbe178c0f24ddd85e23772832c0b704ed3946033806325e24bcc832820f1ca14bce0338063041a084472e52f180ce018c75a90c30416423a977c20b20d14bb62f08572a5d7019c974c5430b294b9e0318e83041641e2972c0170042078a970c0bf016e11e296fc01b04014b363578743074a4b3296ec68b03ed4b6e316863103794b6619e839b07194b5e0ce92d184d207da962c38f016607da95ec23d04e54aee20f92b986920ff226ec4dd02b54ace175867ea5630d4431952a384c207f2950c0d300f5371e0b48dc69bc70b9c6f1529d80ca018c09c529b8cd60b9c33f51b18d0a46c294cc361252f14ec2a9529586be16c42a9528d8b564a343be85550c1a184432991c105294a3638987b1052a183c329528b8f2e182a92bc54324ad36c62b6856b00aa36c2941c5e924f314f42ec527785e2178c04d825aa4c30dbc1ba802aa4bf1de492dc7970c0d437672b90a5073e429a3ccc7750f31198e341866299df33bc0384fd79fae425414e90dca4af170c2b552538392156a332c4cf0cc9493e2348534a48b1c543da8654a47f0bb491cc6370bc219fa917c77d0e2548ae13d8292a44f071413d922705213c561168f14a44f1c543da921ea44b14ec2aa521f8b72194a90dc5af0aa948562e081e2a42314ec9084d5f8876357a908c5ab0aa9483e4408338a41300bc03792990f0d481e0d982028377013c05041b9837206ec31952038356080a8fecdc105e2027a8fdc43b06860e5496a83f4a3f3017c0ce8688a3ef020421e86d2a3e314642918eb283ab082c0ce81d4a08b47c428b8523208947c68b1851b208547be06a823b014147ae0c082e102a5479611b81ad044d477e2d5855b10bf462432945598a76156241ed1df107a0d8442f51df86c60d7442651d9881a102476751d58d461ec269ccd390719355e21a83a51aae0e4a8e9c02f081a022227ec1a5010e13f410e4c6f807e31ba07bc0f702b5474634686aaa37301749684dbb9b7608728d1c055233b159c0f1519b80aa00aa8ccc19f045a08728cac5492303192c3194f49817617f279ec26d05da178c049825a9bef110c2bb838e9beb05fc07881209be705cc90a81189bd7060417083109bcf03540504de386120a141724ddd813605ba6edc5310a66133423a4dd99bb20ce2333c4cf0ccd376666285349baf14e42aa4dd58a7247aa6e9c4cf0a613746341867e9b8f03ac0a94dc385a219921c1c7750f190de61bc801d0705370606b80a09b67013c20f8db186920dea6d7c6610c4215b26d4c07d00fe08c23b9c62d0ada15ac02a834b06f51c0e3b987029b4f151c0154da58f5619526ccc6370db136562a3854500551c7e174867e863f065418f469d84621a7438f4d8b84fa0b6a6c4c08100fe36026c2c7ad0f19360629d85dc9afb0b8490b4d77803207726b8c18f195a021a6b7c04f013d35ae2008405069210ba6b2c05103c5358e921873e9abf0d0c1d58d5b871e355e97a80709aab09ac78a411b80ba12943ce91af0235354e01b805d0192352c1f38d4f839e1ad26a5c15f010d350631b81e29a7b00d41cf838f1a734bd40374d2b9a52440c1da90f49a530e7c1d490f89a4f010c04f45fb8896) (q (ReplayFast.packedGroup 6 0xe941cf83a922b9091e6e283b11b6907967d584f90cfe14c4832839725c2018c19382470a5216841d082d1267207922d0c06500c6391c7588e350a36129443c45298882019c0328059074a0ea482a90c1200a454406684a50f8e4c92123c39725c2091c3f682d12671091e27c806500c6390c75191f11c62127c43c41e5874e0ea475a4111911a21640f28529048e044429a8397073e0ea46958529015a019403185a119ce19fc7e0813e8b4334ac05f80b7224a338c8828474822321640f28247022234a2179c1a50d6d044642c81e5048e0ea41d59113111a21640f28247075216840328fe1022221640f2824707524bcc05e80670042427c8169335019a05cc83980e70d521abc37d86e50322065c18d82f305d2371a179c15d00ce427c7de82f31e3e0b5416f90cf04c24662845c1d3052e3ede917855a8f830e5c3e045a1872e0e7c1d48d2b0a52168429a4d2b9d0a36e22d0c0ad072e19fc6738d28848f223442c81e50a5214d4088888d10b2079429480ad072e3edc896904d1b920334695916f076e455c673867f220600841958247211600cc03390bd041e02dc03686a90d56482c3738275033a08ac11c81d721ae168483cc2612475091e123877a9a57079442c8fb7111a044482680cd1b92019c85e912d0a5202b4979802120f24234073908b0ef6359469585e11f8219fa846c0651ffe41340b980cd0d5e1b940cb831b19c6440a7dbc85900ca018c09f81e5077a0ed4446811110b214a4056839700ca4434828900322b2373c06681732222339c33f80652006019c85f931d229e099c916820b1f6e4232673c0bf016e339a888d107016e10fa0fac20b03e944360f283b5111a216429480ad072e02fc05b847520f236d46958ce3220b0cac8c28272a0f302dc1cb80bf08ea101c446811110b2079429480211d0a4cd4210842320f143ee00f8017021541e6056867f017a41e494d8dc6a0f3019c832909b20523c6483780cd005e039c35592430f0e0224115822d02ba433416f82f28a531a1483c90fb0a52441287dd06522020ee488150798d0a0e941d491110a52419488641e590b2223403181e520f214d434290651ce141e683c853500c61a148328e76a0f3018c1d085350d0a419473a4fbf80c63a0c74483a11d0d079642c806500c604fc1cb80bf016e079423a4e7985d2054a403cea707363a7a0f2c88d0222216473c88071ed607927dec0b7002e4cb27b5c063190231dc1cd8c7283cb14a47de80b700c607947b5867f0bc609cc73b4f6b80c63f0473b41e583ca14a47de80631ed63efc8c98e711f830cac6714fbf80c602dc2f182731ce13dae1cb80b700c60e6c1d38e9f1ed619fc2f182731cdd3dae33e933b00c602dc16882771cdd07967de801f002e00840f2877b1a823dac8c94fb7803e005c010877b1ed70bc40854807911a216473c8421072e3a144038fb7016e09dc0318f6a9f7b02fc05e92229f6f018c745919306563dae73d8e71074e39da403c3971d0a1084446811110b239e429480bd100e4a6c7458dc723253a2e0318fab18d5201e1cb8e850842108c20b888d10b239e46718e8b23263dac4034f75a48e48aa7b5c06700ca018c02c8e711caa39dc71e8e2b1ce637fc25080810876032499282dd1cd9201e08883971d0a108444688591cf2105c745919319c6008499a842300c6007c00b802102160bc411388071bfe39341168e629d1702f4335831501693a1601180170c6e0dfa73cc0631d6e3a941d08eb30a621a146718e7899cf108423a4859911a04440318f6b10b2149467348599ed60444031885919cf04cc7454859822222347b58f7525e60e5c05b806700c6149c42c839902660fbc72b8c6d1d0238fc7cf867f1d0a09841338e651cfe39ac11c8ce69d0b0e640318e81072e008c00b837b080e3a1406880651c5a05cc21a80b700b21b4c36f819706364c5a7d8c0b704e53eae05f806700c6008c964886b83ce1cf242ccf6b00c63eac088483d907a21641af886a9f5704cc7434f759ed6044403181331d053dae44681111eea3daa7bbc0bf016e106423a4f75873e0ec41aa8f750a4a3dda7bac13326613dae056888d02220e5c01180171ed6149429381331eea3eaa633c017072e03340338065003e0e941dd8fed2262429c0b98c5d20f2039c35786e518ce06427d5d30b22453ea6922927e9f3f008c00b837f0bbe0dea7ced03f074a41027b5cf6b1eef04cc8974f6b872e0e947b5852b1eed3e068a48ced21f53dde7bb8133224d3df623a85df0ba53dde0568023002e3dd61bf837b0c6e177c7b6d32b0cfd3dae09991389ec30e5c2694e238f5646fc9154e19853a452a44ac067217a4c0485d47ed8fda0ee41dd916e8fdb459c1de916882234bcc08888951f4e38640318e1d07763eb498680671ee60e5c62e87ed1ed1386608880631c3a22547d383bb1f5a0ee47d480cf261a330c7d580651eb2019c7b986fd25e60e5c05b8023002e149c7ae817318ba4c1c1bf8f690cfe153c019819d0416039c35586af0dce1b940eb8191032e08ac0ae831b05e60274768822d05be3df2708d30d072e31c6011801706f5225603181111f56019443fc86f0e9f0e5c9704111872e02fc05b8111074a0eac1d4874f1f7e3ee46388fc08e9f044497983970e9e4b841cf83a51f3a21fc9728f6a90ff019c7ba87ed8416) (ReplayFast.packedGroup 6 0x19407d834502710f0601b80c919490d162cd806308aa3a0c25783c10e921ec432b83450596338c738434580c6197c0328e3100ce396c413829d1d2633b47384111872e02fc05b811108f20d141e1806318c63a0c74083991d0d318e1e1834518c5371e0318e411c8a0e647214c6d80c631b474b8ea1075e3a9a636ce131d3e0e6475a4c639b8e38420f2ce090732380a0b6ce6f073239d2088c34503ca04440b680630266383a2aec4f918cd05b6088834500c638fa088cc63068a0f0c0f28111072e018c0bb855d07de31b470b8e831d0211041cc833d1d0e383470d8e0118ae05b487d4e1b8d7e02fc05b806300b2007c03e80c900761b2c133826108ea39fc7328407011205748f54e0d80c63a0c0328e2d094a110405f8747072a15d42bf85ff1d1d15761a281e500c615740998e1c98af14ac33f885d817e02dc21284748abb044427c81e507860d1462b855d072e01940318dc71c3638341ce84a51c4a21746334d0580c6016468286cb019237fa2e4c44109f202fc0318747072a15d42bf85c90bfe3af270fc06500c638bc1cc8e329c270e8c74d483d872e20f262bc3c3068a079462b81111d16157433f852b02663846031930d1c41315e031813318ad319e33a8c670a65217603186350cbe1a0474f86ef10ce0d841ae887d0db22172682c2611cc5172605f80b70cea14cc23a85df0b9133061cb806500c61c2462d8e2f07320e747198e390a56197c660455d80ca018c682855d02663832682c063073a04cc70d455d894a11040bb80631a0a384c708867b0ce219f40318059002e008432f81331bf215740ee807d019246c467b82d3235a0a6408c4e13802e008412881dc9a0b19f41cb8d0500c638460998e249b2f337c6714c63868a079403380631cae04cc709487980c6019c631872319810d160f28067068a21e485381331ee53306633867e90f321e401a8345015a07940888cc11c22387c289852b1c4e05dc71a8f911b2e19fc87d80cd002e00840ae82f1193e07749734e35826638d466180ad19be3e1a71acce31f0d389e7ae81332069387e3a78e1190f20ec41a281e5225604cc7d34c9f993e01b2682c65f2675330643c83b707620d140f283971982371c7d38fad0cbe319a660c87907620d141e18397017e02dc99884750bc609cc8704c67817e02dc7be487987860d1489081e502663e6a304c7b10cad0d161d583a5073e04441e181e5072e02fc05b887918ce4cc423c8067214a12940bd8441095e016481984cf019a1f1c44183450cae47543044c67872e07941e1839f075604cc6608fa10cbe3da47c2487980ca3fac0998f5687870e5c011801706f621e40f2813307851bf6032806302ee05ec71443c38222319c2208879072e3a140f284f9017a02dc033806300b21bf47088f591eb612941e18e1f07563ee47bc8ce7082e108c2958fb31db63d8c33f8081018e4c947c68f9905ba337c13a8ddd1a09387e0bd8441017e019c03180591c42384c71a8e25082e108c2bd8e1f1bf2383c3ce80c9246248dc13485fd1c4d0f0e0888c6703ca21e47088f591eb612941aa84af0b36197c7c483c30e921ec432b88829f13079443c865f0222319c7088f59072e3a147b48f891d92108c7c54f89872e3a147ad865f1ed23e2c20b80c7072e174c2e885670aea019c02c8f6f1f123d9c3ce92f501cd3da603186fd1ed93d6e03186fd072e3a140328f5b19ce14ac33f8fc11ea93d667088c6710f20e5c0f28f5907563da403186fd072e3a14970865f1f163db699c8f6ba0ca337e1968cde9ed302fc05b93329eb3018c05f80b7268138460888c67088221e40328063074a38342528e110a36383a708c0631c6a117c7084e3580fa02046fc841f1c3d3846031855d00ca38340bd80590d961c9c2804c6790f204446338e351f4e11740318e1d07763eb41cb8f5d1c2201947ac80631c3a3dac0bd80cf00ce3dcc02c8f6d1da2107c7d291f70d5231740738f689edb01947ac80631c3a3dac0bd8437019e016403e8cf70dca065c9788f869ed7019c7b982671f0e3e5c758c32720c938d643c8dc782660792695c21b22f91a96352865698cf21e40f28111072e1d3c09980630e523a14673852b0cfe008c00b8f5d18ce0dea694c0bd003e056c175815498cf018c70e80651eb203340bd851309f202f4203841708463b440178c671a0a05746584c67816e0b9c17482751f0d21e69878879072e018c1f781e525c2339c742852b1ed921e60318111072e019c032805910f211046338e871fde42ac1d5817b094a44ec62e907b206e00cc10580cd00da1aa490081cf02321e440048011260a0e52633c11110f2018c03283a51a5238b243cc1111f2244ac81a851b00c63a0c6339034876718f432a41e583ca01941d9887907523f8408888791a531294442487983ca01947ee811103ca440c24f88848fdb470c3294677817a1a1418b43b383ca018c73b811103ca19da1d3c3a707663a5a33bc0631ce21274442432b88f246c413941e58222079433b87ed0656419233bc67709f20e5c05f80b70a6211e20f2c06500c6079409f485980ca018c09f47ed9f7e1fb41d483a5226d1fb689683b92255079608881e5065a4192294c52922ae0ef48ac4529876a0edc8b741e589f20e5c05f80b703ca3a147b5853108f214a22d0c39f07560ea48b24529848e))))) (q (q (q (ReplayFast.packedGroup 6 0x342c10790112076414462e8ced207e0ec4825424d9dd2031c0328fc501c2019c80d8031017a02dc00f815d02a60b54191903b02f2099c14e8d0b245a1b6c105833720220c0c18d826f045608dc12690208647007c05e815305aa02dc19391eb20424afc126c0672036069413080c700fa0e5c02c8023002e087437f87010d5a1a3c35e806d01ce1e1c1079011080e0d5c828837d207d0906032824d0482128c19181731fb90c8e88081a902220334018839707620eec22e81910dc61ab4036832321ea317488344a3878612a422e81a907760ee41d884a30482044406680fb072e02dc02c8023002e13fc0b984ad064e0644371826f242637741f3829906f60b4c8ab931522b112b61cb81110352090425483b10776093433b83b909fe038497884ac8cef018c394839700ce19dc44a44ff80c61ca40328ce91ffe13f480144ad806205cc57f86d7053a082c8a2914f18ba4202254c241049a06a4088806700ca44ac85d8ffd01c2419418d83271c322bfa251c241049a044407d806500c604dc09c87bf03520444066839700b212b41dd871109fe128c28984a902ee10dc63a471180c61ca403386779aa213f485f44ff84ce3ac403187291b46453c27ec65f1ed912b600f80bd02a60b5403390bb095a099c130914b23d64352256c0651ffa019c85d80cd0062005c010824701ce42240ee822b049208dc79f84fd21a9091e0b980cd0d5e1b949798190848309340d48111019a02f405b8067003e005c0ae815f048242ec79f809d02a608ac16a9101060208ec84490d501ce06741308dba848306a40318729072e01941dc83bb048233a47f68fff2006197c7b68fdc848306a41dd824d00c61ca41cb8067048222546a890a7217e197c7b6909a848304440ae81a907760ee40af80630e520e5c1208f291e86328c7a0865f1eda3c62120c24d0352018c08880fb016e019400b809f013a178c120813700c61ca41cb82471d0a3daa123c0630e52091c7b54241848202dc00b809f0762107c87a4241895a02f400f815305aa13fc22b824089ff020487f44ad803e099c13090ed23d64332120c0b7002e0274115817301c2033401880590da64aa434a86a9247a01b419181eb0482087486644a9895e133c3e987d70fba11f431e875f0951128e22e87d886b3337c1ac43c3822203ec98743bf817a02dc00f801702d6318a126c24d02e601940bb90010222018c07d887e849b0e5c05f80b7049a11e21acc0b7264d0c8e981829b841641ba126c1a90222033401880fb072e02dc00b86770dc61ab40368359053619f48fe8423253a0c8c04e84cf049a09442dd933b220d0c8e05b80170042377413981dd0f910a6e19186ad019a00c40318729072e019c032829b1fa635440708b6d18ae42f214dc0cd00c61ca407d839700ca039c14d80170042350469a43598352044406680310dc61ab403686e12486115407d806700ca018c02c84ff02de0f0c3df8139095e133c3e987d70fba11f431e85bd0ca21ec43d487490e220efc256835d06b2038414f868d09463bfa27fc1a90222033401886e124860e5c05f80b709fe1c9c97180888f934c0c073906e8f67005c6304763816e1d8666f826e8e4f19ec33e80630e523ca46cb8f1889ff02f405b801f02ba057c0a982e709fd19de28981a90222033405e80b7003e06440cb815d02be0c6c1918153078613fe174826f1e310f0e08881a90646057c79480fb072e0f0c6738f33076a0edc7a08f430a4a197c63343c380ca328c03187290cfe14ac09c432382ba018c39480fb072e02f405b8065003e005c04f84231c0205541918db505350c8e05b8017013e106c0318729076a0c8c30d8dc90a4a138a191c0fb072e0194031829b98ae04e20d4c0630e5204441cb80b700ca31dc7418e3101c206a414d8ea31c8605cc08b92130dc60f0c27f8ea1064603247028e7118ae217466f93268647144c03180651c6205cc63b872903220c8c0af8c571c0913fe289806300ca38c40b980e1022e484c37186dd0e4e31dc39480bd016e007c00b80d103220c8c0ae815f1c0a027c04e81550bc6135433f85271d4a10dc27f43c380c6019471881110352390c0b980e1022e484c371839725c23a84068845d032205740af8e0500c602dc00b809d04560f0c733823b1ce10f0e03180651c6205cc07081170daa48f40338e5b017a007c13081a5043a0b540a9429f82be0a7a120c0b7002e090404e434580fe0694346429f8192022214dc86700c6125c74b83971f3e018c63b87291ed639c20d4c11101f64a74257888d099e06a40888063111a0d147508e4301a2019471881730a2603840338e5b00b20a7c0c886e324260f9c685829905350a7e0b08110853719dc74941a98222018c741888d0a26390c1a28ea101a20c8c63b8729072e02dc00b85330cfe13e41e18f9f0b363a5c0d4815d02be381404f85e3013906a6088803f00c60d1475080d100ca38c40b9888d0a2603840338e5b00b2064437186cf242604141f3847d06b20a6c14f84a90ec21d8c10487b30352195c3e4868e8647018c0328e3102e603840338e5b017a016470681910dc6484c1f38d0b05320c8c7494e0d80c6057c7028e01817a02dc00f801702ba318e73c809c8fe7057c6584345911a044407d8345253a133c1e1c0631d4e16dc0318ea70b761fca1a2c11100c6) (ReplayFast.packedGroup 6 0xcf401f87c102e6018c203841b070e02a422087f31c150e1e033806300b239540f88dfe85bb018c71e427583520edc073816d04ea0794088806305ba0e1c21d83431cde018c71e803f01c2019c031805902e639b472a8d0b053a099c36a86950d1a0d14064819d1cc637fc9568e4c870f018c73942dd81ce07940318e73076e039c0b681e5070e0efc16e438980c639ba16ec67d072e02fc05b8063085a11cc2928e6f0cfa10b405e801f002e008441e8d2905ba138c0a9862d05e207742b8438783520f0c19583b701ce05b40f28111072e0e1c970832b04ea018c292852b099e0e240b9817b1c910e261c4867f068610ec1cb806300421f042038d1f044613641ce84ff1c96157472444ff80ce018c27f88791cbd13fe1a1843b00c601640f88d051c1612942e444d980ce018c02c8e591c8207c4701438980c619e431b8c73085a20f21c3c39700c61d3c6348c56865702f493180b484eb02fc0318023010209d4964873c84eb0cac13a8081072e02fc05b8063070e106c63d8c5708f10e1e13a8397017e02dc03184730f86315c3e2835d18e50cae13a808100fa0e5c05f80b700c6314c37b8e071eee11e416fc52b0cfd09d603e807f017a018c00f8021077e37f416f822705e2054a0f6c6d503da4aa20b6c1a901ce018c0f2816c84b31b8c36f92130da607b61c4811683cb039c1db83c3035204441cb806303da371c63681730cbe4ce47d89065267608ac18d824903ca00dc0af8247819235c20f6c39700c606840f681a3872e02fc05b847508f23ec429585e3034507b6643839d18e5068e7d580bd016e007c66f867f04ea0bc473c41a19f5602fc05b865f19c64ce423c85d304e618dc8d840e7878606a41cb80b7002e02b41cf81ed01ce06841be8d0f204e09647b541a181ce07b40d4839f015a0e5c03381a120320cac80a41a181ce07b40d483ab073e02b41db83c3072e06840d18d0f208e197c671933919bd068e05683971d0a339c7b541a181ce06a408881a10346031c77241a3875600c407080591dca40bc1c392e5201d068607381a9073e409a073c1ed03520eac1cf8111076e0f0c1cb80bf016e068423c8173019a00c40708023002e144c292852b048e068c1bd84070fe6039c1ab8d0b1e6233b479040e7819a02dc90991ad0dc61abc0cb80e7063609dc7918c5d1de9068e0b980e10346484c3718191032e057c18d8ce31e2d091e2898173019a02b405b801706fa068c90991ad0dc61abc0c8819701ce057418d809d04ee35e4129906c83470d5c6858f80834305cc06681ed03520eac1cf811100620edc070839700ce4b84292852b099e06840d1835706fa42da0d1c513019a02b405b8067002e484c371819102ba027c04e8425084642e46a68253267506861db85250a2605cc08880e10352019c0d08efd216e057c668835683430edc292851302e612bc08880e103520e5c03380590046005c1bd8407082e091c27f8c5d0fe63c047828ef308760d0c252835711061b5436e865725a61a343a387ab07e2068c0d0879d09b218ec10444ff81c23c1c863829f1a9e0d5a123c07d01023c020f6c1a907560e941cf8111015a0edc1e1839700ce1af427f86c503da091c861865f1eda4bfa123c0cd072e0e7c1d286bd015a19dc363865f0dae1c4412346d7815a039c36b4711872e0e7c1d286bd006202b407086a9039e1e446388385084e107c7b5910b20e202048fc46c7819a0eac1d2839f006203841cb805922be3944847806d033a1aa43558c71039e107c3c89171070a02043464677872e0e7c1d286bd075602b405b867722be1ef488782490ec519de1cb839f074a1af4056865f25ca091e7b690f683db0e7c1d283ab0cee07b479b92e51e9d07b61d583a5073e019c0f690c325ca42d20f6c15f00fa03340188059002e0084123806d03da1b5492186c7010d07b60b980cd006203841f3879103da07ac1c2838923fd19de06683ab074a00c4070806700b21c4433b90c3070e423a388c0cd074a02fc05e80671e063bdc07386a9039e0d5c2878f4c8daf3db4838424782be091a1c3c07d070d1b161cb839f074a1af41d5803101c2019c02c8f9d203a41643628eed00fa031c9729013070f06741c380e7070a4742362c0ad18e2109c7b5902a870f0674105807d018e039c35481cf241647e408b8387015e07da33bc65f1ec113fe2678513072e0e7c1d283ab09fe419401880b700ce008c00b902b221e43dc84e80cd02e60dfc62e854f20e2082c073819d193e1aac0ae815f0dce3c743dd81d689ff1af40568067059613fc33b910f21ee427462e820b20e11af67428db68cef337c7b68f9f22bd13fe18d8031015a1f943f487eb0fc6044c08086d71a3241647b6902a895b122431944a9a54a195a251c6810a690ede08880fb253907c601b807d01c205cc14f80c90d721ad4909868f0da607c408a437d817e02dc362432b99ce3a1405f80b70656338a1abc17b094a045a191c023002e0c0e20b837a849b09341d883b722d109368aa83bb22b109061db8db4835306a40888241206a40a41268fb1049e344c03187291ed509360328fc501c2019c80d8031072e016401180171dd201f4063824d06061ae404380890456101c3d9901101ce0674355868d06ae0dec81f43039dd2031c0328fc501c2019c80d8031072e1ab4909806d01ce)) (q (ReplayFast.packedGroup 6 0x18ca685cd0b22fd353614d873c9a9716c494c4d2983a6349e13d82909a430d3c9584c17896a12fc60b48ff91fe348447d84ef1219348627884f7176123fe27984ed09ea23fa473cb3d09ee239a5d6c4b912112a2e25c8bac8a9b12d4545435186a2153268ac44707fd344e33582852329343e25a891a9097008c4254d0b84f64c6a682c5ad0705339e1a780f92356101266cc6470b31317605d8c5c97272e4c32a4cd1880a111c2174cc185da26323c6c78d0eea4a5a42ac02310a92146011885099674cec2b94ca58182317264fc0db00f5325e07d927e98f70dcc9914c7188d6030a636c6350d0219fa633d2a50ca9318e25c8be498c30d442024c5d845200a420246d78c761b5c9414b91896a13045c84c5b86e6495a62bc17f01e20552627c5ab0c0d2e8e0808296973b1c341484b7d8972130c5be4b938b2e1eaa1c1c53b07064a620cac321032a194a5b6c01d03c52bfe30a867e951f073494646778cee04fa4c7c26d04bd263631a8dd087070e0c2ee48fd8bd2302244ac38b0b01220e1b9857090ff1c5414948799c4645fa42ec37703b615c2427c377085d20f602e8df2901b008c40647f382760f3409b47d180461f423f5c02310811fa622e860a8fcb16642e547e381d6042a3eec4bd097e12c45c947d38fa6145c2918d208fb318fc52547d7897e12c454747d39a3a146c6f447c98b3a4bea3e3c0c91a291f160c3812080b3032402c47c3819e4b323e0c0cd03211efe0678d56823705ec08d4699819e1a6226ec45509b90d1602f83448b430eac70945298b4214a20eac03303a91ef60658c968f7700dc6a547b9819633623c9c02f0f250cae02a832a857b10cc15e41a38306068a0f2c18303c90a7e01b829e8f670614965479d8b3a375a3c3c189062d0f9e02e83e68ec719a43358159004e055c0608405030202d21c2c183070905b62c2816c8ec3010c950475f8afe17223a7c07f1b151d26265884f06c6210a39ec28505811c9e0e6921a8e23168c0e48dd68e131de437a46fd804a00640f146f7a59e00040068d388daf361432a46c781660e4a362c60b23aa195a318c63105891af6023926887230cf41c84677996605022e4cd5b25b915760d292a28a570144085452789ce13d427988fc89ff190431e8c4e877f16b41df44fd8b5a169c2db8c4489bb0e9412644d9974a17a45d444a78c96150c2c7441d8b4a16e44c743c3877e2e7c2dc898c877f16ec2db89ca876f16742d685ab17450e265cf85a5173909660178258870f497c2ad438581f213721bec04307aa4a821acc0d31a4d0cae11b856703c306b40f042dd8a9600aa15ec33f08120fc214dc1b30445096606387b883e30a6c84d41a98b0e081a0d1c44d09be14320d0c065057a0adc8e2863306a200aa0b6c6210c32189c31691c50405044637386ec81cf013c04e40a98afe4b42011c3b70152019403180230e120f0c0d4839702220e7c1d283ab03464b84073411180c6008c0328c5b01521c241e183970e9e38cc988865f1eda38aa054c023078606a408880a9034205b20d1c0651d0a33920d0c3ab0a4a0e5c03281a303e205dc80681a11fc507c603281f083470eac0328397034607c67e481a11f85068e1d5839f072e01940d181f11ff606847ed41f180ca0df477181a11dbd068e06680310a261fcc20387c082db02a4032806300461c241e181a918b605b416f83bf1bf601940318023015206a41e1816d0a4a38dc37e8e290a26044401b80c902be068c1158d148347018c011806518b61c241e180b70ec238aa0b6c3970cfa339c66040a9804605b41e181a901520e5c742806500c61c247cf8f6b1c5505b61cb81a9004602a4742806500c61c241e183a50756039e804865f1eda3f7a054c0651c3e0e7c1d28ff880b300dc3f94023822206a41db83c301ce05b405481a300b2020c22a83970046005c1bd8f9f085501660d4811107860edc07380a902da068c1d1832b072e3a14033806300b2397c32f8f6d1ca901661e180e7015205b419583971d0a018c7cf80591ed638f202cc3970152008c00b83b7111a0dec08881a90786039c0b681a308aa3e7c21584cf0a260e8c21a832b1d0a12bc070806303e2129416e805901023ab429383bf0cfd0166068817301c2016412c832382c2064216ec1a9022203841db84af0786039c054816d034610d41d1888d099e0e5c011801706f607c4253826904c206a41d18111239203ec30387970e0a058411887dd1bba20120f8c0d102e6144c02c87c71106045c90993250dc6065c0f6d1bd0cad068e1cb806700c60164011801703e2068c72e8e4503da09d6203837a834707c41cb8e8518e2101c0d1803701c2019c03182751c7605cc06487f309da329213ac06300b238f40f6c03700fa03840b980c903da0a7a0f8c39700c607c41be8dff072e3a140d141f186560e5c74280e100ce018c7558e5d1c8a382421d834302e639d40f881170dba1d1c1ca857b09fa3ad20f8c06306561294759888d1d0a149c7cf83590cfd05b605483970046005c1bd83970152008c05f92c91d0a0f0c20e8f6b02d907b635c9243242607b408b80b3070a07c20b6c0e700c638f4054841f080e0e5c19180e700c605b46ff41e589be05520b6c17301ce0444031803701921fcc22e8e748153039c1db8111035207940b682750e9e0b7428985250712) (ReplayFast.packedGroup 6 0x404627684ef1679403617b8a4aa0134a4c33f500580aa15aa3dec03b0f79400e0c0815a9aef00946bb50019d1605bc5cc80eb24d6014c05a8ffd869200aa7f7c4030a8a0d242b84fe3934e07bc5fd4fd381c2045a10fc5d7043d2e6601480250cd2056c8f980c1157f4b2405a44c39732130c55f4fbf96660bdc5794ea3873a3a8a55fcabb157a12fc55f4fbd8c963e7c3194b3185ee2cc27dcc03100dd3ede4b3897705ee26127d9c1c5042538be0e2927a9b8f38bc6e34fb181ea18ca7d6c9b109ce26fa741c3a307763a0a7cfc2871f3d3c0e0338f0298ab013c62a4fab830e04fa7d2c11d02713e7e144802a9f2f11242394aeb9f2e2baa7cecb2124f62a227ccc09b08552b6674482591e591a963528ad89f2f130425f8b9a9f2342549778e6a8def018437b40ed81da03bc3194f63a12a083c7354f61859e0b027adc65f22453c0e03280bd062a0afa70dc63b1845381612b808f04ed322e17b8c8a98672524279894a92b72574279895a97232f2c7024a8588aa14d2516c5e5029a398c5c88a2d1eb630cc5c284691e86345c33a81450a2211342148355150a386c7b14a859c362a125c8c5e5029a3d845c88a27944612d45134b919722139c6b5c4b518292e4629d85ab15122fac0e98f0287ef10ac6b583f7234d28b65168a20942f285c25d8a08970b2e445c284bb17cd2e2e59b84bb16912dfe5bf84c1096a2e2a5bfcbe109762dfa7c4cfb705213e0629d92949efb29e42748a989ef3085c1f285dc9eef174c2c745d98a76176269bc44f1a6d38967318bc78d0a0bac1849280958b139c2798ac4952b139c2798bc68bcb05342f28e251eee2a52516c4e714593dde7bb84e7145d3dde29d85ab1eee139c54c4e25981a288c29d85ab1eee2a2254ac4e7152a38945164f7783a618227b9c63d1be53db6325859096f30d8c5bc4f6b88aa16b43054f69981a05342738c349ec7139c54a48958bd222522f2cf610bca303c2798bde9ec33d6c7b04c339816139c6194f61981e05342738c369eb7398c0a681451eb53d663238f589eb71a046e984cf0a22119429a4f598d02132c7abc5c50cc1370e34084cb249d2fd634084cf1b852f265e484e709d22ee25e4cbf509e62f227a7c7770f392de61b08b788bcb0bac731866b0bca31b27a1c469199511b623684650185386670c855485bb152416e46098c12155279bc4ed13493cc625c84bf142d156697c85589e43182c29083209e3b07244d84f07987213b46024f058e661ad2304c77d0c11369631f8da49e0718f48c54eff8ca246249124c2989ce30a277ec5af24be4892514c4e71451025e04b816e9b47074c6d189e69def16bc3034ef589ca13b450c4ef3829a38ba752c1cd1d493ba62f48aa69dc713b46034eb389da288a119c1d3263208cc385877e926f13b449b4eb189da2a02756c4ed15113aae27684e517dd3a96693922f24493a6e13d81d318e34be491241e983d2182a397c60b0e5e0c723ccc7990c15160e29e86430bd207bc2c1446388c631c2747c1cd04f61f22397c6a30e5d25662dc89589d0b47543054e81889a100273cc44708012a4e2dc86c494fb2a4c27684e514f92a4e53f84e71525398e0a68e629ce707144df4e67a4c215aa731ce631c5f13b4717479586ea15ba3b8c7710f2938f60148e3c9ccb17a461e4e63829a371e6e38c009cbb13b42778a7294eb29fc2798a7497a72f4c27684ef17712f4e5ff84f317a5396622683fe97ab2f542768e5189de2eea5eacc0109e62f5237fc19f0d1e1bfc10e4bed8a8615ba5dec4b517792f065e08bec9c93006c014837a97db2fb427784e5175d391631b85432301390e5b884ef1701213e2ef8097109d2df62ef801d012e0ddc6684aeb96fa3002352caeb097a2afa24dc6a5093530ae2768c2a97332b442608abc90971d8409b47dd8fd613b442544b797321f745be84b69857139c6154e3d804a122471a4d5785160b925ccce3d1aae2e6271fc4e517e938f65f18bff09762e025cccb990966306a25bcbe9096e2e1a71dd1c70ae129be29e85e90bb5251e2db85b9128d0a362db8a6e85170a2c146802a9c73099c0fa4cd199a210b271bc34907fd38d631b866b0516151c319473d86121cf2719c1c5052138be2728bf698b7177c62d4e2d8c6e177c6e84bed97da13a45d84e29a3520772713c235010605ba712c1d31c3612649464e23987e13b46064e21838a349a6a6cde30612353270fc3490805387607d928c8e1f462c3d586110e1d386e0e985ab23be4c6470cc60f25f1385e025809c9c27074c0e6893a9c23192c2a586329c1f074c0e6893e832b18b431181949c1b18f460a419583fe16620c5c18b0329382e8c486509c1307144e04bf197e213a45da4e0597ee13a45dd4e038c6a19ac14286490c651cf6165873c9c0328642728a1a9bfb07141174dfb9bf61394275890c9bf72fb4278890a9be746f4329485f90be4a5a6ebc1cd191524d60e981cd1269247e27a891e9787139c2798bc2923f139c276891e9ba319ac9594bcb89ce13cc5e54da584f608246d24bc189ce13cc2768bc09b8f139c2768c2c983b12d460e4dbb8c2a18642c74db79da2129476c4da7838a26a26d1c1cd1281236627688d88b3f14e431d859e9b2f09ec321869a9b0b15cc2b683771b4d318e6318bf89ae348bc14b4d57896a13045c64d5189c2))) (q (q (ReplayFast.packedGroup 6 0x6d401282e502a54cae0d981ab18320952993c0d91d914c960678070a63f05d4760531d855e3b2a96fd2df00f54c6e87f931985523b2a179c07f05e54c5e14c93159bd63b1a989ced7262304d4765475f874a1d7a71bc4171c6d33be000800b19dd48b69168ebea61b481c763530b82523b2a984c57f067a110c1ca530785e2023c0b74b2f96d62cbc17b8aeea60b2bb45b382f716593cc650389f105ee27ea69aca3f19ab3cc451a4cb59a76335469a92f919694c0e19e8df6a60318dc6c952ff82e6128408c52fb81c21a5297cc4a117d1498e02a8380a413031c904521f8096042a6e5c04f0c6e372a8fec0530215372e1a491fc987318d461c8dcb096212e45434dcb987218d497c921e987318dc31a8dcb243e12d461c81cd1389372e31b8635096212e49314cf5896a26d2674c4a1093a33d224fc49f17d1330e6748dc91986372c5f44b8f896a2e3a97cc4b5153d4bd6903920304b94bce8dc903725e300441c64e4f9c9e41fc858820b1d19393e978820f041a393a978d0630422395a977c4cf0cc14b9e0c082e4a5cb29144f681d315c9394e106820f1ca54b8627684f11151457e8af92e1259639325adcadb16420bdc5aa4b2396462b8417b8b5aa5c7251449a897ca5c3457c108820d1ca94b761d283991d3d4b4606c92cf809201ea966c4f509ee2ed28dac5fd094d45f68bf91b522f9463e2f1918e8c4b1894317858e849b166c1d5824ca597083c1089060a59318dc95fc5e123613aa62bd8ea8a567473499e52b19d86154476752a5a4e6163a6c2c5df1b090a3e0148027051d4a8e2ef856a90ff4a5c42f877f0c1e21fa888d11109c541ee70592968b6316c483d45b38b664612950c4f109da243a281c3f90a06138a94ac25d01aa027a07ec28101fa0a4a949c363252d4a36543836314ed49a60678d82834f06740d3829083f3067410581f8a4c730140e689ae9c2724a40e688b49c1318fc9238d26929f253c54d81c913c128c67098e0914612fa624a8be8a48b184414851c980de49540cc4be9a392491453d863717ca18d43878be8a4bf0cd4169524f8c6e18d42e952458c6e268c5f281cd14f548ee31b804703c606b40ef867b0cf21d84440825aa44748043b2521f8c6e2fe44d381cd14fd486e97a90baa293106c06b91488eef1ddc2a94de1a4860a7a68cc17700b11f4e25787d31bc234628ffd2010e69378628c85231bc147f620f8380a3f3108c6b751f1819642ec2069308a3ab033c3e1431f8c7e0c7a8e4c6370c6a47244db91d18b5626d28e4c6370c6a16e42d78c1ea38719cc2378534a16b00fc85a4dcb8942127c6e551c18c960b228dec27d04360b6a8d5d2911f65466607581e489b70bdc18e434f869e136c202515d83a61c3a7adcf5b22b946263198599238a0acc1005185839a1c3a8c0c5e10ad945c622c860a8f331e642ad48958b4e22528afce7b22af428410590749c63016c02e80611c6140660d58d6493f3010c80c49d9809a3702499c9f913b207344995155957e0d2405a507b9a9613047054d518cd63542622c63f243d2a8e2ef857286a70fec1a949cf83560ae4100475f88861d7a4e4c4a11a71190e0ba80d10d950a8632181ef05411c6e8be82f70e3525564e48c45139616744e7493f939625540e9893e948f07140e48aa293df41ec30549c98b7216ac2d289c893af275c52381c513dd275e0e681c913ad38a60238e28988b16bc2d48c44995b03240af829f195a06628a8c03300dd453e22684df2571452e25d863d0b7a19448e08e32a293111c23a5139853a0462897c34308760e3a893c02f00dd448e05c80c108e938de2238e36a2330a0c16c51118306054a887c7190a6907de0ce81f6a21b429c14e9118a2171cec35f5105808e078c0ee85e10ad532160688c84a1ff06cc1004e199b9a17fa0b6c16d240615c265ec3a119790a9602e805f05491c3e387860d1c311c3e3878652a1af07fc0ee50d5861a0b0a863c2cb0585430e34084cb0cc13d8e7b190e6a183471410250bf88824b6285ec43509424b6285dc43b06860e3285cc51902ee1f0285bc0f103c931e60bd8c78a16b0cf41cd849706c9353e14f8d4f07cd3e5e1e980db0a4a3e5a847c0d7088e106c04f801d07f93ea631e8fa88f9307343e4508d85f20c72255c0e1090212aa3dbc443033a1eda844c1012455420613e82d8a0fb0e7c8af507ba3aa194a832c4a5215d416603380650c5e188416242a185060bdc150505180ce019432586a50c5e0b2281fc64b0b31347e04d8d1e9bf71a14299491f923e37ea42ec5e310b9374e3408dd28f7703243dd4e1b8bc2386a5ccc66b173119963248681059e1992364c26b0d911a5602e8694a06f017499f5035892e0da23dbc57f0f6e02a269cc1731fa51f0e1d8803500dd1e463e183a5235a1e4400880031a7140ce13680c2a057014c6754e858b723a1490f502180a60dea18fc31f0ca53a8e114825c931f023c4c74e9d8a523a747518eb8a0370474162501981a6028280ac5730ada15141bd4fbf8b1a18ca721c2ef02dd2dde72184ed09e62dda352c64b0b29130e26186a48807100c05a4e1b8a8e07642b64b6f9f7e2dba5c5d0a3041639fa56ccd111d1241f456c820b215913fe27f8e1a9673086c1174949971612d42608b388d7713cc4a442278d76089a809c4ed136125a64b484f312d5) (ReplayFast.packedGroup 6 0x15e0b8844d268211346808edd1da23b3c0b88c8f191a37e489c85750afe3b1490192c31d86015c903820704063b1c0129345069e068475f5139886a1db469e4d019da23b3c0b8844d268237e421a876d195215d469e4cf781b24ad2641c0dd02e2018c9388edd19063b147688ec1230e3b640bb930b1d7e129489c4c8381ba0f5460c92df05963b2a3b7c0cd00dd17de2fb81771d8117de1d2876d08860184132807f19ee1b4c36591ad0d521d1c3b785f70afe3b1490182071d860a64019807119063afc25292f118f117de03f8265088601843b686cb0e8e1b4c35483a50bed1dbe030876d0d961d1c36986a9074a15d42fbcd010f1108de1398277086a113497a8ed31a7e1d143b782371d8e09942eb85f6a3f70e148c44237889a3b4c69f87470d660e94176876d046e43fc0d9823d1d863a8c019830900e23b348fd826b1d7e05e434c53139d8e066c10fc265043d4bd62ba93111d8a081c13b827305da4bd42f085cb059a3b2a988c5750afe4d0a8c3c0db0892018c0b880c2a06f40dc1c64d099a1205c60b88ed08f4b1d64230476d81a23b02364c1ad046e088a0b8c1710d910cde0378007071d06d61cc8cb682e31e940b88ed51d8210d406887911bf24c4c76084a102e23b541d0843501a2148c0da86dd0eb21db423084f3098906d60da8ec525fe06048c3417182e23b347658ced1d9105c636481b51d8a0a740b883370232060c6db4337836a3b1414e826702e21b6c19b8ec9060a338a2ffc5750bfe3b72958c2371a0548760668ec0837306e41145187853a3b323b4d3191d9906d63b48ebf261606d23b4c7690d8606d27e0c6dd0e8e0e4a3b4d2651da2080400d80b9036a01ec1cb8ec121fe3b1c03f81ab040e05c476e844304ca1da476d8ecb026a3b5c25092f301a23b5438c92b117da30823b4c3971d820f5c1ea8ed71daa128406892f28d873b2c3618ec8836b06d4364c17f1d7d16261398ec8836b02e476482771d963b2419381b51d8114068d7811887d3127485f85010ed21d0a0dbc4a5072506d63648edb1bf2033476681710172016c6478c8d07d20a648e6820121fe081c7658ec3003600a40db81b51d8e15d42c485870c663b4476e8ec908864cd469e86ad1d9e45441cb83a51daa338c7e0837b065a461c13943e98d923b6c6fc80cd1d9a0fa476e8ed102e209ac221921d0f4b12943d2521da06e20f403f800d1d8e0e542ba92068d9337e476686c90422487476146c98d923b746fc80cd1d9a05c4060805b191e32349888299239a3b0c0198207040243fc03685750b1a3b1c35691c51da24cd46af84411da60d3c76c53119bf203340b893111d8600cc03686a90306073c76c935302314c466fc8ecd243b3b449ab87a583063b62364cec91bf2060c76c93111d9a1b241088ec326ae3b42364ced9088a1b2414c91cd1d861e9487f807f1d8d1b2676680cd02e2487419b86c8a6af03340b880b90756129422086f704c63b247639355846e09ca988c26b03023b32346c2990401043e0d98ec700fe06ac7618ebf26aa129476c8189033615d434693111da6043c996d32d1da94c4626f8d5c8d1b3b0c75f84a11dae129476c819b0042030c224844d1daa3b4c08793111bf1043e1a18061006634fc34c873f021e1a329aac1b31d8e06ac761802104ca3b749a88cbf1b6d4d4e2528ed0a6a3099476e8ec90f0e4d120c2c18502414d3e9a68ecd269e4c6c763443f887e43fa9a6c26b26994d3e132934d9d923b7406e844b25854d2e87f8ec6887f036421f8ecaa69306ac8ce4c83a406081c8fd8ec281eb0adc319834d01ea1222005c0090016320a0fbc20b03ed4cce75f82b91d991e1e05d80b90f0e3ec66fc8d09a6823b223c3ced10b0e3b6c06280330756084403886a91d92037476a93331d82037476a80c5017602e40e79201006615d403f8c8f191a3b441d287bf0f124c9400886af0dca4d24057826304ca3b3476e858b0b1a3ec475f84a5022a3b6414c87870a1e0c6c6844fb1857204840798fb0a693016c3d286d31d7e05d476682b91be94d1e3018edaa3db47b4038534581ba3b549998ed11d8203646fc817300fe016c06e8ed5018a0e943c884a522a23b6435486d304ca4d0e6548edca663129499853099d96476c76151398e323b3c76893091d963b243a18ced235a44e4766534180c60364061533f846e09c299cc15d02a54cd603f8263246d18063008ed5266710d476846018c024cb606e8ec88c03047c0328600a3f7082c76582af1d89466e1a6919aa3b33b2c6a8c2af1d7d095668a8ec901a20d0c219806301b234448ec82551db235440ba81731d9a3afc0958ed7197e32f476e875524620e3c2bf8df505723b126a8cd1123b2036498980d10866148c65e87570dca17ce2f9819684ab34448ec80d10866146c23087552462095268ac3a12625095685d84a5093a3afc0958ed6835306cc0d582e904ba178c12a8ec703fe15d4014802500ce05bc0aa84d503523b5406e8cb91a2a030c76c8ed30896048476e8ebf0bae12948fd41a983660094174816f02aa3b041158ec703fe0b540cd843501a206a476e8265266506a60d58c8d1d8607fc2ba81b5036e06a42c68edb265635446fc8ed3042200cc6af532b836606ac12a932b05da05bc99683271d954cce030807f043a48f495481732663048475f532d8366)) (q (ReplayFast.packedGroup 6 0x48743d1443f80ae37e41d5800b191e32343b6843f1d8647340d5864b23363b3c28580350e8e1acc992425580ae37e412a8ec5060a480c76181a11da210fe02b8df9075600cc218800b02e2357c0388ed30d5211349008ed9072606dc8ec933084ab065c76e8171041b030c13480571bf210c40d08ed1075617220d0c05719dd065e02b8df902e2046c76a80c30eda0eec2278ed11da634fc3a386b3034207ec6af80331d86480c0cb8ec483f7015c6fc820f04223b149018ec2834305c408d8ed500ae37e42278ed31da234fc3a386b308a23b641dd876d032e3b142c6806f00ae37e40058c8f191a000c01a80331d9e3b0c8e681ab23360a6415b9352832f015c3d98df880af015c2ba9327032d015e9938ed100ae3b6c0fd8ec50af6065e7648ed103423b7402b8edb1d82018c0b8811b0d1a09dc76a80c31da60c6c3b68435074611441a18ed9071e05dc28d87430dca065a0fdc17104064c9c99585888343015c76d81a10aee3b420d0c1a11daa3b4422180571db61c64767839d067a0e3c3a291e104aa3b1413481fb1d924c2c7658ebf053a33dc76641fb81b6015c76d81fb0aba08347638ec926aa3b0a12ac43f240e480c12a443f80ae179c031800b0b2610fc02381ab005615242c7864b239910fe2f380570b26095421f8ec884ab015c76d81a11daa1c647618ed108863b3c1ce833d071e1cfc91e80db02e23b1c764819f2586111c76982730456087a0d0c057268d003621a8173074212840d0800d25e5015e02b8ec883430e8430b405783423b7402b8eca83431a4476a8ec102e21a3476882551da5015e35b8d111d9e1a4476a8ec11da2068412a8ed900ae3b4a35bcd111d9e4c2c75f81351dae1adc2508ed08d6f1a4476a8ed7075a3b042918b8d0a5e3b4412a8ed3089a3422348cc831d911a3622793408c2f05cc25090368a1710d41cc8c5e82fb05ec0be9332860b05c428592c284c73b2c764826300fe033414c8067055e0c1475f8ed50c2e20f41f98db68c2f03740b886168a17081c06e8ed506233b2c182c299055e0aa475f930d1d990bce75f8179245906967648edb0896323c64680dd0bf6069416ac4751d9607de06e8ce319be178c13941a58b0e3b146418df90aea0e5c1e38ecf006a3b2c6768ec11d9a03343b782670d52069490581f71d850a2e14c82b919c60c1476641eb875637da0a8c17723ed046e06e927081bf10c40b8850f021a21ba005c171003e009c768800b0862110421d84351db23b4c76a84df07fa11b40d1400b80163b6408d80f11d7e037c0b98ec081bf142c0788ebf02a23b1406f8ecb05321a347668ed100163b6402e828b02e24aa491e931105e607ac76483271bd60c4476382d519c20872179c1511d8a0a2c17986b71d8e06741708ec323ca3b22346c0f11d7e0544762829d01bf03c475f828b01be1a54285c00b1db2007c0b880811da6113426f8d5d0185142626f851082a305446fc80250d8608020a8c0f11d7e05440058ed902360a2c06f80250a121a440bc8ecd004a3452284ced1074a002c76c802702e202040008ed300de113426f83fd0d66142420387590a2611820a8c00b1db2046c76880f11d7e0a2c06f801f004a05c476a84491d82030c0b980db1bf205442508ed70a4a142426f8ed301021a420a8c00b1db23b440788ebf0516037c8dc86f701020e7c7698ecf09be142a08dc01f02e203143b680c308923b52005c00b1d8a00940a8868d023615d4101468d9da2037c0788ebf02a205ec252828b110e49420a8c00b0d1a3b12005c0f11d7e002c14e87691d99002e76881511dba15fc0788ebf02f6129414580df0236002c92847699d823b2476880f11d7e0a2c06f82991d960c9c6f58ec700fe1da40668c191bf11da60bd84a5237105460788ebf02f63b44252828b01be1da48dc8027004a01fc0408ec71da6113c11481510809046e76880f11d7e037c00f8171018a1db40618ed50892111c76c811b1da5345698c820099df48746fc400580de00140fe47a7841e33bc3d3468d804a1a3263cc2ab1d951ece10780748f0f05c41078fb08ed3007c0b880c50eda030c2258ed485174d140128201268a0a2c76e826b0ed10a2e9a280df004a1e1c2258451089e3b547688ed91da60a2c10282990f6603c475f84a518f246bc85d47b3874a34546fc428ba68a009c00c801f191e32343d9828b01f23efa3d9c7870aea113c76984511db23b449a280df004a05c41148ec704c63b3418c87b305324d4e08d8ebe8f0f4d1400f802502e2030c9a982291d8e098c76682030f0e4c229a9c01f268a009c00c8025191e323414580f904063efe2c58fbea68b3b141308ec7004a08a41308ec704ce0b8476653438b96255476d4e11850e06547084d0182f21ab402e876d266a3b1c35492010012004436982671d8a3b2421f8df91a02481a986c17900ba1db489c93390d521ab490081cf022a004476884350f124cd42ba930ca6731db498fc06f230f0e94768513982f2001c0018033022a3b0c36e92030e8e34062ba83e98f123b421a7c43904d648da1a2c05f1d8e01fc35486d3263e3b320d2c6ab19da0f1c7668ed11d9e099c19e92b11d8e06941a280df25623b1c6768ecd0d5e1b9435486fb02e2338c681831b04563b0410e817505aa4ce40c741a18a3605dc76884350c063b6c1eb83e91dad) (q (ReplayFast.packedGroup 6 0x482374c68505de376413046c387ca11a421446b78d42194a358c5e30e3d0fee2ef83fb06e210b2348c44b08f107ce063802f00da1aa40e7920100fa016c0bd844106ae12948fa8011023207cc1ca468b96aa0404475462580a60dfa2c1c5a90b05185e6b8879c8c030a0c10445ff8c161a8c38945f780760d9488580888baf074c3bc91bf248a15522e4cb1108b22c1a2c9c4350f2116360b981908b1309f47c4455786e62a8a27ec025005239246c2837e88a71a1494d443f8882146424e838d24461312218c2f716750fb61da90b924aa1dba1f4c0eb02a90ede025809e80af13f402b43899b2a15ba1a2c345219242441058ebc868b394c730821120cd0cae2a185c30f290c469178556860b11a499142f3888e478a038c0711e450b56234842e85170b9c19942638306056a130c68505de0cca12ac5e308e908e69398da0846f019c12a420d8bc215c20fcc9a709ce26ea0fac1071bb906a656384f315a106966158e3f17fd05c62f18f98821f107c70f40df85de0cd2038d0d1045a41d202bc3b70711002e0278ffc800f035411d82728007001c14c800b1d8a069475f800300e2473476193512695001e764800b1d8a000c0d28ebf00e2001c76680571d8e4d449844057800e3b34005931b1d89001e03880dd1daa002c7628007034a3afc02b8df9000602cc05780c5227201b43548d012651002e765800304ce3b34764832704c23b1c0058271047205bc8f540078006015c6fc80071d8a099c130820b1d923b347638ec31d960c9c99f4007800602cc02b8df902e2001c766934d1d923b541888236800f000c05980068007000c76881a51d7e015c21a84411daa037c76c400383ea000c7628007a632069475f8071018a015c6fc8201040e3b2406e8ed51d823b44087879080073b2400181f5034a3afc03880c500ae37e476081730de63b2c14c8327000e01fc98a4007834a3afc0388ec102e6037476a80c500ae37e402d86d30d52461c03a400383ea069475f8071018a02ec02b8df900b61e1c1058ec91db63b0c76580dd064e3b54760817303521b4c91b86a9246207e400380030d2a07bc1f441a9834a3afc760817300fe4c5c0d441f980e2031402b931f1bf107d60d28ebf00e2031402b8df900b63b340bc8ec901ba3b541068ec5053a4cdc10781f51db607e4761420d9d920834766823780ae37e48e68ec3006601c40d28ebf01ba3b540bc80c500b643fc76393350d5a4ce2106c20d1d8a08dc996807084ab06ac8cd423780ae0c446fc420d8532069475f8ecd02f201c406280571bf2016c99b81f5041e3b0c76d8ec901ba3b540fcc1a90da61a543548003263d06a603880dd1daa069475f80c500ae37e403f80091d8e045419591ad1d9e1abc3e141a59d92002c0b88121034a31e476641a580e23b4400581710242180414c80bb034a3b140d4857f0bfd06a603880c500ae37e413381f51d863b040ba80dd1daa0e9402d8d3d0f4e3b3c76d832b03523b1a0d2c00b02e24c740904197897212fc5a4417d8a4a467a054c1ab234501c6764819700e23b6c6478c8d1da202a40be81a51dba0b541e38ecf067a015c6fc83c71d9e00d41cb8443071e1d1c35981f883f711d41f6847882fb3b5413b80a902e24b0c7628ed102fa17f476e41a9a66a49642ae417d886a015c6fc83a50eda065c02d826902fa082c7618ecb064e3b04766817526aa3b1c1a2933524620cda0bec0571bf21db43af4111a1fe473412e40a99da202a413980571bf2002c0b881110cfa09dc11e824b1d8e3b0c1058ec51d960c9c760816f1d9a098c10382010352054a088c277191e32340be40a9832e3b4402b8df9191e32340888ed5015209cc13b844f1da634fc3a386b303f600cc761824b02f902a676880571bf2044476a8c8f191a3b740548ed3089a3b642fb8ec7257a09dc0beccdf1d9502a62188ed1032e015c6fc81111daa0e943b68d5b0d163b740548ec500e23b6c1f2823708a504460388197086202fc76d80571bf205c464781a519c632e42238edd04e63b6476982ed022200d40198ecf1d860f1c2b3824b131a174a088c22b19c605f476281111d864ac476385d70f09044696b811104a905f61a1820d072a1cfc3a1923d235a4b1c179829902fa0a2c08c8ebe85e7080487f9312851705f414582b904d63b32106c00b02e2083212ac3430456323c96b819d0f6e1bb40eb8397247a153c2e9821f198208f476341fb874a4c920fcc76f1d81065e0cb8ec50aea3b442bf85f91db90686105819d00664c940eb86e90d61065e2ba80711db6480c9038207032e3b54671827305da09742f085cd26860f448dd41978aea01c476d92071d8e17e476e8ed100ae37e42fb92f51db101c602b8df9001605c40cb857503f607e476283052406068476180331da215dc1d58edd00e2113c22886a91da63b6490090bb041b3b2c2528d51266107e60cb857b1da107ae0fc803323d9065e7658197256a015c6fc80671d8a083c032921d1d9a099c179419780ae37e40058171191e32340cb820f04223b147618ecb258647340d582b108620a9c90e919b1d9e34f47684197832e3b740b881eb041a3b120f5c255032e3b742cd80571bf205c496184311da218941d5843f1daa111c224934f1da63b641a181eb0e8e1acc2c491cd1d8600cc039458980ae37e404083ab02fa) (ReplayFast.packedGroup 6 0x31406d82990c9616140549349047e000c3b4807d02323d7c82d80e108861a540bd903d0ac2415a08cc07d056206ac0238201053201ec06d80c50ec21e742218f8902311e760b9869501c23e4a3b4c069025e04c43ce4003847e02a402382b100f6480c0d582010aea03144408761000515861598fbf1ab91016285858b0e7e153c9218d670456022a001c047000604c488a902d1e3e43e40b9807d07323c8a001c29903c6153c20280031dca3c5c2b083e6880b10d403e858b204e3e140b992fa847f011c158807b240606ac1008fb10aea036c4408761080a08fc7e18edf1fbe3f8409881e31eaa159c0af8fdb0f7a358c285458b882600ec1cc833d0a1647fc1b34405847e3ffc09a8fec847f0ac4440812902564392054c2b10356080414c88810ec202a435e822b047e10147ee812b2205101688190291e3204c42c5423f808e480c0d582011f624854158888101524324023807b2406018c0d582011f62161435e8243047e192c06d8761260202bc7e040b3895e3efc86640af895e0a147df84b71aba14ba054c6bd015e011c158807b240606ac1008fb10aea0a6406d876104563c2405480b30232101482f813103c63d942b380e12092158408a440585621d84023807b01b606ac1008299045604649018575080a04bc098913e880b0a640f18567080a354c1f38f3b0ac31da436e440580063e8c76d850a823345dc82d8f510262354c7dd40b3816602bc14c84a102321b743a3839325b20e848ce916081533c2402382b100f6480c0d582011f6202bc2ba829901b6220420284a10ac20e841cd80a921ed101678480470562480c0d582011f621014121823f04560a6444087611ef609ac6aa902521e2354c0988f829e130ac411580af11023c241358f251f1e273c09590f09f1f011c1589203035608047d888810ec23f847e18edf0262078c7aa85c1006e057c26985130f8d3c96784826b008e0ac490181ab04023ec42028243047e08ac44087611e4a3f647bdc2e11f813c9613580af0562011c03d80db11021d844e781231aaa43bc8128f830a4600dc0af87c69e130ac44408fe7025243a2202c22b056206ac100829911021d842028f091faa4364094812b227d3c267928265203e3c248678d5302623dea792d1151e4a40c40988d531f1d436615888811faa3f9a202c047056201ec901858503560804325857501b602ec440930100c610147ea8fe721a312bc02382b100f6480c2c281ab0402192c06d80bb01724c0403182b703c63efc2e090cd8a2214bc25b4fd58562220413582651faa273c8654405816602bc14c84a102321b743a3839507260cec1a183a11f3e3efc202917304ca4362864d10904ca4332280c4a10ac106de0bd84a50a0206da81ec17302f240f27a2d15b08263d1285fd1af25fd42462218392872345ac1c89160a0cf0ba41724ced8c7a33b281bc07f00fa02047875035a0022682806d0f1094243b2800c4f313613c8e19e8fea8563480c79182b09fd7018422192329f9b125c21f4f2383563c8c1014369892e00fc1b44fc9807e0cf481a4f23808e3c8a7e0cdef04b53efe33486331f33121c242802a85630ac40d5804703c6150c8824f23835648326c9c5e305a91fce0b981148b17354c7c342b18356080c79183cf079a06ac0238063239a364c1b992610b160d6408387f30561162e02381ab00c60f3c8e68fb11b26162c9808f9891f7149c47d4f999f322b1c3b149b3896a12fc4d94fb18356129c0f1456188863f0408c42b1a60206ac0f1813b0ac215a41b98cf724c20ac407c86330cd2387c05a47f3a3b61fca791c1ab008e018c0788f229f330dbc93080f91f793e2611586bc81df03bc72281e29e4749840f14d93808e364a786c01106d108e611c80b49dbb01340f14edb9ac6022a76cc0b9018211e276bc4fb17293b5695786509da705dc0bd8fc89da3368c4ab8ecf839207344f34ecd89ee13cc4774ecb952212d45444da18b9e3682764c4431a793b1e06e847892cb257c4b284bf12b93b1633a85349d8701fc03e8f0c9d8332e496a90ba9d7f4a4410a4ca1830611346504e67839a16bc2c44cd3889e4ae2150c2f719a60a82729c63f0fd938fe2e1933c9bf30b4c09d4df79362275426089929bd7245c26088f89bb306fc99e4dd19c36399a6dbca5511c604045904da180ae44f26b8d1b323f9356e8068a549aa33fc47e685511fd5345617b91189a13245c2788c00919313b44644d0184fa073463848b189ea22c267bc62f0512399a677cc0709ea24a2079c0f3030933b631f8ae087db00d41f641b7888206da006c0d10019339e0b9811887470e8c96e4ce1a596455a4c7c2ef131d2b1e3358ac6945b153c51645e58a9e179265cc43b264126361dd898c991f1a1429841b5886a06d2646c0d925bd09be06e826e9907031c8934c79899a470a62fc49d217d30ae16590d489ff193c27f4bff82fe475a5a4c0d723f12b1e338900093771384673498d80660844992422785c202e4801822701d64c1a437c18101850c9619283290cfd1f0e26f91a68f6f0e7498146318c4618c23d9c5df08d21e9e1b984288f470f541e793228f3b3a243cd91368f2b17c4303479188aa182a3c3c5e31ba11e162a785ca8edb191c95992e88ed31d1c285475f85de4a0238fc543254906f60ff81bc8def133c25146f38cca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x118a3f3c0171b091f7600b92608fa3005c65f47cf802e33121f9c01707e5030e00b80c28f4f005c8c1402b802e00aa3c1c78b0f051e763588a2c8ef7139c2798b748e7b13cc59a415789ea055a2fec4f509da23d226ec5390c823d3a1d9d1230a650c5e17b82958c7e37ca130c1cd0a7209ec6cb8b9c84bb178c66041998bc6026c12e419381ae11d20abc4f311d902fe5ca84b5171102f65c38b79173d02de53584b514d101c62ef842e80cf0aa487f406585c2055a031c1ff1ed9005e00b80bd05a222343f38016804714f444a402184f603ec3f640178fee005c4288021002e0c5c05e80230fd621141d987ab237e018c98790fb01f62034130927f105a0c24149827b1035018e1d987ab237e008c05e86851d160b2c406881b09ea38843e887fb05de48e439e40218fba005e00b888c803f177c3d34017817a007c165801f017a1a14745806700c6005c0108065016e0bb433f85e100e2137205bc0b700ce018c00b802104e607747c8406580ce019430e8615058901c682c80bf00ce018c12585fd1c9e40fc2e5401f852a209c00f87cf00e22084413880b0326073470e4071817a0bbc2dc86851d1602dc00b80210c6e19fc2f085df04e61fe405088250446390c3ce877b1046170c038401f82ba007c00b810b0327133494e40a5833202940c94295852a1eac62288a0852b02f4266929d002e007c08582ef01f61a1474591bf0fe2205413d82951c4207344029239111d1fc605e86850a6a18fc22a8e848fcf133c42c47698bd2181a2c2c43507190b3e2d2879c817b1fdc05e85b90ed2225c3ce889c817b02f42c282cf11411e7631d86bc8ed321542c2864b0ed2170c9754769817a16143b482cf10761e7444787f10b7237cc31e887c8f3b1fdc05e85850ed20b3c41d879d102a073418e872b0f5f1de48df92450e4d1e760338063016e09dc010801703c61fdc8af859b10761fdc3b485b31ee6203a3b4c7f700ce1614325806505ea470431785990bce41442cd80bd059e1e7440a8769101d1e762c2806505ea008400b885520a2170c0f180b704ee22342668891039a41bc7e59073094222123b4c63d0d6d1cf62d9884c8b0b161442a46bd8bd21ada2c2c58510e51a5613d8e528c630bc404d85e304bd181617885e118d916162c280bd05a622346e184f30fcd1616442882b017a02dc033806504ee0b4c268888d1eb2370c2c2860503de3f3c250909a8c0b13cc431458580ce018c00b80211cee427c105820f20e64bdc88940bd911a02f426688588ac305dc0c840bda61e03ec05e885100460194031801f002e20343f5810b027e12bc2738847108a3ea40a6882c862f0c5c26084bb10cd0c5e42284b5108102f60338065017a18c482c8e031e0502f605b8277017a019c03283171fae20aa287d10d1fe913760f18f90880b16ac31f86b687d717a430243c38a7216742a943a39a461cf46fa439187223ad483e9168872313741d18ea6856f41a432f9072847f0dcc95141b78b061dc4303417b8bd6115c30241198a8e06ac2b640f5897e277205cca31129d02ce1ac83eb245102be797815f207102a605485ab078502a61df83c30b5e264202ec37f06f6177c99e4003808e0ac403d8f490005003615b8fbf01e9000e0d580470562080403d92030aea036c06280bb017222043b0930100c63ec42c280a92692000c868805d015e00347ed84051dbd003621a83a10532003425081b7072648c43aa80b3095e144c2878eef080a4112059c461204e104c77240af8c9615d414c80c5017602e40598fc720823bb482d8d1b067a0e6c03e81b71fd6415c81e850f231219940578384816712bc32585750532031405d80b9023202cc2878665232e02bc0bd84a125fe1b743a3823f08864cbc41e423fa2c20e6c1c8417b8aea402c7708ff900fa0e6c791817523f63fda059c4af0a5e02cc24e8441171a21ec1cd883d1ff1046614c85130a32143c059d00722f23d34250844300fa20f202ec047056201ec06d805d1102440202ec2b10ec2220478c80470562480c0d582011f62000c8688881269201747e280b30a463f7487a8123082601647c340b380ba011c15881ab040222049018fb103c6170405981751fba273c87640b38006011c158807b2406018c0d582011f62161432580db017602e49808fc5056e02ca02ec2b1110240a402382b10ec206ac100807b24063ec49a480a9053203143b4805d1f5e04bc899405d85621d84023807b018a06ac1008299015222049018fb126921da40b9805d00fa10e436986b51f0e011c0d5820124063ec49a4812f0d7a08ac04591208007000c08c812f026244b208cc00305621d8408c8f41026a3ca208cc119000608fc0548047056201ec9018063035608047d885850c960a64062930100fa1e747ae905301c210e434a817902f640ec2b0904e8f3b0464001823f00ba011c15887610356080403d92031f624d240548299018a05cc3b48faf1f3610e4209803b1f121eba3b4c17300fa03846a7869508723d1208cc003047e011c158807b0356080414c80db0ec23cfc8b3904b02623e9c7c48d52800708fc02382b10ec206ac100807b24063ec49a4829901b6000c3b48119026a41547a58fb503ba08ac6a94119808e0ac403d9203035608047d8876101b64d240018f2b008e0ac403d920300c606ac1008fb12602) (ReplayFast.packedGroup 6 0x2c642798b0c91e32d7c2768b4e8b43168447848ef982e318a433c86711de2f32478c8f1121d25669668910928f24ac27a8c0892172b9c25f8ad49203242c57648e79cba29d246ccacb09e62b6a461cbd909e6301a0d4c8c30351234e57484ed15ad230e27784ed1585218e5b184ed16a920f641e891709e6241a41ec4f509ee2eea3bdc8e709ea13cc472465591b22b4427888d48b4313d4279890086170b9c185441d883a2b0c27b88d4883b13d427988d2875f4a844318bf8802f005c20e424d849a168474b83af1d41136e7418e87075644aa00bc0170b6e16e44c44017802e16e43278df6851b19f47628c5502dd005e4a389a7051a16dc00b859b09e6256431f8d0b0caa06fc3da933d0e62177c3bd8b35029a136c58140178c9e00342cd8017107a13d4461483d89ea055c46885df1bb2342a146c28d134e150c2cd883d098212d425784f315d61a1429a8b730c6e177c95189b388462b1c2324959801a256241ec28d0982193c00b428d9366269c2a186370b3616dc41e8a29138615a42738a6d0cd21194276828c93874a8c4e14a29837e00346858958907b00340df89471a1620f24e1c4f314cd26ce4d3859b267a177c2db84f316f526ae56784e91585252e4a58d0b12b922b627a84ed1159249e27a84ed124d236627a88d8934f193c054499d897613045f2498786264c1488d490b96ce312451c8b2d1193086c8be48a589e613a450c489185e248e2442cef51452380238fc371254515be46489a709de2652160c2cb05810146026805102dd15ae44288c709e229fa232c68523190a9e40d84e28513242c5e784f317f500362dc800c827b0dcc23483d8801b00342b740ef89e62672076c3330a621f3c29a400d936621f4077856901da166c09e800d099a0f7a077c0ed10fa495c1b789b300aa1fac2cd8543001a0a2470d8815099a192c4c880551f4a03bc33689c2851326cc076887d24ae01542a1859b10e6077211bc669247103b643e89ab136621f42a1864b0c6e166c2b5828901da36c48d992e905520a9c05a823681db166c43e89b301da386c14485430ad601541b887eb005622442cd887d1c3611946ee85b711491196077812f02661d32076c59b01d90a264d9887d0b36150c2b580ed1c36261c02a887d06e21fac325802b023a0a24001800d0b3604dc02a864b01de19b438f91b508ca14ca4d9c87d0b36192c00689b313a313344e84997896a13cc4cb48a7914e265427b88a8914f13d427988a693a34cf433a89c38e3e14c2448c5b7112126ce43e859b267a26ae2ef89878b6e26242798986801b0034348491f8bc2205244ec5a513551a462dc85a5138613b44d5456f8b4a274220ec5b708390ac64d9889c801b21f4006859b00c7192c974400d90fa0034031837506de1fac62d85430c9618dc0ff88211781018e43e8063027b166c2a1856f0c962642031c59b00c60f740064119856215ba006c64f09a612dc08c887d0b36150c8c081db0bc215ac70d864b0c6e04f41b892e900061d34675800d054e04fa09ec64f09a612dc43e859b0a8604642f0856b2302076c70d864b0c6e1654015837b0fd6000c410813d0e9a0b2c40286872322247a08cc11910fa177c2db8b76823321f42cd933d01db150c2b580550c9604640ee406390fa150c327859b0d22018c2f0856b0e322aec2cd85432302076c2f0856b1c361a4431b8ed908e23b1c23c842306e200ac3258abd0d0e1ac418a8abf01da134c7d24abd823a3cf41658cfd01da04da031c59b10fa1a440318abb98b611dc7a484a68d23112c25340638b3611c42ef933d0a864a8c02a81dd00c63d243484ab5936229ae27a88b487c71414299411982321652187c4bf17790afe2cd856b07c601dc3fd411f823e0c3c15f4a3185960c3408f82be939f2c4c25c8b16933318f45f5499180064ba2162cc0109722faa0cbc19716ae12d45a6413d823a0b14001874d01da04f24c5cd0f1219229645284f51311253e5f284e71821240e27989029247000c1ef490b89da13bc5da48f7992e2cb247ad2072406095a478c4f7176523be2798bf891db04ec09f8045193d232627684f3133122be4358c6a85630ac41ee48a1923613d45f1489d934612e44d3489784d643c244ac2571dba096a448c98b096a2622447c4e9121522362888532910b13d4464487d8b5621f23d3c7a70a690a2e184828a85130a2480d487d8b72273243dc2cb099a1ba2439c1ff0d4921be27689a890cf13bc2768bb290c74a8427a892290b316e44d4485589ea22ba3fccabd09da2aea2fec5fd10aa23ba0abc1571d9a2dc2185c30b0ff121364268ba090ab17f42788b8090a32e3c5c1484d94e2211e2d9899281bf1a1406f484582021fb2420c6850671005e27a8016907b13d4468483b971213d447c482d9712139c5cb46e98dd2323a00bc01711dd10c64168ab5105a10c457a482d960e0bdc56047918f224c8a415d22b104f03ec6ee419985e20662412c62d0b31005e47b84b511e1003600b800c9047005c8d24821802e3efa40dc0171f31205600b8dd0901f005c67b480d802e21ba374c0170dd10e2600b838889fb005c27e42dd802e0b72405c0172431002e00b800a8237005c08d4805802e3ef23fdc0171b291fe600b8d568fef005c81947f1802e3ff2185c017061511b600b846c8fd7005c7cf4463802e)) (q (ReplayFast.packedGroup 6 0x33cc0eb43af8ec2344412f40ef89de2c2200ac01701de005476541978a9a29ec25c8a7e802b18fc32987ab237e193c00a922b11de03ec39d899d10a103be07e80ef032e0a0e54484f51199065e00b828319dd03be0cb8aa5032e18fc00b86530f561c743d483af0bca03bc4e08a54875f18fc32987ab0f16265c151ca8909e629e210ec2f1075d065e32781970c7e03f400b86530f5646fc91580fb0e76057410e827b0a261ec43518705109a1754415860109ce123c6d2890105d605340b782a31455180631f86530f521c5c15287b50e621ec4351886d17ca044c19086070c1605ec06885ed18e9175631f80fd002e194c3d5871d1312053468a890e89030bac1d7c16f1bea1cf20cbc1970ad6065c07e8017075e0a0e31f86530f5646fc915821d02c2319a0cbc283032e3ac454d419781fa0a0c31f80170ca61eac8df88671056398c0cb428382ba03f400b821d0c7e005c32987ab0f161ea44738997145a11fc14188c9091a277223fca4f09da294210ec63f1dfe41ec02086530f561e2c6c4853b0f521c5c38e91bf04f648ac0e18da50e020a9410e847f09023192151c0830c0e1754118420988ba2a4a089c2ff02260a8a0cbc19713c6232452941978c7e194c3d591bf1c120c5c4998e2112e103f607e80170c7e194c3d591bf11d613d452c868b245503f600b819701fa2d5410489490c021a4c3688961140e299431f86510f5646fc71989848e7b0b4c42546d1829a139c5ae46939bba13cc5a346018c7e19443d591bf01f648ac532420996aa18fc327873b0ca603ec3d587b1237e1e0491584f314ae316c4a2858314c103f63008017032e03f4327873b0c7e252432887ab0ef208246ee87e884131b4494c873c81fb03ec31f80170ca61eac8df8693245603f452f84b508fa14ec2f2896104111a4e31f91bf0f1648ac52f8a5b143e12d44cb4601802e065c300863f0c9e1cec34980fd10f212ec42648798c7e1804327873b0d2619443d587790fd346fc4be46939bba25247058693169d1cee2668df51bf1180631f80fb1eea296226bc5df26762a8a0cbc1970c7e005c32887ab237e135c5a6860114022974710897a8c0313cc59f8ddd01f621e452e44d789ae13b40cb80170c7e19443d886a3166e005c3f444d789ae005c31f81970ca21ea43008b4d16ae11f42798b3f18b62d8429e8d9714b9180626b80170c7e065c32887b10f0240442768c5b16a2160c4bc44d789ae1802368cb4f09e62d02349cb3d1f022cda300c0170c7e065c32887ab0f161de45a68b5716be13cc23e853b252e489459f860106aa06fc57d89090bc9135e0cb9011002e23c431f86510f561e2c8df899709da135a010c0211551120e52085b312b903f652d89ff1d362d6200ac63f0ca61eac8df922b1c1200f43d4871704f60a943c5853b1b12217c0e186d109ea082407e84f709d60d04349801509061cec25d83648da300f432987ab0f1614ec6c4885f0386082407283410da231ba4b0c27b13d1250e0e68d2692632584498915d128529d64af84ed12b929ce71088be94db0bfc63a485390a62e2432184f30f4925ee4bd84ed12f129362e8913c93b74c8c3f8817092fb276c4be8a031c42297a4edd225126b24d497181c913b5287e52b84f314b127f627692e493d72edc2778bfc920f13ac274890687d711741f549e9850629324e0c28309191c068bf87a90c7e09ec2464697943e34ac58d421d9a52087226bcb4f13fa34a452c421d8082362429d863f04f648ac0e18da5054a0d0407286970d261c0424184d70bb2360468a82650439102e941840b07d526f61cf8e8c93372904569915d13d1265e77f853b20f6262e0df83551211261e56f915d13d5252e0b083208fcf03444a54593819a164a38fc2b50fcd01960c08064856b151438f40f3856a03ca338c671008601140b749638d024bba3b6c5c10ed913f600d84fc83d7082c0f5494b886a32f2011c641004524260cc8f791a3d22764c584bf175921f62ef856c90df007404c805319a1123629d885f091a1a6a05fc0bf097613045f54859980e13b461d4855921213ac5f046bb95a613b4572469196620c722d2ceab17f101c60758e42802f00342d285b900e2258c0068071002e16e443e8c5b12b5121656b8a4113d246f4556407180e216ac42c8485096a01c42dc91d0890b01c42dc85ab06a6215403885b90b56005c266800d0c9e216427384f3137a266c0a68a6705a6261a1a9c86f13810c662a4836d090a0d4a146c4f3061d01c62dc801700e20a3462d856e857f2a742768a82851b01c434840ef981a2c845aa8d2b144501c600b807118b616e40778997136103be0068855002e13342cd807118b6150c2dc80ef037e2fb499e9181051a03ec43c8c3281df342c35d894a80e321542dc85a5002e227407784cd0b3611a41b985570bbe01c404d8d77057d06260c48318945309246f348b1899a26a242ac8550b7222742dc85a51161215600b885518b628a24d4c6850a6921562dc85ab10aa26a2533c6851e852566293888f911e13dc2758bae924b291425f8a409207240c27684f51249240e5fd84f1122123ee4ac92cd1205231647d88c709e6231247dc4f509ee29ca447c527111e23ea2a6c4bf0a9928a62dc88a69387052401542c5858a12fc60e49a7964612d45ad498997862ecc2748bee921f) (ReplayFast.packedGroup 6 0xc7e48b84eb17ed0c5e45d84f7141d0bfe47584f516a90b768ca82dd100900860dc8198802b00540108af0857f11a463d4021802a08240108015002e0c5c15f8ced002e194c3da87310f621a8c3d5870505fe05742898015157227c46d486070c160c8418e85ed0bd603440ba882918e90afe6ee80fb020e04243fd8ced0ca61eac8df8adb09ce0afc5218add24fe053455742bf896a11f424d8355041a06fc5c98a4a84132b6c27a88da8043008400a8aec816f2b144d54021802a005c05b80210f561de415f9224816f0c5c00a8017041202dc31e8acd09ea235a05bc015002e0bfc18b82090bc608ac29d865310be462c3d587a906aa01048df878b090613d424c836106b6123446087cd24fe234414086c3016d08266768208862f005446c42ff862e0bfc00a864f063e130c62d82cf12150c7e00a80170cae1eac8df86551cc60d041ed84ed063d0f6e520927b15590d0600a82ff062e195400b83411cc6195c3d5871d090a13b452289ed038a257a1a0c65502ba195c3da87310f621a8c3c883730d8a181c3fc845708be17b422e8ab7103e2074190831d02ea31d218fca4524f62ac218bc015002e0c5c18f86bb124a266c4fe870e863f0c5c00a80170d76266c29d89fd0c110c5e17f8015002e193c18b86bb124a16cc4b243178cae1eac3c587790caa1aec29d860913164a5a17fc01503510afe4eb89308043194c31e89870fb1005600a863f002e2aa4329827b0fda1eac3da91bf0e62008415f82ff211224b217fc94b12250afe00b863f0ca61ed43988f690d21008600a8aa904f6005c31f86530f5646fc0108a051c66260214ac9eb09e60a52010c021002a18fc00b8aa904f61fb4944892c854b1d8412f4021802a18fc00b86530f5646fc010882b1551008600a82a5004218fc00b86530f561c7468a8b0f029a2a545db42a5804218fc00b86530f561c7468a801509d213cc58e814d17e50a562768bd08043005431f8017052a00846ee4295802a2d142798b5285131d8472b4259837e3822104c6530f561e2c3bc8208843b0d546c942098a76217c4c5922483af09ec422418b805e091a07fcc07096a308207ec5a51d5630a205bcd890bb2360413286fe803f02dc26084bb14f5005600a8ecb003d005600f80150c7e03f400b86530f5646fc13d8e09245606fc07f8209031602fc31f86530f52177c62d83730f66075c2b883e50a6e18bc34d848b0c7e194c3d5878b043a177410b8161063e0bd483389a6843b4a0c488418b8c7e194c3d591bf24561ed4398889d2112062c15f420981fe20f2089ca8b176103fe31f80fd002e194c3d591bf245603ec00f864f02ba03fc41582090a261cec24a80170225082666a8e21056103fe0ae863f01fa005c32987ab237e48ac07d801f002a193c07f85130e76087424a81138682285a07fc63f002e194c3d5871d01fe398c1468cd51a56273a07fc0171c1206fc31f86530f621e0432785e1096e38fc14485830561007e08982830226005400f851301fa005c07f820909ea0d0445f4209802e18fc32987ab237e05ea0ebc5df099a0dcc23482d524520f6a07fc63f0ca61eac8df922b1c1200f43d4871704f60a94289854f0f6a1cc4115820909ea03fc2478da50a7e15040eb829506422a4c17f82fd0d6e03442f587e118e9075e3e581d6841318fc32987ab237e48ac3da87311296245a0bdca231c4226c2089c01f0a26005431f80fd002e194c3da87310f621a8c327815d0226082440b881914e20c84303860b02f617b418e80d114d9082626683170d25044e00f815d04b2144c31f80fd002e194c3da87310f521c5c3d886a30f5646fc327827b1c1248ac41582a5007a03ec39d820901fe123c2738da50a7e15041a08481127228943ff8a0b052a0c8454981130d1e05ec17e80d1246d120631f86530f5646fc415814d1e620a521b5c64f0ba10826327801f0c7e03f400b86530f5646fc91580fb0e76096441584810411096641e825905450c5e2f084cd0e76041c08487fb102a0b4c2e185f9154e17a489f4259803e057428980fd002e09641a0831709e628521a0c63f0ca61ea438b827b054a1ed439887b10d461eac3828da90642181c30580d10bda17ac5368df2862f12e4507814d11490966327863f0ca61eac8df922b01f6087639d821c841318fc32987ab237e12e418b8e2112d5007e12c856b04b22f5400a80fd002e382431f86530f5646fc915803d037e1ea438b827b054a1ed439887b10d46193c169801f0bfa05ec10482bf114213d445681130fb60a541908a9305fa034463a42bf92962432104c20925c1007e2ef840718b60dcc2ab890306821b5c1e883e5003d09665ea801501fa18fc00b836b04b2398c300425982ba177c32987b10d46193c115809b059e0afc62d84d305a644f4796854d0ace4c8c22a879b15260964744454da27a026c178822b02ba18c43c8811115b10dae00a8bd50c7e03f400b86530f5646fc327922b1056398c1b5854d09a61a4e169827121c91a2e49b893a8a9b18fc00b86530f561c743278c5b06e61a5c16982710932437a278c4ed09e6284a1b5c63f0d790d066cd922b0c6e153c2b8854d224a18b429b86211b4a43040728341215a0dac0d38fe30e6a1a2427887d48c0311fc46485d593ba13b44f0454d8ae2449429b84911b4912e618b89f483af))) (q (q (ReplayFast.packedGroup 6 0x120c55445378c3e2bfa084c109012d13fe0eb85770c9e153c27f809b0bc614dc0c185a108da0fda2d0c09b0306178c26f84ac8a6f37743428dfb191e11a409885d30a6e463c0998d9c89ff15dc2a784ff095e26a4234884d09822a248ae8a2289ff075c27f86570f5646fc2eb85e513f6368c93d44ff8aee153c3ec8aa9151216c427f4577868a06fc2bb85a119da462a2d0c60d0c2249222bbc345037e1f648c5853b155115ae0148b6c8767060c1d944ff94ce21320ebc5ab03ae0a0a242c9ad09ea22ca241d15d147906f62a581bc87c71a141f1441d8cda19a4283853508d239e405a846724b90a1e1e78990844f0a1c4074065844e01920a9c1530add0e8e0148200869713cc6064345868a0a8c1a585b320010d2e2d989a083af16cc4b388b503ae26c21a2c02511850b661a282d905450d1601285a085b316cc45342a78ca645743ec429b928227348ae895681eb02e40e481cd01e9054e43385b311cd009616c81530a860a9c10685e11c7e009420e863705360bc441e429b9c923a8c027829b1c0a15da173cb0909ea237211bc2f1046d0b660a98543054e08342f08e3f083a192c31b866b050a0ba4815866b0c960a14675804f02de20f2153c15305b20a9c20e864b0fb60b1216cc0bf054f054c153841d0c961f6c5ea42b99e922092153c83d002e0a9a159c8a50ad50a9e5c8814d0cae1eac8df87b10d461f542798a7913422c447178a1484071fc41534153802e13fc32987b10d461a6c27987cc826f120c29a4025883a20f4012887b17a9009601284af026e2bac4d48485191d04de012841d0c9e04dc41584b6826f193c01284b70c9e10740128137095e1a1416585351a4623b209bc2e7103e12da012c64f107a00942f08cb323662f542f082ef0c6e11943e58ac7021e47cc05a402597aa10740128543026e18dc41e864b1a062f1c11281bd1bf61a1495382ef002e1d7c17a830d04e6144406a814b02de04243a082790cae1eac3d8871d0d460b642e4860a804b2f5409b864f107a340c3428535083a174401282ef05960e241018e4f0e760d1209bc41d0c6e054c2a1813705de0acc2f0825704be083404a829a856704dc177864f056632cc33a881d06710ace0a98137083a150c31b882b1cc62074177864b21aa0b0c19c866d056606ec0278f4906f60d2c8c442b3a3663924177864b02de0424815815b0fe2206c15984e324e6166209bc41d02a6150c31b81370bc20bb412b825f041a013c14dce4906f608a41a58d12826f23fc20e882902a6150c2b88d7102a6107414d881d0d0a30ac863813700924b3c38c87730176223209bc41d026e0ae440a41bd850e06f214dc64b050a0c246f1829b074647022bdcfef01690e26098857a804b006c0128e49071115ce184822882a72074327815309a6005c526436b80e2056a0a9c41d1052054c1b5857282a710740a9882b85de207a0a9c41d02a620a633e881f859621020a9c959236618dc32787cb05ce17440a94773a36639241bd87f1069644420a9d0150ee600740a9481d859610722d2c3cb0b4920567c888a68fb7170c4e8441d91b2107481a473b89e6268220ec41d0c6e1f6c2f0873b002a3fbc4c7881508ca2f0240ac627016a08348c08d0d07de4a1c635473b8fb62f5433485e10c6e46c400a44f189e21cea3edc2a30c7e489c39eca1509e6288a348c4e7144515ae3488a0e8a4f28842768a3283af18fc0eb441d883a005400b88c50c7e09ec32987ab237e23fc34285270ad613dc453888f1c6619a491f8a0e8ad7149c00a88ff0d0a005c31f86530f5646fc31b88a90fb60bb42f0856b111d149e47f80170c7e194c3d591bf118a09ec00a90890c6e13cc45385271c6619a495f88b8862f0c5c27a873c900f170c5f647ff94e2116453c47f98306030a3f4c9a109d226fa3edc8c71176388446a43458bf215e41a289b08fab2eec8b88b888f9b2f6c3b48bdc8f971a142b547a9971641da3c8c4f711bd0d762ef835c8f03338c27081708e831fec4104153a222054c06083fe8e7b22ec27988b889af0dc426b473b943613bc50747178b5e267a380c9af0b5e301237fc96b09ce25b236bc04d14511b464ca84e913491b0e15889c5136e12c44d744ad88da10aa1aec4ad0ae102f61ae80bc895b0d3425646bd97e2139c2798bc48cab249c684431f863e13d432a469b8af2181a34bc69709ea13ac50c46979176139c45e469389e62c5a348c4e714210db604d836d1b25195627389208bbb12cc48a45a5878e14d22a6c5dd0b4a1532300c7f1085517f627384f5123117768a28e910752451a2eccfab0ced16961da839b1d25160e2bc84ed1cca388a2bdc9f902dd15e647e8c0c8aef4a5412b435d8aee30141ae836117ad15de1af8361177115ae334867e8a9b3a541cf914c8a8317a4623453f869a248c2ca44018cd219bc05a9155080114de2e980a90ddd14a676c815a890b03742248474810b021411a43a79d3a14a41d3848489b7009c1bf44b98972395a261c4c30af215ec89944c3a14e15dc859448d891a396c2bb8e608973429c1d290aa891f427c97e9072891b15e4754448b970a309460584b3174d1006217840087232e5c76b8b9a849b09341c844858a52201a241c4490a6112063a0872507321ca21adc4db06b50f6e252913286b73a3489d83a522610d0693992750a5d) (ReplayFast.packedGroup 6 0x1420fac65517aa023400381bf03ea06b40d881ab035e49dc44f8315037233642c181f70d7629d477e88d283ef19247b040078cd218d48c7809b0bc60234178800683eb19545ea86690c6a463c04d85e3011a0bc40a681f5000f06643188ea31b9a227c061802919c64d040488007064e138426880210cb20f820fac655029a07d40df8b2b10c6322c27f41f589da0a6432a8b5b09fe218c4538b2083e73a9447340ef81de1a4c58540ef89da03ba0dcc2470c62481493b41b393ea13b44fb418b838a1e5c3cf81818e0a46fc39882351c660a5c18e8321050205d41e084ed00b105b62eb872b0f2e3c820a1c6470cc1048605a88af23b60fba07bc763011b18dc178809b00ca3774075808d0f0e463c11b877320062e64060840104521f52046cddd01d6019407b819924ee076c04640f7824219b46ee80eb013618dc0a1885106e20fec68f8d2105c6329407b41439bba03ac032863102862df43fd820d06e200ac1108180828718c4090866d00ca18dc0a68781037104863368ddd01d6019404d86370c46188442e814302da18c438f820d0cb234441b98371005608840d9818b028e05c43e185d1100a35f400a812116de0b4c57987a9223a143c7938fe91cfe07cc851417182e20fcc271418b82863774075862110ba05b410683710056088431880650303227c0ad416d82863774075809b10a20dc41fd8d1f02da32940ad416d9bba03ac42882b50cb2026c1fd814300ca051416686868287188442e8ddd01d601940cc9277011b076467189da80cb09746ee80eb10a207d42b393230f36347c22385e10c6e01942e38cc1030231aa032c09b04ba3774075885107f6076c0ec81f50ace347c4dd93230f36111c2af86370bc2019462d82bf0536062c2fc81a3011a05b43fb817f146204fc0fb87210f1e1d343ae81430a323992046cddd01d649dc136880d218e193431982e3051d019668f89bb1bba03ac991844701360574203822b0ba215d40c092771a6609b423281fb1db2068c0628c5d00ca12fc1618121054e12dc7188f1f222a01f404688970d6a0ebc1c884450a9a1f640ba86d2875f45b475b8ec922c509b63358ca50d4d060613687f71d8e07ec0c086850ebe009a12ec1f50c6e026c17885e1033218c41238ddd01d60fac3fd857106e60dc41d78ac70056119412e8cdf0442174433b815b0a5232942154677828e134c7088676914f377407d8c8924fd118e2318170914b19a46cc48a1819a31d21edd14307b63fca44ec0cd2391223e31b85710cde18ca435cf0501111fc63fd92a28a0f13542834729896e134c6d040db81b624fa1d1c05103b9001e00380dd08550b1e003816e81b7036c5238e0f13c9036e4e58a47146d009e00e80bb07de19a4335888f0746036c00e80bb0c4e187c0138029113a21ac3f887290b321204392839d058d227600e80bb18d50b1e1cd86ef058e1d3206dc01d017600a410086690cd6036c447d26f24ca3d2469b80b481b7189c30f878f0b32136205dc66b0ec201ec05d80db239e100226bc64f09ae0092446c0170c150b361108b7d08da276a145c683059a0a2a441c5a903de46ac71047758bae496a02ec64b0a860ad495183770b2a435c02e4727802e3822117c1cd045e1c1c23d87751c661844393487d90fa0092360c1c516721b04717487994e249ec583485183b60764015484d819a01d2425c061010210ec91b478588260e6435c873924620cf428583670aea1e12422c50b0b3a0d9a241c48325c6297c0e28a02850f0a1c92b4841943a369c54044bf8cd612fa415c5bb22e120a62ef8882904b0c4c05a481d85de20563428d988b7f0eac2df480f886610243d04441839e4804252844125e20d5a3edc03500de4754066901c8fb3410c826839f1c8d136e00c84da8faf429c22090ae8fab338c93b4119a4ea04623e6c22103791e8e17a80b483eb0ad40fa8e1b0056076c38f45b185da435416185b10ae51e0e334825c8bb71e0c2ed40238b4e008a3b9c5df20111dc649486c98d922a9239dc37106ee1faa364c101180d18964aa85cb20e9179613880a90ba641d22e4c9c509da26ba0fcc1f909ca3cda2d8c093018516862a780b909da3c7434581cd0ba915ce12d825f035a15ca199cc4109da303a186c2ef061a0cca2bbca9f09da2a1a297c17109be14ba26ec47d09b90fae177810880470fac3b880228a6f2a7c3eb8a86861f2f7c1b18c0e82270c3c0894509a026271a281ceb3146913fe7568aa0897f0a1416e44838a9e24d2235c1830a110dfe36490c68653140c061432786fe189404b432581ea0052158c0c919610a9e0998ddc831711ac04840f58b5603d2088c421136503d62bb80f50bc6075c08886270c32062c6be832524ed04460eb857701ea026c6ee85e305de193c2a7818b1afa49ac93b811106520c9c19282470a6e1f946ce418b83ae15dc07a8ddd01f613fc327854f03160ac45478196848f499408d8d3302e1062e6ee809b04560c6c0ae818b0ba61e8c1cb829b0e9a091c15385e319be49dc31881ad1ac90a9e74487931e590a6e1e583d12645091e64087931955062e0c5913d2072447c797813102ea091c0178e8c831704bc099905d22a63d4c75c8175031503d627f84830c9e0a6c07a87ab054e34d207ac54f0ef2489405c80f5097e26c214dc53b0a9e1824767829a8907)) (q (ReplayFast.packedGroup 6 0x42ac234812701fa42b4852839b0246094472b90a9018e10ec69e8575051d00ee07e90ad024e42941cd80b101aa0edc77d820d2152103c01d8fd10246395c641828b0d52127439990af1972061c06e403b841a42a421d80d501620edc77d8127214a103c01d833d01fa42b41cd80070a26128465b8ec10e7e1d0c26a87370eb60d9c26381d701d60fa408f8158841b035405883b71df609447e8820d23321f5a128c0fd215a049c852839b0162048c72b8c830d52480462f90b7215d083605880fd215a049c852839b000e144c2508cb70e861d6c26382d901d614aa0a9c0fd215a049c852839b0162001c2898435054e032c13784611cae1d540919231217a3f42098c20d1fa1049e05880530fc503f606a8007016204c472b85131a92429c1668127215612e421a80cf04de42940a9840701fa11842ba87550d5a0a5464191511df6418c70b84270ace094463685ce82a709bc85280cf0162001c28980d51ade408477d8349190642a4359840d0f49049e16690a7000e02c40988525215e054c8528127099e3f44252826d1ae1054e00390170a4a42bc0988e57019a429c1cf803500de054c35442cd899a001a137c0b1000e144c15391d519321e82058c0b102ce3bea0d2d0dd00dd058e38c8e56822f101c20f81a508c102c6003815d0a2602c485281171cae405c0b190ab097207ee0638c8303f61abc85786e50ac1058e0b49017022e395c06380b1214a001c0ae851301aa351c6a48163215a0f1429282df215e10840bb83790322429c2a785630ad21b8c23a90b1002e393c3b3844b098616fa0b1c0c702ba144c85383a919061abc3728191217205d485790a3027f1f3c84a4117a02e04fc855800704de04c4856815d0a26429c1d0843502c605cc2c684a1022e1b7a09fc0b1214a035409883c9024604fa058c0b104df032480b40b1800e02c4856826f1fa204c41aa815d0a26395c80b858d0dc61ab486e8c8284df02c409390ac816302c47e8815d01aa05fc853839b04de104c20790ab101642a2137c03b0586048c72b40b18162128485340b1800e12bc374815d04de1d0c05890a684df057400385130dca163480b40b1867a0e6c01d8513217a0e3485580b1202e1f1c115826f21290b0e64180c719ad065e0cb853681d303a490f4117a402073c1c68011022d07ee068802f19061aac921808923a6101c0fd42bf81a21d543568c8322a23bec831830121290a5672b86ad190601d477d82951ec50a9e06a840708260edc77d42958d3e393a136ce5708463bec20b90a904da0eac858843b06860a5463f8394852b395c063802f080e014c39f9243011205743f1428f89b217e4859428d81aa09ce1399094827f4b3c09f428b875209b690d8c82841b12845ca41f98be242ca0fac603216506ce20985f681e705d40b990a301e63f420d4c4a10b25069621990a882c7048c7e840dd89aa0fa206ac1a50366035485390171df6395c06e90ab086a06a406281f50eaa058c85281f908c2101c20681fba29e42a20fcc0dd0a4242aa0b1c1630f7106ce06e90ab215e06cc28d9016836742bc06a8efb036603748558437035203140fa8755082a11820fac1a90d5a320a06ac0d5212907ce85681b98742429a0d9c1a51cad06a606e84b9034b036484a4181a55205cc0b8c12b1fa1037606e909482a711040938fd082270b8484940fd886a033c230875524621ab419b40ef999e333433f40c1a38e35dc24440078caa398c0038e230a1213fc3608b2b09da2c82032c1c50f5606043da40218e76208411281bc800f044c01081a5000e1954077850300ca07e407e40218caa054c00380ef0a06008430d86730596026c2f182ef061a03043fb83f902e103062b98330804319540a98007029a19a4077850300ca0bbc060862d0c5e188401091a9045249dc0b8814b00a20b741a840c18caa001c28180ef02a60b2c0a681b900ca044c0d480c107f2118c394864b1eed06a632a80070a0603bc0a982cb0bc616c40a387f682a7001c32a80ef0a060194089885901ea0cca089c11301de001c34186350caa0bbc44286690db246dc73181b30a4e1a2c2d785d504fa1684638411381de001c3c18dc681df001c27880ef03522f04334865505de044c341923910ce0a542b785af03e503be5e086690caa0bbc08986832472219c14a828b0cc603bc2cd88e704fa31c40e6856e82272f4c0fa800d02261eac8df81fb02a603ba0fdc1fb178107d607a81a910ce00940df872711cd001e0038bd482272f4c32986570c7a044c14684ef17c5054e473927b037e00940a94007800e0a3c15f84ed0a0615dc10681f504fa0a9c13685c9039a31c4605428f857e001c281826d054e13b41478a590b6625ea15fc00706660afc731865483f329f42d981f8857f001c28182a7057e11fc2d9896e857f001c281865504da0b1415f8aa0854f1954046826d1e0e0a9c1668b2705862a6a166c655011a053407e42c38caa023447782bf904e226a153c4ed0caa023478380fd04da0a6c0a68ddd163203ec44d8a80853723bc783428f851e148428e84a8851f1b1428f81e884db195400b8bd3011a3c1c00b85af0b91097693f870d249a091e13e8199042e0b6a106c1a503f7053432a41f785ee229a0facb1f09da2ca2003c5031b8e19540a686551b8e2f54003808d0dfa15ac0fa802b05e2) (q (ReplayFast.packedGroup 6 0x3f440b981830261038e85780b300223bec0278059172a429c00590a908760d0c01d8f71024e395c01880cd00de1aa4900838f0c820184257808101aa351c6a48187026203cc0ba90a301e237d43e882bb21660d342be802b03361a2407180e50c2612aa098c00b215210ec1a19201071e018404080d50da6030c22881f8824f02cc02c80d5259d004601d8f7102be0042075c0c9019a0a2477d40b381aa03ac2248059016611e2075c00b2152429c21d834300b2429405980eb0d56049c1c78061010242ac3ed80d11cae06042ba85f1195242ca059d0a5001642a4853843b00763dc428985252156034420480c708c2395c3a9875724861b9414f8efb01660574095858d1fa1049e02c800b2152429c1a1843b0e7e48c43aa80eb0a26149485580d108121182075d2d3001642a406a80eb2156112423984070a0e0fc2075d2d301d50166093805900763dc409390a5007e0e5c00590a9214e0d0c21d85130a4a42ac0688409018e118472b875507ae48c439c88452161049e1cb800b2152429c1a1843b00763dc406a83c5079a0f2c8558e5721620344018806f0d5248041c784c3023f060c411405981aa016407ec4490ff10166852800b215242ac02c83d71cae4754354873301d7141c15e4059a15642c40c180d50c06208c859400b81d63bec80b803b1ee2057c008800b214a00fc02c8131080e049c72b90dd058503ae85381b308d603ac20d90ab001642941cc8435202e034420390af023e05dc28d819108c205743aa82bf246203f472b41b381d6106c855800b214a0e6421a901701a2101c22683f9215e047c0bb851b032211840ae87510882315c7e840eb81d6068e26f8e80828f03543fc40eba02e03ac85580d100763dc485781770a360c8c08fd0a70016429437186ad23aa395c91890af01fb03740da40eba02e04c402c409f873210d4044c357094a1b743a38cb6801700ec7b8800b1df6027c0448010813f094402c400b8692107c0278381001601646d983cb078a42ac858844f03e9002e02c8db30796035420f81bb1c36002c027809f02964aea02cc0d500b242bc22687f881971ce43aa87e680b303f485590ad0a2e016480b817701a20644371874b0372032a02cc0eb1df603f48558059215a145c21b815d06b2101c20f90a5075a047c23081a30ea9047e07e90ab01a2405a07ec0eb1df60354223841b01fa057404f801d07fd03f60d980eb1df603f4857841b215a047c0a383591692405c72b83ed214906ce0758efb01fa42bc20d8447215a00ec7b892bb07fa4294853833b202e125c1cd843e81fb137c17940eba02e03f4857803b1ee2057c00890ad01d6061c08f40fd80b200ec7b890ad019205dc0af85190022064407e86e3214a068e918810398be429a065c51700763dc4853849d092a1312044c15f202d016601d8140806f486c037401181aa00441158272802342ac065803b1ee200dc04386b92462068c85881030112012402c801101aa01ec1cb83cd202e42b485385230f8e10d41c7817502ee130c85187d1215d068e044810301aa3432044c1711cae12e43c94059a156016485681b90112395c3c9817184560a32044d0a700b242b40b880d50112127425090af1fa211340c380c2811342ac0b8810306920224203804906f60f3c22d90b10076020c30190b3212a334c3468c1907c6390c48d4089a156429c02c90ad019600ec7b8803701121afc3ac87e7202d05c602c90ad020642ac065803b1ee200dc06a90a9081a022435c86cf020a05c472b81a3072e4b3a0d1c03b1ee200dc85590ad2152103406580890d7e1d642198461096247c4853417187720b0a02cd0ab00763dc401b80591cae05c4854840d09720b0a0b8c0591cae12e480b90ab020608340fd90af0a26068a02cc103215600ec7b88049079a405c0958fd102e242a41a481b302e609d402c41b3a156144c28d81a3215d05c60b9840d0a420162081d0ab00763dc401b90a50f721ef472b86b90d9e040c1d690ad02e212640824103a15642943de86b90d9e1ee472b803b1ee200dc13690ad036612440b88103214e1ef435c873924621ad4209807d00c20cf40da850b06ce1a2432081c30b3a09fc6ea417180763dc4070817083671ef435c86cf019600dc0d98011020909b63de86b90d9e032c24b8c6f002206ca128c4170262405a106c03b1ee2057c28d81fa83af00ec7b88fd102e6075c203829f00b21ad439984e51972429a0ebcfd102a604ee7e8803b0276429c7cb906482a700ec7b88d390daa490c208829e824f049c35c921302a6060c26f923482b334e47e84153a14e00ec7b880d5215e05dc06e8fd302b104c622380d50262395c1e984748263429c01d8f7101aa01a406681310d521abc372815302ba057c77d908f1692137c86e90af088205667e8817f1015054e22380d508ee144c292819102ee42ba098c0cd00763dc4018844701aa01bc1cb8474824f00ec7b884070836048e14f8efa823f035440540fd869201241e4830281d700ec257813a81d303841ab40dd893a12940b890ac818f475464c880e807700ec85340b1806a1dba01dc0b1018e3bec01d80e91fa100ee01d80d50162031c77d8e170bc6001c07e90ad024e42941cd84a1172a11a421480eb03ca345a063c03b01fa42b409390a50736001c0a990ab08d204c401d800702a6) (ReplayFast.packedGroup 6 0xe5c32b87b50e620c840f681750f621a8c94787ab0e0a1b143038521087209ac01f8da9006e017c4088fb30fdd00de0688036807f03444008803006f00dc365403b83be09c42f282cd20e5004600780a9001a0b4c13885ab0b720d4c0ef9069099a439467a8840801f003c62585af13a9003e13881df01b617943128007189628fc138906905a60a641cb8575001e260c53185d700221bd43cb920b042a182c35480cf23aa3ee4845400f801e275201bcc750eb213dc230400f899a41cc2898299072e15d400784f509921dac8f08a870023175c11786f50aba084a007c5130022175c11786f5042a01fc02d800e802313348398d2f1a5a232c54384e709e612542498a9714ee3d9c83683870632014c08385e71c2200aa007c5d70eea08bc37a872b0f2e099410a8321063a182c0678175087231d2005d01700863f4400780372156429c00584b907420392005c00b21520d0c3569231006e42ac068803b1ee216140538fb91cad003e01b80111df600fc852804f001e42ac28d80d102ee13e400580d50dc606440ae809d212a08ec12480f118ae080c96d84e2808700dc00790ab0a3603440bb80d5212a010c90986e30be5010e01d8f7101c203cc007403f807e00dc0088efb001e42ac28d800b2152031c144403fa14e0e5c01b80111df6003c855851b01a205dc00590a901aa0d0c02c90a5007e42b424e85850e8648c437287550086321202cc00b21520d0c00780372156146c068843d0812031c2308e570eaa029c9188584807f0e5c01b80111df6003c855851b01a205dc06a83cd07960a5437187550086064201bc00f02ee002c854803b1ee202cc852803f006e0164044839707a6395c85380cd00de1ab4425408980b200dc059800f02ee002c854803b1ee2429c075884b01ba484c04440dd806e00ec7b880b3214a00fc0078177001642a4075884b24621ab403790bb014e395a044d0dd025603740ac4059a15a02243b2803b1ee2003c05990a5092e146408180590989040e24e90a6811302cc852800f2402040a01bc0370112395c85380a781ba003a044c0b3214a003c85380a7001642a421e8d3d0aea17ec0fc4037814e00ec7b880b3214a00fc00590a90112395c85390dd006d022600590a90166429419f800f00763dc4044839707a6429c7e690ac811302247e880b3214a429c5ca839b01cb04ac8564089801642a405990a500763dc40078d3901ca395c0a98efb0ec200ec7b880e1001642a421e83970112429a072d1ad0d5e029c01d8f710166429401f8069034902ce007817700763dc405981131fa2048c69c92130dc60394053811681cb003c0898fd1024600ec7b880e101ca0e5c00590a9087a05dc04091b9019a42549688e568247129485341138166002c854800f087a05dc04087191cae016c0bf812309aa315c5ff81131de62282089c0d50186112c859826b04ca044c8514123a14e048c00590a901ca1c6472b80cd00b60e5c059800f087a05dc04088a12552144c9698cb9080e11c2091c0f102fe00ec06a80c3089642cc1358265212a428c8498ce323d60bbc1634117831e0c6c671909481cb02cc07290ad022e05fc091812b1cad048e00590a9001e10f40bb803b1ee2035402d8031019a01bc35486af24021ccc0a886e50322030c22590b3214e0d0c85d912f09f617d41fa4117801e00ec7b88fd1022e395c01880cd00de1aa422090a6822f039485683c5001642a40eb8efb084604ec5ca40f386ae429a072c0b3001e05dc01d8f710a32058c071c03101971dbc92a87c0816700ec7b8815d02be2d2477d400f801642a4007843b214d01661cd90a6801f42bc00790b308a2051a007c00f1df600ec7b880c90166428c1358175001642a404090a700c24aa492181710f75003e00790a500b242bc06a8d471a92032c1cb81f32156112462a8b490846038a065c0b3214609ac0ba800b2152020401d8f710196395c02d8031019a47a43b740cb801e429405990a304d6016485690af01aa351c6a490a700c2032c855844918aa2d2421183c901c70bc412a919308e5032e0ba800b2152020406a80d10a46190c63a87590087057408b8d6e801f003c03090a6801f002c854808100b242b405990a302ea09ac0658e5700763dc400780431df603242078de12551010e1cb8760801f002c854808100b242b405990a302ea09ac0658e57001e034406490ab1df642541be90b100861cd490087b7214d010e00590a9067e00ec7b88497007e0da41b28551080e1b5c831400f801642a4040817504d6032c72b833f00763dc424b803f246e4aa43678739247a0d94203840f1df6010c1ac89f902ba08ac6379095001e47bc10f90928197016c1da80cd23d202c2059d0af027e016485690af001642a401d8f7101aa42ac00880d10a463bec3e890b30166395c01880c707721dbc85286a90d66013c37d8759212a045c05091ef0dae08ac8499063033e087a059c059215a42ac00590a900763dc485380b3214a102406580e2816742ac06a90af0fa242cc30190b1079e02ca071c409216902ce00880e280b342bc02c80b301ca004407184b881cb42bc02c80d502f9038e3b08efa816742bc02c803b1ee2035405981271cae00c4066806f0d56490c07184490a4a11cc20384230245038e01d8f71215e049c72b8031019a01bc35490a701c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ecc04883f91a2e1414061413f81fe12d400b8c27092a124c43f8eca81ab035407f80b7096a3b2c09dc5b31361035608d800f002e00940df814d016e12d431e92471f3902de5f584f3177d003e25780070236005c007813f1c1a2dfc09d86530f561ec48df878b0d4602dc06a84691d8a345c1fb809b0286253c25a8bee82870dcc3d9844d234e318471d40d596fe12bc4c480251efa18dc0df927b05220a5c13c8495175e2c54205866b05d6052435e805105ba192c2e180d5091102de00b801514ce262401280b704b23df209fcb91001e02fc2738017027e2664329413f827e139c00387ab0f1603fc0a0c7b318b60f94604857924f104fe27484e70236001c00b864f1806122c5f38bb70c7a023453389ad1552194c510806516a5003e08d8007002e193c007848b1552457409d84e709d228845db85e3013611a41fb8d168277304c25a8bf2801f005c007849309ce383442f400f801e3df42d986d0801f14ec08d801702762fac31e8653001e462c3d58355037e1e2c484413b802e289c8ae8eca826317f442a412797e613ac489411b817e046c31e84b5000e005c41e8c0d0ca61eac0938c07136216cc14141278f161ecc62d83e52506251a091ca670029046e48e84f517d5045e44f811a822b484455441138c8e3d5a083c51503d104163078103801a194a079c0170ca5002e2d4800a81db0a1c71f40b1876a02c2075c54b10e5022642b808881cb18dc1ae40dd865a1e9a06ac5490a7d03360768338818f18dc3a040c5825e483a05cc6810167199c2678665094614c42ec83d5192623b400c87c4814f0b4426786e8814319a4013840281130344429406f8cca001a036cdcd198d017e0e28ebf1c6501660e682150f5e1bd2029cee90c0d013e643804b9b9e0e7c6de40438cd60bac6368e62808317040a1403f8996001a01ecf59000d00ee802856c806b14f42ed8580806315142b840139da2273451c81c5154900467408e791bf5003e00b885e801717a40db400584e2077c01a803b001e0044005915d20d20b4c14c85e5072e41d4312859f0026156c83691df070e1e643bf83cf0c7a10e437c906f1c9a25341c980cf04261d143a3826923c21acc0024013a2ba00c4306863d0aaa1dfc3bc86f90f2e313c3058013007900c632986b713de1ec40188013251e00f610a894c8077003c008800b006a1c3c01d81df001e00d413889dd20e612d44ef403b806a002c008800f03be12bc304860d23be09c438789dd093241a40998f66806f144c00340359da2002a018c6530f561de4834855b0026393409a812920e641bc2508fca802715d421c80cf1a7a41ba005c1df04e2002c807800f002200dc005848306421cac39687ad0ca6183c31e8013092a2102009d1bf05262a32005c03b0ba60e5c2e58575006e004400781df04e200f401f800b05a6010472680310ede1aa4355920124161cdc01a8fcb055e049415590611ece41ac13381fd00260da483683c720e21e248374035872e1dbc35481cf25fe41ba018c035006241b47b383c7024a41c483781a91f9501062418041039624f40e8895080830e5c0058575095e010409c82af0556010c066876f03d61aac3578f6f212e1cdc3728175009642741e390991f92426a021ce151caa39b40ce817504ce07f437686f10e6e1b940218e7500971b246424043872e0f1c7378fc91ce1010602080c501a20324066818d1cea37fc05c804b08d20282020c397001604942ba8041008638ac73e8e710b0e4bfc2508e550db61b740ce91e10e8e1b1c0fe40438aea1dbc0f586a9039e010c2c3910925fe3f9a021cfcf25fe426a020c397001604942ba80411c5605cc2808e70808304941cb85750ede1aa435681cf0082010c22192ff1a7a3f6a021c76f0d561cdc35481cf21ea3f7467387f3096a3c32020c1cf0aea0e5c0f5805b024a12bc1e38041213644047ee82a902e6339c3f9900d00120d3a020d2010aea0102005c57503be41a47358033019a1dbc0f586a9001648042c390e921c2010602f9090807f12bc0ef82990c7e0b4c3299069028239ac3d887b5090603ec02d8033019a1dbc35187310d2a1ab418e881302ea1adc1a7860a807b00ec2e983970b9615d40ef8271079e0f5401f82d3053200f201fd06921be438c87080410b16142c19e8f130e7e31f44fc403d8076174c1e7803703be09c40978129007a3f2c7aa8fdb092e210201ec2710076174c09783d5079e172c2ba803703be00fc1f386dd0e8e00f483690710a1641ba01ec3e70daa1b340708037007a010a01fcf851f0e3e2c85f850a807700dc008800f03be09c483a90e705a60a6401f803b00a63f9402c812f009e3e3202cc1df21ce014c7f29075039639ec066829903be41d402c806f0d52073c673805f896a210202cc3a9220d014e157812922bd013e0e580e107ce1b543668043892a010a01dc29921ce077c83a84af127a25440e8803b1cf604bc0948f8d1fca03841f386d50d9a26d425a804382c2041201dc29921ce01a4066803b00da04e47f286a901f605cc0e78ce7022a18f414087ec807f09c4008902e80770a6415782ab214238e48794037802209c401b90e721ca0b342e94037801e004432b87b50e6200ec241832104e20b4c14c80370ba6444c099812d026a3e347f28e7b07ce033490986e30d8a0584290858c806f) (ReplayFast.packedGroup 6 0x1944fd40d985de11945cc83a2819706fc06587070fd2008c6fe84e9042e2f746f186c11621032e23d87ad020a0a42000c00125f502be0008c7480f7000479140638002190a01fc03f00c6170c2a18119094d018e2e18062807f170c325807b06de02bc1ba87eb0c9618dc2a185c301d62084006803e815f170c2a186371b3e03ac057880706560dbc3ee80f9100902be2e180af0196112c8da40cb8a86170c352800301d60f742b485c3044e170c6cf8e4501f21f72057c5c3094d028e89489bd2261021604885ca80c3178407b857a80830714042403f98b62f22011c041186e00fc0118b9717ee018461785c7000e04f45c8403f808230dc011803f172d025e04b8041186e19240118b970b8e01ee861800680832a6418f804100f600345718bf71ad6342a020c0411ce628ba03dc041145e383432987ab237e1c1414b927b01f62c941758e26808301ec6178bf701b22e42011c9bf004630dc2de8041185e461454c4041937e008c61b85bd0146195c3d591bf008202bc0df8d27153102be02089bf004630dc2de80a30cae1eac8df8025153238840714041804630dc0208c31137e16f405186570f621a8c920860680832b8c3258575137e008c61b85bd0146195c3d591bf01960b2c0208a99004a2fdc27a8921011a28bc6a680ae81972d7454c89bf004630dc2de80a30cae1ed439887b1251e1eac8df8321063a05d406581bf038a0094071ca2f17ee036604684f51241032e109927b034e099c183832f03f901060df89bf004630dc2de80a30cae1eac8df8a9924f62c946f1830906fd008e01184cf000d008e01180cb0d02010404b40cb937e008c2dd80a30196444c2e08097812e30ba065cc2d08ba26fc2dd809116ba028c44f8dcd19c614340839174815f38bc59240ab85d631b2011c9bf1862008c616866515c6002c61a4023986230540118c3481472fdc2598c14812f2fdc030c061186e2a6403dc5b3137d018654c8061137e073403d800709323d6430b8c3080c32e5c1b085ad00c206fc0e98a2f063e2f2c2f185ad0c6a0bc40cc8631042e13b4616868118da1e7461a8def03ce0e0a030c6350b12018203dc6351cce01865928007063e2e44340879c808b34b41168d608033006406c90e680331d84797807b259e01148948f950032450489880a30d721b8c030913d02563b4c81c80af01921eec0c792c121cd018619e8497073610fc81c4019a26235143b092cf00f6006402280cb01563e54894907f00c244ec071913d1f2e149404b8e63030619f40ad84df0859038e24b839b132629a40e281cd14124bb45d040cb815e3e52055d13100f64b3c894802d00321d84797833d207203240c1815503ca135489a843b081e21ac1f840a3a462484c62f913d025603a47f8406180024b3c894833d00c201ec0228f951a8a41fc01687611e5e104c3de83990d72264c1368739227a0d9c0958d510382038434740819cbe3a9c2bf8ebc80ff090c0f0407d9052009201ac68507660daa004c09b1c850006000800901e6000431e888680131eac38e88190e9e20e443a84f509ce1f840a6888a800300043f084f510e9000645180070c6a057405180090156020403f85130d02000417880cb231e31b403e824501e2059c7bf9023026e00d486d8535072e038c0c88e690dc60f243678c6f21a503c606586350d02463c0788e811cf214b4265814281e3137c0784143a2921bda078c6810a6214cc265914880fb18d434080cb231e18140789037028640dc761868100fa01fc7408e1f1cf23c2c788852d0732132c3a4883e81e303c4040807d05e2032c636823d1e3504de34080cb026d03c606586350d02463c078814d1d0239e409b852c81e303c40a1c4df1ba504de265814681e3329491040cb973219ac11491dd010201fc66d8d69043232846b640018d02020403e807f0002479c64d8d690dd6328429940358d02128c09b819280031bdc078803502a2132c340851302ba14c40a1816700020f5409791a080030e5c0d180010156020403e8eeb0196381a0a1c4cb0cfa05bc4fc8dc100321a0429881830de604e2078c0351eb222642658681010201f403f8c6d05d6128c233853102d205ac0c180f102720f5428884df1e1e37bc0a140f181e21bca0a8cdc3006b206426781530d0218d40a8803502b2058c3ce889282c701f403f886110b61ff441f83610b5a08ca0acc4f309d2053443440358d023664020889902b2053401a415980fa01fc3fe886504621c0c537403580fe13a4424887711120e2c32085e90b4e00d20a8c4cf02a631b437b880902a2020403e8833105e20d427984b3106210642128f4682a71a0403e807f05d620240a88833105e20d425981530c8e010433088370b360d84119415180fa01fc0a8415385d620bc41a807d11320e2c0b58f4082a31a743a741478c6a18148c78147108621c4436885b1b120d7c2d6878c828f020403f84f3107e218468288648287020403e8c911e0105062a7864f000904fe335882482374adc12f40ff87de472c03d40d5a53e0ce2045c7850115030e0d58edc81230b4404840bb8e4619c405d40b389ea24aa048c6830166001a007c091181a12bc003811b002e003c04880d517d618f432987ab0f1602fc234852f02823b2c513915d01fd024606a800f000e046c26084b5172a11a409f85df06e6)) (q (ReplayFast.packedGroup 6 0xde4211840701d6037c6e78d9d075237b426985250a2604cc6f88d251a3203ba025c06901e2012a027c04f01e303c41208c7681e30e741d58c7281d732bc65183ab18a5039e063924e81bf031c31b86350151012602186370cf2379464383991b7a0de426d84fd00921802000ccf11a3a377c6ac8dab1b92332414e80d104ce10d400040dd8a6a001a066c6370c6a065c3618c39039a23bc60f40c7818e001c13b84cd0cf619cc4588a67019a119c6ed818301b9031e63c8006817f17a462440898a82310a021c043174a039c06380bf0eda02fc3238b8901d6166c0738ac1174229c44c98007018e02fc044810111f202ac5fa84311bae2cea044cba114e2039c5608993039a001c28985970e561e5c06f8b3b063a0c8477b860b05fa0222075c00712c602fa021c0df008620b406380bf0cd2001c63682f11075010e59d80eb160e29c44c985a9141a031c05f80431752055c3b48407031503ae5068a7113261b045d440ab8cd602aa073c06f017d031e0638a7081c7053401140c78cfa19bc0718ba10cea48e42ef8b7b1326031c27b88f9029a0396274802281c7038c50680df167603940b685d70eea1cac3cb8321063a182c135808988720222072c5af1325038e2f18b7b09e62e2206fc091017d031e5d48a71160e1b0450640bf94e22eac05f883b1756001c5388513002e2ea40638015167602dc3d887b50d461cc4190831d0c0e182c2f685eb0111031e34282ef018e38245c481bf09ce00944528022818f2b0405b89930f5646fc06381bf038a00940468a0c818f1a1443c8e2d029a2e4205fc847174102761658d9c80c303cc34282371122037c36b8060810309241a2407d8dfa0d1200cc01906b5017e2468080803b00748e382b5202901764a9927b12e5013622c89ee807f170432389628043005400fc64b0c6e150c00f866b050a18cc010822b007e0094060814d107900fe325801f007e177c33586370a860a14319804d0ae2135c1bb805d037a208407c848880bb007c010822b0c96017471e822280bb013400f80210456053405f8006809b00fc00f8021045601742ef866b0c6e150c32582850c66471c6bb8567091205340264021804200fc02f805d0bbe192c00f866b0c6e150c1428633000e01f434b80bf0ace013604e8821009a031a04ec64b003607fc15c809d018f138421640bf8cd618dc2a1864b050a18cc24385df0ae20ddc06381ff0572039c0ca92651a6612b203ec64b003e19ac31b8543050a18cc175814d1c7a03e41d180e480bf008400f8317029a0aca010c64b0a8603ac00f8637050a017c4108021011a0c7a02fc1d90f9900862a1801f050a18dc075802503b2192c078401f801e017c0ae803f003e150c05b87b50e621ec435187ab237e003403e85df004249ec0df8571000e038c05f81c51326261428983210c160c74068845705f60be43fa80ae81db13547d640bf80be01f40468691017d038e8df927f01f61c7417788151c86107c3d19080817f01f42ef8543003e02dc3d591bf004249ec0df85710e76017c04683770c6e192c11281bd104228ba010c07d00be02344fd807d0bbe150c05f81bf0ae20ddc00f805f011a18dc32581c500421bfa05fc01f00be01f404680b7001a038c05f89f481c702dc3d591bf000e02342ef863701c60bbc06c8815059634c205fc007080e1ec4947896b00ca085457c80ad103901f603e801f016e1eac8df8025037e49ec588407d803e02dc3d591bf004a06fc93d803f09e62c1422c8a9312d1017e00f80b70f5646fc02f8025037e49ec17384f30f21017e01f80bf003e01f401f81bf00be135c07640f381ee4b22076c5df0a8606fc2b8873b06ee18dc590891709d6192c05b87ab0e3a46fc93f81612102362c17a8217037a00ac4108e0d18ce04749428b4a80bf02dc01f800d09ea03b4273805f09da13d43da873105fe1f7c45a88f9063a0c8454982fb05f21a8422f8439015d017e2ef854300fa06fc2b883770c6e003400f827d00be1cec05b87ab0e3a040c079813080bf19a405680f70d2e017c45541038bbe150c03e81bf0ae21cec003801f04fa0ddc01f8637016e1eac38e92c901e61a5c479914b115503ce325882103fe06f410b82d705ea0b02076c5df0a8601f40df857106aa003427a88e108fa36dc24d407d803e02dc3d591bf24f636dc14b403f81da03cc2a1807d007e316c00f81030cd60a1472282cb238e35dc244814d0ef5040e05b87ab237e06fc165927b15f213cc57b40ed81da007a079c01f01e603b605b87ab237e150c03e81bf052209e42e1800d0c96178407686ef1c8a150c07c891e81e7003c18d85c3001a09c400384cd2225025e4f38b3914a9007e00382a3003e0bd404b85df01e5025e334809681e718dc05b87b50e622a2427a831d119a119453240f190422e4200fc2a3003e0234141401f812e007c0a68282803f279c62d801f012e19a42ef84070a2618dc05b87b50e621eac3828a8909ea2aa4112895705062954549846504362ce41388a650462071c865832105f629c422f8cb0812f025c54440b7820618f454881030c7a03c40068657017e040c31d863d1846316c05b40f1984216cc4dc40eb83b62174012409789ce025a074c321063a08d40ba82b081c749ec14b80fb09e6038c6ee8b1081c749ec4bb82910c1e040c93d8b0124f6) (q (ReplayFast.packedGroup 6 0x19cc31a809d025e011429a80490b96166406680031969012600d809d00e612bc339812f008a14d431b863501ae1b0c2d7829a808b011c02280730002006c31b867b0ce618d433c83d51b7625546e78cf925f203ba023c04500e612bc00d8673008e0f5406e40478002006c31b86190c2a18d409480c71b39011600d80450e3218dc31a924f0152010c0398dbd0736373a022c001008601cc31b8635249e36ec02b8dcf07423792000c01b013a013c0948135025e011c00083d5079e330c022805519e2377c6dc8de901c2027a022c09d003604d40978129008e013c0008cc307aa19cc29880450c6a1f4c6748c1a80030004023801b013a19e433d812f026a04a433980ef1bda33e424f8df08003166c00d80010c6e000c06f40478036027433c867b000218dc0ef80471a8204bc024811b0252034c001804f0c2a18743e882c900cd000604e801b026a01d40008be901f6013c04e801b0ce604a403c8cb5187214d407e8530800301ec022807501f6013c04e801b009218dc33d86350cf234ec6f683d5079e377c6e48db901b6097c06981291a3a33c40b980e1013e37a43e880010b0e23d203dc0491b0e01d40278045013a006c04583c902522fa407d8cb500f636d42508ce4811701d42cd80fb009e02741ec801b0ce6443c0668129196901ee31b8635092e15446024055803604d402a4075813a006c024812f1975013e00d80490cf619e403a82a5009d01d691d801a809f006c3b0801b013a04bc09a8043008a19ec31a816f01ce013c67f8c951a76057c2ee8be8809f011431b863501b50116022804f003601e408f4067803601e404e8129026a012433d86730c6a01d2027c04f0086019c039c09d0036012409a8d8680cf12ec5f4404f813a006c31b867b0ce618d433c804f008604bc2db85d301dd013e04e804f00ce011400d80490cf619cc31a812900f201cc00680758fa20cd46fc407380ce02740278cc9003619ec339867901de0f5429a82c480cf027409a801a80ab04bc664404f825e006a022c007013a006c33981350a61006e022804f009218dc31a80670aea015400d8c691ac2350c934907924161aa403a8397077e01ca00dc0550cf2012433d8637008a022c0ef88950036096c2b586fd00ce15d402786351b0631a46a19269016236342e9839700f635e46bd8dcb24c635fc04d8d3f02161d1c65d86b31f7101ee2ba80491af610d469e4055809e012431b807b03be06b4956822b1a8201546c18c69193a35e420983b1241101ee03380450c3218542ca80491a5a01146a18c690066013c9348d830c6a022c03385750c6e166c2e9807b072e08ac67d81eb03421aa4355920124161b9c96b81d5080a09ec4d78d7b0f7e142c3c4864508fa0d1c3bb408b809231a4696820b1a8501ee03385750c6e18d42e983970b360114027804918d234b46a1926903d633ec06d863f0d521adc90592d680cf012431b863500cd011602486370c6a0114033c5cb12aa3632022c0f70aea013c024867b0cf236346c18c690b0e033c6bd8d91074a022c0228c9d0186095c87f8d7300ce0abc6ba8cdd04d605e403d869901d635e2061c049009e03dc6c68d7b1b06022c6968637002501160248d8d1b06022c69683a50c6e19ec33986350cf2020c12f800501b60d142039209008a035487f408b809218dc31a80f12602030c0ef8d79005a3274115808a81ef0124634804f1b060eec021859b0aea35ec1ee83e1013a033c02480f11a5a08444c686ab248603dc64e80331abe03aa07bc6af0dca0124099812d1976341c66e829f02be116c2c640f180aa4c02075cdcb1afd013e027859b0c6e186430a863524ea031e2c7895480e7174c6c6404f809e012403983d11b1901ce92780d6809f013c0248d2d009231a40248d7b01d6012403983c71b1901ce06380eb00920f7c6bc8033072e15d4024833d00e6082c6a185871b22110c1c787470d661dbc683407380660e5c2ba804900e61aa4900920b071e03c42218d430b0e3642039c39700e503c60ce92c481d718dc31a80eb0ba637b2075c04918d2010c02483a91af5031e0248d8d0c6e18d42e5404f818e013a06fc6190c2a18d42ca8954816301241078c68809f02c406f804e81cf012465d40df8b360b341ef40b181be02c406bc0491b1902c602786370c6a0f442e580b1021a027409c86370dfa077c02486190c2a187433d86730c6a19e480c8d650a56166408d81ad24ee112c06b84771bb61f44164925e8163027402480b1024a3372058c049197618d431b809d0b9615d402783d1027218dc37e804901ce35e40248d87055e0a6431b81df045601246838d4301621aa4355920b248615743dd8d61255a3272073c0490cf619cc31a82d3030a0cd206fc04918d1013e021924f009d031e02a80490c6e19ec33c81df0ad635041c08423023502760248d72809726bc1b1899e8093037c06386370c6a174c06380eb01ce012c6438dcf110232343b0809d022e0122073c6190c2a03c4073859481e303ac02580c70c6e18d42e78dcf190e1d8444085fb009103ae02580c7008618dc31a80eb0b9e015c64392d11b7a373c1cd8ded026a3672075c0e71b75012e06380430c6e18d402580eb1b8a0eec2e98dce81d7012c06380430c6e18d41d283ab0ba63792025c069018e010c31b867b0ce618d433c924f0096) (ReplayFast.packedGroup 6 0x4401680290aca048404f402d85de27e47218389025e1ba2014c959000a009400a80170dde03742b48029099a1bbc06e8043011604cc72189d9049900a617780511352323c6e08071009e098a013c3a7008500760068005004a02dc01184e91efa01940658b468033071414b816504690016002802919dd00160028029003a002400c8c3a803b00a45528c49000a005c01380751c4a2cb200cc0291dc500163278005003200a400e80790045007600a80b70f561c748df8029154a03640a68b2c803300a4461400d806e2ad401489cd000e00bc05b87ab237e00341778e2512ae03b40118669102a0d140df927b12d1003600c814d0046003404684e909ce265200cc00d011a00940df802f016e1eac8df896924f6255a006c02f003e003400c8025037e00bc05b87ab237e00b402e4019829a1fa2006c007005e00cc175814d001a316c1b987b308d2213c00e8d7700321fc200ec5df0ae200c42a389c28033008c142866b238e03040ee92ab0abe38d417284e70bf20ab406b91a7134615e41ed400d805e007c2ef864f0ba20074021802f00660534716828505d619ac006814902121c7c24492ab0ff602741728045055a0062019c02f016e05743da87310f621a8c00689850fea25dc30583210c0e0c74846843901a205d4057402f802a001c342801712ae00bc7a18345037e38244ad402f808601cc2db81bf1c12259a016c0b70f621a8c006876913a500a6192802d09ce008c05b87ab0ef200a4006802f006615540df82d909e60534588403389e600a429d8b0f09ea24140a68a94805f00a4016802f09e62f72017c029001a02dc3d58779005a46fc94b9293093249fc53c402d82762a22014c02f064a003405b87ab237e1de4016803306aa154c308829301f637740144033805a00cc0038039005e0c94006870f037e0ba401a8043016e1ec435185e30096088402f863104be026404980611036053c19440618046139c093405f805a178c11d8f6b085d012e2f1800701a6037a022c2851bc64b9c2368686806700cc01cc325016e1eac0178779006a010c6a5813a806700bc192800d0e1e02dc3d585b30e3a46fc016848501b200ca01ac035005300bc192800d0a9e00e438789b109ea00a201cc5b3005d00d601680070136178c2348d1706da1f0c2154033839a25d2017c325001a02dc3d5877915524a5c1aa8115037e1e2c016853b12120a0a016c14101ea02dc3d58779001a00b47689224805b28f40a080f5001a02dc3d585d70ef23b4408a40299c262332013caa514721b044e640098d0a0bbc0538029004e002401680bd008a0d14165881f061a020412580c2805b009c014800906f21a14053851304560bbc0ae831b0152174c8238dbf014a02d43709243005a390c79c80c9010e00e40179087018a3a7a016c24f21f9009e01480430d0a1784964808d046e034c01a8061011e02543b0802d004e492c1bd8475090100b616580fe80531334647802d014e299c01480170e02312c2798716805313346478029005b107496440298052133464788b114ce21ec233846f014e0bbc019802d064a01f41a2856b00a2396401581b1035e06ac02582390c3e0d0405f87e50b22311a025c2ef00a202d403f830b070a027431c800f165a3b545524033837e0d14625928d039a012a016c30f189500a63428a67099a323c43d88b1072e144c115815d063603bc05286e324621ab402f8069015a1e4c44e884d016a4b24016803300ee16941c080290ad6080477c824f19c101de1cb831b01d602142ba80772106028c7994077a25e03c484280a31e69017e0ae8513063603bc05286e32462133464786e910f622c453383970d0a017c073807701d64b2404285751d2e44bc74c80f189be39e202fc3970d0a1c6471b85a51d4e3abc8978575040e17e402f40ef899a1ba445886850a26057418d80ef01e21c642d28e4a81e301dc72040ef8d0a0e5c115815d015a1e4c05a80ef1dce093c81340ef82ba08ac1cb87930b4a3bc4127902e81d708ac8238e9f0f26227479c80330146421a03bc12f00ee04a46498fa11ff6456482391651392292405240e78e4a36fc03b8c9281c312cc02140df85d249f206cd27b037e091a000c00101b10376000846481b700043ce40d78002329a06ac0010f0d034e0008452819b000471440c78002463a061c001201102d600091b0816300048e240a38002094a04fc0010cfd02760008632811701cc02280430ad215940514073808a01cc0038001002a0bbc01285df08a611943e586290c3e189c315888f158e04440878dfb031202d2039c209008a010c0398007004a005c26086570f5646fc00a80f309ea22d403dca73119901ce56d8045002e009431f86530f5646fc00a8a8902f603cc0034045802a0114039864f015203d403acaed00263822026c4e70045011602680068013000434282ed0bc60114004918f01361f2c4378b9903c63a8a026c075002e1a1403980f500862bb431f86530f5646fc0268bd9008a23dc004404d81ea2bb431f8017009901e62738c0680eb01cc07a801715da09ec31f87710fd901ce07a8aa480cf20ac021405988aa015e2d7801b251501562d78058809f323c4d4814524d90126413825c808f0d84021404580021ac200dc1cd0f5d000e0e482148003011c03984af0002006c31b86190c2a)))) (q (q (ReplayFast.packedGroup 6 0x279c553800d000d000e01b8047002e003c027859b0a9e011400989e70f3200bc00140178056003c00b805d0b3601845448817154e0f0c3bf87790e621e5c77b87950c1617bc18e832101a2018c3ac84f309da0102015c01706aa2a241b18a79000e0c141414017802e011c54440178a9e0a0c00e8a89002e03845484017801e01f4027801701aa031c04f92171b59005e007804f06f21ffc047806d21f1000e01980170e12000a013c051001d00960278025052e125424c907318b243e2012c007009e166c38986a30c161154042402189e601aa007c01d0086003c5258aa900162a9c03c809b000d003e007800680231bd4109400f813601e40158043004a026c03c800f0056010c00880b5188d0046021802b001e026c03c827b039a16bc7528010801f00ac02180a500421784007807b013600fc041861f0c4206fc049801f1a4e1c4c947802722f602ca013c027014e13cc03f400f8042010c016803b001e13b42d48c08801f008401d8e1b003a00b410280a50caa02347288043003a024425890c509de003a048c4ef177d00ee016802b008630f40058c3e805b178400e80908043001c04d803f014a187c0168043004e008401d807f8b522f6a01dc4f3003d00b602980a50086363c003807b0136188c310807f0bbe008495180830076443c0ee802d1cf501fe015827b00861cf404b8e3308aa17fa010c0a70aae0dcc3168621019a0082015c007003a010c03f809b00f218840158aed0146015a015caef0b522b8456d88d9014e038401540b580163122058c007007e02c42798ac88163001c01f8ad48157015c05180068153011c3cc402b805645ba04cc3111a4d00b601680988103020404c407d80fa0262027c04f0131029e028823e814b01fc00340a388aa025a04cc099000d027e6ad8060804701ec0034015802a008a000c0ab000100fe01f8000813b044c000409b92c6000204cc0b9000101b600a806c812f1bdc0004095856e0002049c605000102463b68000811f3d6c000408b802a4c12044c015165d021e00a8e18810b128c00040839b5e0002040d267000101fe267800080fb1974000407b8d02000203cc647000101de00a88ce80eb00544744073802a2bda038c01516a901be00a88e480d700545a14065802a22da030c01514c9017e2e0800080bb17140004053802a09c2028c5c70001013e32f8000809b0054503404b802a2d9a024c01513e500f600a8afc806b00f4000402d800200b401c80352226159c32d80b1091d00b60009103005a441c2b3865b016207c2021c9b1008613b44e34045802a077c009827120e5010e81a8001099e26c45358001002a010c4ab866512ce1a044c2804912ee07dc13880448093036c71689cc808b00541898fb721e2124c875404380020054332896712ae1a044c28ab50dee108420b8423015604fc4bb83131f6e031c4a082710e363c546454037800e007e4d8801d1512000456d801f180e00fc012cc090016303200fc00104f616bc4a181cd00361f2402a87130f2e30243be860b1eb200dc2ad401d80de000200cc0471ccd005e0199252802b02440004011984e313426e8c48801f2f6c0f78aca801b000438887790f2e1a04542860a8003005400e80170022003c006808d013609f40008007003206fc024401998e2156410e8024801f005c00f800f00221b0400640178032038c273801680830e5c23040398752010a01bc3b1008500d61d58042806716d402140318736010a017c3b9008500b61de804280570e2c0214029897a010a013c5bb0085005600a84f5002d00962d68042804725fc5308b6515fa34045b4402187be009a00ec01d09e6005a000c0011895007e00089d4803b00045ef401980022cca00bc001181d0056000892e80230004628400f800228fa006c0011555002605f8088800b139c0714001800e00240008123000a00242ef800106e60b540418c5b0022005c00680b70f561ec438286a3003a003c0e282348003002400280190bbe00044278b7d08aa19a406e8015016e1ec4351888c800300640088009000a177c00f8015000201ca00fc0210022001400485df0c9e007c2e885f90032005c6bb887d0c4e03741389117029601342bc40218c9e003400b80050022007c05b87b10012174415a87b50e624a3c3d587050bbe17e4021801902ba101c289871f005606fc0d5800104e2441c8508215222e15fc0358a3b01d22daa00ec0531551006600280110012003400b80190f5602dc329863f0411006638291bf003a13d45118019050500768df8705080e005c45f892d059e251c62d8deb050601ec32b8e2f1bfa236c03288e3042e378c17f40118012001400b808d01e6005405b87b10d4600444a3869b09ea0b3c496401180120014079802080130014004801f0012007405b87b10d461eac3c580170696102c2798c08801f28f41678a3a8013001401281bf002e00245658e0914f1002600480050cd200549648025037e005c00680110046003c67686510f561c148df8d2711b601044f840238012001401281bf002e05340078ced1daa38245594011801200143348015259200940df800d14962aa427b8c45119a1eac0a68705012d002601180110052005400489068053001400f80e5003b2f741678bda8023008c008801d09d22852008c959000a009400a868505de) (ReplayFast.packedGroup 4 0x166c025800500e2002c006804700ba004c06d80148027003c0258071001a011c02e800b09ea01d2006c0230006012c0e6800f0b360014038800b1cce156c3bf8715001a017401e80db174601d2006c00300960014007859b039a156c3bf8715002607340388943052e03ec0808ddd0019004e011804b001e166c00181cd0ab61dfc38a870b1cce0014203807100a6077c14b81010026012406d80648027003c0388235012a403c0148cac800b012c03880170006010c00c801300e613d4002806e802f003c038800b00ba0082008c01d0021004e279807080230204050400d803a01da005c013003a003446d800d0086004c005892c801b008c0088043003a0034013857505e2081c00b81ef017648e200bc011001a023400e88d8801b0074021800d016a2bb2008c0430022000c0e28053001e009401b4011802222fc009c4f5006d004600e8023008600340018011002627c402682a113f638b439e40138086000c0078053038a220c0128ada802328e44418aec801b000c00680431d1e007456d400d803a003c03e85750a9e0034008800709e6332c2348aca8023000c02185390b46073404c826103de07342d184910b2e0042001c003008500362e6800e8007003c001805f154e0074525800b1551000e552800f0b36013c00b800300ba)) (q (ReplayFast.packedGroup 3 0x5404988fa802b0064006800f00be002c00a8a3a8033000400e800d001602c200ac00d0006010c000800f00be002c7108bdb0e261a8c0334001801a0074003800f00be002c2ef801900a6007c0008089242e005200fc00d001e017c0058946802b001c007804f21e243b4018803921d600547364019801a003c02f800b011a251a006c01f00320034002800f009e001c042845509ce166c071872f003a022a00cc0030032010a00fc00f009e000c021800700b2021200cc0ab180d005e011809c802b008c88740138046031a006ccef0046001c007804f0006010c29a8455003e0734007859b015100160218023001e) (q (ReplayFast.packedGroup 2 0x2f6a002c007188e0024021800700060734604800500b6003c2cd801b00ae1bd43958797019e084c18e83211dee09a40ba8523087213d405740098002002425780170006002c006c007008601546234009814a010c00180550002001c00b8e77010e002475d4007804e00060058001001a003c02f8011000e) (ReplayFast.packedGroup 1 0x8035001600140068002800b01a40008035001630240598007000a302400480ad001e013c022801309e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32690 : (runProg 6 (evenMask 217) (s32690,get4 s32690 0) p32690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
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
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h56 h63 h64 h76 h77 h80 h84 h87 h90 h99 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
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
  have u13 := (R u77 Z599 77)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have good : Claims4 f s32690 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4229,(R Z7275 u99 99),(R u1 Z4 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z5240,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z1921 u69 69) u117 117),(R (R (R Z5773 u63 63) u106 106) u127 127),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6721 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4603 u107 107),(R Z7532 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1245 57),(R (R Z5376 u90 90) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2099 57),Z6014,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3302 126),(R Z6840 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z459,Z5006,(R (R Z7713 u24 24) u99 99),Z459⟩,⟨Z1564,(R (R Z5520 u63 63) u127 127),Z1564,Z1564⟩,⟨(R Z2426 u63 63),(R Z6296 u80 80),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3524,Z6965,Z3524,Z3524⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R Z5123 u84 84) u117 117),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R Z1763 u106 106),(R Z5665 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2634,(R Z6512 u24 24),Z2634,Z2634⟩,⟨Z3784,Z7113,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4346,(R (R Z7427 u80 80) u99 99),(R u65 Z26 65)⟩,⟨Z1054,(R (R Z5273 u106 106) u117 117),Z1054,Z1054⟩,⟨Z1962,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1962,Z1962⟩,⟨(R u121 Z2955 121),Z6743,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4730 u63 63) u127 127),(R Z7586 u24 24),(R Z296 u69 69)⟩,⟨(R Z1363 u28 28),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2198,Z6068,Z2198,Z2198⟩,⟨Z3333,(R Z6864 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5035 u63 63) u127 127),(R (R Z7741 u28 28) u99 99),(R Z545 u107 107)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R Z5550 u63 63) u106 106) u127 127),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2469 46),(R Z6338 u80 80),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3609,(R Z6989 u24 24),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1823,(R (R Z5697 u63 63) u127 127),Z1823,Z1823⟩,⟨Z2669,(R Z6568 u28 28),Z2669,Z2669⟩,⟨Z3833,Z7150,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4474 u106 106),(R Z7463 u80 80),(R u1 Z45 1)⟩,⟨Z1108,(R (R Z5317 u90 90) u106 106),Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),(R Z6785 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4937 u90 90),Z7623,(R u71 Z331 71)⟩,⟨Z1389,(R (R Z5453 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2256,Z6138,Z2256,Z2256⟩,⟨Z3382,(R Z6886 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z7766 u28 28),(R (R u76 Z598 76) u80 80)⟩,⟨(R u1 Z1668 1),Z5602,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2525 57),Z6404,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3645,(R Z7018 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z868,(R Z5172 u84 84),Z868,Z868⟩,⟨Z1843,Z5725,Z1843,Z1843⟩,⟨Z2694,Z6628,Z2694,Z2694⟩,⟨Z3915,Z7170,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4531,(R Z7490 u24 24),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5347 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,Z5976,Z2052,Z2052⟩,⟨Z3118,Z6817,Z3118,Z3118⟩⟩,⟨⟨(R u1 Z389 1),(R Z4970 u107 107),(R (R (R Z7690 u24 24) u28 28) u99 99),(R u1 Z389 1)⟩,⟨(R u77 Z1487 77),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u77 Z2339 77),(R Z6196 u28 28),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3470,Z6912,Z3470,Z3470⟩⟩,⟨⟨(R u46 Z665 46),(R Z5096 u84 84),Z7811,(R u46 Z665 46)⟩,⟨Z1726,Z5633,Z1726,Z1726⟩,⟨Z2596,(R Z6450 u24 24),Z2596,Z2596⟩,⟨Z3718,(R Z7079 u80 80),Z3718,Z3718⟩⟩,⟨⟨(R Z913 u84 84),(R Z5201 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1869 u99 99),(R (R Z5753 u106 106) u107 107),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u126 Z2816 126),Z6678,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4119 u63 63) u127 127),(R Z7244 u24 24),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4251 u63 63) u127 127),Z7285,(R u1 Z12 1)⟩,⟨(R Z969 u87 87),(R Z5248 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1925,(R (R (R Z5782 u63 63) u106 106) u127 127),Z1925,Z1925⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),Z6726,(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩⟩,⟨⟨Z269,(R Z4635 u117 117),(R Z7547 u99 99),Z269⟩,⟨(R u121 Z1277 121),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6024,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3317,(R Z6844 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5012 u106 106) u107 107),(R (R Z7717 u24 24) u99 99),(R u76 Z477 76)⟩,⟨Z1580,(R Z5532 u106 106),Z1580,Z1580⟩,⟨(R Z2449 u107 107),(R (R Z6308 u24 24) u80 80),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3531,(R Z6971 u24 24),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5128 u84 84) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1770,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1770,Z1770⟩,⟨Z2648,(R Z6520 u24 24),Z2648,Z2648⟩,⟨Z3801,(R Z7122 u24 24),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4365 u63 63) u127 127),(R (R (R Z7437 u24 24) u80 80) u99 99),(R u65 Z33 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5285,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R Z1971 u110 110),Z5817,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2959 121),(R Z6749 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4911 u84 84) u106 106),(R Z7591 u28 28),(R u7 Z306 7)⟩,⟨Z1372,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1372,Z1372⟩,⟨Z2210,Z6084,Z2210,Z2210⟩,⟨Z3351,(R Z6868 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5046 u63 63) u127 127),(R Z7746 u28 28),(R u76 Z580 76)⟩,⟨Z1641,Z5570,Z1641,Z1641⟩,⟨Z2488,Z6352,Z2488,Z2488⟩,⟨Z3614,(R (R Z6994 u28 28) u99 99),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5151 u84 84) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1827,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1827,Z1827⟩,⟨(R u56 Z2673 56),Z6584,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3858,(R Z7154 u99 99),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4483,(R Z7467 u80 80),(R u65 Z65 65)⟩,⟨Z1114,(R (R Z5323 u90 90) u117 117),Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),(R Z6790 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4945 u90 90),Z7632,(R u7 Z336 7)⟩,⟨Z1393,Z5459,Z1393,Z1393⟩,⟨(R Z2268 u12 12),Z6154,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3388,(R Z6890 u24 24),Z3388,Z3388⟩⟩,⟨⟨(R u77 Z631 77),(R (R Z5077 u84 84) u90 90),Z7773,(R u77 Z631 77)⟩,⟨(R u65 Z1692 65),(R (R Z5608 u106 106) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R Z6412 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3656,Z7025,Z3656,Z3656⟩⟩,⟨⟨Z877,(R Z5178 u84 84),Z877,Z877⟩,⟨Z1857,Z5730,Z1857,Z1857⟩,⟨(R Z2713 u120 120),(R Z6638 u99 99),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3967,(R Z7200 u80 80),Z3967,Z3967⟩⟩⟩,⟨⟨⟨Z141,(R Z4559 u106 106),(R (R Z7512 u24 24) u28 28),Z141⟩,⟨(R u7 Z1148 7),(R (R Z5353 u90 90) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2067,(R Z5986 u24 24),Z2067,Z2067⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6823,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4986,(R (R Z7696 u24 24) u28 28),(R u65 Z415 65)⟩,⟨(R u126 Z1535 126),(R Z5490 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6206 u99 99),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3495,(R (R Z6939 u80 80) u99 99),Z3495,Z3495⟩⟩,⟨⟨(R u77 Z684 77),(R Z5104 u84 84),(R Z7825 u99 99),(R u77 Z684 77)⟩,⟨Z1736,(R Z5643 u117 117),Z1736,Z1736⟩,⟨Z2605,Z6472,Z2605,Z2605⟩,⟨Z3729,(R Z7088 u99 99),Z3729,Z3729⟩⟩,⟨⟨Z917,(R Z5212 u106 106),Z917,Z917⟩,⟨Z1877,(R (R Z5759 u106 106) u107 107),Z1877,Z1877⟩,⟨(R u56 Z2826 56),Z6690,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R (R Z4150 u84 84) u106 106),(R Z7248 u28 28),(R (R Z4150 u84 84) u106 106),(R (R Z4150 u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4289 u90 90),(R (R Z7404 u80 80) u99 99),(R u1 Z16 1)⟩,⟨Z986,Z5260,Z986,Z986⟩,⟨(R u46 Z1933 46),(R Z5790 u107 107),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z2946 57),Z6734,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z288,(R (R Z4690 u63 63) u127 127),Z7566,Z288⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2145,Z6036,Z2145,Z2145⟩,⟨Z3322,Z6848,Z3322,Z3322⟩⟩,⟨⟨Z509,(R Z5016 u106 106),(R Z7727 u24 24),Z509⟩,⟨(R Z1600 u87 87),(R (R Z5541 u63 63) u127 127),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6320 u80 80),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3566,Z6977,Z3566,Z3566⟩⟩,⟨⟨(R Z780 u12 12),(R Z5136 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1789,(R (R Z5676 u107 107) u117 117),Z1789,Z1789⟩,⟨Z2661,(R Z6530 u24 24),Z2661,Z2661⟩,⟨Z3823,(R (R Z7130 u28 28) u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4379,(R (R Z7443 u24 24) u80 80),(R u1 Z37 1)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z5292,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z1977,(R (R Z5831 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z6757 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4916 u84 84),(R Z7595 u28 28),(R u7 Z315 7)⟩,⟨Z1376,Z5424,Z1376,Z1376⟩,⟨Z2243,Z6104,Z2243,Z2243⟩,⟨Z3357,Z6874,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z587 76),(R Z5058 u84 84),(R (R Z7752 u28 28) u99 99),(R u76 Z587 76)⟩,⟨Z1654,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1654,Z1654⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6364 u28 28),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3619,Z7006,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5156 u63 63) u84 84) u106 106) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,(R Z5710 u106 106),Z1831,Z1831⟩,⟨Z2680,Z6596,Z2680,Z2680⟩,⟨Z3862,Z7160,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4506,(R (R Z7472 u80 80) u99 99),(R u65 Z69 65)⟩,⟨Z1119,(R Z5333 u90 90),Z1119,Z1119⟩,⟨(R u71 Z2023 71),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6801,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4954,(R Z7641 u24 24),(R u7 Z343 7)⟩,⟨(R u76 Z1439 76),(R Z5466 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2288 76),Z6168,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3417,(R Z6894 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z5082 u84 84) u90 90),Z7787,(R u77 Z644 77)⟩,⟨(R u65 Z1704 65),(R Z5612 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,(R Z6422 u99 99),Z2576,Z2576⟩,⟨Z3689,Z7030,Z3689,Z3689⟩⟩,⟨⟨Z881,(R (R (R Z5186 u63 63) u84 84) u127 127),Z881,Z881⟩,⟨Z1861,(R Z5734 u117 117),Z1861,Z1861⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6648 u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z4074,(R Z7217 u28 28),Z4074,Z4074⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4575 u106 106) u117 117),(R Z7517 u24 24),Z164⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z5362 u63 63) u90 90) u127 127),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2077 u120 120),Z5996,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3199 126),(R (R Z6832 u24 24) u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4993 u107 107),(R Z7701 u24 24),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u126 Z1546 126),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6218,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3503,(R Z6944 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z705,(R Z5109 u84 84),Z7835,Z705⟩,⟨Z1744,(R Z5653 u106 106),Z1744,Z1744⟩,⟨Z2611,Z6492,Z2611,Z2611⟩,⟨Z3756,(R Z7097 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z928,(R (R Z5221 u63 63) u127 127),Z928,Z928⟩,⟨Z1893,(R Z5763 u106 106),Z1893,Z1893⟩,⟨(R u56 Z2832 56),Z6702,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨(R Z4166 u84 84),(R Z7255 u28 28),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7415 u80 80),(R u65 Z21 65)⟩,⟨Z1027,(R Z5269 u106 106),Z1027,Z1027⟩,⟨Z1953,(R (R Z5798 u107 107) u117 117),Z1953,Z1953⟩,⟨(R u121 Z2951 121),Z6739,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z292,(R (R Z4707 u63 63) u127 127),(R Z7580 u24 24),Z292⟩,⟨Z1341,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1341,Z1341⟩,⟨(R u46 Z2154 46),Z6052,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3326,Z6857,Z3326,Z3326⟩⟩,⟨⟨(R Z518 u12 12),(R Z5021 u107 107),(R (R Z7734 u28 28) u99 99),(R Z518 u12 12)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5545 u106 106),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2461,(R Z6330 u80 80),Z2461,Z2461⟩,⟨Z3574,(R (R Z6985 u24 24) u99 99),Z3574,Z3574⟩⟩,⟨⟨(R Z784 u12 12),(R Z5141 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1819,Z5691,Z1819,Z1819⟩,⟨(R Z2665 u99 99),(R Z6548 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3828,Z7143,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4419 u63 63) u127 127),(R (R Z7451 u28 28) u80 80),(R u1 Z41 1)⟩,⟨Z1104,(R (R Z5302 u63 63) u127 127),Z1104,Z1104⟩,⟨(R u7 Z1987 7),Z5841,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,Z6762,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z320 71),Z4926,Z7610,(R u71 Z320 71)⟩,⟨Z1384,(R (R Z5442 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2248,Z6124,Z2248,Z2248⟩,⟨Z3375,Z6879,Z3375,Z3375⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5065 u84 84),(R Z7760 u28 28),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1658 u80 80),(R Z5589 u107 107),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2509 57),Z6380,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,Z7014,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1836,(R Z5715 u106 106),Z1836,Z1836⟩,⟨(R u56 Z2684 56),Z6614,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3868,Z7165,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z88,(R Z4514 u106 106),(R Z7481 u80 80),Z88⟩,⟨Z1125,(R (R Z5342 u90 90) u106 106),Z1125,Z1125⟩,⟨(R u56 Z2042 56),Z5960,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3102,Z6810,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z366 71),Z4959,Z7673,(R u71 Z366 71)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u61 61),(R Z5471 u106 106),(R (R (R Z1470 u13 13) u30 30) u61 61),(R (R (R Z1470 u13 13) u30 30) u61 61)⟩,⟨Z2306,Z6184,Z2306,Z2306⟩,⟨Z3427,Z6898,Z3427,Z3427⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R Z5090 u84 84),(R Z7801 u99 99),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1714,(R Z5619 u107 107),Z1714,Z1714⟩,⟨(R (R Z2585 u54 54) u58 58),Z6434,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3696,(R Z7046 u99 99),Z3696,Z3696⟩⟩,⟨⟨Z897,(R Z5194 u90 90),Z897,Z897⟩,⟨(R Z1865 u99 99),(R (R Z5742 u63 63) u127 127),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6664,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4094,(R Z7239 u24 24),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4594 u107 107),(R (R Z7524 u28 28) u99 99),(R u76 Z185 76)⟩,⟨Z1235,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1235,Z1235⟩,⟨(R Z2081 u120 120),(R Z6004 u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3204 126),(R Z6836 u24 24),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z5001 u63 63) u127 127),(R Z7708 u24 24),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1555,(R Z5511 u106 106),Z1555,Z1555⟩,⟨Z2401,Z6226,Z2401,Z2401⟩,⟨Z3515,Z6957,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5117 u84 84) u106 106),Z7847,(R u7 Z722 7)⟩,⟨(R Z1759 u106 106),Z5661,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2620,(R Z6502 u24 24),Z2620,Z2620⟩,⟨Z3776,Z7105,Z3776,Z3776⟩⟩,⟨⟨Z941,Z5229,Z941,Z941⟩,⟨Z1899,(R Z5768 u106 106),Z1899,Z1899⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6713,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z4194,Z7267,Z4194,Z4194⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4231,(R Z7276 u99 99),(R u1 Z5 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z5241,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z5775 u106 106) u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u56 Z2884 56),Z6723,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z247,(R Z4614 u107 107),(R Z7539 u99 99),Z247⟩,⟨(R u57 Z1248 57),(R (R Z5377 u90 90) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2105,Z6016,Z2105,Z2105⟩,⟨(R u126 Z3303 126),(R (R Z6841 u28 28) u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z461 u12 12),Z5007,(R (R Z7714 u24 24) u99 99),(R Z461 u12 12)⟩,⟨Z1574,Z5521,Z1574,Z1574⟩,⟨Z2429,(R Z6300 u80 80),Z2429,Z2429⟩,⟨Z3527,Z6966,Z3527,Z3527⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R Z5125 u84 84),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R Z1764 u106 106),(R Z5666 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2635,(R Z6514 u24 24),Z2635,Z2635⟩,⟨Z3786,(R Z7119 u24 24),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4350,(R Z7428 u80 80),(R u65 Z27 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z5276 u63 63) u106 106) u127 127),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z1963,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1963,Z1963⟩,⟨(R u121 Z2956 121),Z6745,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4731 u63 63) u127 127),(R Z7588 u28 28),(R u7 Z302 7)⟩,⟨(R Z1364 u28 28),(R Z5406 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2204,(R Z6074 u99 99),Z2204,Z2204⟩,⟨Z3335,(R Z6865 u99 99),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z574 76),Z5036,(R Z7743 u28 28),(R u76 Z574 76)⟩,⟨Z1633,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1633,Z1633⟩,⟨Z2472,(R Z6340 u80 80),Z2472,Z2472⟩,⟨Z3610,(R Z6990 u24 24),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1824,Z5700,Z1824,Z1824⟩,⟨Z2670,(R Z6574 u99 99),Z2670,Z2670⟩,⟨Z3835,Z7151,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4475 u106 106),(R Z7464 u80 80),(R u65 Z62 65)⟩,⟨Z1109,(R (R Z5318 u90 90) u107 107),Z1109,Z1109⟩,⟨(R u7 Z1996 7),(R Z5853 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),(R (R Z6786 u80 80) u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R Z4940 u90 90),Z7625,(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1390,(R Z5454 u106 106),Z1390,Z1390⟩,⟨Z2259,(R Z6142 u99 99),Z2259,Z2259⟩,⟨Z3384,Z6887,Z3384,Z3384⟩⟩,⟨⟨(R u77 Z626 77),(R (R Z5073 u84 84) u90 90),(R Z7767 u28 28),(R u77 Z626 77)⟩,⟨(R u1 Z1672 1),Z5603,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z6406 u24 24),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,(R Z7020 u99 99),Z3647,Z3647⟩⟩,⟨⟨Z873,(R Z5173 u84 84),Z873,Z873⟩,⟨Z1844,Z5726,Z1844,Z1844⟩,⟨Z2695,(R Z6632 u99 99),Z2695,Z2695⟩,⟨Z3931,(R (R Z7191 u24 24) u80 80),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4534,(R Z7491 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5350 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2057,Z5978,Z2057,Z2057⟩,⟨Z3119,(R Z6818 u24 24),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4978 u63 63) u127 127),(R (R Z7692 u24 24) u28 28),(R u1 Z395 1)⟩,⟨(R u77 Z1490 77),(R (R Z5487 u63 63) u127 127),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R Z2342 u110 110),Z6200,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3471,Z6915,Z3471,Z3471⟩⟩,⟨⟨(R u46 Z667 46),(R Z5097 u84 84),Z7812,(R u46 Z667 46)⟩,⟨Z1729,(R (R Z5637 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2598,(R Z6452 u24 24),Z2598,Z2598⟩,⟨Z3722,(R Z7080 u80 80),Z3722,Z3722⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5202 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1870,(R (R Z5754 u106 106) u107 107),Z1870,Z1870⟩,⟨(R u126 Z2818 126),Z6680,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4126 u84 84) u90 90),(R Z7245 u24 24),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4254 u90 90),Z7286,(R u1 Z13 1)⟩,⟨Z973,Z5250,Z973,Z973⟩,⟨(R u46 Z1926 46),(R (R Z5784 u106 106) u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),Z6728,(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z270,(R (R Z4647 u63 63) u127 127),(R Z7548 u99 99),Z270⟩,⟨(R u121 Z1279 121),(R (R Z5383 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2140,Z6028,Z2140,Z2140⟩,⟨Z3318,(R Z6845 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5013 u106 106),(R Z7718 u24 24),(R (R Z491 u90 90) u106 106)⟩,⟨Z1582,Z5535,Z1582,Z1582⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6312 u28 28) u80 80),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3534,Z6974,Z3534,Z3534⟩⟩,⟨⟨Z774,(R (R Z5129 u84 84) u107 107),Z774,Z774⟩,⟨Z1773,(R Z5672 u107 107),Z1773,Z1773⟩,⟨Z2652,(R Z6524 u24 24),Z2652,Z2652⟩,⟨Z3803,(R Z7123 u24 24),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4366 u63 63) u127 127),(R (R Z7439 u24 24) u80 80),(R (R u65 Z34 65) u69 69)⟩,⟨Z1076,Z5286,Z1076,Z1076⟩,⟨(R Z1974 u110 110),Z5821,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2960 121),(R Z6753 u24 24),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4913 u84 84),(R Z7592 u28 28),(R u7 Z308 7)⟩,⟨Z1373,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1373,Z1373⟩,⟨Z2212,Z6086,Z2212,Z2212⟩,⟨Z3352,Z6869,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5050 u63 63) u127 127),(R (R Z7749 u28 28) u99 99),(R u76 Z581 76)⟩,⟨Z1643,(R (R Z5571 u63 63) u127 127),Z1643,Z1643⟩,⟨Z2497,Z6356,Z2497,Z2497⟩,⟨Z3615,(R Z6996 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5152 u84 84) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,(R (R Z5707 u63 63) u127 127),Z1828,Z1828⟩,⟨(R u56 Z2677 56),Z6586,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3859,(R Z7155 u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4486,(R (R Z7469 u80 80) u99 99),(R u65 Z66 65)⟩,⟨Z1115,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1115,Z1115⟩,⟨(R u71 Z2013 71),(R (R Z5862 u63 63) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3059 121),(R Z6791 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4950 u90 90),(R Z7634 u24 24),(R u7 Z338 7)⟩,⟨(R u76 Z1426 76),(R (R Z5463 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2285,Z6160,Z2285,Z2285⟩,⟨Z3390,(R Z6891 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u77 Z632 77),(R (R (R Z5078 u84 84) u90 90) u106 106),(R Z7777 u99 99),(R u77 Z632 77)⟩,⟨(R u65 Z1694 65),(R Z5609 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6416,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,Z7027,Z3661,Z3661⟩⟩,⟨⟨Z878,(R Z5181 u84 84),Z878,Z878⟩,⟨Z1858,(R (R Z5731 u63 63) u127 127),Z1858,Z1858⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6642 u99 99),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨(R Z4051 u84 84),(R Z7204 u24 24),(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨Z157,(R Z4566 u106 106),(R Z7513 u24 24),Z157⟩,⟨(R u7 Z1149 7),(R (R Z5354 u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2069,(R Z5988 u24 24),Z2069,Z2069⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6829 u24 24) u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4990 u63 63) u127 127),(R Z7697 u24 24),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u126 Z1536 126),Z5492,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6208 u99 99),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3498,(R Z6940 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u77 Z686 77),(R (R Z5105 u84 84) u106 106),(R Z7826 u99 99),(R u77 Z686 77)⟩,⟨Z1737,(R (R Z5646 u63 63) u127 127),Z1737,Z1737⟩,⟨Z2607,Z6476,Z2607,Z2607⟩,⟨Z3730,Z7090,Z3730,Z3730⟩⟩,⟨⟨Z919,(R Z5213 u107 107),Z919,Z919⟩,⟨Z1879,(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),Z1879,Z1879⟩,⟨(R u56 Z2828 56),Z6692,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨(R (R Z4154 u84 84) u107 107),(R Z7249 u28 28),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4291 u90 90),(R Z7406 u80 80),(R u1 Z17 1)⟩,⟨(R (R Z992 u24 24) u28 28),Z5261,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z1937,(R (R Z5792 u107 107) u117 117),Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6735,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z289,(R (R Z4691 u63 63) u127 127),(R Z7568 u28 28),Z289⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5390 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2147 46),(R Z6044 u80 80),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3323,(R Z6849 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z512,(R (R Z5017 u106 106) u117 117),(R Z7728 u24 24),Z512⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5542 u106 106) u107 107),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2454,(R (R Z6322 u80 80) u99 99),Z2454,Z2454⟩,⟨Z3568,(R (R Z6982 u24 24) u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z781 u12 12),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1790,(R Z5678 u107 107),Z1790,Z1790⟩,⟨(R Z2662 u99 99),(R Z6532 u24 24),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3824,(R Z7132 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4383 u106 106),(R (R Z7445 u28 28) u80 80),(R u1 Z38 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5294 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z5833 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2964 121),Z6759,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4917 u84 84) u117 117),(R Z7596 u28 28),(R u7 Z316 7)⟩,⟨Z1378,(R (R Z5430 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2244,(R Z6112 u80 80),Z2244,Z2244⟩,⟨Z3359,Z6875,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z588 76),(R Z5059 u84 84),(R (R Z7753 u28 28) u99 99),(R u76 Z588 76)⟩,⟨(R Z1655 u80 80),(R (R Z5586 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6368,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3620,(R Z7009 u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5158 u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,(R Z5711 u106 106),Z1832,Z1832⟩,⟨Z2681,Z6600,Z2681,Z2681⟩,⟨Z3863,Z7161,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4509 u63 63) u127 127),(R (R Z7473 u80 80) u99 99),(R u65 Z70 65)⟩,⟨Z1121,(R Z5334 u90 90),Z1121,Z1121⟩,⟨(R Z2024 u99 99),Z5954,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6805,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4955,Z7661,(R u71 Z361 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5467 u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6176 u80 80),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3422,Z6895,Z3422,Z3422⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R (R Z5083 u84 84) u90 90),Z7792,(R u77 (R Z646 u69 69) 77)⟩,⟨(R Z1706 u99 99),(R (R Z5613 u106 106) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6424 u99 99),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3690,Z7032,Z3690,Z3690⟩⟩,⟨⟨Z882,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z882,Z882⟩,⟨Z1862,Z5736,Z1862,Z1862⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6652 u99 99),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R Z4082 u106 106),(R Z7220 u99 99),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4586 u63 63) u106 106) u127 127),(R Z7518 u24 24),(R Z165 u12 12)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5363 u90 90) u106 106),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2078,Z5998,Z2078,Z2078⟩,⟨(R u126 Z3200 126),(R Z6833 u24 24),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4994,(R Z7703 u24 24),(R u65 Z427 65)⟩,⟨(R Z1547 u90 90),(R (R Z5508 u63 63) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6220,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3505,Z6946,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z710 7),(R Z5110 u84 84),Z7836,(R u7 Z710 7)⟩,⟨Z1750,(R Z5654 u107 107),Z1750,Z1750⟩,⟨Z2612,(R (R Z6494 u24 24) u28 28),Z2612,Z2612⟩,⟨Z3757,(R Z7100 u99 99),Z3757,Z3757⟩⟩,⟨⟨Z935,Z5222,Z935,Z935⟩,⟨Z1894,(R (R Z5764 u106 106) u117 117),Z1894,Z1894⟩,⟨Z2837,Z6704,Z2837,Z2837⟩,⟨(R Z4182 u84 84),(R Z7256 u28 28),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4322,(R (R Z7416 u80 80) u99 99),(R u65 Z22 65)⟩,⟨Z1032,(R Z5270 u106 106),Z1032,Z1032⟩,⟨Z1954,(R Z5800 u107 107),Z1954,Z1954⟩,⟨(R u121 Z2952 121),Z6740,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z293,(R (R (R Z4717 u63 63) u117 117) u127 127),(R (R Z7581 u24 24) u99 99),Z293⟩,⟨Z1355,(R Z5397 u90 90),Z1355,Z1355⟩,⟨(R Z2160 u58 58),Z6056,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3327,Z6858,Z3327,Z3327⟩⟩,⟨⟨Z519,(R Z5022 u107 107),(R Z7737 u28 28),Z519⟩,⟨Z1606,(R Z5546 u106 106),Z1606,Z1606⟩,⟨Z2463,(R Z6332 u80 80),Z2463,Z2463⟩,⟨Z3589,(R Z6986 u24 24),Z3589,Z3589⟩⟩,⟨⟨Z811,(R Z5142 u84 84),Z811,Z811⟩,⟨Z1820,(R (R Z5692 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2666,(R Z6556 u28 28),Z2666,Z2666⟩,⟨Z3829,(R Z7145 u99 99),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4466 u63 63) u127 127),(R (R Z7454 u80 80) u99 99),(R u1 Z42 1)⟩,⟨Z1105,(R (R Z5306 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R (R Z5842 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),(R Z6780 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4927 u106 106),(R Z7613 u99 99),(R u71 Z322 71)⟩,⟨Z1386,(R Z5444 u106 106),Z1386,Z1386⟩,⟨Z2250,(R Z6126 u24 24),Z2250,Z2250⟩,⟨Z3376,Z6880,Z3376,Z3376⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5066 u84 84),(R Z7761 u28 28),(R (R u76 Z595 76) u80 80)⟩,⟨Z1659,(R (R Z5597 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6386,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3641,Z7015,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z856 65),(R Z5165 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1837,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1837,Z1837⟩,⟨(R u56 Z2685 56),Z6620,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3875,Z7166,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4515 u106 106),(R Z7482 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1126,(R (R Z5343 u90 90) u107 107),Z1126,Z1126⟩,⟨(R u56 Z2044 56),Z5962,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3106,(R Z6811 u99 99),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4965 u63 63) u127 127),Z7674,(R u71 Z367 71)⟩,⟨(R (R (R Z1472 u13 13) u30 30) u61 61),(R (R (R Z5472 u63 63) u106 106) u127 127),(R (R (R Z1472 u13 13) u30 30) u61 61),(R (R (R Z1472 u13 13) u30 30) u61 61)⟩,⟨Z2332,Z6188,Z2332,Z2332⟩,⟨Z3428,Z6899,Z3428,Z3428⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R Z5091 u84 84),(R Z7802 u99 99),(R u77 (R Z651 u69 69) 77)⟩,⟨Z1720,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1720,Z1720⟩,⟨(R (R Z2586 u54 54) u58 58),Z6436,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3703,Z7048,Z3703,Z3703⟩⟩,⟨⟨Z909,(R Z5195 u90 90),Z909,Z909⟩,⟨(R Z1866 u99 99),(R (R Z5746 u63 63) u127 127),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6668,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4095,(R Z7240 u24 24),Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4595 u107 107),(R Z7526 u28 28),(R Z190 u84 84)⟩,⟨(R u57 Z1239 57),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2082 u120 120),Z6006,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3206 126),(R Z6837 u24 24),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z440,(R Z5002 u106 106),(R Z7709 u24 24),Z440⟩,⟨Z1556,Z5514,Z1556,Z1556⟩,⟨Z2402,Z6228,Z2402,Z2402⟩,⟨Z3517,(R Z6961 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),(R Z5120 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1760 u106 106),(R (R Z5662 u63 63) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2623,(R (R Z6506 u24 24) u99 99),Z2623,Z2623⟩,⟨Z3778,(R Z7107 u24 24),Z3778,Z3778⟩⟩,⟨⟨Z942,(R (R Z5234 u63 63) u127 127),Z942,Z942⟩,⟨Z1902,(R Z5769 u106 106),Z1902,Z1902⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6714,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z4206,Z7270,Z4206,Z4206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4246,Z7283,(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R Z5243 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5777 u106 106),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z6724 u99 99),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z267,(R (R (R Z4618 u63 63) u107 107) u127 127),Z7540,Z267⟩,⟨(R u121 Z1274 121),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),Z6020,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3306 126),(R Z6842 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z5008 u117 117),(R (R Z7715 u24 24) u99 99),(R Z462 u12 12)⟩,⟨(R Z1578 u63 63),(R Z5522 u106 106),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2431,(R Z6304 u80 80),Z2431,Z2431⟩,⟨Z3528,Z6968,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1767,(R (R Z5668 u106 106) u117 117),Z1767,Z1767⟩,⟨Z2643,(R Z6516 u24 24),Z2643,Z2643⟩,⟨Z3789,(R Z7120 u24 24),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4354 u117 117),(R (R Z7435 u24 24) u80 80),(R u65 Z31 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5277 u107 107),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z1966,(R (R Z5812 u107 107) u117 117),Z1966,Z1966⟩,⟨(R u121 Z2957 121),Z6746,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4909 u84 84),(R Z7589 u28 28),(R u7 Z304 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,(R Z6076 u99 99),Z2207,Z2207⟩,⟨Z3337,(R Z6866 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z575 76),Z5037,(R Z7744 u28 28),(R u76 Z575 76)⟩,⟨Z1634,(R (R Z5565 u63 63) u127 127),Z1634,Z1634⟩,⟨Z2485,(R Z6342 u80 80),Z2485,Z2485⟩,⟨Z3611,(R Z6991 u24 24),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5149 u84 84) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R (R Z5701 u63 63) u127 127),Z1825,Z1825⟩,⟨(R u56 Z2671 56),(R Z6576 u99 99),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3840,(R Z7152 u99 99),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4478 u107 107),(R Z7465 u80 80),(R u65 Z63 65)⟩,⟨Z1112,(R Z5320 u90 90),Z1112,Z1112⟩,⟨(R u7 Z1997 7),Z5855,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),(R Z6788 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z334,(R Z4941 u90 90),Z7628,Z334⟩,⟨Z1391,Z5456,Z1391,Z1391⟩,⟨(R Z2264 u12 12),(R Z6144 u99 99),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3385,Z6888,Z3385,Z3385⟩⟩,⟨⟨(R u77 Z628 77),(R (R Z5075 u84 84) u90 90),(R Z7769 u99 99),(R u77 Z628 77)⟩,⟨(R u1 Z1674 1),(R Z5604 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2541 121),(R Z6408 u24 24),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,(R Z7021 u99 99),Z3649,Z3649⟩⟩,⟨⟨Z875,(R Z5176 u84 84),Z875,Z875⟩,⟨Z1855,Z5727,Z1855,Z1855⟩,⟨Z2700,(R Z6634 u99 99),Z2700,Z2700⟩,⟨(R Z3935 u106 106),(R (R Z7195 u80 80) u99 99),(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4539 u117 117),Z7496,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,Z5980,Z2058,Z2058⟩,⟨Z3120,(R Z6819 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u1 Z396 1),Z4980,(R (R Z7693 u24 24) u28 28),(R u1 Z396 1)⟩,⟨Z1495,Z5488,Z1495,Z1495⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6202,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3472,(R (R Z6935 u24 24) u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u46 Z670 46),(R Z5100 u84 84),Z7813,(R u46 Z670 46)⟩,⟨Z1734,Z5638,Z1734,Z1734⟩,⟨Z2599,Z6460,Z2599,Z2599⟩,⟨Z3725,(R Z7081 u80 80),Z3725,Z3725⟩⟩,⟨⟨(R Z915 u90 90),(R Z5206 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,(R (R Z5755 u106 106) u107 107),Z1871,Z1871⟩,⟨(R (R Z2821 u117 117) u120 120),Z6682,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R Z4130 u84 84),(R Z7246 u24 24),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4266 u90 90),Z7290,(R u1 Z14 1)⟩,⟨Z974,(R (R Z5257 u63 63) u127 127),Z974,Z974⟩,⟨Z1928,(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z6731,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z271,(R (R Z4670 u63 63) u127 127),(R Z7550 u99 99),Z271⟩,⟨(R u121 Z1280 121),(R (R Z5384 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2141 46),Z6030,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3319,(R Z6846 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z493,(R Z5014 u106 106),(R Z7723 u24 24),Z493⟩,⟨Z1585,Z5536,Z1585,Z1585⟩,⟨(R Z2451 u127 127),(R Z6316 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3563,(R Z6975 u99 99),Z3563,Z3563⟩⟩,⟨⟨Z778,(R Z5132 u84 84),Z778,Z778⟩,⟨Z1787,(R Z5673 u107 107),Z1787,Z1787⟩,⟨Z2657,(R Z6526 u24 24),Z2657,Z2657⟩,⟨Z3805,(R Z7126 u24 24),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z35,Z4374,(R (R Z7440 u24 24) u80 80),Z35⟩,⟨Z1082,(R Z5288 u117 117),Z1082,Z1082⟩,⟨(R Z1975 u110 110),(R (R Z5822 u63 63) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2961 121),(R Z6754 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4914 u84 84),(R Z7593 u28 28),(R u7 Z309 7)⟩,⟨Z1374,(R Z5421 u106 106),Z1374,Z1374⟩,⟨Z2213,Z6092,Z2213,Z2213⟩,⟨Z3353,Z6871,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R Z7750 u28 28) u99 99),(R u76 Z582 76)⟩,⟨Z1650,(R (R Z5576 u63 63) u127 127),Z1650,Z1650⟩,⟨(R Z2501 u110 110),(R Z6358 u24 24),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3616,(R Z6997 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5153 u84 84) u106 106) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1829,(R (R Z5708 u106 106) u107 107),Z1829,Z1829⟩,⟨(R u56 Z2678 56),Z6588,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3860,(R Z7156 u99 99),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4490,(R (R Z7470 u80 80) u99 99),(R u65 Z67 65)⟩,⟨Z1116,(R Z5327 u90 90),Z1116,Z1116⟩,⟨(R u71 Z2018 71),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6795 u24 24),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4951 u63 63) u90 90) u127 127),(R (R Z7636 u24 24) u99 99),(R u7 Z339 7)⟩,⟨Z1427,(R (R Z5464 u106 106) u107 107),Z1427,Z1427⟩,⟨(R u76 Z2286 76),Z6162,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3413,Z6892,Z3413,Z3413⟩⟩,⟨⟨(R u77 Z635 77),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z7778 u99 99),(R u77 Z635 77)⟩,⟨(R u65 Z1695 65),(R Z5610 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),Z6418,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3663,Z7028,Z3663,Z3663⟩⟩,⟨⟨Z879,(R (R (R Z5182 u63 63) u84 84) u127 127),Z879,Z879⟩,⟨Z1859,Z5732,Z1859,Z1859⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6644 u99 99),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z4061,(R Z7205 u28 28),Z4061,Z4061⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4567 u106 106),(R Z7514 u24 24),(R Z162 u12 12)⟩,⟨Z1222,(R Z5355 u90 90),Z1222,Z1222⟩,⟨Z2071,(R Z5990 u28 28),Z2071,Z2071⟩,⟨(R u126 Z3195 126),(R Z6830 u24 24),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4991,(R (R Z7698 u24 24) u99 99),(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),(R (R Z5498 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6212,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3500,(R Z6941 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z695,(R Z5107 u84 84),(R Z7827 u99 99),Z695⟩,⟨Z1739,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1739,Z1739⟩,⟨Z2608,Z6484,Z2608,Z2608⟩,⟨Z3732,Z7092,Z3732,Z3732⟩⟩,⟨⟨Z922,Z5215,Z922,Z922⟩,⟨Z1885,(R Z5761 u106 106),Z1885,Z1885⟩,⟨(R u56 Z2829 56),Z6694,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨(R Z4162 u84 84),(R (R Z7250 u28 28) u99 99),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4306 u90 90),(R (R Z7412 u24 24) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R Z5267 u63 63) u127 127),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u46 Z1939 46),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2949 121),(R Z6737 u24 24),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z290,Z4702,(R (R Z7578 u24 24) u28 28),Z290⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5393 u90 90) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2149 46),Z6046,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3324,Z6852,Z3324,Z3324⟩⟩,⟨⟨(R Z514 u12 12),(R Z5019 u106 106),(R Z7729 u24 24),(R Z514 u12 12)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5543 u106 106),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u46 Z2458 46),(R (R Z6324 u80 80) u99 99),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3570,(R Z6983 u24 24),Z3570,Z3570⟩⟩,⟨⟨Z782,(R (R Z5138 u84 84) u106 106),Z782,Z782⟩,⟨Z1791,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1791,Z1791⟩,⟨(R Z2663 u99 99),(R Z6536 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3826,(R Z7135 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4387 u107 107),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u1 Z39 1)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R Z5297 u63 63) u127 127),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6760,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4920 u63 63) u84 84) u127 127),Z7607,(R u7 Z317 7)⟩,⟨Z1379,Z5431,Z1379,Z1379⟩,⟨Z2245,Z6114,Z2245,Z2245⟩,⟨Z3372,Z6876,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z592 76),(R Z5060 u84 84),(R Z7757 u28 28),(R u76 Z592 76)⟩,⟨(R Z1656 u80 80),Z5587,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6374 u99 99),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3632,Z7010,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5159 u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,(R Z5712 u106 106),Z1833,Z1833⟩,⟨Z2682,(R Z6602 u99 99),Z2682,Z2682⟩,⟨Z3864,Z7163,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4510 u63 63) u127 127),(R Z7479 u80 80),(R u65 Z71 65)⟩,⟨Z1123,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1123,Z1123⟩,⟨Z2030,Z5956,Z2030,Z2030⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6807 u24 24),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4956 u106 106),(R Z7668 u99 99),(R u71 Z363 71)⟩,⟨Z1447,(R Z5468 u106 106),Z1447,Z1447⟩,⟨Z2295,Z6178,Z2295,Z2295⟩,⟨Z3424,Z6896,Z3424,Z3424⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R (R Z5086 u84 84) u90 90),(R Z7798 u99 99),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1712,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1712,Z1712⟩,⟨(R (R Z2582 u54 54) u58 58),Z6428,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3691,(R Z7042 u24 24),Z3691,Z3691⟩⟩,⟨⟨Z885,(R (R (R Z5192 u63 63) u84 84) u127 127),Z885,Z885⟩,⟨Z1863,(R (R Z5737 u63 63) u127 127),Z1863,Z1863⟩,⟨Z2732,Z6656,Z2732,Z2732⟩,⟨(R Z4083 u106 106),(R Z7227 u24 24),(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4587 u63 63) u106 106) u127 127),(R Z7520 u24 24),(R Z166 u12 12)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5366 u90 90),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R Z2079 u120 120),Z6000,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3201 126),(R Z6834 u24 24),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4995,(R (R Z7705 u24 24) u99 99),(R u65 Z428 65)⟩,⟨Z1553,Z5509,Z1553,Z1553⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6222,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3509,(R Z6948 u24 24),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5111 u84 84) u117 117),Z7843,(R u7 Z713 7)⟩,⟨Z1754,Z5655,Z1754,Z1754⟩,⟨Z2613,(R Z6498 u24 24),Z2613,Z2613⟩,⟨Z3763,Z7102,Z3763,Z3763⟩⟩,⟨⟨Z938,(R Z5225 u106 106),Z938,Z938⟩,⟨Z1897,(R Z5766 u106 106),Z1897,Z1897⟩,⟨Z2838,Z6708,Z2838,Z2838⟩,⟨(R (R (R Z4185 u63 63) u84 84) u127 127),(R Z7258 u99 99),(R (R (R Z4185 u63 63) u84 84) u127 127),(R (R (R Z4185 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4341,(R Z7418 u80 80),(R u65 Z23 65)⟩,⟨Z1044,(R Z5271 u106 106),Z1044,Z1044⟩,⟨Z1956,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1956,Z1956⟩,⟨(R u121 Z2953 121),(R Z6741 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z294 u69 69),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z7583 u24 24),(R Z294 u69 69)⟩,⟨Z1358,(R Z5398 u90 90),Z1358,Z1358⟩,⟨Z2194,(R Z6058 u24 24),Z2194,Z2194⟩,⟨Z3328,Z6859,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5028 u63 63) u107 107) u127 127),(R Z7738 u28 28),(R u76 Z522 76)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5547 u106 106) u117 117),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2465 46),(R Z6334 u80 80),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3591,(R Z6987 u24 24),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z814 1),(R Z5143 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,Z5693,Z1821,Z1821⟩,⟨(R u56 Z2667 56),(R Z6562 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3830,Z7147,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4470,(R Z7456 u80 80),(R u1 Z43 1)⟩,⟨Z1106,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1106,Z1106⟩,⟨(R u7 Z1992 7),(R (R Z5846 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),(R (R Z6782 u24 24) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4929,(R Z7614 u99 99),(R u71 Z327 71)⟩,⟨Z1387,Z5447,Z1387,Z1387⟩,⟨Z2253,(R Z6128 u24 24),Z2253,Z2253⟩,⟨Z3378,Z6883,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z596 76),(R Z5067 u84 84),(R Z7764 u28 28),(R u76 Z596 76)⟩,⟨(R u1 Z1663 1),(R Z5598 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z6392,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R Z7016 u99 99),Z3642,Z3642⟩⟩,⟨⟨Z859,(R Z5166 u84 84),Z859,Z859⟩,⟨Z1838,(R Z5718 u107 107),Z1838,Z1838⟩,⟨Z2686,Z6622,Z2686,Z2686⟩,⟨Z3881,Z7167,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4518 u107 107),(R Z7484 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1127,(R Z5345 u90 90),Z1127,Z1127⟩,⟨(R u56 Z2047 56),Z5964,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3115,Z6813,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z370 71),Z4968,(R (R Z7688 u24 24) u28 28),(R u71 Z370 71)⟩,⟨(R u77 Z1476 77),(R Z5473 u107 107),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u77 Z2334 77),(R Z6190 u24 24),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3430,Z6900,Z3430,Z3430⟩⟩,⟨⟨Z652,(R (R Z5092 u84 84) u106 106),Z7808,Z652⟩,⟨Z1723,(R (R Z5631 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2589,Z6440,Z2589,Z2589⟩,⟨Z3713,(R (R Z7075 u80 80) u99 99),Z3713,Z3713⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5198 u90 90) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1867 u99 99),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6672,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4114,(R (R Z7241 u24 24) u99 99),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4598 u107 107),(R Z7527 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5374 u90 90) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z6008,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3208 126),(R Z6838 u24 24),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z446,Z5004,(R Z7710 u24 24),Z446⟩,⟨Z1558,Z5516,Z1558,Z1558⟩,⟨Z2412,Z6232,Z2412,Z2412⟩,⟨Z3519,Z6963,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),(R Z5121 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,(R (R Z5663 u106 106) u107 107),Z1761,Z1761⟩,⟨Z2625,(R (R Z6508 u24 24) u99 99),Z2625,Z2625⟩,⟨Z3780,(R Z7111 u99 99),Z3780,Z3780⟩⟩,⟨⟨Z943,(R Z5237 u106 106),Z943,Z943⟩,⟨(R Z1919 u69 69),(R (R Z5770 u106 106) u117 117),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6719,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z4211,(R Z7273 u99 99),Z4211,Z4211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4250 u63 63) u127 127),Z7284,(R u1 Z7 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5246 u63 63) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1924,(R (R (R Z5778 u63 63) u106 106) u127 127),Z1924,Z1924⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),Z6725,(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨Z268,(R (R (R Z4619 u63 63) u107 107) u127 127),Z7544,Z268⟩,⟨(R u121 Z1276 121),(R (R Z5380 u90 90) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z6022,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6843 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5011 u63 63) u127 127),(R (R Z7716 u24 24) u99 99),(R u76 Z467 76)⟩,⟨(R Z1579 u63 63),(R (R Z5531 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z6306 u24 24) u80 80),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3530,Z6969,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z749 71),(R Z5127 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1768,(R Z5670 u106 106),Z1768,Z1768⟩,⟨Z2646,(R Z6518 u24 24),Z2646,Z2646⟩,⟨Z3795,(R (R Z7121 u24 24) u99 99),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4362,(R (R Z7436 u24 24) u80 80),(R u65 Z32 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z5284 u63 63) u107 107) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1969,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1969,Z1969⟩,⟨(R u121 Z2958 121),Z6747,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4910 u84 84),(R (R Z7590 u28 28) u99 99),(R u7 Z305 7)⟩,⟨Z1369,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1369,Z1369⟩,⟨Z2209,Z6080,Z2209,Z2209⟩,⟨Z3341,(R Z6867 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5041 u63 63) u127 127),(R Z7745 u28 28),(R u76 Z576 76)⟩,⟨Z1637,Z5566,Z1637,Z1637⟩,⟨Z2486,(R Z6348 u80 80),Z2486,Z2486⟩,⟨Z3613,(R Z6992 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5150 u84 84) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1826,(R Z5703 u117 117),Z1826,Z1826⟩,⟨(R u56 Z2672 56),Z6580,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3854,(R Z7153 u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4482,(R Z7466 u80 80),(R u65 Z64 65)⟩,⟨Z1113,(R Z5321 u90 90),Z1113,Z1113⟩,⟨(R u71 Z2007 71),(R (R Z5856 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),(R Z6789 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4942 u90 90) u106 106),Z7630,(R u7 Z335 7)⟩,⟨Z1392,Z5457,Z1392,Z1392⟩,⟨(R Z2267 u12 12),Z6148,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3386,Z6889,Z3386,Z3386⟩⟩,⟨⟨(R u77 Z629 77),(R (R Z5076 u84 84) u90 90),Z7772,(R u77 Z629 77)⟩,⟨(R u1 Z1675 1),(R (R Z5607 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2542 121),(R Z6410 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,Z7023,Z3651,Z3651⟩⟩,⟨⟨Z876,(R (R (R Z5177 u63 63) u84 84) u127 127),Z876,Z876⟩,⟨Z1856,(R Z5728 u117 117),Z1856,Z1856⟩,⟨Z2706,(R Z6636 u99 99),Z2706,Z2706⟩,⟨(R Z3939 u107 107),(R Z7197 u80 80),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4554 u106 106) u107 107),Z7500,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5352 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2061,Z5984,Z2061,Z2061⟩,⟨Z3123,(R Z6822 u99 99),Z3123,Z3123⟩⟩,⟨⟨(R u1 Z401 1),(R Z4981 u106 106),(R (R Z7695 u24 24) u28 28),(R u1 Z401 1)⟩,⟨(R u126 Z1530 126),Z5489,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6204,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3489,(R Z6938 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u77 Z683 77),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z7823 u99 99),(R u77 Z683 77)⟩,⟨Z1735,(R (R Z5642 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2602,(R Z6468 u99 99),Z2602,Z2602⟩,⟨Z3727,(R Z7084 u24 24),Z3727,Z3727⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5207 u63 63) u90 90) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1873,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1873,Z1873⟩,⟨Z2825,Z6688,Z2825,Z2825⟩,⟨(R Z4146 u84 84),(R Z7247 u24 24),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4278 u90 90) u107 107),(R (R Z7400 u24 24) u80 80),(R u1 Z15 1)⟩,⟨Z980,(R Z5258 u106 106),Z980,Z980⟩,⟨Z1931,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1931,Z1931⟩,⟨(R u57 Z2941 57),(R Z6733 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z287,Z4686,Z7559,Z287⟩,⟨(R Z1282 u90 90),(R (R Z5388 u90 90) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u46 Z2143 46),Z6032,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3321,(R Z6847 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z506,(R Z5015 u106 106),(R Z7725 u24 24),Z506⟩,⟨Z1591,(R Z5538 u117 117),Z1591,Z1591⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6318 u80 80),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3564,Z6976,Z3564,Z3564⟩⟩,⟨⟨(R Z779 u12 12),(R Z5133 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1788,(R Z5674 u107 107),Z1788,Z1788⟩,⟨(R Z2660 u99 99),(R Z6528 u24 24),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3820,(R Z7127 u24 24),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4375,(R (R Z7442 u24 24) u80 80),(R u1 Z36 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R Z5291 u63 63) u127 127),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R Z1976 u110 110),(R (R Z5827 u63 63) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2962 121),Z6756,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4915 u84 84),(R Z7594 u28 28),(R u7 Z314 7)⟩,⟨Z1375,(R Z5422 u107 107),Z1375,Z1375⟩,⟨Z2242,Z6094,Z2242,Z2242⟩,⟨Z3355,Z6872,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5056 u63 63) u127 127),(R (R Z7751 u28 28) u99 99),(R u76 Z586 76)⟩,⟨(R Z1653 u80 80),(R (R Z5580 u63 63) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6360 u24 24),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3617,(R Z6999 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5155 u84 84) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1830,(R Z5709 u106 106),Z1830,Z1830⟩,⟨(R u56 Z2679 56),Z6592,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3861,(R Z7157 u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4491,(R (R Z7471 u80 80) u99 99),(R u65 Z68 65)⟩,⟨Z1118,(R (R Z5330 u90 90) u106 106),Z1118,Z1118⟩,⟨(R u71 Z2019 71),(R (R Z5868 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R Z6796 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),Z4953,(R Z7639 u24 24),(R u7 Z341 7)⟩,⟨(R u76 Z1430 76),(R Z5465 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2287 76),Z6164,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3415,Z6893,Z3415,Z3415⟩⟩,⟨⟨(R u77 Z641 77),(R (R Z5081 u84 84) u90 90),(R Z7780 u99 99),(R u77 Z641 77)⟩,⟨(R u65 Z1703 65),(R Z5611 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6420,Z2560,Z2560⟩,⟨Z3665,Z7029,Z3665,Z3665⟩⟩,⟨⟨Z880,(R Z5185 u84 84),Z880,Z880⟩,⟨Z1860,Z5733,Z1860,Z1860⟩,⟨(R Z2716 u84 84),(R Z6646 u99 99),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z4062,(R Z7216 u24 24),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4570 u106 106),(R (R Z7515 u24 24) u99 99),(R Z163 u12 12)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5356 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2074,(R Z5992 u28 28),Z2074,Z2074⟩,⟨(R u126 Z3197 126),(R Z6831 u24 24),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4992 u106 106),(R Z7700 u24 24),(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),(R (R Z5502 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6216,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3501,(R Z6943 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5108 u84 84),(R Z7828 u99 99),(R (R Z704 u80 80) u110 110)⟩,⟨Z1741,(R (R Z5652 u63 63) u127 127),Z1741,Z1741⟩,⟨Z2610,Z6488,Z2610,Z2610⟩,⟨Z3754,(R Z7096 u24 24),Z3754,Z3754⟩⟩,⟨⟨Z926,Z5216,Z926,Z926⟩,⟨Z1888,(R Z5762 u106 106),Z1888,Z1888⟩,⟨(R u56 Z2831 56),Z6700,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨(R Z4165 u84 84),(R Z7252 u28 28),(R Z4165 u84 84),(R Z4165 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4309 u63 63) u90 90) u127 127),(R (R Z7413 u28 28) u80 80),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5268 u106 106) u107 107),Z1023,Z1023⟩,⟨Z1951,(R Z5796 u107 107),Z1951,Z1951⟩,⟨(R u121 Z2950 121),(R Z6738 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z291,(R (R Z4706 u63 63) u127 127),(R Z7579 u24 24),Z291⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5395 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2151,Z6048,Z2151,Z2151⟩,⟨Z3325,(R Z6856 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5020 u63 63) u106 106) u127 127),(R Z7732 u24 24),(R Z515 u12 12)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5544 u106 106),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2459,(R Z6328 u80 80),Z2459,Z2459⟩,⟨Z3572,(R Z6984 u24 24),Z3572,Z3572⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5139 u84 84) u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1818,(R (R Z5686 u63 63) u127 127),Z1818,Z1818⟩,⟨(R Z2664 u99 99),(R (R Z6542 u28 28) u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3827,(R Z7138 u99 99),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4399,(R (R Z7448 u28 28) u80 80),(R u1 Z40 1)⟩,⟨Z1103,Z5301,Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R (R Z5837 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6761,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4924,Z7609,(R u71 Z319 71)⟩,⟨Z1381,Z5436,Z1381,Z1381⟩,⟨Z2247,Z6120,Z2247,Z2247⟩,⟨Z3373,Z6878,Z3373,Z3373⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5063 u84 84) u106 106),(R Z7759 u28 28),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1657 u80 80),(R Z5588 u106 106),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2507,(R Z6376 u99 99),Z2507,Z2507⟩,⟨Z3633,Z7011,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5163 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,(R (R Z5713 u106 106) u117 117),Z1834,Z1834⟩,⟨(R u56 Z2683 56),Z6610,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3866,Z7164,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4511 u63 63) u127 127),(R Z7480 u80 80),Z87⟩,⟨Z1124,(R Z5341 u90 90),Z1124,Z1124⟩,⟨(R u56 Z2036 56),Z5958,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6808 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4957 u107 107),(R Z7669 u99 99),(R u71 Z364 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5469 u106 106) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2300 46),Z6180,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3425,Z6897,Z3425,Z3425⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R Z7799 u99 99),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1713,(R Z5618 u107 107),Z1713,Z1713⟩,⟨(R Z2584 u58 58),Z6432,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3692,Z7045,Z3692,Z3692⟩⟩,⟨⟨Z887,(R Z5193 u90 90),Z887,Z887⟩,⟨Z1864,Z5741,Z1864,Z1864⟩,⟨Z2735,Z6660,Z2735,Z2735⟩,⟨(R Z4086 u107 107),(R (R Z7238 u24 24) u28 28),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4591 u107 107),(R Z7522 u28 28),(R u76 Z182 76)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5371 u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2080 u120 120),(R Z6002 u99 99),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3203 126),(R Z6835 u24 24),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z5000,(R Z7707 u24 24),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1554,Z5510,Z1554,Z1554⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6224,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3512,Z6954,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5114 u63 63) u84 84) u127 127),Z7845,(R u7 Z714 7)⟩,⟨Z1757,Z5656,Z1757,Z1757⟩,⟨Z2619,(R Z6500 u24 24),Z2619,Z2619⟩,⟨Z3775,Z7104,Z3775,Z3775⟩⟩,⟨⟨Z940,Z5228,Z940,Z940⟩,⟨Z1898,(R (R (R Z5767 u63 63) u106 106) u127 127),Z1898,Z1898⟩,⟨(R Z2851 u63 63),Z6712,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R (R (R Z4186 u63 63) u84 84) u127 127),Z7260,(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4343,(R (R Z7423 u24 24) u80 80),(R u65 Z25 65)⟩,⟨Z1046,(R Z5272 u106 106),Z1046,Z1046⟩,⟨Z1957,(R Z5805 u107 107),Z1957,Z1957⟩,⟨(R u121 Z2954 121),Z6742,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7584 u24 24),(R Z295 u69 69)⟩,⟨Z1361,(R Z5401 u90 90),Z1361,Z1361⟩,⟨Z2196,(R Z6060 u24 24),Z2196,Z2196⟩,⟨Z3331,Z6861,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z525 76),Z5029,(R Z7739 u28 28),(R u76 Z525 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5549 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2467 46),(R Z6336 u80 80),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3594,(R Z6988 u24 24),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z817 1),(R Z5146 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,Z5696,Z1822,Z1822⟩,⟨Z2668,(R Z6564 u28 28),Z2668,Z2668⟩,⟨Z3832,Z7149,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4471,(R (R Z7461 u80 80) u99 99),(R u1 Z44 1)⟩,⟨Z1107,(R (R Z5312 u63 63) u127 127),Z1107,Z1107⟩,⟨(R u7 Z1993 7),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R (R Z6783 u28 28) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4936 u63 63) u127 127),(R Z7616 u99 99),(R u71 Z329 71)⟩,⟨Z1388,Z5452,Z1388,Z1388⟩,⟨Z2254,Z6136,Z2254,Z2254⟩,⟨Z3380,Z6884,Z3380,Z3380⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5071 u84 84),(R Z7765 u28 28),(R (R u76 Z597 76) u80 80)⟩,⟨(R u1 Z1666 1),Z5601,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2524 57),Z6400,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3644,(R Z7017 u99 99),Z3644,Z3644⟩⟩,⟨⟨Z864,(R (R (R Z5171 u63 63) u84 84) u127 127),Z864,Z864⟩,⟨Z1839,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1839,Z1839⟩,⟨Z2690,Z6624,Z2690,Z2690⟩,⟨Z3899,Z7168,Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4530,(R Z7485 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1128,(R Z5346 u90 90),Z1128,Z1128⟩,⟨(R u56 Z2049 56),(R Z5972 u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3117,Z6816,Z3117,Z3117⟩⟩,⟨⟨Z387,(R Z4969 u106 106),(R (R Z7689 u24 24) u28 28),Z387⟩,⟨(R u77 Z1481 77),(R Z5475 u107 107),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u77 Z2336 77),(R Z6192 u24 24),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3469,(R Z6906 u24 24),Z3469,Z3469⟩⟩,⟨⟨Z663,(R Z5095 u84 84),Z7810,Z663⟩,⟨Z1724,Z5632,Z1724,Z1724⟩,⟨Z2590,Z6448,Z2590,Z2590⟩,⟨Z3716,(R Z7077 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5199 u90 90) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1868 u99 99),(R (R Z5752 u63 63) u127 127),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u126 Z2815 126),Z6674,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z4117 u63 63) u127 127),(R Z7243 u24 24),(R (R Z4117 u63 63) u127 127),(R (R Z4117 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4602 u107 107),(R Z7529 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1244 57),(R (R Z5375 u90 90) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2097 57),Z6012,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6839 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z450,Z5005,(R (R Z7712 u24 24) u99 99),Z450⟩,⟨Z1559,(R Z5517 u117 117),Z1559,Z1559⟩,⟨Z2423,(R Z6294 u80 80),Z2423,Z2423⟩,⟨Z3521,(R Z6964 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R Z5122 u84 84),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R Z1762 u106 106),(R Z5664 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2632,(R Z6510 u24 24),Z2632,Z2632⟩,⟨Z3783,Z7112,Z3783,Z3783⟩⟩,⟨⟨Z958,(R Z5238 u107 107),Z958,Z958⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5772 u106 106),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6720 u24 24),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z4223,(R Z7274 u99 99),Z4223,Z4223⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32690 ok32690)
