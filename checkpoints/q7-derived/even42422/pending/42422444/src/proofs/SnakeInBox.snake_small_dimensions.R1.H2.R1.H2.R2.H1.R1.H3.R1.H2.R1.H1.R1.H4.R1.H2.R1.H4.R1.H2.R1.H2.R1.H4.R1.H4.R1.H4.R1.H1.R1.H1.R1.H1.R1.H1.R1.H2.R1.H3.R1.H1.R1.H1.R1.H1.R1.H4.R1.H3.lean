import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s23946 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12214255640) (lf 155653) (lf 155653)) (node (lf 6862972516324592599178) (lf 15033172054) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 7969885237237047148570) (lf 7449862223) (lf 7449862223)) (lf 3260685)) (node (node (lf 42334217805837) (lf 123155772080156) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751783085) (lf 127553415331848) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101321423) (lf 1044943977012838448) (lf 15101321423) (lf 15101321423)) (lf 3227975)) (node (node (lf 47830836387863) (lf 12482723892) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559213) (lf 127558247759880) (lf 12953559213) (lf 12953559213)) (lf 135805189808295) (lf 3473789)) (node (node (lf 12953313437) (lf 918836585679126586) (lf 12953313437) (lf 12953313437)) (node (lf 47833655337027) (lf 7674584206371291693076) (lf 47833655337027) (lf 47833655337027)) (lf 958517) (lf 900825487650652224))) (node (node (node (lf 1138823) (lf 123151745466392) (lf 1138823) (lf 1138823)) (node (lf 130304007577771) (lf 15301689444) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223433) (lf 972878685588357156) (lf 6510223433) (lf 6510223433)) (lf 3293463)) (node (node (lf 81605370723245044590002182) (lf 7527091331768779194412) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461703204) (lf 127554354970632) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 141302345441489) (lf 1071975470918910040) (lf 141302345441489) (lf 141302345441489)) (lf 3490125)) (node (node (lf 1269787) (lf 123151745466420) (lf 1269787) (lf 1269787)) (node (lf 864796144299327662) (lf 8781316788803793485836) (lf 864796144299327662) (lf 864796144299327662)) (lf 109412288176133265261609034) (lf 9060401176)) (node (node (lf 11208532131) (lf 12885606464) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 7969885233938512265236) (lf 48933166964745) (lf 48933166964745)) (lf 141303956300009) (lf 112157300195339))) (node (node (node (lf 2483134469) (lf 7527046286976412385308) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 693631310173929480) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 1044931881713664038) (lf 48934106488855) (lf 48934106488855)) (lf 3457321)) (node (node (lf 1187857) (lf 8265042159511796252716) (lf 1187857) (lf 1187857)) (node (lf 105015642841239) (lf 127554757672968) (lf 105015642841239) (lf 105015642841239)) (lf 1876069) (lf 3539301)) (node (node (lf 51129237020685) (lf 102266795671606) (lf 51129237020685) (lf 51129237020685)) (node (lf 17248559295) (lf 7453250294686092181516) (lf 17248559295) (lf 17248559295)) (lf 15906676909) (lf 85769020735499)) (node (node (lf 125905692565637) (lf 1117002666804428872) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175202411205714526218) (lf 7969732112650693017622) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1007675) (lf 15301927012))) (node (node (node (lf 1677795333) (lf 100066027552796) (lf 1677795333) (lf 1677795333)) (node (lf 16040452267) (lf 891794094777597960) (lf 16040452267) (lf 16040452267)) (node (lf 16711950553) (lf 8191327237512327004198) (lf 16711950553) (lf 16711950553)) (lf 3359031)) (node (node (lf 1812127763) (lf 8486529189186280128556) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 130854232637448) (lf 1531963) (lf 1531963)) (lf 13208400242012121219110) (lf 3539313)) (node (node (lf 2080595991) (lf 8486511180285328752694) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 6051207677487115059220) (lf 15235375299) (lf 15235375299)) (lf 202317522370640) (lf 109960223064116)) (node (node (lf 1035927981061849222) (lf 112157300277324) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871693) (lf 891813891356016662) (lf 130305886871693) (lf 130305886871693)) (lf 3260675) (lf 900814488306286616)))) (node (node (node (node (lf 155659) (lf 1026926274868150296) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 126450951569494) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 7674593222366639472676) (lf 16040730831) (lf 16040730831)) (lf 3211535)) (node (node (lf 95118293082253) (lf 10469851164) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318457409680) (lf 972862187813158920) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332690051153) (lf 936853188446388286) (lf 53332690051153) (lf 53332690051153)) (lf 3408201)) (node (node (lf 84023517546408279848181766) (lf 12885426228) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35738356244535) (lf 6051198665889813790732) (lf 35738356244535) (lf 35738356244535)) (lf 9076843046387410583718) (lf 94567060045835)) (node (node (lf 15100780689) (lf 123157785346106) (lf 15100780689) (lf 15100780689)) (node (lf 98530627489893313900199942) (lf 7305658332095684329492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121147447) (lf 12885426187))) (node (node (node (lf 1204363) (lf 136347495612440) (lf 1204363) (lf 1204363)) (node (lf 103915728511141) (lf 16643981418) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322191048) (lf 7674737337554715590692) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3162395)) (node (node (lf 1433745) (lf 8486322023603420708908) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 101166210138120) (lf 1499191) (lf 1499191)) (node (lf 1153045214564909264) (lf 8191291226307494019142) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3342673)) (node (node (lf 10404224882845061103626) (lf 704564) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 860289795624386718) (lf 828744804203675660) (lf 860289795624386718) (lf 860289795624386718)) (lf 1941613) (lf 126452897726488)) (node (node (lf 11476983971) (lf 125357211287616) (lf 11476983971) (lf 11476983971)) (node (lf 1477229061658451976) (lf 7969930269934786052116) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 136905775456441) (lf 125353386082390))) (node (node (node (lf 1155205) (lf 774704904928591900) (lf 1155205) (lf 1155205)) (node (lf 3154468903) (lf 792710503452475400) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 936849888703545382) (lf 66526963769431) (lf 66526963769431)) (lf 3309867)) (node (node (lf 3288473609) (lf 8412634126500250615852) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 909823886718533640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1603345246266892324) (lf 3359083)) (node (node (lf 1279072873654419468) (lf 900819986804178998) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953526449) (lf 7969786150348663422988) (lf 12953526449) (lf 12953526449)) (lf 7449960551) (lf 94567060111404)) (node (node (lf 125355399856260) (lf 1008916274808094792) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758980291) (lf 7305658333195195957270) (lf 13758980291) (lf 13758980291)) (lf 1711434936395595868) (lf 868359))) (node (node (node (lf 4899151881) (lf 7527172387765978988572) (lf 4899151881) (lf 4899151881)) (node (lf 1450033) (lf 127553281097736) (lf 1450033) (lf 1450033)) (node (lf 14966939803) (lf 855785096081817648) (lf 14966939803) (lf 14966939803)) (lf 3473723)) (node (node (lf 10403111059) (lf 126455380754476) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559979) (lf 127556100014088) (lf 105016045559979) (lf 105016045559979)) (lf 128108608643239) (lf 3408249)) (node (node (lf 6375596055) (lf 125356540198966) (lf 6375596055) (lf 6375596055)) (node (lf 15369609411) (lf 828744804740546580) (lf 15369609411) (lf 15369609411)) (lf 974947) (lf 1105972)) (node (node (lf 2617548809) (lf 123158993305676) (lf 2617548809) (lf 2617548809)) (node (lf 15906480269) (lf 7969849206241004863510) (lf 15906480269) (lf 15906480269)) (lf 3326211) (lf 11543085080)))) (node (node (node (node (lf 548883) (lf 1008916274136809496) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 8486529217773582450784) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 828759099465662500) (lf 14966972615) (lf 14966972615)) (lf 3326223)) (node (node (lf 7526974222789667537028) (lf 900814488306352172) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 792723697592205320) (lf 3691421747) (lf 3691421747)) (node (lf 1585320401457348696) (lf 999907981276201030) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162443)) (node (node (lf 100066162565254) (lf 1026930672914726964) (lf 100066162565254) (lf 100066162565254)) (node (lf 11732417495893667069982) (lf 828743704692031500) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 128108608659657) (lf 94560952975371)) (node (node (lf 123155906789520) (lf 136351925076026) (lf 123155906789520) (lf 123155906789520)) (node (lf 927851487757353094) (lf 828759098391920660) (lf 927851487757353094) (lf 927851487757353094)) (lf 16712130791) (lf 1008916276754251848))) (node (node (node (lf 1597587) (lf 123152416636952) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 127554355683364) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322158224) (lf 1044949473765752868) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3293467)) (node (node (lf 1695883) (lf 9150422824656682041388) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578662) (lf 972868784883023880) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6778806307) (lf 1071984267951456326) (lf 6778806307) (lf 6778806307)) (lf 3318163)) (node (node (lf 10537361555) (lf 15301640244) (lf 10537361555) (lf 10537361555)) (node (lf 175926223028272) (lf 6493947545257412608012) (lf 175926223028272) (lf 175926223028272)) (lf 7315742765) (lf 774704906874748956)) (node (node (lf 15235113123) (lf 918844280918343752) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035271) (lf 1044953870738587668) (lf 128107132035271) (lf 128107132035271)) (lf 141303956054201) (lf 704523))) (node (node (node (lf 1105927) (lf 85767678754844) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 127552744161288) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882073) (lf 1071957877524906022) (lf 66526426882073) (lf 66526426882073)) (lf 3506477)) (node (node (lf 11879456909) (lf 1035922479141011500) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 127555160375304) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906709733) (lf 3539307)) (node (node (lf 86322065875085) (lf 8265060179407863906358) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595545776) (lf 7453376395475658784780) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 13503516619794991923246) (lf 864785690750451723)) (node (node (lf 3691307043) (lf 125357748158536) (lf 3691307043) (lf 3691307043)) (node (lf 51132727140365) (lf 1044926383081701398) (lf 51132727140365) (lf 51132727140365)) (lf 17181802684) (lf 16644137080))) (node (node (node (lf 221195) (lf 900805694495195164) (lf 221195) (lf 221195)) (node (lf 401455) (lf 765694402843820040) (lf 401455) (lf 401455)) (node (lf 1654938) (lf 972878686393663536) (lf 1654938) (lf 1654938)) (lf 3408193)) (node (node (lf 1220629) (lf 837769590141796404) (lf 1220629) (lf 1220629)) (node (lf 855787295844221098) (lf 999907975236206600) (lf 855787295844221098) (lf 855787295844221098)) (lf 135805324288199) (lf 3506553)) (node (node (lf 1564831) (lf 7379562422871689527354) (lf 1564831) (lf 1564831)) (node (lf 1646725) (lf 7674521155976508391444) (lf 1646725) (lf 1646725)) (lf 811059) (lf 100064618528822)) (node (node (lf 162730271342600) (lf 126457528238156) (lf 162730271342600) (lf 162730271342600)) (node (lf 5436465223) (lf 8191291199919214952470) (lf 5436465223) (lf 5436465223)) (lf 3178761) (lf 5771788312)))) (node (node (node (node (lf 1138821) (lf 112155958018072) (lf 1138821) (lf 1138821)) (node (lf 11068532857727317475340) (lf 136354475212896) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465225) (lf 1044931881579446308) (lf 5436465225) (lf 5436465225)) (lf 3162391)) (node (node (lf 253969) (lf 94565113954348) (lf 253969) (lf 253969)) (node (lf 12282388627) (lf 909817289648668680) (lf 12282388627) (lf 12282388627)) (node (lf 15101321433) (lf 999913478834339920) (lf 15101321433) (lf 15101321433)) (lf 3342667)) (node (node (lf 48929945346057) (lf 1008918473160097844) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691405471) (lf 7674512144379207122956) (lf 106115691405471) (lf 106115691405471)) (lf 128108541542600) (lf 105557411430411)) (node (node (lf 123158188490896) (lf 8412634137495366893632) (lf 123158188490896) (lf 123158188490896)) (node (lf 1035941177349128326) (lf 936849887495585812) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1693419988264583256) (lf 13422878792))) (node (node (node (lf 872488965) (lf 15301640216) (lf 872488965) (lf 872488965)) (node (lf 8707655931444491223180) (lf 118759604838488) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1769620) (lf 828759099599880230) (lf 1769620) (lf 1769620)) (lf 3227943)) (node (node (lf 1433759) (lf 9150449846254446313516) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 101166478606344) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789603) (lf 1044957173836922968) (lf 15369789603) (lf 15369789603)) (lf 3375461)) (node (node (lf 12550627475) (lf 7527109351664846848054) (lf 12550627475) (lf 12550627475)) (node (lf 106115691389105) (lf 7674584201973245181964) (lf 106115691389105) (lf 106115691389105)) (lf 7315693645) (lf 918820090991050763)) (node (node (lf 6778363941) (lf 9150503904843137646664) (lf 6778363941) (lf 6778363941)) (node (lf 15638143177) (lf 6272631657866327261206) (lf 15638143177) (lf 15638143177)) (lf 1153058410315055288) (lf 15033491552))) (node (node (node (lf 581639) (lf 7527091322972686172188) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 765693303332175880) (lf 12819243183) (lf 12819243183)) (node (lf 66526426767385) (lf 1044943976341749798) (lf 66526426767385) (lf 66526426767385)) (lf 3424565)) (node (node (lf 14027202705) (lf 8412724198492798189612) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261814) (lf 114361557975048) (lf 136352328261814) (lf 136352328261814)) (lf 1062977070778040484) (lf 3408241)) (node (node (lf 12684861589) (lf 1026920777310191670) (lf 12684861589) (lf 12684861589)) (node (lf 1630403) (lf 8191264172823892541452) (lf 1630403) (lf 1630403)) (lf 16040706222) (lf 94565113888779)) (node (node (lf 127005875298467) (lf 136352864600136) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027432139) (lf 828759098526138390) (lf 14027432139) (lf 14027432139)) (lf 141303889002688) (lf 85767678558232))) (node (node (node (lf 1269899) (lf 112160655638556) (lf 1269899) (lf 1269899)) (node (lf 3288702993) (lf 891795194289242120) (lf 3288702993) (lf 3288702993)) (node (lf 6241755165) (lf 7305766433879904206896) (lf 6241755165) (lf 6241755165)) (lf 3522881)) (node (node (lf 10182728842672787832836) (lf 1008906378532012084) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 855786745484361882) (lf 999913472794427400) (lf 855786745484361882) (lf 855786745484361882)) (lf 131407143526567) (lf 3375485)) (node (node (lf 14966579355) (lf 8265042167208377647162) (lf 14966579355) (lf 14966579355)) (node (lf 15369609349) (lf 6493992585651732906004) (lf 15369609349) (lf 15369609349)) (lf 1859763) (lf 900822184887795723)) (node (node (lf 90067113590792198824411146) (lf 1026943867054456918) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 7969732114849716273178) (lf 6375989323) (lf 6375989323)) (lf 3326217) (lf 100061329932312))))) (node (node (node (node (node (lf 286725) (lf 1035930175722176536) (lf 286725) (lf 286725)) (node (lf 783720904639398026) (lf 1035953265466703958) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448523) (lf 1044949473094664218) (lf 14027448523) (lf 14027448523)) (lf 3293453)) (node (node (lf 80999653353768227677749252) (lf 1026906484061798428) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751766673) (lf 747682203089190920) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101321375) (lf 7969930285327948841008) (lf 15101321375) (lf 15101321375)) (lf 3260743)) (node (node (lf 47832447000599) (lf 918839882200645684) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559197) (lf 130857453862920) (lf 12953559197) (lf 12953559197)) (lf 9076870068535266394310) (lf 3506557)) (node (node (lf 15100797085) (lf 9150503897146556252218) (lf 15100797085) (lf 15100797085)) (node (lf 56629748359235) (lf 7969732111551181389844) (lf 56629748359235) (lf 56629748359235)) (lf 2023543) (lf 900825487919087680))) (node (node (node (lf 1204359) (lf 125351037157400) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 136354743648356) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 127555698196516) (lf 53331750363153) (lf 53331750363153)) (lf 3326231)) (node (node (lf 1187979) (lf 819749695953223724) (lf 1187979) (lf 1187979)) (node (lf 1387172460461703188) (lf 1071946878649925640) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101272273) (lf 130857454469230) (lf 15101272273) (lf 15101272273)) (lf 3178833)) (node (node (lf 85231410240267290920763402) (lf 125351037157428) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299327646) (lf 6051207673089068548108) (lf 864796144299327646) (lf 864796144299327646)) (lf 109412288176133265261609002) (lf 9328836632)) (node (node (lf 11476967587) (lf 8412724209487914467392) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 8191246162823429537812) (lf 48933703852041) (lf 48933703852041)) (lf 141303956299993) (lf 13691314252))) (node (node (node (lf 2483200005) (lf 774704903586414620) (lf 2483200005) (lf 2483200005)) (node (lf 3288719403) (lf 738667307118723080) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 855785095410728998) (lf 52232641372183) (lf 52232641372183)) (lf 3522857)) (node (node (lf 1140957193) (lf 8486403088396713525292) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322663) (lf 101166881308680) (lf 135802505322663) (lf 135802505322663)) (lf 1603345246266892386) (lf 3359079)) (node (node (lf 1279038238836817932) (lf 7379562420672666271798) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557171377) (lf 7969759128750899150860) (lf 106115557171377) (lf 106115557171377)) (lf 15906480301) (lf 1116978478555529244)) (node (node (lf 94569074278532) (lf 13422477384) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291179273090748661770) (lf 1044925283570057238) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1007725) (lf 15301640203))) (node (node (node (lf 1677860873) (lf 7379535384781250838556) (lf 1677860873) (lf 1677860873)) (node (lf 12819226791) (lf 936830091722391560) (lf 12819226791) (lf 12819226791)) (node (lf 16711885001) (lf 828759099868315690) (lf 16711885001) (lf 16711885001)) (lf 3359035)) (node (node (lf 10134659219) (lf 1026915280154820652) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 891817184522125320) (lf 34638576050203) (lf 34638576050203)) (lf 13208400238163494748198) (lf 3359091)) (node (node (lf 4228112411) (lf 1008906379203444790) (lf 4228112411) (lf 4228112411)) (node (lf 1646787) (lf 6124994653782087483412) (lf 1646787) (lf 1646787)) (lf 202317522370608) (lf 9060401204)) (node (node (lf 1035927981531652230) (lf 13690912844) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15906513101) (lf 936849887629803542) (lf 15906513101) (lf 15906513101)) (lf 3285391) (lf 918828887084204056)))) (node (node (node (node (lf 286731) (lf 1035933474257109016) (lf 286731) (lf 286731)) (node (lf 26941055131685) (lf 15435874390) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 7969741127546529169444) (lf 13893198023) (lf 13893198023)) (lf 3244303)) (node (node (lf 95118293049477) (lf 136349911810076) (lf 95118293049477) (lf 95118293049477)) (node (lf 864788446912544912) (lf 999883785980035080) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690018385) (lf 972881985465417790) (lf 53332690018385) (lf 53332690018385)) (lf 3424585)) (node (node (lf 84023517546408279781031942) (lf 918844280247222324) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576148527) (lf 6124985642184786214924) (lf 34638576148527) (lf 34638576148527)) (lf 9076870068535266164902) (lf 112159246352395)) (node (node (lf 15101075613) (lf 125356808634426) (lf 15101075613) (lf 15101075613)) (node (lf 98531217785703672605851654) (lf 7674593213570546450452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7986798679) (lf 918844280247222283))) (node (node (node (lf 1335435) (lf 704536) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 936830094205911060) (lf 97318390243469) (lf 97318390243469)) (node (lf 8265082710607389065360) (lf 7969885242734605287460) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3195163)) (node (node (lf 1695889) (lf 100067101294636) (lf 1695889) (lf 1695889)) (node (lf 30239992635415) (lf 855775192826560520) (lf 30239992635415) (lf 30239992635415)) (node (lf 6913040483) (lf 1044949476047454278) (lf 6913040483) (lf 6913040483)) (lf 3227993)) (node (node (lf 87421711769747) (lf 1026943867054456884) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581121) (lf 7674521151578461880332) (lf 1581121) (lf 1581121)) (lf 893035) (lf 9060565016)) (node (node (lf 12013854883) (lf 126456722931776) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 8191291198819703324692) (lf 14027399367) (lf 14027399367)) (lf 136905775325369) (lf 126452897726550))) (node (node (node (lf 11074183301) (lf 9150359765465805717532) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 101164465094664) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348761) (lf 972878685722574886) (lf 53332287348761) (lf 53332287348761)) (lf 3391789)) (node (node (lf 5435957257) (lf 918828889097732140) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 936845484885409800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15638241507) (lf 3391851)) (node (node (lf 10537361557) (lf 8265042165009354391606) (lf 10537361557) (lf 10537361557)) (node (lf 141300197695665) (lf 1044931879968833548) (lf 141300197695665) (lf 141300197695665)) (lf 7449960527) (lf 94561490010123)) (node (node (lf 1026915284114751620) (lf 9150593976835685220424) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 7674593214670058078230) (lf 927853687049044106) (lf 927853687049044106)) (lf 2105581) (lf 868363))) (node (node (node (lf 79791760533807327459983364) (lf 900805693153017884) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719405) (lf 693636807732150280) (lf 3288719405) (lf 3288719405)) (node (lf 1818826) (lf 891813893100847152) (lf 1818826) (lf 1818826)) (lf 3211583)) (node (node (lf 12013723795) (lf 1116987273641803820) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276699) (lf 909835981346619400) (lf 105015911276699) (lf 105015911276699)) (lf 135805726957799) (lf 3424633)) (node (node (lf 6375858207) (lf 126456051843126) (lf 6375858207) (lf 6375858207)) (node (lf 1876163) (lf 7010438369321756573716) (lf 1876163) (lf 1876163)) (lf 974899) (lf 425995)) (node (node (lf 3288653833) (lf 1026932872340865100) (lf 3288653833) (lf 3288653833)) (node (lf 1062963875027697804) (lf 7969885235038023893014) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3350935) (lf 105557411659800)))) (node (node (node (node (lf 548899) (lf 1026930672914726936) (lf 548899) (lf 548899)) (node (lf 11068262641749675245580) (lf 125359358771296) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714439) (lf 7305703376888051138596) (lf 16040714439) (lf 16040714439)) (lf 3178773)) (node (node (lf 7527046280383705464964) (lf 918828887084269612) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 101166075904008) (lf 3959857203) (lf 3959857203)) (node (lf 1585320401457315920) (lf 127556637884486) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195211)) (node (node (lf 819742003734659206) (lf 1117002666804314164) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732412989545260630046) (lf 7010429357724455305228) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 136904835915977) (lf 9060122648)) (node (node (lf 123158188507292) (lf 900825484362317888) (lf 123158188507292) (lf 123158188507292)) (node (lf 8486430125394151096454) (lf 7674638249566820237332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16712130743) (lf 1026930675263766600))) (node (node (node (lf 1597603) (lf 1117015860944044056) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 936845487771353136) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229187940496) (lf 8191327236412815376420) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3375389)) (node (node (lf 1302663) (lf 102266124582956) (lf 1302663) (lf 1302663)) (node (lf 11437512780695877238806) (lf 999890383049900040) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181492323) (lf 8191327260602071187536) (lf 7181492323) (lf 7181492323)) (lf 3440993)) (node (node (lf 12550643867) (lf 15435874356) (lf 12550643867) (lf 12550643867)) (node (lf 21475369008) (lf 7305604284502109274124) (lf 21475369008) (lf 21475369008)) (lf 893029) (lf 774704900767711243)) (node (node (lf 8338730055520019054755) (lf 8265060189303468556360) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107668906183) (lf 8781623037976501747732) (lf 128107668906183) (lf 128107668906183)) (lf 136904835801273) (lf 1026943869403299936))) (node (node (node (lf 73735) (lf 1008892084880834588) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 675621309442588680) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769417) (lf 7674737338654227218470) (lf 66526963769417) (lf 66526963769417)) (lf 3522861)) (node (node (lf 14026940557) (lf 94565114232876) (lf 14026940557) (lf 14026940557)) (node (lf 136902151184567) (lf 104465953177608) (lf 136902151184567) (lf 136902151184567)) (lf 130307766132901) (lf 3285391)) (node (node (lf 103914386186389) (lf 918834386655871030) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033746499) (lf 7969885229540465754124) (lf 5033746499) (lf 5033746499)) (lf 16040902862) (lf 900814492534374444)) (node (node (lf 6912532515) (lf 1035937872572366920) (lf 6912532515) (lf 6912532515)) (node (lf 12249124504285802504266) (lf 6494019608349008805910) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 17249018081) (lf 85765396856856))) (node (node (node (lf 352267) (lf 109961632350236) (lf 352267) (lf 352267)) (node (lf 4362477613) (lf 792716001010696200) (lf 4362477613) (lf 4362477613)) (node (lf 14899822746) (lf 999900284157935664) (lf 14899822746) (lf 14899822746)) (lf 3440961)) (node (node (lf 29138736029715) (lf 900819985864507444) (lf 29138736029715) (lf 29138736029715)) (node (lf 855787295844221082) (lf 127556636950536) (lf 855787295844221082) (lf 855787295844221082)) (lf 135805324288167) (lf 3539321)) (node (node (lf 1826975) (lf 8412580091001303466042) (lf 1826975) (lf 1826975)) (node (lf 15369576581) (lf 7969669061156398088212) (lf 15369576581) (lf 15369576581)) (lf 111830139851395718072385586) (lf 1008906381149601846)) (node (node (lf 162730942431240) (lf 1117004865827848268) (lf 162730942431240) (lf 162730942431240)) (node (lf 6376005711) (lf 1044949472826228758) (lf 6376005711) (lf 6376005711)) (lf 3211529) (lf 125351036878872)))) (node (node (node (node (lf 1204357) (lf 1008918473160097816) (lf 1204357) (lf 1204357)) (node (lf 11068532859376786243596) (lf 1035953265735155812) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750395977) (lf 855785095276511268) (lf 53331750395977) (lf 53331750395977)) (lf 3211543)) (node (node (lf 647185) (lf 1116987273641361452) (lf 647185) (lf 647185)) (node (lf 12550824099) (lf 936838887815544840) (lf 12550824099) (lf 12550824099)) (node (lf 141302345490641) (lf 127557308973136) (lf 141302345490641) (lf 141302345490641)) (lf 3375437)) (node (node (lf 48929945329673) (lf 112157300195380) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911309487) (lf 7969660049559096819724) (lf 105015911309487) (lf 105015911309487)) (lf 136355080093896) (lf 109960223064088)) (node (node (lf 1335331) (lf 918839884214009920) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 972878684514615316) (lf 1646665) (lf 1646665)) (lf 206716307161204) (lf 13422911560))) (node (node (node (lf 1409359877) (lf 15435874328) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 972891876976427088) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106587159) (lf 7305703377987562766374) (lf 48934106587159) (lf 48934106587159)) (lf 3260711)) (node (node (lf 1695903) (lf 105564659515436) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 891806189405683720) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504007363) (lf 1071984269159415896) (lf 15504007363) (lf 15504007363)) (lf 3391845)) (node (node (lf 6862900449933387776138) (lf 8264979114614571089974) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575609) (lf 7969732107153134878732) (lf 12953575609) (lf 12953575609)) (lf 7315693613) (lf 85770967367708)) (node (node (lf 6778429477) (lf 112163608428616) (lf 6778429477) (lf 6778429477)) (node (lf 128107668971721) (lf 6493992586751244533782) (lf 128107668971721) (lf 128107668971721)) (lf 1121531562716496056) (lf 15033171979))) (node (node (node (lf 1237127) (lf 819740899860201500) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 792714901499052040) (lf 16040468655) (lf 16040468655)) (node (lf 12691792317210438467608) (lf 7969930279830390702118) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3473717)) (node (node (lf 1204243) (lf 8486511174787770613804) (lf 1204243) (lf 1204243)) (node (lf 16644513974) (lf 118759604551688) (lf 16644513974) (lf 16644513974)) (lf 1892455) (lf 3441009)) (node (node (lf 12684861581) (lf 1035927976699150390) (lf 12684861581) (lf 12684861581)) (node (lf 1663171) (lf 1044946173620207628) (lf 1663171) (lf 1663171)) (lf 131407076245678) (lf 11543085067)) (node (node (lf 127005875364007) (lf 1008918473160179788) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082829) (lf 7674638250666331865110) (lf 114912724082829) (lf 114912724082829)) (lf 3195139) (lf 1026906483658555416))) (node (node (node (lf 1400971) (lf 1026906483659030556) (lf 1400971) (lf 1400971)) (node (lf 4362477585) (lf 936831191234035720) (lf 4362477585) (lf 4362477585)) (node (lf 1826911) (lf 7674737344151785357360) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 10537312403) (lf 1026920777309929524) (lf 10537312403) (lf 10537312403)) (node (lf 12953559227) (lf 127557308121096) (lf 12953559227) (lf 12953559227)) (lf 127008828350631) (lf 3391869)) (node (node (lf 12819095703) (lf 8486403096093294919738) (lf 12819095703) (lf 12819095703)) (node (lf 1876101) (lf 828752501322055700) (lf 1876101) (lf 1876101)) (lf 16510632114) (lf 102260353220619)) (node (node (lf 90068884478223274941366282) (lf 1035951066443415638) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 828753601236353050) (lf 7449731147) (lf 7449731147)) (lf 3178765) (lf 1008906378532012056))))) (node (node (node (node (node (lf 548869) (lf 12482723864) (lf 548869) (lf 548869)) (node (lf 837765199746654346) (lf 125351439925334) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027448519) (lf 828753601907441700) (lf 14027448519) (lf 14027448519)) (lf 3326221)) (node (node (lf 81000833945388945089052676) (lf 125354795368476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 864788446912544912) (lf 792718200033984520) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123160269275294) (lf 8191327243009885143088) (lf 123160269275294) (lf 123160269275294)) (lf 3293511)) (node (node (lf 84022336846697872777953286) (lf 1008911876090232884) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12684992669) (lf 5534689831825006821388) (lf 12684992669) (lf 12684992669)) (lf 9076870068535266394278) (lf 3539325)) (node (node (lf 15101075615) (lf 112162668904506) (lf 15101075615) (lf 15101075615)) (node (lf 56630687899719) (lf 6494001592850987663380) (lf 56630687899719) (lf 56630687899719)) (lf 8121147495) (lf 105562176667712))) (node (node (node (lf 1335431) (lf 126450683002904) (lf 1335431) (lf 1335431)) (node (lf 130303739125925) (lf 15435907174) (lf 130303739125925) (lf 130303739125925)) (node (lf 101553310987325458780586000) (lf 1071957877390688292) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3408153)) (node (node (lf 1187975) (lf 8264961094718503436332) (lf 1187975) (lf 1187975)) (node (lf 11363716796102272647188) (lf 765703198936973320) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 17248821465) (lf 7969903275824812474438) (lf 17248821465) (lf 17248821465)) (lf 3211601)) (node (node (lf 10404098780955983101962) (lf 126450683002932) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 864796144299262110) (lf 6272568601973985820684) (lf 864796144299262110) (lf 864796144299262110)) (lf 109412288176133265261412394) (lf 123154362794008)) (node (node (lf 12013838499) (lf 123158187999296) (lf 12013838499) (lf 12013838499)) (node (lf 1477229061658452038) (lf 1044943975133790228) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 141303956299961) (lf 13690830859))) (node (node (node (lf 10000375941) (lf 8264916049926136627228) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 747674506507681800) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 891813892429758502) (lf 1777753) (lf 1777753)) (lf 3195179)) (node (node (lf 3288473613) (lf 109962706092076) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322647) (lf 855780690384781320) (lf 135802505322647) (lf 135802505322647)) (lf 13134604257418382426148) (lf 3408231)) (node (node (lf 1279072873654468620) (lf 105565330604086) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953559225) (lf 8191120057635816423436) (lf 12953559225) (lf 12953559225)) (lf 130307430383788) (lf 10470088732)) (node (node (lf 125355869642914) (lf 8412724213885960978504) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175328513094792527882) (lf 6494001593950499291158) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1007709) (lf 15436144742))) (node (node (node (lf 40133852274697) (lf 7527109337371195686940) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452263) (lf 972858889278226440) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930377) (lf 7969786166841337839658) (lf 136904298930377) (lf 136904298930377)) (lf 3391803)) (node (node (lf 10403094675) (lf 9150611975841031946284) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 972881979022753800) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 131407277777123) (lf 3252619)) (node (node (lf 6375596059) (lf 123157516910646) (lf 6375596059) (lf 6375596059)) (node (lf 15369576643) (lf 6272568606372032331796) (lf 15369576643) (lf 15369576643)) (lf 202317387923504) (lf 123154362794036)) (node (node (lf 8486322024707295297670) (lf 1008918473831350348) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027432077) (lf 972878684648833046) (lf 14027432077) (lf 14027432077)) (lf 3293443) (lf 94563771711512)))) (node (node (node (node (lf 548875) (lf 12885426200) (lf 548875) (lf 548875)) (node (lf 26941055131661) (lf 868438) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1044926384021225508) (lf 14966972619) (lf 14966972619)) (lf 3260687)) (node (node (lf 112711552966797) (lf 819749693805723692) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995960976) (lf 747687700647411720) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332555800657) (lf 936857586492899398) (lf 53332555800657) (lf 53332555800657)) (lf 3457353)) (node (node (lf 86871553228934) (lf 109956934729780) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576148511) (lf 6272559594774731063308) (lf 34638576148511) (lf 34638576148511)) (lf 9076870067985174806694) (lf 9060401163)) (node (node (lf 15101075601) (lf 126456320278586) (lf 15101075601) (lf 15101075601)) (node (lf 98531217821735768226848774) (lf 7969741118750436147220) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7986798647) (lf 109960223178824))) (node (node (node (lf 1597579) (lf 1026943867054456856) (lf 1597579) (lf 1597579)) (node (lf 130304007577765) (lf 936830094608564244) (lf 130304007577765) (lf 130304007577765)) (node (lf 941365585509941392) (lf 7969930278730879074340) (lf 941365585509941392) (lf 941365585509941392)) (lf 3244315)) (node (node (lf 1302667) (lf 837764094462738476) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 891803990382395400) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181475939) (lf 8191327255104513048646) (lf 7181475939) (lf 7181475939)) (lf 3277145)) (node (node (lf 10671595675) (lf 15033172020) (lf 10671595675) (lf 10671595675)) (node (lf 175926223028272) (lf 6125012663782550487052) (lf 175926223028272) (lf 175926223028272)) (lf 7315742821) (lf 136348502523928)) (node (node (lf 15235080355) (lf 12885770304) (lf 15235080355) (lf 15235080355)) (node (lf 14564270279) (lf 1044949472692011028) (lf 14564270279) (lf 14564270279)) (lf 141303956185305) (lf 136348502523990))) (node (node (node (lf 1220741) (lf 94568469331996) (lf 1220741) (lf 1220741)) (node (lf 7449468971) (lf 891789696731021320) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882121) (lf 999900283486847014) (lf 66526426882121) (lf 66526426882121)) (lf 3440941)) (node (node (lf 5436219409) (lf 112161729380396) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 972874282441244680) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15906676963) (lf 3441003)) (node (node (lf 10537361549) (lf 109963377180726) (lf 10537361549) (lf 10537361549)) (node (lf 17248559289) (lf 936849886958714892) (lf 17248559289) (lf 17248559289)) (lf 7449927759) (lf 819749693805658123)) (node (node (lf 125355869642884) (lf 123158724870216) (lf 125355869642884) (lf 125355869642884)) (node (lf 1679437) (lf 7969741119849947774998) (lf 1679437) (lf 1679437)) (lf 2105533) (lf 16644104312))) (node (node (node (lf 1138699) (lf 8265042150715703230492) (lf 1138699) (lf 1138699)) (node (lf 3288719405) (lf 738672804676943880) (lf 3288719405) (lf 3288719405)) (node (lf 1818778) (lf 909828291610361904) (lf 1818778) (lf 1818778)) (lf 3309887)) (node (node (lf 12013756563) (lf 11543593004) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 936857579513495560) (lf 105015911211163) (lf 105015911211163)) (lf 131407277777095) (lf 3449251)) (node (node (lf 1302683) (lf 12214681654) (lf 1302683) (lf 1302683)) (node (lf 1679561) (lf 7305586274501646270484) (lf 1679561) (lf 1679561)) (lf 1007715) (lf 900819990092513334)) (node (node (lf 3288637449) (lf 9150611993433217990732) (lf 3288637449) (lf 3288637449)) (node (lf 1695823) (lf 7674755344256643710998) (lf 1695823) (lf 1695823)) (lf 3482023) (lf 109955995041816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117002666804314136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532859376786292772) (lf 126458870415456) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040845519) (lf 7674638258362913259556) (lf 16040845519) (lf 16040845519)) (lf 3195157)) (node (node (lf 7527046286980976582794) (lf 94563771777068) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550856883) (lf 855774093314916360) (lf 12550856883) (lf 12550856883)) (node (lf 1585320401323098192) (lf 127556906319946) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3244363)) (node (node (lf 13745439023113) (lf 13422362676) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405495) (lf 7305577262904345001996) (lf 106115691405495) (lf 106115691405495)) (lf 136904835899593) (lf 100064618266648)) (node (node (lf 1008911880251736208) (lf 900825485704495168) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1035937878814244998) (lf 7969786154746709934100) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16577781943) (lf 1035937874518523976))) (node (node (node (lf 7158066364012550996100) (lf 15033171992) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6936768500368374268044) (lf 114361558278224) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 1071984265669754916) (lf 5839151123) (lf 5839151123)) (lf 3490077)) (node (node (lf 1433735) (lf 864785692227010604) (lf 1433735) (lf 1433735)) (node (lf 101717107957927) (lf 127554489204744) (lf 101717107957927) (lf 101717107957927)) (node (lf 15504023779) (lf 1044953874765119568) (lf 15504023779) (lf 15504023779)) (lf 3490145)) (node (node (lf 102815008776339) (lf 868404) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691421873) (lf 7453178237092054122508) (lf 106115691421873) (lf 106115691421873)) (lf 893005) (lf 85770967089180)) (node (node (lf 1351717) (lf 8486421118188385828936) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 1044957169273520148) (lf 14564335817) (lf 14564335817)) (lf 1153058410315186392) (lf 1035951068658057312))) (node (node (node (lf 188423) (lf 1116978477548339228) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 738671705165299720) (lf 11879702699) (lf 11879702699)) (node (lf 53332287234073) (lf 7969885243834116915238) (lf 53332287234073) (lf 53332287234073)) (lf 3375413)) (node (node (lf 1450129) (lf 1116987273641639980) (lf 1450129) (lf 1450129)) (node (lf 12886417590) (lf 108863999754248) (lf 12886417590) (lf 12886417590)) (lf 15638241445) (lf 3309935)) (node (node (lf 103914386186381) (lf 112162400469046) (lf 103914386186381) (lf 103914386186381)) (node (lf 5570617411) (lf 7674755338759085572108) (lf 5570617411) (lf 5570617411)) (lf 16040902830) (lf 94567060389932)) (node (node (lf 6912663591) (lf 126457259802696) (lf 6912663591) (lf 6912663591)) (node (lf 100344827939109294114947084) (lf 7674611229068567592982) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17249018049) (lf 864776894657298456))) (node (node (node (lf 614411) (lf 8486421093999130017820) (lf 614411) (lf 614411)) (node (lf 401453) (lf 101165136265224) (lf 401453) (lf 401453)) (node (lf 6510321741) (lf 127555698294832) (lf 6510321741) (lf 6510321741)) (lf 3473729)) (node (node (lf 29139004497941) (lf 918834384642424884) (lf 29139004497941) (lf 29139004497941)) (node (lf 855787295844155546) (lf 127556905418760) (lf 855787295844155546) (lf 855787295844155546)) (lf 128108608413863) (lf 3187075)) (node (node (lf 10671579287) (lf 105565599039546) (lf 10671579287) (lf 10671579287)) (node (lf 1876173) (lf 8781325800401094754324) (lf 1876173) (lf 1876173)) (lf 2023651) (lf 12214919222)) (node (node (lf 1400875) (lf 13691076684) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 8191327228716233981974) (lf 7449747535) (lf 7449747535)) (lf 3227913) (lf 426008)))) (node (node (node (node (lf 1335429) (lf 1026932871938015256) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 126459138850916) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448841) (lf 891813892295540772) (lf 5436448841) (lf 5436448841)) (lf 3227927)) (node (node (lf 385035) (lf 11543150636) (lf 385035) (lf 385035)) (node (lf 12550824083) (lf 972867685371379720) (lf 12550824083) (lf 12550824083)) (node (lf 15101321425) (lf 999917876880851032) (lf 15101321425) (lf 15101321425)) (lf 3391821)) (node (node (lf 1261056275853262868) (lf 1117004865827602484) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015911309471) (lf 8191020978444014092300) (lf 105015911309471) (lf 105015911309471)) (lf 136355080077512) (lf 109960491499544)) (node (node (lf 2617548835) (lf 112163071557696) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 7969849205141493235732) (lf 48933703852103) (lf 48933703852103)) (lf 1693419988264583256) (lf 112159246434380))) (node (node (node (lf 2483101701) (lf 868376) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 127557845344344) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775721031) (lf 7674638259462424887334) (lf 52232775721031) (lf 52232775721031)) (lf 3309863)) (node (node (lf 1695919) (lf 7527172396562072010796) (lf 1695919) (lf 1695919)) (node (lf 135802102669479) (lf 936842186350477320) (lf 135802102669479) (lf 135802102669479)) (lf 15504007331) (lf 3424613)) (node (node (lf 1286173) (lf 837769593363054646) (lf 1286173) (lf 1286173)) (node (lf 12953575601) (lf 828753600296828940) (lf 12953575601) (lf 12953575601)) (lf 7315497005) (lf 1026906486007955484)) (node (node (lf 55528894341157) (lf 1008916274136924232) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044953874766045382) (lf 828752501456273430) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1153058409375531192) (lf 15033524320))) (node (node (node (lf 1368199) (lf 8264961085922410414108) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 101165002031112) (lf 11745452199) (lf 11745452199)) (node (lf 12691900407449987383320) (lf 8191291208715307974694) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3506485)) (node (node (lf 1543675923) (lf 1008900881645305900) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 122058139484168) (lf 136352328261814) (lf 136352328261814)) (lf 61029808136231) (lf 3457393)) (node (node (lf 846763051944411276) (lf 100062672371766) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1859779) (lf 8781559983183671934988) (lf 1859779) (lf 1859779)) (lf 131407076245678) (lf 102258474123275)) (node (node (lf 819750800901554310) (lf 1026932871938097228) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15906480331) (lf 7969786155846221561878) (lf 15906480331) (lf 15906480331)) (lf 3219847) (lf 94561490010136))) (node (node (node (lf 1663115) (lf 1035913683047989276) (lf 1663115) (lf 1663115)) (node (lf 532529) (lf 972859988789870600) (lf 532529) (lf 532529)) (node (lf 53332690001951) (lf 7969885249331675054128) (lf 53332690001951) (lf 53332690001951)) (lf 3162439)) (node (node (lf 10537312389) (lf 1116992771199516724) (lf 10537312389) (lf 10537312389)) (node (lf 12685107373) (lf 999917870841004040) (lf 12685107373) (lf 12685107373)) (lf 135805726941383) (lf 3416479)) (node (node (lf 14966579351) (lf 109963645616186) (lf 14966579351) (lf 14966579351)) (node (lf 1026932878649868420) (lf 7010501419716539875348) (lf 1026932878649868420) (lf 1026932878649868420)) (lf 991349) (lf 12483354682)) (node (node (lf 102816082665643) (lf 123152416637014) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 7674611231267590848538) (lf 6375989319) (lf 6375989319)) (lf 3195149) (lf 1026920777309929496))))) (node (node (node (node (node (lf 548871) (lf 918839882200645656) (lf 548871) (lf 548871)) (node (lf 837765199679471754) (lf 15301640278) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966989007) (lf 7305658340891777351716) (lf 14966989007) (lf 14966989007)) (lf 3162383)) (node (node (lf 81000834017446539126980612) (lf 126454307012636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564995961004) (lf 891797393312530440) (lf 105564995961004) (lf 105564995961004)) (node (lf 1843297) (lf 1044953872617635888) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 84023517438318590189256710) (lf 1026926274868150324) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 5682263784414951669772) (lf 1564735) (lf 1564735)) (lf 8781695141208057757862) (lf 3383707)) (node (node (lf 12953297041) (lf 12482953274) (lf 12953297041) (lf 12953297041)) (node (lf 56630687883331) (lf 828753600833699860) (lf 56630687883331) (lf 56630687883331)) (lf 8121147479) (lf 12886007872))) (node (node (node (lf 1597575) (lf 7114244120) (lf 1597575) (lf 1597575)) (node (lf 130303739125901) (lf 136354877866086) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573321) (lf 7969849213937586257956) (lf 123709085573321) (lf 123709085573321)) (lf 3490073)) (node (node (lf 1302673) (lf 8412535047308448284716) (lf 1302673) (lf 1302673)) (node (lf 1387172460461588500) (lf 792724797103849480) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 17248821457) (lf 7969930297422576746566) (lf 17248821457) (lf 17248821457)) (lf 3244369)) (node (node (lf 10404224882845128286218) (lf 136347495612468) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 864796144030826654) (lf 6493929530858903093260) (lf 864796144030826654) (lf 864796144030826654)) (lf 109412288167125515646877738) (lf 125353386082328)) (node (node (lf 15235063971) (lf 1026926275271098432) (lf 15235063971) (lf 15235063971)) (node (lf 12101460473106039095304) (lf 7969903248337021779988) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 136905775456473) (lf 123154362794070))) (node (node (node (lf 11074117765) (lf 8412490002516081475612) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 765688905285599240) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348809) (lf 909828290939273254) (lf 53332287348809) (lf 53332287348809)) (lf 3260715)) (node (node (lf 5435957261) (lf 8265060173910305767468) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 891809487940616200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1603345245797105700) (lf 3457383)) (node (node (lf 10478164980977407000588) (lf 7527172402059630149686) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559217) (lf 7453277316283856453644) (lf 12953559217) (lf 12953559217)) (lf 1957999) (lf 10469212171)) (node (node (lf 1026915284114751620) (lf 8486511190180933402696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893214411) (lf 828753600967917590) (lf 13893214411) (lf 13893214411)) (lf 893021) (lf 15435874315))) (node (node (node (lf 4899086345) (lf 8264979100320919928860) (lf 4899086345) (lf 4899086345)) (node (lf 16040583343) (lf 999880487445102600) (lf 16040583343) (lf 16040583343)) (node (lf 136354476007624) (lf 936849888971980842) (lf 136354476007624) (lf 136354476007624)) (lf 3440955)) (node (node (lf 12013707411) (lf 125355869110316) (lf 12013707411) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 999903577189629960) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 128108608643271) (lf 3375481)) (node (node (lf 4228112407) (lf 8486529194683838267446) (lf 4228112407) (lf 4228112407)) (node (lf 1679555) (lf 6493929535256949604372) (lf 1679555) (lf 1679555)) (lf 1007735) (lf 136348502523956)) (node (node (lf 3288653861) (lf 9150593979034708475980) (lf 3288653861) (lf 3288653861)) (node (lf 130306155323533) (lf 999900282413105174) (lf 130306155323533) (lf 130306155323533)) (lf 3318163) (lf 1026915279751708696)))) (node (node (node (node (lf 286739) (lf 918844280247222296) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 16643981398) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 7969759141945038684196) (lf 16040714443) (lf 16040714443)) (lf 3293455)) (node (node (lf 6346382602072256233604) (lf 864785690750517292) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995944592) (lf 765702099425329160) (lf 105564995944592) (lf 105564995944592)) (node (lf 12986944728738600517712) (lf 972886383511928902) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490121)) (node (node (lf 100065692762246) (lf 1008916274136809524) (lf 100065692762246) (lf 100065692762246)) (node (lf 96111964126363120197550110) (lf 6493920523659648335884) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 136904835916005) (lf 94567060045848)) (node (node (lf 105563720745104) (lf 12483117114) (lf 105563720745104) (lf 105563720745104)) (node (lf 98531217821735768159698950) (lf 7969759133148945661972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7986667575) (lf 109960491614280))) (node (node (node (lf 1335443) (lf 1035951066443415576) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 101166076616740) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322190992) (lf 8191291207615796346916) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3277083)) (node (node (lf 1433739) (lf 837764095804915756) (lf 1433739) (lf 1433739)) (node (lf 65424633159703) (lf 936839987327189000) (lf 65424633159703) (lf 65424633159703)) (node (lf 6778806339) (lf 1044953874094030918) (lf 6778806339) (lf 6778806339)) (lf 3277151)) (node (node (lf 102814874558611) (lf 1117018059967332404) (lf 102814874558611) (lf 102814874558611)) (node (lf 21475369022) (lf 6272586616372495335436) (lf 21475369022) (lf 21475369022)) (lf 7315742797) (lf 1105944)) (node (node (lf 12013887651) (lf 136352327729216) (lf 12013887651) (lf 12013887651)) (node (lf 15638012103) (lf 8191327227616722354196) (lf 15638012103) (lf 15638012103)) (lf 141303956185273) (lf 1106006))) (node (node (node (lf 1351813) (lf 918820090991247388) (lf 1351813) (lf 1351813)) (node (lf 4228243495) (lf 936825693675814920) (lf 4228243495) (lf 4228243495)) (node (lf 48934106505241) (lf 127555698212902) (lf 48934106505241) (lf 48934106505241)) (lf 3457325)) (node (node (lf 1187981) (lf 1026915279752052780) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651826838) (lf 999895880608120840) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15369789605) (lf 3457387)) (node (node (lf 12684861595) (lf 918834385313693750) (lf 12684861595) (lf 12684861595)) (node (lf 17248559281) (lf 127555697999884) (lf 17248559281) (lf 17248559281)) (lf 61030076833839) (lf 837764092583575563)) (node (node (lf 1368103) (lf 9150611991234194735176) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 8191102048734865047574) (lf 44535388921869) (lf 44535388921869)) (lf 1941693) (lf 16643981323))) (node (node (node (lf 106507) (lf 8486403079600620503068) (lf 106507) (lf 106507)) (node (lf 4362477615) (lf 747680004065902600) (lf 4362477615) (lf 4362477615)) (node (lf 14899822746) (lf 936849889374634032) (lf 14899822746) (lf 14899822746)) (lf 3350935)) (node (node (lf 801725406134829203) (lf 136350985551916) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 102816351084699) (lf 972886377069330440) (lf 102816351084699) (lf 102816351084699)) (lf 131407277777063) (lf 3473785)) (node (node (lf 1302679) (lf 136351656640566) (lf 1302679) (lf 1302679)) (node (lf 1876169) (lf 7453160227091591118868) (lf 1876169) (lf 1876169)) (lf 1007667) (lf 918834384642424843)) (node (node (lf 162730942447652) (lf 125358016593996) (lf 162730942447652) (lf 162730942447652)) (node (lf 5436465227) (lf 7969903249436533407766) (lf 5436465227) (lf 5436465227)) (lf 3514795) (lf 112155286732824)))) (node (node (node (node (lf 1106053) (lf 13422362648) (lf 1106053) (lf 1106053)) (node (lf 11068532859376786292748) (lf 15033253984) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1712209) (lf 7969786163542802956324) (lf 1712209) (lf 1712209)) (lf 3227925)) (node (node (lf 7527046286980775231620) (lf 1008900880973856812) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388643) (lf 891802890870751240) (lf 12282388643) (lf 12282388643)) (node (lf 123710025179345) (lf 972891881070067792) (lf 123710025179345) (lf 123710025179345)) (lf 3260747)) (node (node (lf 48929945346069) (lf 112155958018100) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691405487) (lf 7453151215494289850380) (lf 106115691405487) (lf 106115691405487)) (lf 136355080093924) (lf 102258473893899)) (node (node (lf 123158188507280) (lf 109964048269376) (lf 123158188507280) (lf 123158188507280)) (node (lf 1035941177416278150) (lf 891813891221798932) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 2039929) (lf 109960223342664))) (node (node (node (lf 1089541) (lf 125351439925272) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 114361558327376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1777813) (lf 828755801064947750) (lf 1777813) (lf 1777813)) (lf 3211559)) (node (node (lf 1695879) (lf 8412580083304722071596) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 792726996127137800) (lf 105015777091751) (lf 105015777091751)) (node (lf 15369789635) (lf 1071984268622544976) (lf 15369789635) (lf 15369789635)) (lf 3514795)) (node (node (lf 12550660251) (lf 16643981364) (lf 12550660251) (lf 12550660251)) (node (lf 12953575613) (lf 8781343810401557757964) (lf 12953575613) (lf 12953575613)) (lf 892973) (lf 819740903148535836)) (node (node (lf 3557138469) (lf 918844282260521032) (lf 3557138469) (lf 3557138469)) (node (lf 15638077641) (lf 6125057705276382412822) (lf 15638077641) (lf 15638077641)) (lf 1153058410315186360) (lf 1117015861950873696))) (node (node (node (lf 319495) (lf 10469408796) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 747678904554258440) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769369) (lf 8191246172719034187814) (lf 66526963769369) (lf 66526963769369)) (lf 3391797)) (node (node (lf 1712273) (lf 11543429164) (lf 1712273) (lf 1712273)) (node (lf 136352328261814) (lf 111063023042568) (lf 136352328261814) (lf 136352328261814)) (lf 15906676901) (lf 3342703)) (node (node (lf 10537312397) (lf 1008906378532274230) (lf 10537312397) (lf 10537312397)) (node (lf 6644359235) (lf 7969903243938975268876) (lf 6644359235) (lf 6644359235)) (lf 131407076245678) (lf 1026915282100977708)) (node (node (lf 88859811120685952352403462) (lf 13422641224) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124504285802504204) (lf 7969759134248457289750) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 17248821441) (lf 900805692213133336))) (node (node (node (lf 1155211) (lf 918820093004709916) (lf 1155211) (lf 1155211)) (node (lf 4362477613) (lf 855766396733407240) (lf 4362477613) (lf 4362477613)) (node (lf 6510321693) (lf 1071957878195994672) (lf 6510321693) (lf 6510321693)) (lf 3506497)) (node (node (lf 29138736029701) (lf 100061329932340) (lf 29138736029701) (lf 29138736029701)) (node (lf 846779546229620890) (lf 972891874627551240) (lf 846779546229620890) (lf 846779546229620890)) (lf 131407143526599) (lf 3219847)) (node (node (lf 12819095707) (lf 7527172404258653405242) (lf 12819095707) (lf 12819095707)) (node (lf 1679493) (lf 6125057704176870785044) (lf 1679493) (lf 1679493)) (lf 2023603) (lf 864793387331960843)) (node (node (lf 58827831877675) (lf 136353133035596) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 8781623039076013375510) (lf 5302214727) (lf 5302214727)) (lf 3260681) (lf 900819985864507416)))) (node (node (node (node (lf 1597573) (lf 13690830872) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 1117018059967381604) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223437) (lf 936849888569327652) (lf 6510223437) (lf 6510223437)) (lf 3277079)) (node (node (lf 385031) (lf 7379517379178834346028) (lf 385031) (lf 385031)) (node (lf 837769598262853778) (lf 999889283538255880) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 17248821471) (lf 127557845844056) (lf 17248821471) (lf 17248821471)) (lf 3457357)) (node (node (lf 1261056275853246472) (lf 13690830900) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 7084410014100092207262) (lf 1044916486805815308) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 61030076604459) (lf 112155286503435)) (node (node (lf 2886000675) (lf 1026926274868330560) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 7674737328758622568468) (lf 44535120453641) (lf 44535120453641)) (lf 206716307144792) (lf 112155958018059))) (node (node (node (lf 1409392645) (lf 16643981336) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488437388) (lf 666609712007053320) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232775720983) (lf 7969786164642314584102) (lf 52232775720983) (lf 52232775720983)) (lf 3408169)) (node (node (lf 7600842271574581133446) (lf 900814489246040108) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642841255) (lf 972870983906312200) (lf 105015642841255) (lf 105015642841255)) (lf 1035953273856082082) (lf 3457381)) (node (node (lf 15944730714125) (lf 9150422830154240180278) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744817) (lf 7305676342096147333132) (lf 141300197744817) (lf 141300197744817)) (lf 15906676941) (lf 1026906483658555403)) (node (node (lf 125905692565667) (lf 1026930672914841672) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 7674584207470803320854) (lf 1663051) (lf 1663051)) (lf 1007723) (lf 125351439925259))) (node (node (node (lf 1630343) (lf 9150404801462079504412) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 855765297221763080) (lf 12819226795) (lf 12819226795)) (node (lf 15101272265) (lf 1044949473899970598) (lf 15101272265) (lf 15101272265)) (lf 3522869)) (node (node (lf 1812111379) (lf 123156845821996) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 15570763784) (lf 16644571321) (lf 16644571321)) (lf 13208400242012121219142) (lf 3482023)) (node (node (lf 1302559) (lf 12214517814) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 1071984264059142156) (lf 13624729795) (lf 13624729795)) (lf 7449747505) (lf 105557411659787)) (node (node (lf 1035923583015338118) (lf 1035940071327055948) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980237) (lf 855785094336987158) (lf 13758980237) (lf 13758980237)) (lf 3227907) (lf 864785690750451736))) (node (node (node (lf 1155085) (lf 10469687324) (lf 1155085) (lf 1155085)) (node (lf 401425) (lf 999881586956746760) (lf 401425) (lf 401425)) (node (lf 1576312652513787934) (lf 8191246178216592326704) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3211591)) (node (node (lf 85771907383428) (lf 12214255668) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685107357) (lf 127557845057544) (lf 12685107357) (lf 12685107357)) (lf 135805726941351) (lf 3441021)) (node (node (lf 14966841503) (lf 8265060181606887161914) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 7305649324896429572116) (lf 1630279) (lf 1630279)) (lf 958565) (lf 12482723851)) (node (node (lf 102815948431523) (lf 1117015860944044118) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 936849887898239002) (lf 7449731143) (lf 7449731143)) (lf 3244301) (lf 100062672109592))))))
set_option maxRecDepth 524288 in
private def p23946 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a3636f868c8d7f1b7c35f45738e0e15ca364c7070d911b0e38386c28cdf19bc36b46a98cde1aa2358c6b10da91abe36986ae8d5b1b4c35645db8dee176a2e4c7050b911bfe38185c88df71bec2e446e38e0217222f4c6ff0b9115ce3718572802b17a400a45e18bc200522efc5df0029176e2ed80149bab0b8c0b1824b061d34be07080551a5d356e02e8d5a9a9316046a44d258b223492685c07b1a15339e06b8ce6812f01dc04b409380ee024a0eec05d03b90f2e03e83ca83cb01740f241e180ba07820efc05d03bd078e02e81e2840f01ec103420180f60802101c07b0405081603d820499a301ec668439380be0e4a089c05b0225024603b8090811f01dc047409580ee0252086c05b021904ee03c813a872b017c1ca439780be0e5a675c35f19d5330602e8cc08c2b17cc37b861501f1374e29f85d09ba30f942164dcf8cb6193e36f864e9b9b0d342e8853f038d336606780770122023c0c78cd90a860c0411b4dcb82de044266cc0cf00ee02440478191031e150c1188cd89b93150c11b4dc78bae0c046644dc582e612640c84dc38932064a1ccc05f0731370624c8dbf82e612126dec0d7085919b6358866c8d3319bc34c46298dea18a26ddc06f018a084402080829b7308f4068828c9b6f01e40bc8dae86230cac1884db582de02fa6d9c1a103911836208850c814318340504db18a9225b26d7c0d9080e02fa6c4c0151b1217fa69ecd3d010d36b612d828c9b5701cc6a14da98cfa17c22f5c05300ea17ac6c94da78cf619e41994da58c5619fa1e2c35307891a4e37b86929b4701ec12a80be9b43035405f4d9f81aa064269bc0a11a6e041a6cec05d04ae02fa6ccc16300e236626cdc0ab017a0a226ccc0e1055a350a6cbc039010d3656055828c9b270fbc0298353073e0e2a6c8c40f0ab1363e06780be9b1b09842ac4d8b894610c2308c6110141362637285de9b0f029c05c8288878b147c1e246078c0e02826c2c1a3047d360e02580fe9b030c24402455d89b615726bfc0bb017213bc2ae4d7d84120a122eec015014217742ed46498d6219226bdc0e31af5043e02d810e9af7016c0be810c9af3068c11d4d7781c635d2189c2e3062535d602d816f02191a1e33786869a7b34f40504d738346070a304c6090141178e17180a10bc6048a6b8c0530186020c0358d6f8bea17fa0fcc2e303f11b7602e86dc9acf02e46b34d6d80e607e26b5c273066535a611b823d01a234fa332c6fd0cc9186630c86f50c2603e26b3c0a70519359626a81c89ac70d241654d618b660b7a6afc0d505191816354866f0c090e4602f840506b20e42301c6490d62180a69fc257051908ae03b80d1045634fa6aec6eb0ce5179632480150d6217926adc25703b935662cd8d578b921ba437e86fa9aab196c320c6df0c81354e02d80e3021d1b7612b86dc9aa3143c26c4d4f876210b26a6c27d06591bae37686ea8c1f183c0504d4b8b020a4c1514d4985260a82194c177065134ae0678d2a9a8f099c2ac4d45833e13740eb46398dca18e22fac6e50be9044602d81109a8701540508d370215198e38386629a8316041508d210b3517f637b85fc8c7b15cc31e86b89a7f011c04746458dee191269ec6070dea17ea2f5c687014217ac308460b8c160282340c6e50d0134ee0ab818e9a730d4c221838e9a6b34d4050461d8dca187269bc61d0dca182a69ac60d09e20412695c07702ae34aa699c6f50c3118be369862e9a6306ec4fc4d2f82c20412315c6f70c5519f637a867c8bc718ac2eec6f70c11001e092862b0c5e17742f186090d2e028400383c08c770cf4192461f8c3e1b4c31d4d2d8dee185231ec7070dc5179e2f3863c8d971bf436541cd8c7a02842f3860e838b071400e81cc9a57011404746dd834207722f6c5ed0db934a602f83590729349e00f803303851be637c85c8864710442544321864602e41904d159a2a198a0d6c1ab035a15ea692c4631a47144c2da449188ee1242690c6e90caf1bf432b4d1f8b26175416985b88bdf1ad42f78677065d347667680349a37111421c4d198346011c0e346618e0e198268bc0bd09093456383865499df0a8c32cc5c919de1962313c5ef0c4d344e034844f14f9344617982f50536080a687c6ed0cb134360178031097d342e12e82028d6711842e985b4891f166424784338dd61bb43594429885202ac21941a5834a068c17b4d0985e60bdc03d81a304be080a683c0e301fd34162e985bc9a0703fc01781c89a030bf417b4cff8602174267ec0ab0176064267dc39d15e533e602f839099ef1a0c278c6d30c3d139e27384f10af533d605880b7006933ce299857f099233c62e486bd19df1bb437f4ced834a069c2bd4ceb80be102c1c84ce980be16d42c88398833316442dd41938332029c0c94ce7893a101c2184ce58a3a14642c8857a99c703541a4828c99c3096c2ad4cdf894e174266ec49b0ba1336e0b9818f032233662eb85d099af101402f83ab06b20e4a66ac3050ba1334e18185d099a306a41004ccf8afa166c2628ccd8dd21aee37e86ba9997172432786df0e0133262a185d08b3b15f42c384510b39331e2be84530b3d33162be85890b39330e29b82770ac933060d4825d03c90f4e29a847507a532fe65f894908a6255a65fc449089a252a65ec2770a6e08522ccc57d0b31279e20e842113cd) (q (ReplayFast.packedGroup 6 0x2af6104820d04062af277cc2ff0ba1180e12186029def0584070810a9deb01540b4860e9de7039c778c01d01fd3bbe12481d682a7054c72d4eed821a0b42731c2fb1cc500ae02e81df005602fa775c6e90d76130a67fc5d719fd3ba625684c29dcf3b9c35f84c50ad215c42cd8d2105493b9e32d86ef054a15ac2cd425f82e2097a772c6d90ac91a8629e80810dc61a7c1eb43d388ea1a841e94373860a150c046823a86cb0d941b980349dc7012404b4ec18b023b02770cc37188e147c6284edf8b223b762ea85b69db717a468782a09db32f6461c82ad18d13b5e23085b89dab09243034ed385463b4632f86f30b313b3e2a085d09d9b14ac6ac4ecb898a3b2635f865a9d8f0a4407a82a29d8b0a441514ec380ee01e40ae4ec18cb2352275fc0b1015a01f403c848508dd3af637486571a913aee2c48d598afa356275cc07d00f211c275bc34904691396272857a9d6b17b42b04eb38dc61afc2614eb18d9e148a757c23b015e028c1464ead9c6a148a755c5c10d553a7e32f8e9e9d5310c41f54ea7852633ba752c03900d635bc36a4ea3815e028c1444ea18bda1b8a74fc6f30b353a7612e81a903bd3a6e12b8e949d33012404941af835e06c42bd4e9780e6090c3074e958342077a749c0a7085d3a461a482849d1f03540b880be9d1b0f742e84e8b86920a1a744c0d502e602fa743c413072d3a1612a82889d0710142164e818346080263cc349067631e273fc0e102c20154304860b1a86176c31c838703ad39f62998e609cf71324714cccd0b352fde25684c4976738a42914b758ac62dbe2f686ee96cb2dbc5b2811502362fdc28f8bd696cb2ecc08c8b650a3e2dd25d9cb8f0a3e2eca73ccb1b02322c1273bc0d7019e2c6273ac039079e0212301c20d0106180c6b64e7382c2038409146ff8d6a1bfa12fc07b04be02fa738c0dd01c22c1a69bc0551a6d39be0278d649cdb12ec735c5950af539a60ba80e90225399e0bb82ed04be0c7a147c22f01a2024a143c28f01520a1a732cd0f0ce5398e18a829505e1398625584c49cbf1b0c35c4e5d8baa174272dc0e50275396612f83269caf118421c4e55882a156a729c0d3085d394635b86cc9c9f16043714e4d8dc617b42b24e4b8a5a38aa37cc08d02660572292c5310df21b242924e498bae12a2723c6e30d9e149a722c6671a1e352a721c41f0a6a0f5225bc4b9096e00d20a2c47702893906099846c9c7f16646aecd5d065d38f60c48183017d38ee13b82169c730bf42e84e378ca6086271ac6cf0dc538ce2e485670b3138c617d85d09c5f0a4c1734e2d8346080a712c07500de3892715c07500e6388a714c6eb0d99389e6ab85989c4b107c1ea414580e201bc0a24e23895a149a194c25f05da0ca26c7c0771b1d388600d81c29c3f0d641d68cf89c3b01240484e1b8096072267bc05508860fe467b810a9c3310242ab4e1782ea03a409d4e15815602a42ac4e1381ca05b40a5813a9c230a2405e842c9a7703545d38d3a97df05ec08644fd880e121227bc4f709fa15ea5d3cd2b045e0d3a5b7cb6f022a046c5f74b6f96de04645d345e380e6092c2f14e0f894610a2706ce0d069f0d3c1a385d09c1b056c66f828d051e02f4046842e87cf08bc1f34e0b84b2035419e82849c1303641464dfb81aa37ea703c02f01fd38161a185d09c070aa40884df7864a0c9c17f8df69b6b016c6da4e018172063a6ffc2591abd37f606a842c9bf70cf41464df985c6058c0914df7852a0bda6fac33904b20a326f9c319017d37c612c817f1b5d37be086803119f137b620883989bd710441cb4de986b2379e2088cf89bcb0df401981c89bc7101467c4de18542195c338832c8bc3041c27885e09bbf10142154ddd8b661472119c0a9014e0c92118c233046217426edc35919f13766019837c9baf110c0854d99892e10c26cbc1a5038535c61ac83989a8b00940e14d3d85c20c7a69ccced0395340e66f819687cf0f9c049423982e2063a11ac2390b9e08d267dc5330d55336602380cf04621c1e0ad808e8e0b33c426247038bfe185c07c47018b9219e4197435d86ba15ea37ec04704660fa404946fb82ca181a350c6a10dfd1bde071810c859f01140ab8cd8858f0b1c2bb82ce800f01d400346f580de34f22f5c3f70bd507e603981f8878b01d41e246ed849e3662372c0591a890fe61fc8d388dbf01bc6b846d78096340a36ac06f1b2d1b4e02581c28d7b0e8c67d406b80a601aa292c5bf0a49149e2df85268a4716fc29145218b7e1482263c57f098d048e0388122810f01bc04341fb80e607ea092c071024904a60388128871701641c5408380de020a1e1c07507850e2602c8388871f01641c7438d80b20e32093c071024d075e02b81d682170154085410780aa041a084c0550211041602a8104878301d41e0408580de02121e9c41f07a50a962c082a48547160415142a78b020a9a150c5810541166e2be859a85cb170417242e78b820b9a2cfc57d0b3d13262bf84c8898715fc26144c58afe1312345c6ed0d151ade37686bc8d571bf437d469d8dfa1a72325c6fd0c95177e37285de8d231b9435546178dca185a303c6f50c0d19ee37a86908cf319ec33c465f8cf6197a329c67b0ca5190e33d86428d6b1adc35a46a18d6e1a82347c6b70d1d18d635b86348d9f1b7c36746c78dbe1b1a34fc6df0d3d) (ReplayFast.packedGroup 6 0x17c02e802518a62bb421b8b7e974711343d34b8195de2dfe1ab8f3103d2125a533c05f00ba31547968c52892f30ac1d18c2886af32ac1d18cae855f0d5c157805f14c230b424b4357855e017c5308357173e0e8c5d0849917451b9e26a81e916fd0d5e02f82af174612741aac39b1dfd0abe1cd80b7014a0abc1cf83a106aa2ec45d68d9917690d56157839b06aa3bfc1cf8356892f01a4392435786ae3c245c0435780ba07a45c54355855e0e841cf835506ae12645d44357892e10e21aacbaf09462eaa157ca6707363d0c38d879108ce2992155c4dd04a2182c340838f00220d5c1aa8d43055e0aac2cc85730dcd3d0e24c849d1e8329941ce8a629e7f10c45314f3d8d061a04278860b0012041a616c48718593b7618180fe985b1c6c76e8c2c9e77196c32081f0985b1c6c2108c2d073602dc052843108ce2bda79cc4ad0a5a131279bc59f0e593cd625a84d88d1f1a3c3784f29816a029428e8541051130b66168f2387361c6c2334f178d2618da616cf2907423c8c78b8421073602dc052805d004a10c462d8f3103d230b2798c4d51c353ca638d8edd08420e6c05b80a500be3cc2791cf231e513cc62188ca69e530e6c38d8edd00be1c6c2338cae9e470e8478b8421073602dc0528437086232d278bc421073602dc0528f171e4310c45d6450b8cae0a9a283c50b0aea141a78bc42107363bfc78b871b0a393c5e02e8b8b09aa07a45c04f0f993e0e846494f0b9e1a3c3a784c4d51e053b7622984470f5934961a983c098bf1ba4618c65705412fd60dd8d4897a306f429d84c88f6b1c0c042470b80de01d43858a4b07be2b5a3b9c4210ee51c6e059871b1e511d9602d8a808e53017c1c28af28e371d843b2872908c62b9c38d47618eca1d842d98729016e02cc23184850f323c5c1cf8adc8ec31d943ca84630ec11e562c982d31db91d863b287290ec21e545e1839f00ba2ad42d58017004a1ed478481c91542079c1a48ad08f6b2f0c02e839f0f6a2ad25e1c05f00d22bca3cac7291e463c5c3b6c39f16011d863b6805b18be01743b08bd08f1b3b3c0e447618ec2016c00b802503aa1e542c88f090f2607240dd8bc28ecb1ca420b805f00b61d947988f2b1a3e30c41de871b0eda3c8c3c6810317e930c67958d1f1e621d94394805d00b630c438d876d1e423c2c62f8bcc98633cac68f87650a2a144c7908d2518613c867958f350eca017400b80251e42072479b8c0b069207b461f4f3783d207ac1a48c169e6b1d947918afc9e631d943948f231e613cce13e8acc9e63017c57e839f19592b9e21087248ecb3cac68f8729082e017c57385910f220ef42d487651e423492573cd1f0baa16d43c88ae70ec937861488de09e5f09f41994f0b8a1e3c2c3dac4210f692ede2208bb69877017c02e8aad180f301c0f68c3a9e5b017c02e839d07462ab2793c05d155e30240f68c3c9e2706ec7894f0b8a1e14547854f2583ce07a45664f139cfa32e676482a0990b295408b8a6c98c307ac08d8b78986729cc08b8a5a98631c4c02e8017004a072439381bb18152f9e02e805b17ce29bc08d8b6297cf017408c811714ad1ece02e805b17cd1d9602f805d00b6005c01287910a2a072461887650e261c9c0dd8bb70882301a3b2c017004a072402e805b08961dcc3b287b3020606ec5db4c31802e00940e4805d00b61c843b187a903762f9e5468119176d2b9e2898f131e491e4657387910f4e11543c647918896113c3c84ae78e4a1c6c22387208e533c8c618805d002e00945738a7f0e5231840f48cb91866072428a8bf0979f382464247299e56017402d8729179e30c45738a7f17ce17541698f130b2216d42898bf09e27349422587b58ee607543da4d259e261c52394cc3115ce29fc5f3805f00ba110408c8c571e4e175416987250e2a111c0ea871b1a4a1ca2793c05f15ce11046548c3114fe017402f8c57016a07ac63fce0918fd29fe02f805b15fa29fc2208af095cf30c45f38f271e5a3cac3b8c2d30ee20cec5734f2d98622f9c793805f016e02d402e8f2b05a61c843b8806903aa1e343d585910a263c62795c0b31e5302940cb4f2780b601746308ab3179e04643904c9184fa1e125f3cc311e462f9a5f8c05b00be02dc052843119662fc465483a118e711043c64be780b6017c02e8c9d193232445f38c4d088231cc2c885931e4b1eac0ea877098e7327402f8c9100b62f9c22080b50b7217543c28e0904fa31ca791c0b701661212790c0b70166016c7908f23023212145f34f23816e02cc2428c9c9e4302dc059848515b930c605b80b3090a30c278fc1d70c3e042a780c11517c530c6231872f0166029478085b30b56065c1698eff18613c062318f009e3b02cc0528f1b832e0c0c0c84ae780b629fc1568ae69e3315642854f1780be324278ac5430395317e081878c9863005c0128c3103923c2457d805d00d21db43ca81d518bd3c4e0ea87289e2302d4052828c8eaf06dc0dd87569863017457d8c5f03d230c2787c05d155230e40f68c049e1b07ac0f48c109e171db40ea87949e13017c02e8f07896a1422782c1eb18d53c0e00b802503913c0664c8eff816e02942184efd852a3bee17e82f282eb05d4086463188260e4a301c0bb0156065a001c1ad03b90006171820d0006048c000800f0c05000e318862f0c9218040fc80030105))) (q (ReplayFast.packedGroup 6 0x17402f8aad00b629e405980a51b8a063c0c88af106920cec2518169158e2b8c5768245019a0ab41f9870d1a851b9e02f805b14f2045c390410180ca0404145c0f10871040602f87b715da1e4402d8a7915aa0e6c01380170e5e040c08084a509322bc42308a2b0ba20a2c2a1854106f90a2e1f9805d00be2ab405a80a514c61b9c122824f158e31e414546e794ce017402f8aad016a0144012860b0c721ca43734a67816a017c01280730dcd298e05a80a500be03347488ac68e53067c124839b03ae136c28d872894a73b542fd4a2d8ba228ae1a282de8f6f1e4402f805b14f212742518af1087e2bba3c8c05f15aa017c1cd879115de119c2d98eff15da2f0c57346e784062aea167cd3b1a56089c1674497848a092455b42af8422021a155c6ef0b3d054e221872080cb0abc1cd80b7014a1b9c3db843700ca054c1cf8bad094610aa0a9c43714d1019615784970b660e6c3db843702a61b9c1fe8445016e029402e805b00a2294c1cf842d16e22e2c5168a2b02d2110c3ce870d0f5a1c842cf80650a6a1bbc1558eb494a70abc3db84370dce054c02d8a5308861e741cd80b7014a10b420e8a628f6f0abc21b82af0f6e299c55284a317592a960a986e7055e125c3db8a67154a110c22285b315f20ea434686ef0b3e1eb257cc2af092e1edc533839b0b662e042518af917252a9602d84a316e1299e3db849707360abc5338aa507363bfc2d98af917262e067948f1116db0d2c7024af980ba07ac5c54aa5816e02947904a67816e029479f47b786ea1b9c1cf849714d20abc2d98b808dcf125c15787b700be29845d285b300ba2e241cd86e70a39293e1a2814f031d1ede21b82ae86ab128c1aa468f8d1e0e923d3c65f054d125e24b839b055e129e05b80a51b15125e157805f086e29745cb839f17310d0e2c38598855f054c02e8025055e1edc3b88343092e1e9c2538a4f159a2ac479881e71539293e3d384a708f60e6c21e8a4f0f211e9e02f847b00b62bb45778a7915e6122c21f87a7149f12a42d787ad08b21c8224bc05f149e299c24b83a303d631ea24bc05f06ae299c0128c7d1e62079c24b47b78736016c552835515f20e845b687b716e52db60a98ba915f3054c02f805d00b62db462a8af917912db61aa839b00be016c5d587b716d92eae0a982af00be2eac63e8af9887e1eba3dbcaf90f6d2eae0f58aa49743166c69082a2954b0e6c5d08acb06aa008c00b8aa519bd2ea622187ae97430abc0a9839b00be016c52d8a6114ba294c2218acb192202dc0528431173f175c1a285d0960310c467f82888687017c1a18b0117420e8c5cf4b0187420e7c5d4434380be3d0453042af855e2c043b883431e212c062e780b5069e3822157c39b016e0294157877108621ede5658cde8ee3017c3b887b707420e7c64b47b7991e0e8c64644a789362bfc1ce8afa855f054c157834b1e210abe23d839b055d126e1d0839f19690abe2e880b7016a02cc0528349032e12a46fe85430515054e05a82af0f6e2eac0a984a7073e0e84580849b19c6325a24dc39b093602d40528023002e2b2c2e88bcf1dba0a2a580c2af0f6e2eac0a984a715f22c025e7c023002e0c1407f4bb58a7606f41538bb19d921322580c49b149e0e6c56585d0949f0e841cf805d18b607ac64144a7855e1edc5d581530936017c01284a706ae299c52783a31e6207a46144a4f94ce017c1ab839b016a016c0288027002e00946478beb194e032c7988c2b15f200f42e884d119c60df463e83cd1d1a150c1f48245194a2d4c1f78a4e894f1edc1578bab02a612742534acb816e02945d8475584d207ac61d44a789360e6c05b80a500be32b41d18ca915f22ed224dc0b500be175c25387551596126c63f4acb80be3c4463d83a318f91d562eb80b5073e0e843aa849b1e22320a3aacbcf1965129e3aa839f0742127c2538cb28eab017c02e81eb18ae126c533415397561edc157839b00be00940a987710eaa299c5798f31152e2b2c2eb8f1115d7079c5634acb80be00947988a9700b629e457680b500a2009c00b8af90ba21344671837d158e0f3474683e90a8603341228aeb149a0fbc0208a4f84221c3e38786f48eab1dc405a805d004a293c5588aff1e622a7467181e715991c3e38781010ea9293e3b8839b00ba016c012839d155e29ec57d84411e622a6c52785d71e222af60f38aca949f02d40138017004a2be42e884d119c60df456583e90a861d5455e8a4e95f3008c00b8aa582b203fa3b8c05f15aa2b6c1ce8ad882a70e6c05b80a5085a0abc3db8bab0ee20f8c66e8023002e2be415787b717561dc41ec83e302a5090e02e824504862a9257ec0b5004a08241008a7f1486082c5234af985fe03fa0a9c15319b929fe1068211151d054e059815308e11dc61cd80b7016a029402f802515fa2b745788a7f073a2be45808f310ee2172c2e685d71c121e142168acf07ca09dc11f87548ee3017c5788afd073a2be453f805d15660e6c05b80b3014a1c8422c87ad0ee2063c0ac8bb58ba22ec61f1842c975f04cc14a82f2975710dc15747b79e461eda5bfc1e9183d1ede5bf839b016e02cc3db839f090a2fc23dbc0b701661edc2428afc97030e6c28e4b7f855e017c0128b7f082e10dc53387b717012dfe15780b7014a0e6c2188b7e974715ac15147b7985a1c6c5d187b696ff) (q (ReplayFast.packedGroup 6 0x15bc2e44a2d8a521d643d6ce2b095a1b3435b87728f0b0a541644773837613123b8c1b90a7639823b6c25703c51d960dc853b03e2398435d863e8ec300bc00d81c88e0f033c3834755856a07820cac34903291cee0d081e08e4b14cc261470f8af21422384c56516de167a37fc19f1ddd1bb64ea854913ad1af62ca84b50a05126e17b821d1a110d5e1ab8afb0d7a2bfa1abc49b06ad1b9e10e84d50c3b068c0e3455582f2396a2a9c0c707ea1bd2253c57b06ba125e25e8034892713b431844338352342a1a6cc0703d61bb2198c553017a1552121c25703bd054e0c88cff031d04062c284ab1dd6166a032c33100b601940a9810100ba090c1a68a6f1e560d243b28a731e120d560f38a6c869b0e6c05b80a508620e6c1cf805b00ba2f2c5f98f090b662e045df81e717b5090e25180650486016c3b2834d1e1229b21a6c05b00ca090c1cd81530eca16cc5c08a7300ba079c53742438202019402d839f17e6016c02e8bcb1e1207a45df40cd829a0242032c1530662090c2d980cd073611140808065094e3c241aa803b022a124c1a684331e6d124e08a805d09321c842218c5d03d230ba1aac39b02a6090c19880cd094e3c2454d805d155e16cc5c08abc869b111406e83550e49090e066839b066201943978115094e2bea066c101073e0e6c0a98243019a029401380171e563c741a6849306fa1744268854101262942249c34900ba005c01285d107d2150c5228a491b9a079c52140cd848604041cf839b0662054c03284a5092603345288a4d07d2062c3aa40cd8b663c2406684d10a3903362d983f10166029402e85d10dfe0d140c78755060a0bfc0a78a451486292416c8afd1482010c0ce80cd048a0aa43848e7e89270cc4252839b02020e7c013801706fa118424b849314a1125e0528017149a024c0c585410ea9124e198839b004e005c1be815302020e7c02e8f0909a2174437f83450eaa291452181e71491090e080833100ca03740a9803f0c3a1cec230839b004e005c252849904860df424984d11459124e1cf8af50eda0f3c221879c84871264063807f00de0fc41cf8417016a01740288025079a0fac2a1820304862ad457a8ac10eda0d4c12486e702d21822121c06f016a01740288f0919c6090c5538acf15922adc24b816906a6124a121c051048629fc387473b8736009c00b80251e563c741a683490ba21cec1be85431b9a37741cf805d0e151cee1cf805d09a2135c385cab515a2079c550461d82a618743858f1d0ba20d361a68f2a8e1702dc01383dd07951876032810102a60cc4063803f073e037405b802708c21c2c24c876d088618741e5470b86620194080815308c2031c01f839f0736037402e8f09094a126438583dd0c3a1bfc2218acf1566079c54f470b804e02cc052801706fa13442368a4f0ba11bfe5b682de8c3b0f3405980a5094a12647468345031e04f40a7808505b217fc154861d1dee042c0b48a8a8c331bfc24a44938dce18221aac493092a1c3423b861886630a2c032415380ca054c1988355022a045c56d43558662040402d8a7507422f92198c06502a604041cd805b066229d41cf84a71e010cc6032815302020e6c05980a5022a0cc42218add0932065c3b0846686631dcc0a98065022a04041cd80b3014a129c56c83f115be0cc4795818f094a126456e816906aa0f34385873b0ba21344230851c8e7704f402e8aa9016a0144012815b060a0bfc5258201018e02145298ab886ab12642528027002e0df426885d1029e11b2198c05d02a6019408a8aa90736129c56c83311526067456f8773004e005c39d877106fa13441aa473b82a601940c5873b01ea1d8a3b8c15300ca04541e6870b01ba040405980a500a2064409e835507d20f745258ad7018e02141a98d888663054c03281150ee2292c037877300ba2aa42228101073602cc0528051004e005c1f88adf018e13541be83cd14c63cac0c7849908c204f456e87850f5a02140b4859f0bf61bcc3038679048a093c1984a63802e0e6c013815300ca045456f84d506fa009478a8355002e009467f81ca86ab01740a98065022a2aa402d8f1d06aa17423b8c05d02a6019408a8aa9073602cc052805b0ee11dce02e815300ca0454554839b0166029402d803f0086292c549877199b2298c37e85d115b212940cb835586820b1c56982ad0ee5054e1aa805b14ea04040a9835514ce2b643b88add093210843dc4a67873602dc052843106aa0404251849d15b62b7421e872094c702dc0528dd086ab04041cf805d06aa312464d81e91e12307a1aac39b06aa298c7848f0a94c72b2c05b80b5014a2c0470447b787b210b21aac05f06aa3c3a386c1690886041a080c05f0e1a324c02f870d020201746228017004a07a46b28c1c8f230dd428c470d82021e443db8f090e19293605980a5002e063c0c8808f145702441f48cfe820b05a408247b78f22017c02e8c5903d632023c8c3491e211d5605980a51e56063c252872982b61742386c75500be30ec376c1e91825106600b8d448203017c0328ad502021062373c073033e176a20cc05f0dce2bbc02d8a7901ba0e6c39484191dfe2bb220ccf2b00be016c53c833b15c6059c02e8aad06922b1c12282ad0e1a033420c8d430dda01bc543814d14991ca602f86e715de016c53c846101ba1c340c582de8e1b) (ReplayFast.packedGroup 6 0x113450647e18fc222fc22c87e48fc3113422887e09efb2ec41504f7b831634421e4c37702660f227bcc51d193d3dde0de88ec8ea701943a94f759e9a328a7b9cc71192e157c65043c99d720f242384521895a14827b8c10317c93dbe12c83269edb16542824f6b893e39027b4c0691539137e2a484de9a4716442e984651a453d9e5038a4f8afa293a7b2c1bd18ae3ce27b1c367006937366e684c4892f12ec24b4f6188a220d2155c2ab098932e665c8f389a1f17a435b8d0f1ebf0a842b884c48e030c1c3804f5d8c9619c27adc27503e523ae29d852d11d53d6633d85fa85571afc1554187830e02fa6c4c2951b121e127abc1bd1ea53d5625681bd05220a8432d86bf055d3d4e0dd889c9ea304545ee4f4f8ce235aa5fbc1bb17ed3d362a489329a2304cc17f8e4108e2344477f48838a56220a656c5bf19590f261e4829c97ef31e47648bf69e9706f4758ccb917ed1d960ea87648dc71b8c2568eb09e93195c3124f47896616342a481d509c127ae0998470919323244f54f4584ca000a7a1c27d0e113d0663e85c89e7f09d42b14f3784ea1c22735ce6b00920572796c4331e530adc1784f239dfe11c272cc2f71cb20bca790c2770ac533c61488cf105413c762df8a2898bf10341e5491b852233ba44ccc5f12362262735c15d019e024a719c4b51cd5389e719865f054215bc2b58e2691bb23742978531118d23764f2853d11b93c562b782a097672ecc2cd432d84e60cb2688c0ad1a213aa603b807d014602c4754402180f200847764f0f853a0bc2785ccf90a0d3c2620f842112153c06224890c8a4712cc2a485229dff10342424ef785fe3b6c0b882f29ddf2944531c57d14c5246e29e891a9ddb0bcc17a807b05393bae03c807b05e93b9e05180ad032d3b7676e845108b226f276ec811089a208214ec29b053a00d2677c58119dd3b6e0ae80cf032d38ce3798e329dab034c2184eb584aa080a753c5870b12255a748c375145938962958e249d1f112422989c29d1b107c30c4e838a1e16ea465c52b119539fe18a82951dd939960db82a09c8f1b6c375859a9c6f14242828e35882633e2688c0b902fe344268ac1f51a2938ae2c4859a9c5306dc63c4c2f8b1230ba199c671066531ee731831518f5389629b88ec919714d429b88ca9c4716244b64e0588922832571cae30ace15bc7694ddd999e1ba42b88c309ba306f429b8e7b17a237362b58cb8811f01140474b6f96de167a441c8ed0a762882424c8830a7621226ccc069023d362621982f095c715f45714d65989207ac56c4d458b0a161c5054d3b8afa389a68ac30705e9344e35b84c4999b33342cc4d0b887234261ad8cf7809a0df2678c1b711bd2b8e61785e90ad62b8a423c52d0a62211a66ececb054d33661458ec4910333644f484791101336623a847710f1214e509847513dd213e427891908f2214a427c47508ee213a668c2950b2615ea662c52d1c523ba2659c269066532be0dd8de0995b33c47744ca98cbe32a2339c6b70ce532a62b582a0994f033c0474ca58b023b6a648c4ab0b0a333a2b9c2910b1a15ca640cec9054d31fe14a8595059931f633c8d6a985730ac6624c7b88661e1263cc29105411e9e3d385c8919314b44644c5f8a6214bc4494c5d85f60a5418a82f293d727ac29d8539119527ae471853d13d52326298852f11913166023809098af3b241524c538b0e21fa61dc539020130be2c08e26985b0d7c20583ca98570a4462f4c298b221432603c07d08720d6c07d803497e7161c2c4895e97e301f41ad8034938b2fc44e2845910592fc6229845710252fae1808e5c97b7039407f4bcf80ca1e623cbc0650f2d293e2c38a4e979704847174bc385220a925dfc5d30ba12eb62c38a06975714b47114ba98b82160475341b18362068c26c4ba581ae10c25d1c6ab0bd21ba46878ba30b352e4e28784b517112e2e25682ae971316442814b818caa0a825b8c1031a252dbe28586e8960339941994afd803e072257cc025016a081a57ac0b9032d2bc67178d151a91137e1c284de95db161c4944ae78cbe0a8a571cd0f05452b3e0b680be959715c41734ac99a1e3b1255dc1b5054d2a9612a828c94ff15fc53f4a9f835209741034a8b8152029c103802f02752a1e0d181c894ff16fc29684ad1c8d299e2998a1e94c7355c2cf4a538b1223fa528c5bf1269293e2248e268003091c00046a188f21a822f1c1630bc529362998ee68ee705a467b431384960c4a2f5c0cb0bd50abe2998772832b03540ca404180820aba520c16502511eb606c8e828eab096474747418a6a389237cc2ff0df107e612581f8878b0fdc1e246e5849a1b921fcc05907f11b7e01c86de8e7f06ac3aa46e7809e1b9a399c25b19c505d6074817487cf034c1f346d581861b52292c25d19a10f861f082270a49194e03780730e821ccc329873e8a4b14943d68092945b0d6c1e547ad803a007c10180bd0795193603880731c5d149605480ab040600cc1e543d5882a098405f42178ed61f2c294864d042e0f5471585248da306840ee45258eb615043e143d58a5216fc2c08e34842f16fc2c0807500e6149403a806f00e6332c10b855f0dc61a7c1ea464d8c9a14fc3d2464d8c9a1f0a329ce2b037a38dc368464d8a52193451685430f5a1e82326c52900e601bc0de82190c9a343c32985810542)))) (q (q (ReplayFast.packedGroup 6 0x7a456f502981da04ea4c3c98712be0c244d04e8d88ea3a32813c41f09292b8e07a8ae2a04b117c21c502380ee01ec2e585cd047940862a18cd4a03f15dc2bc850298cb150467f4a49852a3192523ca47203e290c1058a48a03f08341078a90a03b11dc30c501b8ab2141a387c5770e1d369605880ad09092ade03d807905fa0bd21fcc3f91b4a2902523ca47151e084455b5019851a08d279dc0b1015e1562152cf3b0549401e25a9006a02f16fc29784790d552fde2968bf695cf031466286c10ad62b9a7e9c4711fa611aa666cccd018936162e39002878f0c140468543026204b401a83c71b0a0dca80ac2fd202a07fc7875015806a04e477643c78a860a047e283c708d636bc1f5486788ea11e44335013847a034404850118b7e14ac69d500f88ee1aaa618cc310ae2131a74fc5891d3e31e2495c92b0372225a46cc1bb036e236273dc5331cf53c560998c5c99e714cc26486c10cbe3c546794da99b52167231ec63d098540361f28e1c995b14b46564d5d8b123572805c59505a10b9e14981f705cd2ece2598549176540266aa8f9c8cab1b0c32a5007835214322aac4710aaa11aa802c57b0a1a0afe0d682be9bb300746ec42bf84c60afc0ee4097808a025a801c1bb0f813f062a084d8988310742b24c19882a3f025a4c17916911c2e3858c0d981a07ac0f48c18981b30340f68c40a003014c02a805914f1351e20a8d469fff03942364ffd84c2081a7fdc405072d3fe66118c7503ce313a723c0d7095124be0db81b9125d23ee7238564914f3fe447d81b7114d3fe60dd81b911193fde01e806a9feb07ac5e64ff383c6077c15e81ac9fe32ec41524fef805a0df27f6c0e1020d3fae7c580fe9fd303840924fe7835e08027f2c04d01fd072e26a81ca9fc70ad415e8fe189d215ea7efc37d006203fa7eec44108b53f6e1d583909fb33a7c6a54fd7807201aa7eac0a7017610b27c0c01b1f013f4e0bc813a9fa305f40884fbb809e00d41b581ca9f1f01cc0388b2e899f133c0e54f8180620df2795c03300623e3a62bcc5717a1354625a8d50835306a412e81dc9ca716446eec1e3017204426ebc16f1db53736205835f07310f461e8821a98ab096c6ca8ce0987711c45e4c46d149f0d6c62f4401880215423e2c2690ac91f063e085691b991f066ee859a8397013c0e5468f8d1e16623d1c04f17e10f6e1ed8e528dc715fc371479989ba324a3bec16d02751da60a6816d0276008c6c747458a860a1a31dc1710c751c860d681e08e3704947dd806a8b3b0fdc1a98388866f0d0419b85d0892305a46eb444998960ab464543d38ed211241e987af0f72019405b80b3090a12443cc872f02063152248cf2b0f720194059805d00461dd43cc8e7f0e890f4e1e987cd08c62f3a1e9c439016e02cc24287b90046005c3b4858100ca1e6407f846b1c820db41df877d0f46170429a83d288f704cc17f82f288931ee438d847b0892115c390447b816e02cc242847b0f721c6c3d7872f0b3a019437887990d6a12445e447a998761ea223dc7af0f721c6c032879908f61d163be85c106da0dbc3d187c108ea14e4527447b8e361ee422480650f3211ec3b485831c821d1423b87c51da615bc1b68f810f45315622483430de2189c08e80f517931d141b6836f1c821e8c3e0877d08ea14e42e08a4e8f8b03d4397471b80be017402d80650f9a1c6c2c985910eea1e6423187af18aa1f140ea8bc91799315602f805d088610fc3e281d518a93f3e15482da9f9b017402d85790aea0b327e5caa909ba2b525e4c43d17913f262ca8fb91f8f15e41684f89896a017c02e8f889dd31654286431382c60c4a290c52d0a4103162968ee88083031402047ad87621eb23a0c4750e813ed62a08fb49a6b015469a4e0d81a6383279ec0551e7931860f48c6096032c046a54fc585060a0405f4d5d9aba166a7e1c0f51da53f0612d8e8893e714ac29a89f29f7f2e6c56d811517c93ef611f823d0502081a6fbc57701dd008617f807900f602b40578df70041000606280008f1f114422c878e9f7718ac2f944ff89fe15ea7dcc5950a113ede23a8a4e9f6b12e40df84d8836306c41034af581522bd27d1cfa3135d3ece01a812f1dd93ec60fb82149f5f0e145074fad8b8216fc4c7423382e208cc0cb4c6580f201ec17b4b4982fe0bca5a1cb4318ca2d241078c1696873eb4105821116853eb659d820d181d11be27e846e9f570c2447f4975836e25d27d4c13108d90b960fb82e49c4300bc7104bef81ba041a0fdc51f03f50b261668bef05913e9e56d8c7103d6312a7d2c26303bd04ae095816f01dd3e8e4c8830912dd2e760988b9d19eb317c2384b9d88d611b41e5813119e92b965728b9c9f4316547cb857a9f3f00ec0354975921235244ba4f918a7a086a786c1b715e13b767c88a931e1a3012747ce8f1db93e760db81ee9f3706dc6a44f97852e3e6a7c2c05d016a3e127c8cf971f213e6e14c80349f3305cc76d4325989630840f48ada82f705ec1924f9783da079c5544f9595be31d47c9c1eb189d2fa601a80fb08712b965f4811515c93e4661c8f0d15853e3e14f835c9f1b164c7c34f8b81ce15ea7c4c50f0b2214227c3c29905913e1602d80b3064a0b1a3c0c06504fa1e027c1c5351c993e0629a8d3a9be70c5c6f94eb1999e15ac7584cdd837a33727bfc9d7117f) (q (ReplayFast.packedGroup 6 0xc41f684110816101458e8b17163205a403a904f07f634dc174839487f7015c5828411163a00c421f8395075a2c6a17cc057160a00f406d803105f20fb4208840b080a2c7458b8b1902d201d48278d43087e2c6c1fd8f1f07290fee17c8411163a015c58283ed02d2101458c904f007a102c58b807500aa183c2f384db147e2c7c27a8b0b0dfe07a458681eb16121b9c58742f9806240cc67c42e9947e3c7c73c42458c3e1bfa04dc257005e40d2031c2a903c1015e04d805716420994585825b1d15015e122809b01d22c1c03880eb007a0ba4587825709fe018c58f805709ce2c5202bcb0b00ae0ffc304904f1a062c62031c4ff01360ba458782571616015c0748b0704b22c4c12a8b0d05c603ac17c824500e200f41fd86090a022c5426e8a3f00c6200a280c09b017a00c41cc44ff81d22c1c04d82e9161e09645898255161a0b8c12280db09ef18ac09442e9964e2c2c58882bb05d113962798fe0848b026c05e80e9160e008c014816316261d541318a3f161e07ac585409b8052008c033809b017e39dc1228b211b6a410223fc2e11481091604d8b1f01d613942ad409b8156026c589824516162c9c587903f0519026e0748b0701d6036c0178307013613dc31784ff082a2c7452082e308fd13fe04d80eb09fe139458f44ff8ab6026a27bc09b09f603a45838163048a2c2c02b807101d600f405084ff07e20fbc58a8b1709ee373227fc03101d6026c0748b0702c601c401e82451616015c27d80a10052008c03384ff163a2c646d78e8a89ff0fcc1fe8b1509ee412431844fb804600a403380c1209e02fc2048b18813703a45838163060e03ac06d8023005200bc0338b2109f6030482780bf163210142018b15162e026c34b83c508ff13e4586409ba09e2c642038b1d013618bc357812508fe04f42438cfc89f72c8427d80e9160e01c401e8163048a2c2c02b83fb0c1e179c01884ff09ba40ec58a44ff860e091458580eb01d200bc03384f9161a380c37f43fb87fe0fec82644fb80ce13ec2ca811089f703a45838163060e091458580eb003600bc2bd84b509f22c3417c819f05c613ec0fc8209038e2c240dc898a89f7036c323862f025113e61038efb0405091681b8244893713ec280857a85d3019c0884251805e077a122c02f03b900f601e8241005e077401e82451642094c6bf4245807a0904017904a813f13e427f409d9df610cc17c403d84822c2c1288b210ab22c2c1248b0d048200bc10382511642103c58b8413162a0d4c20a8b1d004609245868245161e093c589809f013a036c018801b00520b8414e82ed05d22c1c520862d09362c240ce85df007a28fa15cc16b09d60ae45895043806640ee1ca9033875e2c7a6f1c3b11bc540c628b8b1e9e7b0fd4129860a9d2f2c4c0b38b0502c6410a745cb27161d340e51f80d900ce2c2c0f48b1116123a2c1a4822d0452340a6ffce9702d62c4c81f8dfe9d2f0e7c82783ff00b2093403980a10c2213c43438f3d20621374585876d05523a5c5828443205a1242818c073049a0ffc79e8059209e183c2f386110d0e0e7c0339053160a3a5c585903302213cf602c904f0c221a1c1cf806709b6414c582810d02220a648228e330ec22c222a8c51f0aa107ee12681fa99c3136c6708b0b04ae1db41468289060240c42a0851705a62c42670c4db09ba2c8420a8ce09ce33cf41c443118bce1bfa033c3111632019c1f9905680cf0c4458c904f00ce2c2c0af816f02da05c451f8b05160e39c45898071049e0ab469a81eb162240ec58787331641413e0658a3e9e3f0ecc58f4311947e0c440b88b1286233c7c58f80bb014e0c446c590548623019c58582ad209e019c58582ad049e057c05c86210cda07ac58783111c11416e0d78206a0b3032451f504f82de05b45828d2f160d35fe6c08b12821313d40ef406780ce28fc81d8d7f1641019e0af80b9147e019c74a8e9d03c62c246bf8b0d055207b48228b2100e609345878b050212382458c904f019605b47388d3480cf019c78fc16f1609019e58f84ef164213d458a83ff147e3c7c033905782e62c7278fca3f014e02e40ee81a1161207b4587828d021328fc58881ed06922c3a033cb1508862c8426d815f05520424311868720a60e3c033800d002234d4129824d1e3e2c4a825d04b03bd35fe6bf8b1ea07740ec82ac16f1cf140ee58f903b1621414e221838ca07702ec05380b919c62c3c2af8b191b170eec6c5421d843a0a2281ac2a903b93c7e81a8b0c9d2f095c74d81e3208a2c226dac0d51b69003e26d800f163209745868257161e09945908055048202f40548e97208e1ac434085510a3e2c7c58b84f5162a0e341cd87b6801f095c58782652075002e0b38055055a00243058d430c72003c0eb40098012002c78f505181d615ea827c3ef07e2413658b8dcd1629412e2778b1ea0932c641d88b1ea08f01cc125860aa08b07a458882bb1615410e0ba8b06a083157c587503f86722c42089c113160940f61a48b10a077157c5905039873e28fa81bc2bb162140d60d48d81856e2c42593c1eb147d2c8e6758b1689d7057c08844e589d61392249c3af092529c64008d811019296652c811714e1083e591820f04162c9a591cb23041a2eea752c0c31d4940ce15486e4a0633a7474d823ca05f34dc79e902d80220e22815cc23189e) (ReplayFast.packedGroup 6 0x2c640eb821d9a7e2c2a0ebc0db147e364c33f8645033e09242f58dad16423a5c0fd82591af9074e58a8b1907e228fc827812900a60024033807d1b3a2c2c81e81d1161a0a346d6825916422c4c74b90470c721b941548113855a044a0e8c0671e22368a0e6c3f1147e413c0298b1106722c4c74b82ad208e18e437f4129817a338c588412396da2c42084c33d1625036e81e8dad1642036c58584dd162a136c8198d2881b7136c58f82571d363a743b680db163238241448301047a150428c90310776347a06dc4db163e3a7458683311642036c58a8a3f1bfe338458e40db84ae0152031c1ad03bd01865878b0904aa087202bc289041207ea02acb1f20860422005c00b161e2c7c204806701ae28fc0f58b0b007b0994277802a8027035c2048d8a801f0d64249400b8e662c42004c2e9162a018c583800907fa0fdc1958b1c8013002c59081231616002458e802300523064745400b8016002458e825d161e004c02b8b0502462c2c007803d05d22c5426e830e8017004c0918b0b05d22c5402b8b05007a036c0308b2109ba002c02a8b1281b702f400981231616002458e82e9162a015c58280db0132413c82c8b19161e0fec12d825502162c84586862109ba0c42030c01302462c2c02b8b05007a036c133826116262c340b382ad1b55004e0918b0b00122c741748b150026413c82c800f16322c3c05e83fb04b609545908b0d09ba1bfc78b824480270ba458a8057160a110458d81231616002458e80230052004c0b38b13093228fc03081eb161e3a2419e860280c302f46e0401382462c2c0308b130026015612c8e8a80270fe402b8b0502462c2c0098b11055201845898063160e015401e80670c1219140e88b27161e0ce4733831f161a0b846b68209050d004e0048b1d039a004c5908129082a15740eb406185d22c5402b8b0502462c2c02a803d01b60ab40e681290c1234d40eb838702462c2c02b8b0500aa036c0e985db00c228fa0ebc057160a00f406d8d3500aa182c31c868102462c2c17482431629004e0e681231616002458e8063160e0ba458a8057160a015401e802309ba0fe430586810c722c9c0eb8b0f002636dc1c5903916310fe60048b1d00c62c1c03a832b88d22c5a0e6c1cd161e09760918251964e2c2a0e6c12316160ba458a8057160a015401e825b04aa2c8458684dd00e6073437f412380122c74091825d161a09945908073007a095c587905900ae2c1402a82631626059c3088699048b018c58382e9162a11a41e28b16824700c400d8023005200bc0ee81df1f4213a458f400f804600a403380c1209e02fc2038b18801300bc0048b0b001e098c81a80091616003c1318057160a05a41748b150886018c583803d01b6048c6a18073161a0bb454f4123805e048a007c009161600bc589800f048a416458782570247048c26d81de848b2c4c1748b1501b6015c582800f02d2110c01e809b8f62350a007c0091616026c58790590552015c582816905d22c54221802f03c2003c0ee400980ae2c1400482ad06562c4a004cb27161e0ba458a8251164213741228057160a05a4221803d01b6048c0048d4286572c9c58782e9162a094459084dd048a019c1548501162109161748b1500ae2c1406d825504b22c3458982ad048a1242187c00b16262c4419c8d5e84a32c9c5878057160a05a41748b150886018c583803d01b6019c12d84fb0252350c15482ad16260cf406a831f025e063a094c063160e00bc0398b0d0272081a031c06316163a2c0948b21004600a4033825b09f636840948b2100ae2c140b0807105d22c5402a803d07da103c20a84090c222c5c58e8b190d0e0d4c2219039071104a60318b0b00ae2c14094830f161e41641288a3f055a13fc589430f82520ba458a80631616015c582816101b6095412c8b0d16260b8c15686e509ee18da094c2e9162a018c58584dd00ae2c1406d80230052019c094830f0182413c82c8123017e2c6458782ad080e100c5898b11163a2c5c19c8d3d07f10c3e0318b0b1d16015c58280631616094458882ad162604a4033850084a30ba458a83ff00ae2c140b0803d00e2015430886870c1e179c0318b0b09ba036c69a824383ae004c1c58069147d04a602b81210251048e1748b1500ae2c1406d80230052019c060904f017e2c642038403163a1dcc58b4063805e048c031905904862c3a031c12102460c3c017825104ba098c5868b1300c6177a128c12304a10c3e1748b1500ae00bc1ff8b2104ca0794094c29901dd048e017812304c636040ee412380ae04846fb802f0246413c82c8b19161e356c12b8e090532358a091cb13163e13bc590812905d22c541ff85df161a048c1708a9e82470ba458a8057160a01c40b080db007a350c2208b1b08862c7402a860f0cda1824315830f0656048a2efc2e9162a015c582807102c2036c01e8d4308822c6c2218b1d00aa183c33686090c5637e46ea832b827a0cac6e1412985d22c5459083ff00ae2c140b0807100aa00f406d82a901362c3c82c81a90c122c3431582e302510be6076849a85d3015c58282f905d22c2c58882ad162628fc154806709fe2c9c587850186720c9a27fc25903d62c3a174c2e909ea2c7a1fdc057160a008c014806707f50ba601882e907310fee6f880d9162636741568b0a85d3015c582803d01b6))) (q (ReplayFast.packedGroup 6 0x17402d83270eea09f476c4bb983923b725d9c05d1db9067e295819e974707b45584b9d8af60bbc7f34b418af215dc2848f45203d28ce5198e4c966b30442d98c16925712e40d084d88a430314728852091b323644954acf8a3e31b203cc079159d0036817800d1ce119ae03780751669181617e82f086270fbc1e784250c0a021a0b1c07300de01d45a0412782c60c4c171866b0c56049a5bacc6b08822f62587ce09017a2c3a5b5c17309512da635d80c4969316145d94b3f808e0722593c5c11321177e05585de87ab01ec1ea46fb80e21bea591c43f0c5905de0bb82eb20512c864a58961070a255a58fc0a7017610c258ec4ab055d2c6e75e859896330bec1784b1783723d4a3cccca30f32313a58ac32119112c4e1438c6e9623013c6d94b0f81b210c240ace8f1396112c40a4b0d80e601bc59f4a1f9aaa07ca4e0ce8f1052270422a89fe91d715dc2bc85048a6323ac4728531143d2c2e0da8d48961315fc2998eaa960f15fc6564b0588aa3662580c27d195d2a2e20f856494bf15f45d1401980323fba288c5111e691ee606387b89483297c08c8b6a864717342028322947f14ac49a497f8a5a400a432c53307fd200e0dd838a8f730f3c1f786f48f6f391c0c747ad9f5624023b9c0ef092d1dc64bf847710c91d5613e89ae8e8b0a4c0dd8cb88dcf08d474e870a8dcb16244aa424b849e092c61b46e3951608d2357c5790aee06bc54f8ffd0a09163e2c7896e8d3314dc79040e9853203a234bc5931ca51a162988fb08c8f00bc323400182c6000233fc3f71a4918ee1118d18899f069c26743db81863f5a12cc2590c7500b620183da804300b401042e982ae0ba2339c06f1f1d034e069900c8cdb0bfc7d9465986023ef2324c5811c4d191e00d8b9c8c8b14c47a54021803200821f5c4751c850e46675839107d518e60678e1c87570eac6ef40cd819e033231bc04b1a3918c612b8e888c5b05847f6433f80920d6c1ef837c866b0cd419f85d084c30984716462181fa03ec24b461f84c6078a308c475204d182668885eb8a863be21decd710779177e05384848bb71dc43398d6a857314d415c41b383b206ca2aec461021a038c21c455196ea166a297c5431c71148e2288f708a03143c3ca44ff9c8e10b425444fb944e152451444f7810211e4665821a870f05641a28192841f0e1c1078b2489df03540cb411d82060472275c1a903c6098c17844c799023982261cc811cf912fe16582cd04c6018a249c27d1b4d1246268851888271184682440f88ea107c7c143ff8376160468743fb8a7606f435d86571ebd0fe66028c1b055a2ef21e3c3bb08510f1612484bf1a1a3bc21c5c2931ef90e1e03f820f177208445e94379815238021b4c5d71c610d0e1848996867302ec749432b8096011c0ae43118bd215b4261430f8a7214bc51042e9819e0b5e0228090823b03d408e8f491d89096e0dd825b054d0ae620f856084cf14b437140e998ba398c18a80e91d3a0b4212ec0f51601096e76484c684a301a456f42498062007c07f42458b96173c1a8424397c62e6408a8ad884533efc1148b69023629d2114c119022e297210ec59303f705d416541d78a8610b20e9c2911f8507466e782a0839b14ac291419f8a921582094c6591c51042617f8108822724b40898a011ec216544b285830b321ba432b81290a8233c2094c59512ca0a442c18a011ec2164408985990dd2195c15081b50dde1a343de87b91e6a14444e68e2911be0c142e885d91da603c409489e906d202341bc83c702b904a629a841d0e12048e0f683a88213390408489ea8227284c4968a011ec20d0c37480db8d76036a084cb491dfd036e29981bb0991019e0bf848480c3150c688405787e605ac303405581a2087c742400980aa2c3c0048e770012157c70a8b2080ab0354004403d89b60e32015c39b19d5002e20181cc801300241288b1f001228fc0f68b09034239ba004cb0f163e00f40048b0b04ae13d402a400980162c64587803d00be019c02b800907ea0fbc5908b1704b601f405f400980ae2c3c01e805f00ce0024590825b1d7202fa004cb0f01b600ac586824900162c648278a3f00a60184039860b0c721bfc1548057007a017c004806702122c5c03e80bf04b2044c5894109961e036c0158b0d0492002c58c904f147e014c03080730c2219bc2a8406196222c3c6fa8e9680af00ac586819f049228fc588800b1632413c587803d00a602f41f684110816104c58e8b171642015c15c81691609015e039860f0c92015a015ca3f03d20182005cb0f00ce2c7c01e840500562c2c084805f1b462c340cf83b10862002c59087ad01b60a1c3a28209024618dc32281fb1645048e1438a3f03d21bfc58482a904522c445df82d68057095c27a802a82132c7c01e87ad07c6048a01ed03d043a2c7c01e812902122c5c0e6c3b70f6d042658a803d00162c841ff812901b60d4c084838b0cfe1914146828704aa0824586819f03f5042651f839b074210c42518b1a807b04a458a80db00ce2c640e98b17007a2c3403d8da31b3a2c2c0e8805b160a28fc0e685eb049e04220e6c167021100f658a80db147e2c640e98b171b261a142f381d7007a2c2c12486ff039a17ac15484eb160900f658a80db147e2c640e98b171b2619fc3498129163e019c01e83c51641075e0e98b17162a) (q (ReplayFast.packedGroup 6 0x2fa4e7c48502f211c24e0c621087126fe11b8b3f047526ce0268438936311644e1453d82fe02fa27bc53d09ed25e60ba82d092ef17047db836d133125c629a8e8c9287091c02b49138b7e2882486c26911f521b64e48475136d21a620f89b490c70b6c64f481593a2204e48a87b38a66400a3d7c97908ea25da1a1c7ab12861eac1a189708f5725f4184894c8f4714ec7a0411d889604723cbcfff1fc91e4e431847712f107de0fb8baa8f1b03bc1bb80348f0f1e1c23c847713651e1e436847510d11e0605580bb031d1dd60db81b91221191614986448ee7157c570476797b22ef40f68a748ec7342c4f5475792261fb4228890c8ea7273c4098451137d1cf663c81b50e791d2622889b08e873cac1be473d99661e7239bc90f08ea242a085c30502151cd66dc823681a305d46eb409581a202521eacec91639005e00b83d480f3005c03c4731802e1dca31bc0170c6d18c600b86308c43005c3104497802e125a397c0170f451cb600b8f62830f005c0c3472b802e4052393c0171f4112de00b84b68e2b005c7dd4713802e3c3a383c0171f8919b600b8c188bdf005c3364573802e37ca2abc01717d1137e00b8f968793005c1e4429d802e0a72253c0171dd9106600b8c0687a7005c5f84365802e129a1aac01706c9097e00b825e864f005c7444289802e363a13dc0171c7902fe00b80be806b005c01a422d8a7a3eda101c54317d5071e0dd84ab052215cc5c0410b8a86023411e40b78b7e275a05ac51b09b102ce40a89c0814b17bc24a406582da052c0c7402781aa2a92012c1d91ed9008e828810c802f009401383d30046005c0328438804b0f4c230802480bf12cc26f405d991e312c26e8ca0804b2f3c01283d280b72abc55e8a9a804b016c012805d02161d0a02ec10b0e621cd46e8836f0e7900960138cff004e017c1a480270bae071c012818b0a82017438585170b2a150c01380b3014a008c00b8091046a39fc57c4025804e0c0400b80250f19017e0e380270bae017400b8025016a0c042e8854100be2ee205ac0b5014a017400b80250512070c76e405f9f9a02dc05a805f00ba08b42ac902b1dd2145a0e3c1c700b61cdc085c18b004d016e10182db0216080c13d836f002e009c09e80a51456009c011813d0166017402d832706aa04ec7318295062a088480587ae86ab009c05a802518ba081c75b432799fe009a13dc017004a0dbc0e442038406042c0128017004e31940e44203838e080c38a813d00b6008c00b80ff08be08a2101cbb300ba009c02d833d058d042e05a80a500ba0a2420c8edd02162e7c013410b8a5202d40528289027a008c00b80250216070c07f827b040603d4396836f20061c9a13dc10b06de1d5a101c05d16ee29540f58b78821702d4052828904f603c438987670406117c08584510ec509ee09e80b5014a0a2402e8023002e00940e1820301fe09be5c28a5b03d22de2107c58911f5080e13a8748838f3f3c22f8203038e0dbc3938589198a1caa101c72d038f009c00b805b0452008c032c18b01fd009e1938c811ac20194013410b80b62b34070cf511729009e01380e1153a2f4c7888acc81c303840f58f11041d038601380b500ba302c6af8bd3187d009e39780b500ca357c013820f03d607b43d94027816a01946af805d00b6009c539805186aa29ba013c0b5016601940e38d5f014a063c0ab814b027a0f4c397878700be01740288027154e2ab45418a450f6609ec137807102c236ec2fd860707e22acc24e8f26804f02d40598065038e357c052818f029604f40138c81064e017c10181e7158e2a1422080e10552075416e85130f550386070816102160a1630d862b0249080e05a80651abe1e1c13e8a90838f1cbc05a805b17ce080c6af81c703ce3212101c11b023207a45b041c780b630ca032c025004e005c0e48c81064e145416f402787a63c44032878700be016c01381c704fa29cc6398ac6838f009c7998786804f009c3978327004600940e38203022a1e041078b951b06386c3ba82de8407017402d8ff517b9071e013878704fa1cbc08c811b064e016c012820f16ce328c70d4027838e1e1c3a98273014a02d414280b3004a063c01386d302ae083c1018a46841f1cbc02e820f0232305c0f48c3e841f017402d8bbb040307a45e241c78f0e1d4c13980a5016a0a14397806500b6005c01281c70f2606e45488bbb0232305a013c0b3014a063c3a980b5050a1cbc02d8017004a106401382ff0e0e0804049ca4716860464107402788320c9c3a980a5016a0a1439780b700b6009c00b802505be3e245df853f01260f2c10185570f2e2d945234c81804a005c640805d014a02d414281c30e1532061938c8119470b7c05980a5032e1dd40c74c8180ba02d4052828d1e061c2a34cc5490d312ebe17f8bae9567017c02e8ab307fa2ab263fc54119a930c62a08cde97a701740f681e715611ebe28b870a8b0b16143d747cd8d7630c23d7c52b0a9215423d4c4ab04b51e76182808d0a8608fa3bac3050a822efa04cc09900d50c9e3978bd30f9a2f3c05a80b3014a017402d819708be1dd415483270f3a11262248be48f3b11443d747758eea016c5e7805d058e3e14183836d18fe0dbc6a28c8108a21eac3d4879c990338fc3c34bd397a63f346688f8498db16442dc4bd3816a029414687870166) (ReplayFast.packedGroup 6 0x21062cb82db0a3624d41988f748fc72464229890a83a714d429b889310821f8c0e988a0958f273420e89e893d714d429b89eb1179248649084531e012486490844d121d2ae605b878714c52ab632c8ac7040d2336466899d13e21a644fa48679d3a3ca23b8c8670ee12a8e25b857a815f01ec03b80a3015e406254ccab31c1125ce4b98ae891730d345758aac865b09f445c4215842a3d7419642139eba084a2a8c5370aa122e613a88b88e6315e43984a8f97a634ec23a884094cf1ffc0f1455184ea154252ac0bb0275291e4fe8451106127fe2958a6690373ebc4ec480f9036203a4b6c96d05e527b620f901c93d7114c4634507953e141a0f2c0bd03c9279e507883f020625ba191c323072d272e1c2844f191d26f63018dc09373404c11b497793ce25da4d3c5350a6627b24d1c5d30b711c162bf87048ff7111c3fd499f8a9228724cdcf2308d9266682d82348ea71d4c77049499292251a12bc257000526560408f90932729540f38a5692ef26e420f89ca901f203c20f881092e72a041568ab492db05d4163481b8842107440d4949883e252a414c82915511fde08a8be081671fdc05949038406147242cc5d518d91fde74787f69067312c08c8bc6905331141cf8c48901320247928a9d03d6305a404cc3f1746302a070c80903d60382404cb8d022a2f323a9c80903d61d4a404cc63159e31da3ffc0a90172064228fca991546147c54747fd807600e400440d981b238423fbc7f708aa111c41447f79066113c4ff47f195be326c1cf8c928f1f107421089508e4733f45d2471d8f1e1c8c226871c8fdf281c22888388fdb39b424b87268fd714d44a947db84ea1a12188c59b0dd21bac35d83108fb301ec03b8eae8fa711d46ac475395ae2b8428f8ab88df315042ec8cd48c7b16fc256863c8a4714ac35543438b7e3b3216cccf508d908a6291834304521ffc228895c84530d0c41e85230686162422285971702166c3748657088a0b6449a8ec501e208a21a1c75306861be429187f9089a0dbc3fb47538df20d0c3fc8587198a1ff237cc5230686114422c86f906de252237cc52306861144222885911ee10e40788ae686870d0c29186f90b1215f42cd86e90ea61f4c80b87ef06da1fb422687f08ea716242cd86e90d7603143a9836f06ea1d5c55b87d79032113440747578fb211343eb47538cae165c5a487db089a2adc3a9836d10391be6291845908a20d0c2c485970b361ba432b86f906de1d5c763886a8df316242cd86e90cae33145a443438a460d0c2c4859b0dd2195c2228cd90fe90d0e29184590df220243f5836f068635723f5c7eb08ae1164228836f137920262918451088a16244038cc51245201e2c487d58b361ba432b8cd88df32034291845908a21be41b789928df31624662899e8a47148c4b68523107a16242cc84930a4616242cc86ef0d1a1f541ba836f13361be44ca47d58b1216643748657134e24d439ec1bb18f1148e295873d0a461f541ba89548fab1cf43ea85231e8610741b7894c8fd739044f584811d211cf629188ff0e7a25a23eac52312891cf6256852d03760aaa291c8090e7a148c2c485990dd2240c2be87d5202e201c3f5473d8a4616242cc86e90cae20244b9873d0fd238a43fa473d8a5616242cc86f30cf21ba432b8f4306de205c20e881f0e7a1fd24b9c809101922d613a88b4920b1e74013810a902b247c20e8914901316242cc86f30cf23cbc29185890b321bbc346837506de265c4ce86f980d210741d4452392061be448288090b2e0b744cf8523102924162c48ccc8df3064c37c89038b121664249c4930de51be62c485990dd21aec2cb82dd12061be440ac8150a3a0942481c80917161faa37cc5890b321ba435d89050cae2f3c2df8a47120e267c2958ec512ee3edc07889730df226645c58902920b268c5c5890497a711dc5314bcf979e22dc7148906979f3ce423dc1bb0372223a1e4c3c908f52f1642786aa96d30de41444b49924621ec76388228257043c08880eb0255201e0e98375100d04d60148134956f160480b458f8b0e163a323c52b1691009625e8024806300c4323466b80e219aa329c5bf1d590876169821c862315fc18843418682194a133c5bf04cd074e2c481d28e5717047604713956e1caa2c5ceeb0e25017e2c5805e948f167c5b486e88aab15541e580bb1cb6291a283cffd0a0d2ef62c385891d4e115c3fc452388be2e04291493d8b8216fc49e4bb990f611e44ee4bb393de2e5623c8884970b172c2e682369703354c21c485992b211443fe484981ca3f92253c363006904d617e803100361c4c25381fd026a02fa423c8cd08ea237a2f7c98908ea261212fc25f08ee11e44a84341908e212212fc85908ea2172097c5bf12d90226182812f0bde05746808089094a0d04301825e936b271c23a89b4847708ec11b4b79835a38da5b3c55508712d0e439847913752cfe1b58556915f17042df88ae957b3a7455e4b1d896a3c1c1ac8e36955f0dac5574af98bae334a571c0bd07312b1e0548e1c957b077c12b8236956702a405e842e955f12d41bd8726954f076c2ac4aa586ea10a254dc0a9012108ee62c823a859715e41654a8586f612da165c575059a0b2c4958fa495070d8c2ab4a5b88f22b8a523c46d081a1552522c91f145711d4496431d861e27ba18dc31b063a))))) (q (q (q (ReplayFast.packedGroup 6 0x162a074c077012a1c745578077012a111407487e1066a08b40408fad1dc6165c2be83310a362d2c5af855f0d4103a662e80b5887226cc5ed407781d20c0c05a80950b2e0f5c219829d06f60dac0d88077043e06cc0178484836712e401a8fc10366146a0d8c541050208f432c851b036110ce07483d7086602d2242c4670aad10ce6cd818106d612121ebc18b01d10a0e1eb893481d302d404a80e908660a0c70e86598a820c0411e807b155d10ce04a80e9016a3a8c55740e9816a02542cb84330a820c0414182810a3638741bd8fc11f6a08f42ba820700f603a425b44338b2e10cc21488cb1572146c32c4433812a1a3c21980b51d46366c19e80d5030a36741638e17187510ce14a82fb062a398c219896c8d1f0d2405a4485890a0f2c23545c5953e3ff4286458b809212fe1b58726816b02d41abc09505973ae455741b3852e06ca05ac0b50b2e062c214851b06620dac233839519760d5c37640b5812a165c05a82bd8a820c0411b85c50a820c042c5823e816b025415e8597016a146c04a8eb918760dac70b837b0596137c12284bf05863fe215ec5970a36232c15e84291572196623384cd9a520d5a15ec345012a165c28d85d70ba23ae41b584cd06f6137c2bd82bd0e15162e2c585750c23146c7e040b585f60c546c482450aea02d22e2c51b1f6a2ab2165c2cb09b1162e07482fb14920a540248aa288a705f423643358eae1164228886a845b1f5c22c87488227221c439887f10f210741c2868e812b044c04a8229060607a41168c650a8204bc2c5829d06de30ec4a0833502421ba432b86651a9638bc07881f5087208dc22282690e121e3c4a4429d8a820c0c14e422d822602542298d11045a0dbc688893d03d232fc2cf8a6318761ba409086650b8a24e423a893a8b8b171423a895305ce22822e2c96305ce22922c5c8f514a61f4c47c44f388b2200224ac4751c990cd665f859e845b23d4478888d11f223dc2e0822c853b3354811836b06f602240ff8237066a162a044c29d0aae022401a441b8a5612521a1c37b167d022607d808882270d0c2c48113088a1f52089ceb9012a0dec01884b708a608a418183430b12165c2cc86e90dde1a7434685c50a823f041b7836b0852146c01a81130c2219644dd841b09e606b232cc52b13e9184629a841f08ea1f8a089c113035e08dc13489e90a6a2b1c38445c59196227c68888af0b12211c6ac44b98a8212e425b808b0cb1125629a898086871624229891f14560d0a229c095031608a21ebc52b123e227440a891486870d0c49a41e98a561faa0e9c52b0a6a21da04ac36f0129048e29a8a8a812b074c04a8cbf0b12166c3748657012a111466c8452812b02542a0822906020dec4dc81a903a610a42cf86ef0d1a048c0f48951128e106c295895283d3048c2cf86ef0d1a02542a0822906020dec4dc81a903a610a422983d703d2125420dc42107521c240f681eb181107a60f4852b136d07a62cf86e90cae31e4377868d0a8210a421083a903da07a46248b6d18790f5e2c4812303a6279444090108247167c374869d012a1504114830103a6048c12f85c50a6a2ae42cf86ef0bda1ba434e841b0f8a0f5a2e2c94b083a1712091c53508a6074c0918495816e1e1c617412388a6167c37485350dde1a3432b858918f2107409188fa88a708a404a830103a6213c24a88f511f223cc663845308361ba434e85410b8b14d42e2449583a624840e986110b12166c37886b5109e3c2424a47e3921a0f5a308c5890b36074c427809504520c0448c86e90d3a15043f888df0b8b1c2413483d7847e01fc1eb420f8de21ad4308409583a6171444b82690afa025422980b70f0e083c4a389491f05083e2298787016e27ac75d409583a610a42e28897012a09a410787e3114a254442e894b036e10740408b388fc711142c4859b0dd2195c71488dd100d083e3f187f111f2237c10745c583a6232c44c88410852171442248999082074c29b8898913f16247688e289083074c42048998b3e348445e489783a622644658897108a2304403c80708a602dc3c38ebb113d201e40388a49183165c13a81b705b63042422c4290b3e1ba432b88bd108a2ae42108a3b151e298a422c845114a23044638479185e107451d4897885215f442788410fc6237c51982751122114c44b48df883a3c24487489983a610a4222859f0dd2195c44c88cb117a171646f84450b3e1ba432b88bd1572108448585c5151f097c2c48a8e921711142cb8a6305b628da46fc1d311bd22f60db8e2904be192244cc445108322644278eee902b107479b47f18a6a24622a3cc2115b607b463841d386de08a42eb81d309ff0c0476741d383a611142cb82db0452175c2a38ea31b3613fc1a386310ba21344815454783a608a4222859705b6224c21c84d106d2242a0e9c36f045231942cb82db1082366c04a80d903a609a4384859f0dde17b42b18acf0a8e2054320822915d6327c5a7836b1d22387c7858c950fe2073c1e78f9d11792bae268834e959f146c3b6902a9083165c16d88930b2e0b6c42084b51d720dac16c837b1dba13cc0d6857b01da00d2420c5970a36224a40ac1d3108209a440a87089083165c16d88411127308c63a81ed15bd210642084b50b2e0b6c114889309a20da2485c2490aa9224e61d8edd09e6000c2bd80b92051) (q (ReplayFast.packedGroup 6 0x2ac06b8c4905122cf406a8c3902260824108820d180a30dc13088968227029c05480ab01ae31241448b3d155200e402980d51872122c62583f31112030436a85ff0d023e4c76e82710dea11f41c684db09aa0ee428c405781ae31246268889019e2cf406a8aa9187200e44438c4700ae09ac08948879552035461c889901ae31241f988890182228421286a51dba17f436a8209041a221a450c0ab079a28b244fcd77178d226662886fb01ae157c62448978abe314237dc0d518711a8e0678b3c80af2aa401c8053187201bc06b8c4907e6222406080a9079e044c2128209041a1a8c76e8c370df6015c7408bfb05da310a449c209042208346028e2d186d222606b8c4901560e6c4448c4b073a376c6224889911202ac70f488d8abe30e2444c0d710510106752804104120834602888784c230da440cbfb02ea2f1a37bc6f7170d0bde21b8b86842b0bfc14a8133175e0bdc18381f5042921fe0ae81f517951b8663e86e090f316442da46538a56194a43bc53513d902be29b8e29036e196c32780ae88670c5474e843290d7160475548678a5614d44db485d98b6320c0f58af6909f0804404481f903e107c41a453d880e14f2077c57901dd201e00e8e068867201c2194845908a24bc0dd889a908b24bc472481b8afa206a420c5911d05206e2e48ca91ab119662c88658902b12d428785911c6e1b4405e826519f22e4a403c2fb0ff9200e13a81d5201238a23f1c2730fc51ff614a886704591fc613a87e28fd702f470f47e3836e1a163428dcf1f351f861cf87c48faf09f43eb47df8afe160448847dd873a298408b8a788faf09d445b47d5889e3da23e9c9151a9225f20e0c1c1037e00d2082c0dd02091f2616a859305bd1f163fe806a8e5f15ec67680ed0e5d11ee23d8907036e22da0f3c1e71589081668882048f67013c0e447a78b0206dc3d343d587aa2fd23cec5d71ba51e5e2c087a68ccf344c33346559e8e195476244e38956138a3c7c1b50f1b0dd402f43fd9a6619f422183fd205a1c321a6c27504fa1f7a100c201069a1e340f388b9088229ba3c6ca97088229b21a6c34d03da07ac5db46b58236318408c8b6284031ad42208bbb040229ca3bec4990efa11b23c2cb8f157e04545eb475784fa22d210ac27304291d2605e8d948e3b2b94520811b022e29da324c64902b91c4e6b384ee8e1306a43b682348dcb180c5d246b59172304a350c59313451a3e6ed8c8e8cdf205c41d83851055183620a860c8cb3143c2db4027847a009c11f464982da13ba318c5930aa9184625986528b1714dc7508f3e83f70a540fd82f2824b11dc09245719b3e0d422aac5d31dad12e60dd81b9112112de7bb8934852f0a5c14c89b308722a0c07f42c78b26018c16344b1837206ec3ee421d852a0c5410e8c5c895f035c78d445382ea114c4cd448f86ce0ddc2ab44859036289a22bca1908ea27da226c0b119f110ce18a878486af173476d433584520c4e187831306ae150c57c83350dd21aec062830f06260d5c2a18e23069e1e740da8e7a86af0c3c0c583350dd21aec062844d12690cd62cf8bbd0b350c4e00a81b506260cd41ab85330dca333a1abc53917e6333a19ac5690ae23502189c015036a14cc5298356862300cc57e430f84520c3c2968313066a16244b2886108ee0c4219accc5061d0c4e19a8dc708660c3c5298cc4861f0cd422b854311120c4c1b48a170a6611dc18743139c46263c67f8a170b3611dc1894457886624d2226cdd111d910ce2198f571d3d10ce6e888aa87af07f405f43358f6614cc19a88f50b120af40da8357999e12b449a42bd857a017c1ab89ee857b0d5c02f8b9500be0d5c29a888512620af41d3c0f510710d5e19a85332006247a19ac33508f222246298cc4866b14e4188c57d062215a42b38eb286272c24374430f97e60c4215eca5f0ace15bc5d042ab887226cc7ef429d86ce1e320e3c581038d083e299880283671e5c21c40f384ea13da00ac20f00be0a7415e801512fe27d200ac30f037600542568eb0802b06ec6488d85142e1f243e5841f149a06cc41e859f05561c2407980f70dde15a425784b104e217b42478015057219bc20042bd93de244c5098853061e3d9a14ec29d0f66083a14ec18b00be27bc187891317662eb46ac420f923e0a7449687f508ae083c2cf429d8316247c42b847900be24c429c8a5115da35620d9ce05148d02be13a821a80bf0d5c02f40779d721c9a02fc36f00ee165c02f81b3015e0dec01884b70c2108b614a897905e506ce03b85970a360a1c16f88928227031c189405f86de044c11680771a8a166c37785ed088a017c06c88cd0a8206ca02fcd450b361bbc36386e90afa3dfc2df90171ab22d0c43f805f110d08b61b785350a56278422689b682270dbc2cf86ef0d8e044c4fa89e313e2017c4dd41139a8a167c374857d045a405c089422d8a6a167c37785ed0d1a24d45068889144a275c1c28479083a0e9c32481ed0ac906ce17e837b06d630ec4dc82ed0e2506c609c8c3a81d303a4228844d102d03a64d8882a812b0d3445c8a9680ef0dbc03b81b100ee3a3c632809481b32d9c21c835b0aa9025603b8e8f01d2175c03b8445012a3a8c06c8d9b095218c419e8349058e10e44d98d0681d303a403b81b183163a3a074c0950b2e03a42a08301046e08fc15e807b096a) (ReplayFast.packedGroup 6 0x24409e8aa9007601f41cd83b50082312203ec04900ae0f7c0488e9900720cfc63f807d1892100c250842a80fb015c1ef8049012200145c38aa9007604f401c800f188a00a41cf8041819601ac2f98d2d008100fe2348c4c8073001421c400b80ae002c627402b800a2e1c01c8c49000a2e1c01f802900fa312c03f802b155218541ed402b873a00ac622407f9892031c0028b87007e00a462383cf0f6901f662480c7000a2e1c01f8029155201f462387031ce901f65548c49018e00145c3803f00fe00a40078c450c2a1f82020c0f9007b00145c3803981ba037c440400f875a33aa002c005188a10dc6258aa90742003c6248aa902a6034c59e8005188a00a41ed85f70d5a10dc6258039090e00a47ee889e801f0014622843718960e740a98039090e00a402b8aa90196003c35385f50d22313c1ed8ff708ba2cf4602859705ae13541b6851c801f10dc625839d02b600f459e4005955200147ed8c48800b001459e8359001e0f3c623840b04e1003e014843718960e8c1ed85f90d5217cc2fe80c30072121c21283f507de3144623807d0082049c61c4005886e312c0a9802900ae023c16b80d307be0f346248c4707de2aa406583a302b61a9c35285f50d263fdc0358c05000a08ac11183c31f2a003c3a9415b82a6034c624805705ae10dc6258039090e032c1d1815a82a7054c0ab8b3c82b70f341ef83b30849054e09e80390296060c0c58bfb113e00a40b08153093a128c6268c4b1646186c3158fe882a72aa4061805300de3124627815302220fc41f78c45188e0ebc675415398922aa406180290bf617c473a83db188e0e6c6758828822305840148d330c52181c6978e7304820c2c15482e1063e310a083c4051a9d004633e8d33071200440834039805200e46248437189604440ad881102a631141ac8039189210dc62581110916379c626415b87462aa20a9c437189600e4624839d0222056c4e14111989e0e6c21b8c4b007231241b683af155231140a9803d82b600a41ed85f70d5a17c4699803d08b6311c2458c4d1aee11a40888bc682b710f42208c4d1af62f1a01cc03900ae056c201842e82b72aa401c80570756311421b8c4b188e056c626815f880e10ba0adc029087a00f40a9c2e9167900e601c8c4506ce378c627403d874200f2088c62d17f500e621b836d0071033e1d08441007b36a41ed4039989600a455483a1102d00a6554816b005231240888057005231242518039163e064201cc0291892128c01e8b3d155200e40618057027a054c3728431085202f41f68405080610241e68c45188e02141a985fb0cf60f0c6278ee1040a0dd4481403d9552033c01e8157170e04542298bc682a700a462481118776313a067c111007b00a40698c488053015c0ad803d019e00a40c740cf819e31140b78bc702e631342218417155220a4419845f138500a601e815b0052061455481531a56329c5c3801b022a04345e3415380ae00a40ad803d030a175c1188153045e3b7201ec0cf188a015c0ad819102de2f1c0b98c4d088605b45fd807102e2310c0af8cfd03261ffc1f880590052105c5548829019604545c38ba71872157c1238c510c16156c340803c82b7033c62283f100b200a402b813d02ae05345c38bfb01be2aa408a8bc702de056c0cb80eb9552032c0758337069e310c2f18c371f2a3b7426a863a81d7012402b80ea82b700a4088c157170e2aa408d8c4b02b6015c25285d1009203ae37e83e9051e3b72067caa90052015c0678b87022a046c5e38c4b08fa0eb469480e389ce313a067c2e902ae34ac1f4815302de10dc419402980522f1c1308aa8805300a459e805702de35dc088810d02ea2e1c154802f01d62fec09f80e3058a310c067825509f1038e7c3833d04b2063c17f815c80532aa40b58edd00522aa461c80e3188e0d6c7c9804f077213540e2837d150e0dca071c029027a2cf45548c39018e39d42ff855f1f2a1a0462883b909aa003c28c8c4509b6364a014caa9189e038c01482f7178d00a61dc805702de06442ae81111aea147428d8029155d038e5548c4b1066046c5c380e31fc905ae6258833023635dc5c3412787ea0fcc628866d1899033e0938c368143035476e4057842211b435186fb00ae028409e80ed014e04ec1778c3702ee310c1258211189a05ac134820d1552035c62480570af215dc02980390f723b743978c468143035c6248211189a0fcc02b80c1019e2cf403780d5155230e40298039058211f45e380a11fd22fec1c6861d0106310c4a185fa814300e4029806f0c5e1804050826b0105187606a8c391552015c4448177071a052c36f8115170d11f60758d7485830844626805702ca05a40b58bfb178e310c1608e688423015c2bc8577014e2aa41088023178e098617b88328423028c05580a9064e30e40538289167a2aa406b8c4904220f341304211911208421c6c0570af215dc0548209041a2e7461b42f7822a0bda138ccf902270ebc62740578d462aa40898c4b014e0e3413880a30156015c054832718722aa444488931d4908467528209042208346028c37009e187426a8c4e87670fbc623438d9066046c37b4271879a015c06b8c4904c30f3c5278c468227015c0558dc080af035c62480ab189a015c2458c4b0226311462783b309ce0e5a089c0d71892313420f80a70152))) (q (ReplayFast.packedGroup 6 0x49e148812684e314dc0db8271176a259a138c291145e33bc610848d183d09be13081cb036217542de88591a3e34a428c84d504de25844e3827111b509be2ea85bd10b2146424885d510b234a413081b10b020a2c68f8285016e230c4a68537052209d4677815b04dd0a162ea85bd09aa09840d888591a3e0a1422388e9036e3082142c95b11a209c614881b7025230741d08c2084df11dc669837510e909ae4b08a1111b60a440de8c5684c317541808ecf0baa09841808cc9145a072c4e7846a84c317542de8859039602ec28c83710872266c108c14b17b5072e2ea818b1cae013407f81cb01ca0c046648c3a839706c42ea85bd1cae062c02680ff005e072c108828b10b2347c0f08edd1c160d3c268896b05220fe409381b711c109361e58fd2843f09d44ca42119a3e2e020d8c8591265036630f876d06a103562e685cf19aa0c043c0819305fa035406c8499009e1df4235802f1d22072206cc0d50b9a173c66a82fd01b210e41ba86d681ab17342e78cd506020de43c0819305fa035475c846d09060c9c24c8289046a10e44038206834f1f2435940d580f21da406a86e2820306dc46740e983621fbc08080e9160d040641e8451141903a6080836d01d104060d38c3b026604043f781b186de03a2080c445087203c42e38335020206c41088ae7125108460d38eb9088a22fc50489c31382087a0d8c4510b0e1fd47ec8804834f03a422281a70b0e3ae421c836d042201341b1836f057a06c431b85750b8e2ecc1878cc500ee040451241a7888a3ae421c836d042201341b1836f057a06c401a8637034e160c5dc85c7061e331403b8101141101460f586b5049a045c028425997ba045456641eb84de264c0f681eb16ed093635a8c32849702c424b860c848f07b460e424196fe2b62118c2090a8908be6a48988819303240a68780845715fc67d42238b6a1f242de421f8b2a054a091c27d0245086e255873d03763b2a108c36d01b1057e0af8d50841b04cc066420588ea0ffa0f3c809012a0e8455581e7152906e6026824901fe33dc2658f8a831f143c35940278b96009a0b5c57f02d503260b680c8830b1cec384416b8a5a18f20b4c5371c75059602b8bde82bf0dac40a415b883e12520a9c2970af505060a8853b037a09dc10d858102a60a9c0a08f4082a7195c7a741518c9e19d46b541479e5a08b2095c7491bf904a613a81b7143e3992093c53303763fc2089c25b0ada2192088cac30b662b42082c27d188103ae0dd827d03e61f3431f40e38a7206ec5d8873c819f3d342b140cd88e20f7461d40cb9092395a064c14d16d102662878878812314cc2bf85e8811f31dc61281ed15c101fe58b88e7036e24c201cc4b1007101f6161806280b302044ca81470c6a194202bcd530255011602280e502a203fa02ac1d50009014e182808d10fe042a024cdb112d5010657081eb18ed00fe7e58ae080571b1c7a340298b0204a2009c3af1a51004614381c50056004c13a80108027004c01485330056071414382df182209f43e0888e805711ec13e802b005206ec01e402b8052004c143803f00560a1c16f83b918e900ae143851d005500fe16f84b108a231c201ec1b9112900a614387d70052071416f8c1100722b0c08c811b17b235dc5c840398fce06dc3f9402b85be31d2014c7d7050e0b7c63a8c7107721472009c287038a0cb4422801185be3042005cb7b172207b452e4005800a044c008400580220d6467c8e351a5200f4002847d01c500160088411189a3f6c6248c5107da136c5e3800b000a2232005caa9019631440058c4700ea30dc770824d1dea1ac42004005802210446268bc702d22aa40658c51017602f4029800b188e01d40028b870052004c2f885f51a6618a479e810518860aa419e8329063e11fc5fd4013802210446268bc702d22aa40658005170e00ec02980291f3e004c6218253083a366c02a82090aa62cf2009c0bd1bf5004601c80130022002c02b81751b8a11ca009c01102de00145c38029027a2aa401d8039007a05d45fd899b0932128c6268c4910520594065871a80232f1c622800b188e00145c38029155200ec01f801100561672008c03f000a2e1c554803b00222f1c06e800b188e31141a983f700b201d4014839b10520e846258c4f002631446738c4d02d21c342f0861b0c46066c349868707860e3c770854f1a6e03240618c39167a087c75a403f955200445e38c45088611046268c4b007e0e6c6738828807f00145c3803b0016311c6228029007e3124065806b0be219ec33f403f988a002c6238029007e0f9433f8b3d0d2a17d41ed403f8932015c0af402b8d061a1c27885f901322fba008cbc7005631241e68c4500222cf4554800b188e00a402080cf189500465e3802b18920f340058c47188a0fdc0028b870052034c0a68bfb02c200fc61c8aa9007603240088c4b00830ed470740118742110403580110be100fe069804907ce3832015c3cd0016311c1e78b3d009218e4066813d17f600ac0658aa8805705840028b8701ba0a1420b8005170e03740058c47188a0fdc02c807500521c346268173155220a401d806b01d604442f8400f9eb20f02005c039000a2e1c0148041167a003c622800b189200ac063813f17f62aa441487c50be205d45e383fd007d010601c8005170e00a402b83df0092) (q (ReplayFast.packedGroup 6 0xf8c5cf40cd821e000402a8e49068a063466d80cb0199043e0c5800081cf071402a853f173d03860d4876d046d03662088ded0a2633a2000c375000210e44038d1f1aa60db41b386d70012015468f83490ffe33f40ee8cf9109d000621c800906ea0db407880d905220004070881713a2112c4e482031eca2312070c44f088e20b45fb8830800303640788d1f0baa1824004830300ae0dd41b68cc9038a00040708b71007103864418bc11786040c32d88050d7e13243f387f1106d00060e289d10972000206cc5d506060dd41b680091a3e036466481c5114e000206cc0d9089e1fea06cc8170896252a000c0551a3e04f419d834902ae052c6138809182e2cec5fc81a90002303a04bc1c516e62e0c08188a6807b0c0c2ea8dd2803b09d44484009887224a400485d50b2216d428989c30a1e036468f824919ee007401e8959052204a410188ce807b347c02a80090baa16442da850f125203c428989c301b2092467b804d01fe007407386d71aa606ec2858bb514da18fc1018f8b09ce0cec1a481f1114613a415681e6803b01a410182708013007468f805501b2072c0f58009036a00f40ea8761021e1cec36b8115012e09bc1a480e0812f07ac04b839b1a3e045a08ac01d1a3e03640e581eb001206d401e81d5012e0e6c3b0810f0e761b5c52b8b8d16c6046408b403d91ee1fe4129894f12b214e4263401d83d6036468f887d124a20944ad8a0301ea049a004cd1f0012256c49281eb14062fdc504400d8376131a004c92900aa347c04b81eb07360d240f2819b00aa036400481eb0dce16a41e28f8b1fc9002668f805501b2025c0cd81cb03d607e46e58349068a003448b89230012007401e81d7036204545e0401d80aa347c0c28050801321440048081003a2252006cd1f00aa03640cd81cb03d6372c04b81f9067609fc1a2800d10f625644ee80f51d8e002432d80810d8e0984467400d87360a14006885a850b12ac07a825a84ff21f4492895b13be280c07a81bb00122d845be8081055a23440c28b7683f30e6c08b41eb86de025a0ebc8f7124a22543b2892283970db404b419b812e0db40cd4051869201420cdc0d90c71045e3fa87f9104a003441140e38fea06ec40e401d83d633040f081e3030a372400e8a9a81c3046c07040979056270c04b80d91a3e01a4071825303aa03c44e180551a3e0cec1378cc10e7e078439d81e30eda072c58c802f033602a405c80bd0276043c38e9001068a397408b8aef14fa09643c28a9d15120e0c06e80730416010c2f281f8822f03c44e1811714b230cc3ee8a6b14da082c53d82e303ae22b2137cab1022e372c537425391ee03d442d40e3938601a404b80d900aa347c0718253100e078413781d511ee255c22a8b050c4a0d2432b8abb101109be40389c3156a2ac42d48f3108aa06e4546892d06ea34c2129c06914ca11544ab81d514ce295a071c929138601a404b80d91a3e038c42d81d505220a940dd81b710f6319442140e3938601a468f80e304de094c451426f9a3e257413f82a70cb61afc79c826e84ff347c0dd826f98ca2562071c055138601a404b81d505223b1c152865b03761b1c1a280e304c317547678f471409038e14889c300d2075415281b70caa234a04bc9c304c210e449280d91a3e256c4ef80e31406209403485d5009a03fc27f89df124a21f404b88d11c4206dc0408a4284c3036468f895b104a249443e8ec70cb61afc49283750406280c5e888d08363046408d8b6080a301444044101884221a206cc0d9036204042898a0a820306c42ea85b50b22282a06cc1b10baa347c4e180d90b6a1644492882512b609bc14880690252234206cc9c31a3e09840c580d90a8614fc0e2827100d209fc22a8a9d020200f449141018376040213fc92d12ae27f45fb89f884e31fd43fc87e510463d544134261831606c468f82610a1e09c43fa87f91032038c41142718852270c68f805700d209c449689f913b6107457b8a7b022e049c4ab427188aa108457b42618852270c41289df13f601a420e826084df175481084cd031610a2130c45515ed094e0db82a70cb619047ad41e584a607920d8c1b11252347c46b82539006257a0f2c8a3119e00360ea82910b1a12ac0dd82af0d721b0433086c30c86197c15882b309c2138c0f781f11786059c129854d04fe045400641b19252347c06c854112be281c50684ab055e397c7a340d98baa334a02ac0d91a3e23fc06c87f501b224a40d885d50b72216468f810300aa1cec3b686970ecd03660d885d50b7a098428a8d1f10b20a2c06c81e484c307940d8828b10b2347c694826104de09c450089cb106909c668f885905160794694826104de06c421082711056115464b8b1f04d612bc72e4271870a111c647426f9386205c4e6810308962f946a98b9a84d70f8c21442618baa16e42ba85770b7a098426a8ce484c317542dc85750aee16f4672818b0baa21642de8d1f09a20dec72b8e5d01fe00bc0f083471db907962ea85bd1a3e257c1308515129a0794227880083cb06c42ea8d1f12be16f428a894d070a21640f242619a3e25a40d8828b0f5107966478e870092328206cc29103aa200c00280d90602195478988e283970e541cb803303c900a629b8028836309840e581b1051617542de88591a3e09bc28a83b7038a09ac13888e11152) (ReplayFast.packedGroup 6 0xb20dfc375168502260f389d103e207e40f389d1041615040f889d9041a0dd41bd805f1d72270c07481b5037e161c58d87af011238e2106c1e713a2084c0f8420b83ce27440f889d9005a1ba432b820b041a084e1ba8786841b34441ba805f16161eba105c1f103ce27440fcc3750e6d07c60f389d113b215f405b802d0dd21aac0f5c37510cd079e40989d8831b0bf4178818d07ad07961438c1083af1aac2e185bf028a24d20e8ca3f1a92106a0e3c1c70b86086a0e5c467085225dc0598c968367355c01641b1881236f20d3c59710c501ce6938e2100e6295416c417182e23dba0cdc6570b8235245e24183845e24b20bcc1a7082505ce74e8d6882d30fec7a7408986d602220b1c78f1d3d051e63d8295062a0bec0a34155998624220a8c89d0fb624020a2c81b0ace15bc6a04017802e17720a1c0170c1d019e20a8066825309d413e88ba824f16547dc8aa70a05038639d80e0821f0a4413b8de11a2a043a08bc1b7043d045632c85cb1aa1044657785b315e5043e0e88cbc81cf3cbc06d867081b3044456640cb85fe2efa063c35f06c2143204ecab515e6137458140759f820d5428d40739a4e3884126405381e2014a037c91d10aa020444d40178f96005c03786cd0dd600b2037c01700de01d4039852b0a4e15a4249859a80e316fc291406f802e01bc2cd80170b0e1ec2037c78900e202743748301002e0c4c34e807500de1f0c76785d70f760fac1ba87a4813b005c18986e9018e1f0c29580170f1e195c32580cb013a1d32065c06f00e60862063c01706261ba4325806f00e61efc3ac85370f1e086204ecc790e9501c637480710a661b2c7258017200624d2038c6e90f861f2c332801700e6191c3e3876b0c9a1dfc030c2951c6500b6074859e802f00b400b80d90e960364065801700e201bc38880f5013a050a00bc0cb0f9e01843c480170ba61eec0a2809d8c6a19dc7974017813a1dfc17e801701ce031c3dd40e7813a1dfc17e80cb0f9e2efc297821708f21e92065c0170e8d031e2e88cc9018e085a04ec0170e8e1f3c06587bb1cae03c404e40cb828a18cc331864d0ed500b60308788802f1f3c0308017005a3444073802d021e01c403980cb0eb5043e016874f00de01cc3ae8273036e084c6b540e7805a1d443bb807100e63c343af40cb9e1a1daa016c02d00db04cc066402d805a0c1403680cb0a860d9c0668377026200d4049864901e21dfc04ec09d0ed5032e06580cd88da05cc4cd40cb819a1eea016c0cb011a1eec016808d01ce107c3d240e7860a01c40398bfd044e17445ff85af180500b6016833908dd032e3dd8133011a032c3d240cd8f4a04cc065c7cb00ea01bc1f5869b0d92198c29a807100e6149c565877e802f032c00b8305177e060c1678e56802f174c810806f00e6005c3398163185a2c342348b4502ea2c9422187b0802f1184066807500de174c8108b57002e2d642548e4701ce2d4421e87b081cf01d4037810716b5005e0378075019a19ac1828bbf04422d1c0bc8189093a005c5aa855f16b903362e99021179204cc7098e568197018406580cd01ce0dbc2a240e78196348c23280e7084e01b45df85d300e201bc0398729029e09ec597825516621d6c13b878881cf2efc17f87c70ba601c4037807309522dac0c48729029e2cbc33580170a4a2cdc59684dd1b9a2cca066c36d01971dac23080cb019a08345df40cd8eb603343bb80d982a201bc039816881970bfc065875b019a03643bd844f0ef1036617f85d3019a1ddc06c8591013216d413e8287038a06dc59a40d985fe1de43bd807100de1f1c191838516a6055460040cd80e201cc78640cb80de01cc38c87110e2e1934334864f02d1018603087cf016b1184000409d9c8a1932030c7cf0f76032c17d85d508a6174410e8001042e1dac23b847508c6027410180610169032e3bf87bb0ed601c4039864d15e219a434f86cf0e82032c72587a506ea1f0a065c7a104060dd425b87be818f11dc23a8738816b14fc1a0409d80ea01bc039876f0e3e1e7c3c584290842040c5f68b2b07c22f5204bc6e90d76031449a408786b233da007c0c7079e003c04340939af208fa02ac5c919de197c14982a7036e22c2028c9ff06ea27ca004c58f141d000600480010872052c0c0899a803b0ebc6f34001816a000461d40098316032c0c58055003a002468f80010baa01447248e4706920d141558b81013230c47fd842d017a078c04b40518316015400e80091a3e2e0400085d506760d241a2805101323b3c6f58a4f0126025e4278e211b06395a049c73f013a2d9a028c001003a062c155403d8ae60bca00ec36f1cae062c02a83491a3e17540048dcb1a46092440386d703c2213c38580d91bc63922000c5d500aa0d146e9805500021fd468f8009007a372c1a4820301ce0db4028801d0faa23ca00ec10316e200745dd4051914e2dc43ba8890807b002402a8d1f007a3f4400087f5125a112c101809306920d1472e89350a7e071404b805104b206a43c28dbf113a1054206820b16ca147a049c375000224b468f803d1fa2024a01ec00900021fd4496844b1a3e372c0d9803d019a024e1018001113a080c0e2800900021fd4225820300aa00043fa8d1f069234ac40481a90125033602a820300021fd40048d1f012e0d2412c8275113900060008055019a)))) (q (q (ReplayFast.packedGroup 6 0x4162cb86f881e7079c29589ac819f017c0da81d0815f014c00a812906ea389401686e90afa017c0da81d700be06d47128229108e2914079811680e7389444e893504ea033a029c05306ea0052029c015015e0b2c00a805318ca02bc01686ef0bda017c0da80970a6a0dbc0158105083a26b40cf89aa80a7232c057802d0dde17b4374864b002a017c0da857d022e01cc029812901e629440aa83d10d5503ce01686e90c961bbc2f6814507a21592039c015015e045c01686e90cae017c0da88ed113a2adc6a4884d03d222ca029c015015e045c02f802d0dd2192c0da857d00a6294449a80f302a23dec42b4053815e00b43748657002a017c0da8d491cca15ac165807303d2263c029898c80e702bc00a805f009e01cc6b98e62822f017c0da82cb012d02be00a805f036a02bc4aa8e9f123d02be00a822918ca017c0da80af02b603a45f985990dd2192c32b8c7910c2045c455415b802a08a4632805f036a07a40748bf316363a7c4a040af802a08a4632805f036a15f4528889d11fe24d40798e2b10ae1ba40f4864b02a1025e01686e90d96195c4fa891f13e235242c281cd130a09f40fa8e631339014e2a48550802b025c00a8931110a20e4029836d01d227bc18e8a5a80a7025c44280f5005601a422c802d0de2189c08f401583f2025c0c58a13012e2884295893103f2121c00a802d1e2a1ba44c586570cca070c435805310a500560ad836d012e07e400a81b5015d07e601686f30cf2025c79789a883e32884473898b13521f8c49841eb86ea0af20f4c13305fe0cac6cb41dd81e2409204bc02d0dd2036c04b802c838724c43f888e6837f013c6f240af815e25a20d3c35d19ed014e6a48d4b036a014a0c7c57f0f4505a649b82931321058e15a870e825f08a40d38163031e056c2cb82db037e04bc0e184d706f605a41a78f94838708a4269836900e504be0c781a70b2e0b6c0b1812f02b506fe2cb82db0452069c0b1818f02b63194097c4d5085200ac56f8c9b074604ba0d4c391080a3b520b4c6dd125606a40ee81c301520c0411d412f831e06d40d9859f0dd2195c6158169025e097c0f48d5882c7063c0ad85970452058c63280e905b6119c26a8c9e82c7069c01581630fea1164141416382b6058c015818f045206d42cb81bf01e210e40c58466837f13cc5b741a786ea056a0c7c78d02b505a62b58589054223fa0afc04f1a71056e114815b0626165c4e2851d08ce069a0adc18b02b60c4c4b48885052216241d38ba082b7165c28e802b0b2e0b6c12887f48283164c2db412386d60dec26f410f88ca1a82084c0db04fa3b92066c4550055032e20e802a816f06f426140a586120292057ce9f126102262a48a2080ef267c50d402b8056275406680af0112057c0448915019a01dc2e980af016e27444a684610002265c58087ab019638e443981411189033606680770c620222066c02b13aa02241698915019a27440738996819b022403b8593031d01de48a802b13aa033403b8996819b273404480770212274406680af016e175410e8cd310ca11dc3c9874510e1042604480cd015e14046a884b50f06013c25f407782b6274429980cd0056048c03b897b052a27342c080b7021e403c084886e82b701dc13e815b066600ac2c080b70d560dd44da415b805614ac4e94077819a02bc044815b1aa212d4027836b00ed056e0ad89d10f9a043a0adc0af011206d46a881be8247048c0da802b015e02240dd89d11aa22752091cd490cae043a066c089019a245440b85d5015e270c66989cd129a047443940cd932e24544a689cd024621cc0b480cd18f2195c338832f060e0f243d540cd922a056c06681bf837627420b4c915139a056c06689d1016e26ec23a8864819b253414889cd019a02bc04480b71aa206d4652847506ea26ea091c12302b714ac4eb41238b0202dc807810f8ce23cba066c9d5005724544eb852b021e253406680b70056393a087c9d70966043c06684db015e022405b89150b021bb429580710ca6172436c81f50cbe158c134827d132e0c0410e8237036a1f4a087c915019a136c4628581016e1bb42c540cd819a02242ea8001015e334c4398477037d03360878915015e022406685d3177e38e4182897d16860dd41ea89d0819b1e6c05789cd08ea11dc4dd8873011a0c141bb8367019a04b4098803509de024a087c997118a275c3708698815f245405789970b9e048c4e885cb1d9e23140db815b0b9e048c4e885cb1d9e231413b853f1376275c2c080b70d0a13dc4be88730266043a0adc5cf024627442e58ecf118a14fc4dd85810a5202dc4a681b703d603cc10a88728247048c46280af02d2265a091c0b70a86056c091886d10c9048e0ad8543015e2e2c35d86d9132e26ec09189cc82b702242a184c1016e275c230874510ca25f43b18b42815f275c0fc853f0b9e172c76781f10a5202dc48a894d118a26ec2c080af04ea056c04089cd031621ca0fcc1f113a224545fb894c83e307c42a087df13a202242a18001088a02dc0fc820b136e25c44e4420b811208744be8745122907e605a808883e3022410e81eb93ae24544be87f1118906fe23089cc83673c24496408993b215f405b80890366276404481bf03d627420dfc0b7005a08ac3744089922a27640448d8513a102260df89d90112062c4cb81e78926) (q (ReplayFast.packedGroup 6 0x143c03a806705d615ec25e87b3014101d615f84e480e3144c2c880b5000216cc28780a700e21d8403a808900ce03b46cf84e51db9022605a81750bbe11b203ac0ab0152028c04040718156029c05480a3021a019c040813a80cf02ac6ed80a308da11c403390050af212f414e8a2c80df0d9c1bb82030a8616442e88bbf0fb216b421c806f0aae064a037c02f035e33b41b2810b1de501864df81a1170900860d48428803f09fc56f401b843a006c17e8a490015006e00d80611cc607fc3d9401b8042007c00d821d062a398c0e98209020601dc0ff81f504760bf452481fb0aea01bc115403d86ea0542010c21d1cc6074c198821903fe317417e8a49001604e4112803519fe0d9c253808880170244005831905fa04dc17a8077017636340fa80a7007a0a6c2bc857718ba04d4010823b08e211b41df807114fe0052038c35500ea37a4803400b81220bf40058281062e07f47318097046d002e048807118ca031c03b80150016398c18a81f5031a120423583bf17561b3435b80c4801701c406380f5012233fc04b800b08e211ac1768481051208d2005c09119fe0ab41df815b046a0cec167800a82b702446328077002a0ab402981f517561b34564807281eb024467f82211cc605c458c40c7812231940068dc70aee15e414a80c70e0e095c240846b1b2230b428640c7852a15dc0488c65001a33fc6e380210006025c0bb82d908e23644063409785b60912038c053004202442c0823b00ee070c2958e4f0d7e01c473181f502b62e2c2ca8097002901c603b852b0b02008411d81c30b92197c03886d90d12045c039818701ea062400a85410a22096c2b28ec5054207b40788d1b04ed0626010824881eb01dc03886c51e8e0862048c0f50042070c00a80910d6e01dc25682af00a503d602980770a56070c01081550476160472780f50d9e0a540308219039a07d4380860481eb0084029823b038603d40c44091847602420c4c91b00e5061e1488072827f2d345ff813f1731060e08c8ad88303305412c8a9082ff096456a415b843201dc0e986108293086c039412188da11c42408a2c8207008402f40bf80423442040c181030d0086099846d00da062c01080bf0312020423840bf85fe0bd40fe827b090211b2040c3bf00da062c01080af0102005417f848118be351c0bf8077185a0c6c1b080bf1cb2098c2bb850d03a61482040c08100d902de1b6824c815f02bc17f8e411d9e127c2ec40af82663904057840d08e102be720818b1b7d025e731806108650226214820d09b6146c65b40819ed617aa037c1c100e90166632800d801a371c02c400d802a082c10c82ad001a014a02cc219002a0ab405b4029805201641b48529055a31740e181330476060c3d38096805301640e1818b0476060c04b80290111016603b83690a520ab42df806f18ba0484040805900a606dc02f40598206066c057827500b1040e09e823b0f2d02061b4852905f60ab43ce8015095a017c66e805280df0bec037879d05b60db4158406f827a0204037808102b6020409e821f02920b6c2368e69020505267e8813d043e0b6c081c19f02063b8c5944081827a08ec15680731d8a197431a814902a2020402f40b7816e014a151c0f3054502de05b805e8567098460e40f581ea087a158c2170a3a071461142ad816a087c0c580f580a603d407442a98b2212d45a0857a854b00540dd805285270dbc5524285816a05e2141c49d01ae0194236427f84c2326a035c39b00d500ae1d2802a84ef0ea40154271870200aa137c4230055099e1ce802a84c30e7c015425f874200aa034c0690055096e210802a84b30e8c0154255889e00aa129c38500550946223802a801f0fbc007403d85f600f203ec07d0c3d05c619e8170803b0d6400e41fb8ffa07ea02cc47900b101f6131807c849b119c24741bd895a06f433382e6847708ec126837500290936029824981d2087c07a8077095a096a11dc0e908f20542117c74500ed08ae133801484531334015422799da1eca079c293052203ca00ac015144505a600a8168839700540e5406f802a01ba10fc015107d002600a800880ab005402a4219802a289a10bc0151089085600a84848427005422b420d802a25da105c015134d07e600a89e683d7005429841e9802a2c9a0f3c0150659075e00a875483a7005427d41d1802a3e8a0e1c0151e39068e00a87d0833f0054493419b802a24720c1c0151095056e00a88fc82ab00544d74151802a27da0a2c015132104be00a8a0e822f005450c4105802a260a079c015127d03a600a888a819f005446a40af802a226a04bc01510a9022600a885e80ef00545144051802a0142039c01512dd017e00a88ee80a7005449b4031811201da016c27d1289005600a81050596014c00a80970f1a00b41ba836b006100b600a878d036a014c01686e90cae017c7d686ef0bda15f4057807306ea35242f7405f812e017c78a8104812f041402f8015012e398c62e813903d63ae402781a306d600d204bc105005a1ba432b8053002a15f47d6837503d6033c0748d45036a060c04b8b1b201e1dc40794105802a0dbc097403180623afc0e040f38afa074c3554097805a1bbc2f68935012e3d3415c40af9c4a1aaa02fc59700a600542ec80af01e604141ba854100be06d401686e90afa066c0eb8e390ee1) (ReplayFast.packedGroup 6 0xa1c03480d8805700044d2827d000e0dd402a8ac706f60dac02b8a010f7a159436d868b00e200ac50a837f0a1e12d439382a880af14d41ba89e880ab015441582511069015612a80cd1401014e000890880871554003403981fe039416c4017800e00042e982830951003e133809480070d9401a83591681000600380430002118c00785b30b560b4c00b80b519fa1ffc01c80031e31010e003804306020004231800f0b6616ac16985d519921c8476781bf0e160d2400740438086361c0038001001e16ac02180ad0b660b4c05c81e300a5010e003800f05a600042d985ab1d721c8402180538e1601467108ced0e29010e003800f002e02d40ca400f800e000400780170085003e003800108c601442d3800f0a32132c1b5837b0af6014c75c84de80a7001c000846300a2003c28c84d50b4e1c8476e80070002118c028800f09220d3a028c0070002118c76f80299a5200a2021c463016a1c8a00bc007060639740038001086e0c0c23180b50baa01443ca80530b56005c0218541096a374c58e82a91cd634442bd81ad05f20a7a021c007002e0004231830300a616ac02884371d86010c1f4837702ba04c41b3872d092e2de2021c0070002118c7c080530b56089c00b805500a21e542a2804300ae02f4001870a80af001c000846300a616ac113801700aa01443ca8303086e3b0c6ed8b4106ca022c11a81fd0101010e6ec8743011608d44cc87eb0a0d005e003800108c602d413580070002014c2d580510f2a1c8402a8043002e015c26b8c0c80af001c02180170002014c2d580510f2a1c8402a8227181901561a4805280870cec0294017800e000402985ab00a21e5439084631a520c0c02b8437016a11142ea805f20021c8402a8059035e2ad45348a8112e62bec57487b301ba2c841f88167049e2a84137809b00860674138801680bf34a402b8dd3066202744b98afb0202258202cd00100aa2ad45348a8112e62bec5748ac101ba2c841f88167049e09bc0a1809b0bce094c37f40558222001a029c0070002118c0288edf1a5202d4135802880a3001c007800108c6124201ecad3183607b46344029803e324a00dc14b032500461b784288013035400385d31d9e001c2e9846119920aaa003c21f0036014c0038091028a0024074815503ae0972004c02900360044057837502a2068c0978053028a045c1b780cb043e002412a803d0516048c6a58e330cb608643468070807b004400d84a518fd00a600d8011000e121c37c801106de004401e80070036024409780e903d20944029858110ed006e008836f000e079c1438007043e0b7c00ac06915850046003801100a600541078144801b0354664400b8a760e2a004c00703a20c840fc82dd02c9001e00482fb000e175c0068cc918ca006c00c8dd90f66002a00dc0070bae002417d800d1992062c22f90251366048409c80fe801b001c014800980a601dc0038009055a00340c5823a801b14ac2c081e900a9002600382ad00a6062c632823b02260052003c00700a60db41b7820b002a006c03b800d0e8a0022006c4ad00a6006c0f481bb0e09001e003823b00a1001e0068007011100264c484750209001e028801b00b2003403b805306ea00541e685c7027a001c12d8116800f0024079816b095a1c9435c8663025e10d435d86d90d9215942b0805f00e6051413c826d0a960b940de81f7061a001a02cc051001a08ec02c808985b6072a02cc3010a8633241ba8ea9011a02dc23380b301260d2c7bc405180a2006c006805301e616040f485c90bd2197c3458059002a0a8c15080f106ea10e4106844504ee07b4726405980a6006c0f48864803702fc006805300b2087a006c00d0b2a022400d81468113025c1528097002a0224496822f1311022602980970112082c05082130e55028604b8089041600540f482050209025e00684b506d60dec75f872681130dd41b6851d043e119c059806915fd0166097811701d20474039400d801a025c02c836f0a3634a41ba8088812f025c1b7800c812f146c04b833103a630d469482190a3632c4129819f036e033a04bc2190a36349c1ca80a104a6025c0cf40a181422bca04bcd27072a00341ba8097055a06d402f8275054e196c32081f3014301a410f40978a360226214820d042a32aa006c517001a086400a84ab0112014c15782a50a661b0432f8d49028a006c0a44089802a12ac10b81c503d6014c51884c50e0a1b0411d865f017e05a415040758172345a008c091002101c6129802a80cf0b640988034801f02d4289800f000217541e3872307c6334a01cccfd1bb5003e0338001016a003c0c88dc502da11b2007c513001e0074675846a801f000418184370a26143c05a85b300e205740ba800f0406071401c807505662a4a03ac25b11b100e60e282430072307a007c001060610dc289850f016a16cc2ea8cd300e205740ba8dd90f66003c56c8a37146a090c60f87f503da06ec071840f1059003e0ba850f0a26203c0d9807514ba29d456a8a93149603dc044844304e22b742348ad70462003a044c25b1a6101d613087f7172d01c619f814d08e1019e000843700ce00042ea80b50b6601c42e7834f05f61644180850f02be0c0c05580a71dba13948148dc108d901c605580a70152028c040857080cf01c400085b3043a372c05a85910a26))) (q (q (ReplayFast.packedGroup 6 0x2d6350800681670b1c00340af80022a62056c00101a102ae000898680cb000403240a780021eda052ce57000d028e0008c5481431acc003409d8002180a04dc0011f3102660008ef6812f30a400340939712001a048cd05000d02360cc8006811316f400340858b6a001a041c5af000d02062e9800680f7169400340798b26001a03bc591000d01ce231800680e300044ce406d80020a32035c001101901a6287800680cf144c00340638a2a001a02bc5b3000d01462dd8006809716e40034047800226aa022c0011349010e2d8800680770c441cc40398002064a01bc00105a900be00089bc804700044d0401b8002006a00fc0070072007c0118c1f193614543fa81bb005d008e003801f0046144c23181988047008c0ba8007003e326c28a831100722f8c01b803b192e10fc415403b800e118c00f4037800e007c01c8c991bda32344158441008900a600081728047001c00f80390fea00a4011820905fa326c28a802f0376307c0d281c9006e011c0258ad9169a04fc06180831ade01aa017c039107100a600f80290076010c028802f00ea11b2017c00700020a64017859303be0b340bd8f8c80a3001c00f8513193500ee5ff8001003e00a4021823300763222021c10f000d00ee01c880505c6319c003800100f6007c014859308c6010c14b89b315ea0b243f680628053000401c8a711629007e00f8c97007634a4003801f192e00e42c88199108216e401485cd15b2097c646835909ea0014120804f00de0df201dcc8d04be2b62011c0390051007e003800100a234a46468461086e2e642228039003e16b42d38ad90076180c0c98af5027a019c129882f1016015c5ff80df01f2184c699862900462f8c0b08d2f1ce6049405240238002064c7738af50c06008a033c00103263b9c09e8af50c062e6401d80391042015c5ff80df01f2184c699862d17c6008e0b78db501a2008c6378305099e07b460f4057827a28d451b803902ea053403c814f17c62d3406085d101ba14a407c86190c2e11d42ff8084803f0144694801f1919014664d800700021644230850f044e2b6460f81ed0e2631ba01ccad900d2001c000805102de2b640ba8d771732046c64b84650326001c0008ad91732046c64b846500720ee41ab814080a3001c56c8be3023201162318c968073000401c8af50e2631bc6b281ed0da2307a01cc00708c2001c64b86a100722e646a9818317c500e608d8ad8805300041a68b12802f001c2c882268007000c00b8009801600a400080090325005e0008007002e0dbc143812900063ae401c88070da6011408a8ac31a5201a43378c6a808b0004003836f05aa1f2421b837503722abc0bc8429045100e600380010006395c0c940178006005c0058029887226cc1b1836d0071009e000812903c9005e001800b087226cc15580ff01ca11c41ec80158002071403f8129050e060402f400b800e000423081928007001c00b8e570872118c0018d11002a01fc0e280270b662a4c03487f50fd220e40058804804f001c00180170872118c00a81c500fe395c688800103e22a8403487f50fd22014322883c802b001c000843908c6395c75c837506d60a4c0948287002a16ac16a81230af60b640988a84802b00544078c6e8007005c75c804500060dd41b5837b1f6a019a001c007000210e401485b10b46172c18284631d72089c4828027205637647c0808b067e2af423880030fda076c09986af0e6900a6003843908c6395c66a806d04d601442c885ab0051014600380012042335463f843908c6395c2db81bf05aa0144045828f06fa1c2c02ac2b506b90146000830500a101160038001060a005c21c84631cae16b42d38c7f20423e04113806d1bb2011404580518c922bd44cc4045800e000472b83d308d611c42ef812d032d005e00b801d886e001c000805104463ae40288055003a0c1407e85cb00ae123c54184190f66021c2148471008a08a4099850680af001c00085cb00ae16442c987c901c21c4c7ca40578b96089c02b40559f6a0d0a028c007003a0c1475c80510b96168402a834309aa015e0d7804480ab007418280fd1d72089c02281af091e2a0c2ab8419010e14640d384bb08e20bbc2e2404580021cd411e8075008a11b2028c01d01f603f463f8cd5204201b4028836302960b62028c0071d72124467b8d090b220d94795846b139e16e415a824a803b001c2e990210296048200bc001000e03c402a85d308c2005c0bc8d77003a01c40288057121209d403940518002001c2e9846102f201c444e80511a460dbc47487a911cd0146000800711ae3ae412a806915b62bbc3e4825300a223a454e850f00fd015e00080070ba611840bc807104e601cc494807704aa015a03bc0071a460dbc49985db126101ce0008bb5036e0a9c32d864103e63e7403481cf06de071450382870402017a038c007000220343fa87e904e62ed40db883906de026426a82870cde304a02ac0011a22015440687f50fd220143f1883c80ab03c402a836d06de01fc00088c900e601c448489a5133a11d43cb4073916622744238ba880e335ac3388657054e29140c7893080ab0154034811f0c4a189c32b867700e235ac0008975121101c64598d4b1139017e00081c500fe04a41438c1680b31184003402b80022694496802b142620d403480ea80af) (ReplayFast.packedGroup 6 0x341ba836b05b10036003800d001e035c1ec806508e1003e68482ab029611c2006c5190451001e0008077000e015c03480670026003400c81bf002a06e40d380870c4200dc15a80970e66003a00ac001000e015c21c400d8002001c02b800d00ce004c0348014801b000400380830019004e00080370002001c03380c10026035c041807707c60ddc05285d11aee3f8c0ac80d11f8e3faa009c001000e019c02b80d719ce020c08384291b7a06c47ea80b1006e029c4e08fe3012d001e00080d5019a027401c800500260e1c0a78ebf000e406c15d8017012612ec077849706ee0b6200bc00101aa033404e8005000e406c0b1809e800f001406a80070072004c17f80c3019a027403b801700360b442ac88ea803702740b780731bdd005e000802d0009004e000800700861744000800500ee004c02a84bb000e035404e80771c3e1422009c00701aa00e475f8077002e004c03986211c6d004e00b8013000e001406a8039013a030c03980ad19f23f22009c01301aa344401c4017800a076406a80391d7e005c01a809d1b7e3ea200bc013003e0ddc2a240138002035401c8013013a033403b80371d7e005c00d8efd0ab20adc3108504802f000406a8039002600dc14a81330131004e000800701aa00e4182809d019a007c75f8037017e156400b8025040e08d40ab80c7011602b43988012803f0004003803701aa027425a80139c3e049a003c077010a020475f8039138200140a9800500f20214040809d00723afc4e0800100f215ec6ed8162800b00dc000c00100e60014015800100e6001412d80c1003d001602c80018026001c0008021014602ec0028051012201e43b680271ae21e62013ca151416112c41d4005800e00840318005126600c40234005800e001400082690052009c496836d009e107c48f4029800a001c0318a1306da013c20f89ee804f06ec2998e7d0d821aec33c86d90aca3cbc0374005800e018c0008021016a1db4002802703aa23fc4b481bb03ba130a009c007193e018c0108029016a004c013ca1d12d628945fb8932802700040038021005202d43b680a3017603a402e40078002009c00380910026007c3c880c48027001c04880270025001e01580070001009e0008077009602040158007816e096c00f4001800201dc04680670096020400340018002011c013827d18e200cc0368c6a8067097c5614027804e0004499804700c600c60738a1c804f000402389330122001c073836f1439000602080bd0002022402885cb0aea01e401384d91ae21cec1988798804f00040288079011217342e5802701c23e52000c03100020cc401f40318062018c0008041017a00ec76e403180b60006020826304ca02f402481e10066000463b80310a320e4c06e8c6a806331a463881e1035600cc74e8063004e18141cc8ddd16ea02aa000c04104c601240f081ab0e763a7406480010c0a2e140c2806100c6377439d804104c609942a3808f007a1d9c01880ab00a610ec0e34061817a146463f8547012a034c00f40499d3a01e405a804b000e17342e5806300c2009a020c0410092078c74a8079016a01440648c1100fe018c003406f808a107c1b6807080b700140ea8007016a257c00082531a5231aa020c3311f4e3e540028041007e016c1d7806d9ff601ba02dc55f19ae007a01fc005007e0102027c01f015e10a455980211c32013c0138049000a016c1d8804100da00fe01f84dd1e0901b64f88933143a011c29a810880b702bc21480211566013c01380491f29013e010806300a201e40f18f94804f071403f802680933a740f18e9500f22e14025402180ce0232003c0070042007c0098228804300a47fd842906ea1464649825f15bd001e03b804b0b960234014800709da008400f806f04b21dca003c077009617342e5808d017200a4003805b003e2c7c27e842907ca08fc0248ad5048e31aa024c25f15ba2b0c21e80ce800f0c44027837d000e0712014c029017201247d38b110a8d0126014808d00ce02ec05b801f01be1a3a014c029193a177c03a80e300da32847b985df00ea369427e853d02fa02cc0f18449009100a603e8029017602a406c801f06da02ba06cc41701b2018c1de40d994722854244893310ca2872054c0bb016e036400f402980523e9c2a38c9f1d2a004c05480bd0862007a014c3311f4e151c64f873b00c601e402585cb005101f619880e5191e01746508c9f01ba00a429485cb0b9e012c018857700f201f427580491916086c029402980be3a746508029009615dc03c807d0e76322c3028031184206ec02940dd80c6094c06e40298b9a3a7402f80291d360182072cc9f01ca01e402585cb0b9a03ac1cb839901d2018c188802900bd039664f80e501d203ae05d84051ee503a61cb839900c60c4419240e583c2078c0198ae281c701d472a401381be004c0bf8c8e81bf099c1308ada81bb152450640d9812a2b6c1308397191d025612c8267072e2b52037c01f04b22b0a029c7ad00a5016e12c826715a9003e02d800f1011016e42e809504be016a016c2b509350006000802c800f01bc00340d5850a001a068c0010471033e0008756819b000457a40cb80021922064c0010251031e00080c8818b000409540c3800208ca060c0010dc902fe0008712817700043a440b99082001a05bc001161d)) (q (ReplayFast.packedGroup 3 0x1c06082288007006c0088009003202040098017008a112c51e8002802f0064040801304fa005c48f892d0896107c65a80af190d005e13e85cd0102005c0dd80db0c7e19c40f78d4d039e0c1c1078cf3045a17ba00dc0090a6602043fa881f021201aa008c009004614cc0408a0113c624a420f8108801300440048a0680230064040801306de004400d82291e762aba004c839010200242258a128013004c02f8439003a002200dc0190102004c1b7836b002208a435e844d155d003e007843880033fcc00040198106000200bc07b0001005602b80008027010c000400f801a0d8c026836d04220b62006c04d0422) (ReplayFast.packedGroup 2 0x2000c17f800f00b210dc72081330135000e005800e80030004039800e8003000400a800d0871000600280790006028404280c3005e005401c8007019a01e4236846b000205d40a5814f029a0b4406585790e5e1c2a001c00500320204009800306da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23946 : (runProg 6 (evenMask 217) (s23946,get4 s23946 0) p23946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h90 h98 h106 h107 h109 h110 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s23946 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1070,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1070,Z1070⟩,⟨(R u7 Z1997 7),Z7379,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3376⟩,⟨⟨Z267,(R (R Z5041 u63 63) u127 127),Z267,Z267⟩,⟨Z1210,(R (R Z6762 u52 52) u68 68),Z1210,Z1210⟩,⟨(R u109 Z2429 109),(R Z7716 u52 52),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3645⟩,⟨⟨Z500,(R (R (R Z5339 u63 63) u90 90) u127 127),Z500,Z500⟩,⟨(R u126 Z1541 126),(R (R Z6881 u52 52) u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2659,Z3877⟩,⟨⟨(R u80 Z787 80),(R Z5538 u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1767,Z7090,Z1767,Z1767⟩,(R u62 (R u57 Z2972 57) 62),Z4422⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4869 u76 76) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1106,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1106,Z1106⟩,⟨(R u56 Z2047 56),(R Z7527 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3428⟩,⟨⟨(R u7 Z317 7),Z5211,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z6804 u52 52) u68 68),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2497,(R Z7765 u28 28),Z2497,Z2497⟩,Z3677⟩,⟨⟨Z599,(R (R Z5383 u90 90) u107 107),Z599,Z599⟩,⟨(R Z1601 u127 127),Z6900,(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2740,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,Z7154,Z1827,Z1827⟩,Z3102,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4926,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R Z6715 u68 68),Z1129,Z1129⟩,⟨Z2198,(R Z7586 u52 52),Z2198,Z2198⟩,Z3512⟩,⟨⟨Z334,Z5251,Z334,Z334⟩,⟨Z1379,(R (R Z6827 u52 52) u68 68),Z1379,Z1379⟩,Z2560,Z3783⟩,⟨⟨Z670,(R (R Z5430 u63 63) u127 127),Z670,Z670⟩,⟨(R u80 Z1642 80),Z6976,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u126 Z2816 126),(R Z4107 u117 117)⟩,⟨⟨Z909,(R Z5678 u107 107),Z909,Z909⟩,⟨(R Z1893 u45 45),Z7211,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4965 u63 63) u127 127),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u71 Z1171 71),(R Z6741 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 Z2280 106),Z7627,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3572⟩,⟨⟨(R u1 Z398 1),Z5298,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R (R Z6847 u28 28) u68 68),Z1447,Z1447⟩,(R Z2635 u52 52),Z3832⟩,⟨⟨(R u7 Z716 7),Z5489,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z7039,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z4266 u90 90)⟩,⟨⟨(R Z967 u84 84),(R (R Z5721 u107 107) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1960,(R Z7250 u28 28),Z1960,Z1960⟩,Z3323,(R Z4772 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4832 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,(R (R Z5807 u107 107) u117 117),Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z7496,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3384⟩,⟨⟨Z287,(R (R (R Z5053 u63 63) u117 117) u127 127),Z287,Z287⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6775 u68 68),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2456,(R Z7736 u28 28),Z2456,Z2456⟩,Z3653⟩,⟨⟨Z518,(R (R (R Z5351 u63 63) u90 90) u127 127),Z518,Z518⟩,⟨Z1554,Z6887,Z1554,Z1554⟩,Z2663,Z3907⟩,⟨⟨(R u80 Z799 80),(R (R Z5571 u63 63) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1787,Z7100,Z1787,Z1787⟩,(R u57 Z3022 57),(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4874 u76 76) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1113,Z1113⟩,⟨(R Z2077 u120 120),Z7547,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3441⟩,⟨⟨(R u71 Z321 71),Z5217,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,(R (R Z6808 u28 28) u68 68),Z1341,Z1341⟩,⟨(R Z2501 u110 110),Z7824,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3696⟩,⟨⟨(R Z625 u45 45),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1605 u127 127),(R Z6907 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2772,(R Z4030 u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R Z5642 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1844 u34 34) u52 52),Z7163,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,Z3106,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4933 u117 117),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u7 Z1141 7),(R Z6720 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,(R Z7592 u28 28),Z2248,Z2248⟩,Z3524⟩,⟨⟨(R u7 Z340 7),Z5262,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,(R Z6833 u68 68),Z1389,Z1389⟩,(R (R Z2586 u34 34) u52 52),Z3801⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z5445 u107 107),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u80 Z1649 80),Z6988,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u56 Z2826 56),(R Z4190 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5689 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u109 Z1902 109),Z7220,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z4717 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4991,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1182,(R (R Z6746 u52 52) u68 68),Z1182,Z1182⟩,⟨(R u109 Z2336 109),(R Z7688 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3594⟩,⟨⟨(R u65 Z424 65),(R (R Z5306 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1475,(R (R Z6854 u52 52) u68 68),Z1475,Z1475⟩,Z2643,Z3859⟩,⟨⟨(R u7 Z723 7),(R (R Z5498 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1744 98),(R Z7043 u28 28),(R u98 Z1744 98),(R u98 Z1744 98)⟩,(R u57 Z2939 57),(R (R (R Z4310 u63 63) u90 90) u127 127)⟩,⟨⟨(R u20 Z973 20),(R (R Z5737 u63 63) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u98 Z1969 98),Z7261,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z3327,(R (R (R Z4783 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4842 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,Z5838,Z1088,Z1088⟩,⟨(R u71 Z2021 71),(R Z7512 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3390⟩,⟨⟨Z295,(R Z5196 u90 90),Z295,Z295⟩,⟨(R u57 Z1239 57),(R Z6795 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7751 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3661⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5357 u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1578 u63 63),(R Z6891 u28 28),(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2695,(R Z3983 u76 76)⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5586 u63 63) u127 127),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R Z1813 u107 107),(R Z7118 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u121 Z3046 121),Z4486⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4885 u76 76) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,(R Z6395 u52 52),Z1119,Z1119⟩,⟨(R Z2081 u120 120),(R Z7559 u52 52),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3447⟩,⟨⟨(R u71 Z326 71),Z5233,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),(R Z6814 u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2516 57),(R Z7832 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3756⟩,⟨⟨(R u109 Z632 109),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6921,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u62 Z2781 62),Z4054⟩,⟨⟨(R u65 Z856 65),(R Z5654 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1850,(R Z7168 u52 52),Z1850,Z1850⟩,Z3116,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z4943 u90 90) u107 107),Z88,Z88⟩,⟨(R u7 Z1148 7),(R (R Z6729 u52 52) u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2252,(R Z7596 u28 28),Z2252,Z2252⟩,Z3533⟩,⟨⟨(R u71 Z363 71),(R Z5280 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,(R (R Z6837 u52 52) u68 68),Z1393,Z1393⟩,(R u98 Z2598 98),Z3809⟩,⟨⟨Z683,Z5457,Z683,Z683⟩,⟨Z1654,Z7016,Z1654,Z1654⟩,(R Z2851 u63 63),Z4203⟩,⟨⟨(R u20 Z919 20),(R (R Z5697 u63 63) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1939,(R Z7225 u52 52),Z1939,Z1939⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4998 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z6752 u68 68),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z7693 u28 28),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3615⟩,⟨⟨Z440,(R Z5313 u90 90),Z440,Z440⟩,⟨(R Z1495 u125 125),(R Z6866 u68 68),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2647,Z3863⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5509,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z7048,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,(R u57 Z2946 57),(R Z4334 u107 107)⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z5746 u63 63) u127 127),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z7284,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3351,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4850 u76 76) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1101 u30 30),(R (R Z5852 u63 63) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 Z2036 56),(R Z7520 u52 52),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3422⟩,⟨⟨(R u7 Z304 7),(R (R Z5204 u90 90) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),(R Z6800 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u80 Z2487 80),(R Z7760 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3670⟩,⟨⟨Z555,(R Z5366 u90 90),Z555,Z555⟩,⟨Z1582,Z6896,Z1582,Z1582⟩,(R (R Z2715 u84 84) u120 120),(R Z3999 u76 76)⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z5602,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R Z1817 u107 107),(R Z7132 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1125,(R Z6555 u28 28),Z1125,Z1125⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R Z7578 u28 28),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122)⟩,Z3501⟩,⟨⟨(R u71 Z330 71),Z5245,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,(R (R Z6819 u28 28) u68 68),Z1373,Z1373⟩,⟨(R u121 Z2542 121),(R Z7849 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩,⟨⟨(R u109 Z644 109),Z5420,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1637,Z6954,Z1637,Z1637⟩,(R u62 Z2789 62),Z4079⟩,⟨⟨(R u20 Z877 20),Z5661,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u98 Z1858 98),Z7203,(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R Z3120 u122 122),(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),(R Z6736 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2262,(R Z7616 u52 52),Z2262,Z2262⟩,Z3566⟩,⟨⟨(R u71 Z370 71),Z5292,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z6843 u28 28) u68 68),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R Z2608 u122 122),Z3827⟩,⟨⟨(R u80 Z690 80),(R Z5475 u107 107),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z7024,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4239 u117 117)⟩,⟨⟨Z958,(R (R Z5707 u63 63) u127 127),Z958,Z958⟩,⟨(R u98 Z1951 98),(R Z7238 u28 28),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R (R Z3315 u120 120) u127 127),(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5011 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u56 Z1198 56),(R Z6757 u68 68),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u62 Z2368 62),Z7698,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3619⟩,⟨⟨(R Z462 u42 42),(R Z5320 u90 90),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1499 u125 125),(R Z6875 u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2652,Z3873⟩,⟨⟨(R u71 Z746 71),Z5525,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1757 98),Z7084,(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u121 Z2962 121),Z4375⟩,⟨⟨Z1044,(R Z5796 u107 107),Z1044,Z1044⟩,⟨(R u7 Z1992 7),Z7316,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3359,(R (R Z4804 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4821 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1072 u117 117),(R Z5802 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2007 71),(R Z7390 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3378⟩,⟨⟨Z268,(R Z5043 u117 117),Z268,Z268⟩,⟨Z1222,(R Z6766 u68 68),Z1222,Z1222⟩,⟨(R u109 Z2431 109),Z7723,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3647⟩,⟨⟨Z503,(R Z5341 u90 90),Z503,Z503⟩,⟨(R u126 Z1542 126),(R (R Z6883 u52 52) u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2660,Z3878⟩,⟨⟨(R u80 Z788 80),Z5540,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1768,Z7091,Z1768,Z1768⟩,Z3018,Z4424⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4870 u76 76) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R (R Z5862 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2048,(R (R Z7529 u28 28) u52 52),Z2048,Z2048⟩,Z3430⟩,⟨⟨(R u71 Z318 71),(R Z5213 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6805 u68 68),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u80 Z2498 80),(R (R Z7768 u28 28) u52 52),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3689⟩,⟨⟨Z620,(R (R Z5384 u90 90) u107 107),Z620,Z620⟩,⟨(R Z1602 u127 127),Z6903,(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2741,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨(R u65 Z843 65),Z5632,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,Z7155,Z1836,Z1836⟩,Z3103,(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4928 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1132 7),(R Z6717 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,(R Z7588 u28 28),Z2207,Z2207⟩,Z3515⟩,⟨⟨(R u7 Z335 7),Z5253,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1385,(R (R Z6829 u28 28) u68 68),Z1385,Z1385⟩,(R (R Z2581 u34 34) u52 52),Z3784⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z5431,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1643,Z6978,Z1643,Z1643⟩,(R u126 Z2818 126),Z4114⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5679 u63 63) u107 107) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1894,(R Z7213 u52 52),Z1894,Z1894⟩,(R u62 Z3181 62),(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4967,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u71 Z1172 71),(R Z6743 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2282 106),(R Z7633 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3589⟩,⟨⟨(R u65 Z415 65),(R Z5299 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R Z6849 u68 68),Z1461,Z1461⟩,(R Z2637 u52 52),Z3833⟩,⟨⟨(R u7 Z719 7),(R Z5490 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 (R u98 Z1740 98) 106),Z7040,(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5724 u63 63) u107 107) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u98 Z1962 98),(R Z7252 u28 28),(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z3324,(R Z4773 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4833 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1077,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z7497,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3385⟩,⟨⟨Z290,(R (R Z5056 u63 63) u127 127),Z290,Z290⟩,⟨(R Z1232 u120 120),(R Z6776 u68 68),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2459,(R Z7737 u28 28),Z2459,Z2459⟩,Z3654⟩,⟨⟨Z519,(R Z5352 u90 90),Z519,Z519⟩,⟨Z1564,Z6888,Z1564,Z1564⟩,Z2664,Z3931⟩,⟨⟨(R u80 Z800 80),(R (R Z5576 u63 63) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1788,Z7102,Z1788,Z1788⟩,(R u57 Z3032 57),Z4471⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z6149,Z1114,Z1114⟩,⟨Z2078,Z7548,Z2078,Z2078⟩,Z3443⟩,⟨⟨(R u71 Z322 71),(R (R Z5221 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1355,(R Z6809 u68 68),Z1355,Z1355⟩,⟨(R u57 Z2509 57),(R Z7825 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3727⟩,⟨⟨Z626,(R Z5397 u90 90),Z626,Z626⟩,⟨Z1606,Z6912,Z1606,Z1606⟩,(R u62 (R u56 Z2774 56) 62),(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R u65 Z851 65),(R (R Z5646 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1845 98),Z7164,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z3107,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4935,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R (R Z6721 u28 28) u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2249,(R Z7593 u28 28),Z2249,Z2249⟩,Z3528⟩,⟨⟨(R u7 Z341 7),(R Z5264 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1390,(R Z6834 u68 68),Z1390,Z1390⟩,(R u98 Z2589 98),Z3803⟩,⟨⟨(R u80 Z679 80),Z5447,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1650,(R Z6990 u52 52),Z1650,Z1650⟩,(R u56 Z2828 56),(R Z4191 u90 90)⟩,⟨⟨(R Z915 u90 90),Z5691,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1920 u117 117),Z7222,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 Z3201 126),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨Z163,(R Z4993 u107 107),Z163,Z163⟩,⟨(R u20 Z1183 20),(R Z6748 u68 68),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z7690 u28 28),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3608⟩,⟨⟨(R u65 Z427 65),(R Z5308 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1485,(R Z6863 u68 68),Z1485,Z1485⟩,Z2644,Z3860⟩,⟨⟨(R u7 Z725 7),(R (R Z5502 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u106 (R u98 Z1746 98) 106),Z7044,(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,(R u57 Z2941 57),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨(R u20 Z976 20),(R Z5739 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1974 u110 110),Z7274,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3328,(R (R Z4786 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4843 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1097 u30 30),(R (R Z5842 u63 63) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2022 71),Z7515,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3412⟩,⟨⟨Z296,(R Z5197 u90 90),Z296,Z296⟩,⟨(R u57 Z1242 57),(R (R Z6796 u28 28) u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z7752 u28 28) u52 52),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3663⟩,⟨⟨(R Z545 u107 107),(R Z5361 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1579 u63 63),Z6892,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2700,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5589 u107 107),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1814,Z7123,Z1814,Z1814⟩,(R u121 Z3048 121),Z4490⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4887 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,Z6515,Z1121,Z1121⟩,⟨(R Z2082 u120 120),Z7561,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3451⟩,⟨⟨(R u71 Z327 71),(R (R Z5234 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1365 u28 28),(R Z6815 u68 68),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2518 57),Z7843,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3760⟩,⟨⟨(R u109 Z635 109),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6925,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u62 (R u56 Z2783 56) 62),Z4055⟩,⟨⟨Z859,Z5656,Z859,Z859⟩,⟨Z1852,Z7169,Z1852,Z1852⟩,Z3117,Z4650⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4945 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),(R Z6731 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2259,Z7613,Z2259,Z2259⟩,Z3534⟩,⟨⟨(R u71 Z364 71),(R (R Z5281 u107 107) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1427,(R (R Z6839 u28 28) u68 68),Z1427,Z1427⟩,Z2599,Z3823⟩,⟨⟨Z684,(R Z5460 u117 117),Z684,Z684⟩,⟨(R u1 Z1672 1),Z7018,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z4206⟩,⟨⟨(R u20 Z921 20),(R Z5698 u117 117),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1945 u34 34),Z7227,(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R u126 Z3302 126),(R (R Z4735 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5001 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1193 20),(R Z6753 u68 68),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z7694 u28 28),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3616⟩,⟨⟨Z443,(R Z5315 u90 90),Z443,Z443⟩,⟨(R Z1496 u125 125),(R (R Z6867 u52 52) u68 68),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2648,Z3864⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5515,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u98 Z1754 98),Z7049,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u57 Z2948 57),Z4342⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5748 u117 117),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u7 Z1986 7),(R Z7285 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3352,(R (R Z4793 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4852 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1102 u30 30),(R Z5853 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2041,(R Z7522 u28 28),Z2041,Z2041⟩,Z3424⟩,⟨⟨(R u7 Z306 7),(R Z5206 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1279 121),(R Z6801 u68 68),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2488,(R (R Z7761 u28 28) u52 52),Z2488,Z2488⟩,Z3671⟩,⟨⟨Z561,(R (R Z5369 u90 90) u117 117),Z561,Z561⟩,⟨Z1590,Z6897,Z1590,Z1590⟩,(R (R Z2717 u84 84) u120 120),(R Z4002 u76 76)⟩,⟨⟨Z811,(R Z5604 u117 117),Z811,Z811⟩,⟨Z1818,(R Z7133 u28 28),Z1818,Z1818⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4512 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1126,Z6675,Z1126,Z1126⟩,⟨Z2193,Z7581,Z2193,Z2193⟩,Z3503⟩,⟨⟨(R u71 Z331 71),(R (R Z5246 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,(R Z6822 u68 68),Z1375,Z1375⟩,⟨(R u121 Z2547 121),(R Z7851 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3776⟩,⟨⟨Z646,Z5424,Z646,Z646⟩,⟨(R u80 Z1638 80),Z6955,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u62 Z2790 62),(R Z4086 u107 107)⟩,⟨⟨(R u20 Z879 20),(R (R Z5662 u63 63) u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1861,Z7204,Z1861,Z1861⟩,(R Z3121 u122 122),(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4957 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),(R Z6737 u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2264 u42 42),Z7623,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3568⟩,⟨⟨Z387,Z5293,Z387,Z387⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z6844 u28 28) u68 68),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2613,Z3828⟩,⟨⟨(R u80 Z692 80),(R Z5476 u107 107),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z7025 u52 52),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z961,(R Z5718 u107 107),Z961,Z961⟩,⟨Z1954,Z7243,Z1954,Z1954⟩,Z3319,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5023 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1199 20),(R Z6759 u68 68),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2401,Z7713,Z2401,Z2401⟩,Z3620⟩,⟨⟨(R u106 Z473 106),(R Z5321 u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u126 Z1530 126),(R (R Z6876 u52 52) u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2655,Z3874⟩,⟨⟨(R u71 Z748 71),Z5527,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 (R u98 Z1758 98) 106),(R Z7085 u28 28),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z4387 u107 107)⟩,⟨⟨Z1046,(R Z5797 u107 107),Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z7322 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3372,(R Z4806 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1073 u117 117),(R (R Z5803 u107 107) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2010 71),(R Z7491 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3380⟩,⟨⟨Z269,(R (R Z5046 u63 63) u127 127),Z269,Z269⟩,⟨(R Z1229 u84 84),(R Z6768 u68 68),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7727,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3649⟩,⟨⟨Z514,(R Z5345 u90 90),Z514,Z514⟩,⟨(R u126 Z1546 126),Z6884,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2661,Z3879⟩,⟨⟨(R u80 Z794 80),(R (R Z5541 u63 63) u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1773,Z7096,Z1773,Z1773⟩,(R u57 Z3020 57),(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4871 u76 76) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1109,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1109,Z1109⟩,⟨Z2052,(R Z7530 u28 28),Z2052,Z2052⟩,Z3433⟩,⟨⟨(R u71 Z319 71),Z5215,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1312 u28 28),(R Z6806 u68 68),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u80 Z2499 80),Z7819,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3690⟩,⟨⟨(R Z621 u45 45),(R (R Z5385 u90 90) u107 107),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1603 u127 127),Z6905,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2743,(R Z4022 u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R Z5637 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z7156 u52 52),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,Z3104,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4930,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),(R Z6718 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,(R Z7590 u28 28),Z2242,Z2242⟩,Z3519⟩,⟨⟨(R u7 Z337 7),(R (R Z5257 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1386,(R Z6830 u68 68),Z1386,Z1386⟩,(R Z2582 u52 52),Z3786⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z5442 u63 63) u127 127),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u80 Z1644 80),Z6979,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R (R Z2821 u117 117) u120 120),(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5687,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1897 u45 45),Z7216,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u62 Z3182 62),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨Z159,Z4968,Z159,Z159⟩,⟨(R u71 Z1174 71),(R Z6744 u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2285,Z7639,Z2285,Z2285⟩,Z3591⟩,⟨⟨(R u65 Z418 65),Z5301,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),(R Z6852 u68 68),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2640,Z3854⟩,⟨⟨(R u7 Z720 7),(R (R Z5493 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1741 98),Z7041,(R u98 Z1741 98),(R u98 Z1741 98)⟩,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z4286 u90 90)⟩,⟨⟨Z969,(R Z5734 u117 117),Z969,Z969⟩,⟨(R u98 Z1963 98),(R Z7253 u28 28),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3325,(R (R Z4775 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1079,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z7499 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3386⟩,⟨⟨Z293,(R Z5193 u90 90),Z293,Z293⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6793 u68 68),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2465,(R Z7749 u28 28),Z2465,Z2465⟩,Z3656⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5354 u90 90) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1565,Z6889,Z1565,Z1565⟩,Z2665,(R Z3939 u107 107)⟩,⟨⟨(R u80 Z804 80),(R (R Z5580 u63 63) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1790,Z7103,Z1790,Z1790⟩,(R u57 Z3033 57),(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4883 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1115,Z6151,Z1115,Z1115⟩,⟨(R Z2079 u120 120),Z7557,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3445⟩,⟨⟨(R u71 Z324 71),(R Z5226 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,(R Z6811 u68 68),Z1358,Z1358⟩,⟨(R u57 Z2512 57),Z7827,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3729⟩,⟨⟨(R u109 Z629 109),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6919,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u62 Z2777 62),(R Z4042 u76 76)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1846 98),(R Z7165 u52 52),(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z3114,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4936 u63 63) u127 127),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u7 Z1145 7),(R Z6724 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2250,(R Z7594 u28 28),Z2250,Z2250⟩,Z3530⟩,⟨⟨(R u7 Z344 7),(R (R Z5267 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1391,(R Z6835 u68 68),Z1391,Z1391⟩,(R u98 Z2592 98),Z3805⟩,⟨⟨(R u80 Z680 80),(R (R Z5453 u63 63) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1651 80),(R Z6996 u28 28),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u56 Z2831 56),Z4195⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5692 u63 63) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1924,Z7223,Z1924,Z1924⟩,(R u126 Z3203 126),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨Z194,Z4995,Z194,Z194⟩,⟨(R u56 Z1186 56),(R Z6750 u68 68),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z7691 u28 28),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3611⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,(R Z6864 u68 68),Z1487,Z1487⟩,Z2645,Z3861⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z7046,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,(R u57 Z2942 57),Z4322⟩,⟨⟨(R u20 Z982 20),Z5741,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1977,Z7278,Z1977,Z1977⟩,Z3335,(R (R Z4787 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4847 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1098 u30 30),(R (R Z5846 u63 63) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2023 71),Z7517,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3413⟩,⟨⟨Z297,(R (R Z5199 u90 90) u107 107),Z297,Z297⟩,⟨(R u121 Z1274 121),(R Z6797 u68 68),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z7757 u28 28) u52 52),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3665⟩,⟨⟨Z548,(R (R (R Z5362 u63 63) u90 90) u127 127),Z548,Z548⟩,⟨Z1580,Z6894,Z1580,Z1580⟩,Z2706,(R Z3990 u76 76)⟩,⟨⟨(R u80 Z808 80),(R Z5594 u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1815 u107 107),Z7124,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u121 Z3059 121),Z4494⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1123,(R Z6549 u28 28),Z1123,Z1123⟩,⟨(R u57 Z2099 57),(R Z7566 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3456⟩,⟨⟨(R u71 Z328 71),(R Z5238 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1369,(R (R Z6816 u52 52) u68 68),Z1369,Z1369⟩,⟨(R u121 Z2535 121),(R Z7844 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3762⟩,⟨⟨Z637,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z637,Z637⟩,⟨Z1634,Z6926,Z1634,Z1634⟩,(R u62 (R u56 Z2786 56) 62),(R Z4058 u90 90)⟩,⟨⟨Z864,Z5658,Z864,Z864⟩,⟨(R u98 Z1855 98),(R Z7170 u52 52),(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R Z3118 u122 122),Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4950 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),(R Z6734 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2260,Z7614,Z2260,Z2260⟩,Z3563⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5283 u107 107),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z6841 u28 28) u68 68),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u98 Z2602 98),Z3824⟩,⟨⟨Z686,(R (R Z5463 u63 63) u127 127),Z686,Z686⟩,⟨(R u1 Z1674 1),Z7022,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4218 u107 107)⟩,⟨⟨(R u20 Z926 20),(R (R Z5701 u63 63) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1948,Z7233,Z1948,Z1948⟩,(R u126 Z3303 126),(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5007,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z6754 u28 28) u68 68),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u62 Z2362 62),(R (R Z7695 u28 28) u52 52),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3617⟩,⟨⟨Z452,(R Z5316 u90 90),Z452,Z452⟩,⟨(R Z1497 u125 125),(R (R Z6872 u52 52) u68 68),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2649,Z3866⟩,⟨⟨(R u71 Z742 71),(R (R Z5520 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z7052,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,(R u121 Z2955 121),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z1023,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z7287,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3353,(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4853 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,(R (R Z5856 u63 63) u127 127),Z1103,Z1103⟩,⟨(R u56 Z2042 56),(R Z7524 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3425⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1280 121),(R Z6802 u68 68),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u80 Z2489 80),(R Z7763 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3672⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5371 u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1591,Z6898,Z1591,Z1591⟩,(R (R Z2718 u84 84) u120 120),(R Z4004 u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R Z5607 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,Z7141,Z1823,Z1823⟩,(R (R Z3094 u28 28) u64 64),(R Z4518 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,(R Z6695 u52 52),Z1127,Z1127⟩,⟨Z2194,Z7583,Z2194,Z2194⟩,Z3505⟩,⟨⟨(R u71 Z332 71),Z5247,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1376,(R Z6824 u68 68),Z1376,Z1376⟩,(R u121 Z2548 121),Z3778⟩,⟨⟨Z652,(R Z5427 u117 117),Z652,Z652⟩,⟨(R u80 Z1640 80),(R Z6961 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u62 Z2792 62),Z4098⟩,⟨⟨Z882,(R Z5673 u107 107),Z882,Z882⟩,⟨(R Z1869 u68 68),(R Z7205 u28 28),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R Z3123 u122 122),(R (R Z4672 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4959,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z6738 u28 28) u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2268 u42 42),Z7624,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3569⟩,⟨⟨(R u1 Z389 1),(R Z5294 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z6845 u28 28) u68 68),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2632,Z3829⟩,⟨⟨(R Z703 u110 110),(R (R Z5477 u107 107) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z7026,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R (R Z2877 u117 117) u127 127),(R Z4259 u90 90)⟩,⟨⟨(R Z964 u84 84),(R Z5719 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u98 Z1956 98),Z7244,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z3320,(R (R Z4768 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5024 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z6760 u68 68),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2408,Z7714,Z2408,Z2408⟩,Z3642⟩,⟨⟨(R u106 Z484 106),(R Z5325 u90 90),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u126 Z1535 126),(R Z6878 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2656,Z3875⟩,⟨⟨(R u71 Z749 71),(R (R Z5531 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1761 98),Z7086,(R u98 Z1761 98),(R u98 Z1761 98)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4418 u63 63) u127 127)⟩,⟨⟨Z1051,(R (R Z5798 u107 107) u117 117),Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z7338,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3373,(R Z4807 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4827 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1075 u117 117),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2012 71),Z7494,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3382⟩,⟨⟨Z270,(R (R Z5050 u63 63) u127 127),Z270,Z270⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6772 u68 68),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2454,(R Z7728 u52 52),Z2454,Z2454⟩,Z3651⟩,⟨⟨Z515,(R Z5346 u90 90),Z515,Z515⟩,⟨Z1553,Z6885,Z1553,Z1553⟩,Z2662,Z3881⟩,⟨⟨(R u80 Z798 80),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1779,(R Z7097 u28 28),Z1779,Z1779⟩,(R u57 Z3021 57),(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1112,(R (R Z5868 u63 63) u127 127),Z1112,Z1112⟩,⟨Z2061,Z7535,Z2061,Z2061⟩,Z3437⟩,⟨⟨(R u71 Z320 71),Z5216,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6807 u68 68),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u80 Z2500 80),Z7823,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3691⟩,⟨⟨(R Z623 u45 45),(R (R Z5388 u90 90) u107 107),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R Z1604 u127 127),Z6906,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2744,(R Z4026 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5639 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1843 u52 52),Z7159,(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z3105,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4931,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),(R Z6719 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2247,(R Z7591 u28 28),Z2247,Z2247⟩,Z3522⟩,⟨⟨(R u7 Z338 7),Z5261,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1388,(R Z6832 u68 68),Z1388,Z1388⟩,(R (R Z2584 u34 34) u52 52),Z3789⟩,⟨⟨(R Z677 u30 30),Z5443,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u80 Z1646 80),Z6986,(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2825,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R Z913 u84 84),Z5688,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u109 Z1899 109),(R Z7217 u28 28),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u62 Z3191 62),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4972,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u71 Z1175 71),(R Z6745 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7647 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3593⟩,⟨⟨(R u65 Z421 65),(R (R Z5302 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1472 u30 30),(R Z6853 u68 68),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2642,Z3858⟩,⟨⟨(R u7 Z722 7),Z5494,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u106 (R u98 Z1743 98) 106),Z7042,(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,(R u57 Z2938 57),(R Z4306 u90 90)⟩,⟨⟨(R u20 Z971 20),Z5736,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1966,(R Z7254 u28 28),Z1966,Z1966⟩,Z3326,(R Z4778 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4838 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z7508,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3388⟩,⟨⟨Z294,(R Z5195 u90 90),Z294,Z294⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6794 u68 68),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2475 u64 64),(R Z7750 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3658⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5356 u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1574,Z6890,Z1574,Z1574⟩,Z2694,(R Z3982 u76 76)⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1791,Z7114,Z1791,Z1791⟩,(R u57 Z3034 57),(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4884 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,(R Z6363 u28 28),Z1118,Z1118⟩,⟨(R Z2080 u120 120),Z7558,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3446⟩,⟨⟨(R u71 Z325 71),(R Z5231 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1361,(R Z6813 u68 68),Z1361,Z1361⟩,⟨(R u57 Z2515 57),(R Z7828 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3754⟩,⟨⟨Z631,(R Z5406 u90 90),Z631,Z631⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6920,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u62 Z2780 62),(R (R (R Z4046 u63 63) u76 76) u127 127)⟩,⟨⟨(R u65 Z854 65),(R (R Z5652 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1847 98),Z7167,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z3115,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4941 u90 90),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u7 Z1146 7),(R Z6726 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2251,(R (R Z7595 u28 28) u52 52),Z2251,Z2251⟩,Z3531⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5279 u107 107),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1392,(R Z6836 u68 68),Z1392,Z1392⟩,(R u98 Z2596 98),Z3806⟩,⟨⟨(R u80 Z681 80),(R Z5455 u107 107),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u80 Z1652 80),(R (R Z6999 u28 28) u52 52),(R u80 Z1652 80),(R u80 Z1652 80)⟩,Z2838,Z4199⟩,⟨⟨Z917,Z5696,Z917,Z917⟩,⟨Z1928,Z7224,Z1928,Z1928⟩,(R u126 Z3208 126),(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4997,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1187 20),(R Z6751 u68 68),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z7692 u28 28),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3613⟩,⟨⟨(R Z436 u105 105),(R (R Z5312 u63 63) u127 127),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1490,(R Z6865 u68 68),Z1490,Z1490⟩,Z2646,Z3862⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5508 u63 63) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z7047,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,(R u57 Z2944 57),Z4327⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5742 u63 63) u127 127),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z7279,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3337,(R (R Z4788 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1100 u30 30),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2030,Z7518,Z2030,Z2030⟩,Z3415⟩,⟨⟨Z298,(R Z5201 u90 90),Z298,Z298⟩,⟨(R u121 Z1276 121),(R Z6799 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2485,(R Z7759 u28 28),Z2485,Z2485⟩,Z3666⟩,⟨⟨Z550,(R (R Z5364 u90 90) u107 107),Z550,Z550⟩,⟨Z1581,Z6895,Z1581,Z1581⟩,(R (R Z2714 u84 84) u120 120),(R Z3995 u76 76)⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5597 u63 63) u127 127),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R Z1816 u107 107),(R Z7130 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3071,(R Z4498 u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z4890 u76 76) u117 117),Z35,Z35⟩,⟨Z1124,(R Z6551 u28 28),Z1124,Z1124⟩,⟨(R u106 (R u98 Z2177 98) 106),(R Z7568 u28 28),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,Z3500⟩,⟨⟨(R u71 Z329 71),Z5241,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,(R Z6818 u68 68),Z1372,Z1372⟩,⟨(R u121 Z2541 121),(R Z7848 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763⟩,⟨⟨(R u109 Z641 109),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u80 Z1635 80),Z6931,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u62 (R u56 Z2787 56) 62),Z4062⟩,⟨⟨(R u20 Z875 20),(R Z5659 u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u98 Z1856 98),Z7202,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R Z3119 u122 122),Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R Z6735 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2261,Z7615,Z2261,Z2261⟩,Z3564⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z6842 u28 28) u68 68),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u98 Z2605 98),Z3825⟩,⟨⟨(R u80 Z689 80),(R Z5474 u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1675 1),Z7023,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R Z2874 u117 117) u120 120),Z4230⟩,⟨⟨Z943,(R (R (R Z5704 u63 63) u117 117) u127 127),Z943,Z943⟩,⟨(R Z1950 u34 34),Z7234,(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u126 Z3306 126),(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5008 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1197 56),(R Z6755 u68 68),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u62 Z2364 62),(R Z7696 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3618⟩,⟨⟨Z454,(R (R Z5318 u90 90) u107 107),Z454,Z454⟩,⟨(R Z1498 u125 125),(R Z6874 u68 68),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2651,Z3868⟩,⟨⟨(R u71 Z745 71),Z5521,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u106 (R u98 Z1756 98) 106),Z7082,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,(R u121 Z2957 121),Z4371⟩,⟨⟨Z1032,(R (R Z5752 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1990 7),Z7289,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3355,(R Z4801 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R Z5858 u117 117),Z1105,Z1105⟩,⟨(R u56 Z2044 56),(R Z7526 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3427⟩,⟨⟨(R u7 Z312 7),Z5210,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1282 u90 90),(R Z6803 u68 68),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u80 Z2490 80),(R (R Z7764 u28 28) u52 52),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3675⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1600,(R Z6899 u52 52),Z1600,Z1600⟩,Z2735,(R Z4007 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5619 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,Z7153,Z1825,Z1825⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4519 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1128,(R Z6713 u68 68),Z1128,Z1128⟩,⟨Z2196,Z7584,Z2196,Z2196⟩,Z3509⟩,⟨⟨(R u71 Z333 71),(R Z5249 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1378,(R Z6825 u68 68),Z1378,Z1378⟩,(R Z2556 u117 117),Z3780⟩,⟨⟨Z657,Z5429,Z657,Z657⟩,⟨Z1641,Z6975,Z1641,Z1641⟩,(R u126 Z2815 126),Z4099⟩,⟨⟨Z897,(R Z5674 u107 107),Z897,Z897⟩,⟨Z1871,Z7210,Z1871,Z1871⟩,(R u62 (R u57 Z3129 57) 62),(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4964,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),(R Z6739 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u106 Z2279 106),(R Z7625 u52 52),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3570⟩,⟨⟨(R u1 Z392 1),(R (R Z5297 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z6846 u28 28) u52 52) u68 68),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R Z2634 u52 52),Z3830⟩,⟨⟨Z705,(R (R (R Z5480 u63 63) u107 107) u127 127),Z705,Z705⟩,⟨(R u65 Z1698 65),(R Z7036 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u56 Z2888 56),(R Z4263 u90 90)⟩,⟨⟨(R Z966 u84 84),(R Z5720 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u98 Z1957 98),(R Z7248 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3321,(R Z4771 u76 76)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5028 u63 63) u107 107) u127 127),Z247,Z247⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z6761 u68 68),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R (R Z2425 u45 45) u63 63),Z7715,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,Z3644⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1536 126),(R (R Z6879 u52 52) u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2657,Z3876⟩,⟨⟨(R u71 Z751 71),Z5535,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,Z7088,Z1765,Z1765⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨Z1054,(R Z5800 u107 107),Z1054,Z1054⟩,⟨(R u7 Z1996 7),(R Z7357 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3375,(R (R Z4809 u76 76) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23946 ok23946)
