import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33443 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7113736199) (lf 57349) (lf 57349)) (node (lf 11476967587) (lf 123151745499176) (lf 11476967587) (lf 11476967587)) (node (lf 14027382921) (lf 1130507970141470742) (lf 14027382921) (lf 14027382921)) (node (lf 1859795) (lf 7010438369321756573716) (lf 1859795) (lf 1859795))) (node (node (lf 79174032212100) (lf 136348502523994) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131661) (lf 1116994970222805044) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 138003608846378) (lf 14027448519) (lf 14027448519)) (node (lf 3383707) (lf 7969741119849947774998) (lf 3383707) (lf 3383707))) (node (node (lf 11879456909) (lf 105560230330392) (lf 11879456909) (lf 11879456909)) (node (lf 1532083) (lf 105559156768832) (lf 1532083) (lf 1532083)) (node (lf 123160269275294) (lf 7969660047360073564168) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260721) (lf 7674593222366639472676) (lf 3260721) (lf 3260721))) (node (node (lf 18143888236565) (lf 8412634117704157593628) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197744825) (lf 1026943867457142880) (lf 141300197744825) (lf 141300197744825)) (node (lf 127008828350631) (lf 122058139828232) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391845) (lf 999913477894701098) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1138823) (lf 112159246352424) (lf 1138823) (lf 1138823)) (node (lf 55528894341157) (lf 1008900880973856812) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044953874094915720) (lf 1130512368456482842) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 2023655) (lf 6125057704176870785044) (lf 2023655) (lf 2023655))) (node (node (lf 95118293082253) (lf 1026906483658555416) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577741) (lf 123151745466420) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206733) (lf 16846143672) (lf 15101206733) (lf 15101206733)) (node (lf 3260687) (lf 1044953870872805398) (lf 3260687) (lf 3260687))) (node (node (lf 12013723795) (lf 7114276888) (lf 12013723795) (lf 12013723795)) (node (lf 12819259559) (lf 9150620994035402981440) (lf 12819259559) (lf 12819259559)) (node (lf 123710025179297) (lf 1071939183813246984) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309887) (lf 1071953479343669284) (lf 3309887) (lf 3309887))) (node (node (lf 846764701413228684) (lf 9150620974244193681436) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1597507) (lf 1130494775062216712) (lf 1597507) (lf 1597507)) (node (lf 1630362445917470762) (lf 1071975467697504264) (lf 1630362445917470762) (lf 1630362445917470762)) (node (lf 3408241) (lf 1071971072335282224) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1409392645) (lf 1116987274916986924) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 918828887755554860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 122056529059872) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153058409375531192) (lf 7969930269934786052116) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 385055) (lf 94561490010136) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 126450951569460) (lf 11879702699) (lf 11879702699)) (node (lf 14497235092) (lf 138003609075782) (lf 14497235092) (lf 14497235092)) (node (lf 3440925) (lf 130856783134746) (lf 3440925) (lf 3440925))) (node (node (lf 10256777031044749778950) (lf 1008892084880736284) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 9224227824150620029098) (lf 9150593979034708475980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369789635) (lf 1071944681371467784) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 127558248333348) (lf 3227975) (lf 3227975))) (node (node (lf 14966579355) (lf 6040223784) (lf 14966579355) (lf 14966579355)) (node (lf 11953940561512599404548) (lf 1130491476795719692) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906480301) (lf 7969660049559096819724) (lf 15906480301) (lf 15906480301)) (node (lf 3506553) (lf 1071967775276744774) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1105927) (lf 105562176667712) (lf 1105927) (lf 1105927)) (node (lf 58827831894059) (lf 1116987273641672748) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 101166210785318) (lf 112713566560397) (lf 112713566560397)) (node (lf 17249018081) (lf 7674566193072293806102) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695903) (lf 136347495333912) (lf 1695903) (lf 1695903)) (node (lf 4362477613) (lf 1008908577555562554) (lf 4362477613) (lf 4362477613)) (node (lf 16711950553) (lf 6051162634893771505672) (lf 16711950553) (lf 16711950553)) (node (lf 3408169) (lf 1071953479075233824) (lf 3408169) (lf 3408169))) (node (node (lf 50029859659795) (lf 85769020932124) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953575611) (lf 1035953265466703958) (lf 12953575611) (lf 12953575611)) (node (lf 130307497435301) (lf 7305658325498614562824) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227993) (lf 127555698212902) (lf 3227993) (lf 3227993))) (node (node (lf 123705863954589) (lf 1026926274868150312) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369543813) (lf 1130494775867523092) (lf 15369543813) (lf 15369543813)) (node (lf 958547) (lf 828759097855049740) (lf 958547) (lf 958547)) (lf 3506559)))) (node (node (node (node (lf 155655) (lf 774704906874748956) (lf 155655) (lf 155655)) (node (lf 12013854883) (lf 136347495645224) (lf 12013854883) (lf 12013854883)) (node (lf 14564335813) (lf 1130522263792844822) (lf 14564335813) (lf 14564335813)) (node (lf 991349) (lf 1044917586854330388) (lf 991349) (lf 991349))) (node (node (lf 614411) (lf 1117015861950873696) (lf 614411) (lf 614411)) (node (lf 11068532859376786292772) (lf 1008911876090232884) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966972619) (lf 1130507971886301232) (lf 14966972619) (lf 14966972619)) (node (lf 3260681) (lf 828759098526138390) (lf 3260681) (lf 3260681))) (node (node (lf 11879587985) (lf 1026932871938015256) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 105560230510656) (lf 12550824083) (lf 12550824083)) (node (lf 14966964382) (lf 5682272789415183171592) (lf 14966964382) (lf 14966964382)) (node (lf 3391797) (lf 7010528450110397169700) (lf 3391797) (lf 3391797))) (node (node (lf 18143888187405) (lf 1116978477548617756) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171361) (lf 1117015860944126048) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266394310) (lf 7969885227341442498568) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359079) (lf 936849889374634032) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1204363) (lf 126452897726504) (lf 1204363) (lf 1204363)) (node (lf 125905692565667) (lf 7527109346167288709164) (lf 125905692565667) (lf 125905692565667)) (node (lf 50033081294923) (lf 138003608715290) (lf 50033081294923) (lf 50033081294923)) (node (lf 1693419988264583256) (lf 1044925283435839508) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 112710479093893) (lf 94560953106456) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488486564) (lf 136347495612468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322190992) (lf 1130514569895690302) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195157) (lf 130857454190614) (lf 3195157) (lf 3195157))) (node (node (lf 29139004497941) (lf 123152416636952) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974287270038) (lf 1026932871938097228) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123709622460577) (lf 7010456377123196321800) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440961) (lf 130854233079844) (lf 3440961) (lf 3440961))) (node (node (lf 2214846491) (lf 864785690750451752) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 1130507969201946632) (lf 13356277955) (lf 13356277955)) (node (lf 893035) (lf 5534689831825006821388) (lf 893035) (lf 893035)) (node (lf 3506545) (lf 130857454403632) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4630814725) (lf 125353386082356) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 918828889097732140) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 1130494776941264932) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105595) (lf 1071975468502810644) (lf 2105595) (lf 2105595))) (node (node (lf 1187979) (lf 94563771711512) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 864793388808405050) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 1130522267282505802) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211553) (lf 7969732118148251156512) (lf 3211553) (lf 3211553))) (node (node (lf 13745439023113) (lf 774704901304713244) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227823600260169882) (lf 1035940071595622476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1035953273856082082) (lf 828752500516749320) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195211) (lf 828759099599880230) (lf 3195211) (lf 3195211))) (node (node (lf 8191210140627843104918) (lf 7113965608) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758931139) (lf 1130500272888872972) (lf 13758931139) (lf 13758931139)) (node (lf 131407076245678) (lf 6051207673089068548108) (lf 131407076245678) (lf 131407076245678)) (node (lf 3375485) (lf 130856783528010) (lf 3375485) (lf 3375485)))) (node (node (node (lf 581639) (lf 1116998270033264704) (lf 581639) (lf 581639)) (node (lf 90068884532267570048622602) (lf 9150593961442522431532) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323533) (lf 1130514568285077542) (lf 130306155323533) (lf 130306155323533)) (node (lf 3162371) (lf 1071944682310991894) (lf 3162371) (lf 3162371))) (node (node (lf 1140957193) (lf 102260621656088) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 1116994970223067194) (lf 106114751783085) (lf 106114751783085)) (node (lf 50033349713947) (lf 1044912088490803208) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 127555698163744) (lf 3195179) (lf 3195179))) (node (node (lf 85232590831888008332066826) (lf 837755299711893532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325103) (lf 1117019159478976598) (lf 12819325103) (lf 12819325103)) (node (lf 1062975421309026468) (lf 1044926382142177288) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3391835) (lf 1071967773129261094) (lf 3391835) (lf 3391835))) (node (node (lf 123708011454621) (lf 112156226453544) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027664488512300269574) (lf 1130507970007253012) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 974899) (lf 972878683977744396) (lf 974899) (lf 974899)) (lf 9060024344)))) (node (node (node (node (lf 548883) (lf 1116978478555529244) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 1117018059967332392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564237449) (lf 1130491477735243802) (lf 14564237449) (lf 14564237449)) (node (lf 991351) (lf 6051252713483388846100) (lf 991351) (lf 991351))) (node (node (lf 1663115) (lf 136347495776263) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 1116998268757737524) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 1130517867491098672) (lf 16040845519) (lf 16040845519)) (node (lf 3195149) (lf 1071953478404145174) (lf 3195149) (lf 3195149))) (node (node (lf 1543675923) (lf 6040502296) (lf 1543675923) (lf 1543675923)) (node (lf 11363716796102272647188) (lf 1035933474257322048) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332555735073) (lf 6272568599774962565128) (lf 53332555735073) (lf 53332555735073)) (node (lf 3359035) (lf 828759099465662500) (lf 3359035) (lf 3359035))) (node (node (lf 10478164982626875818004) (lf 85769021243420) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 141300197695649) (lf 137999045009434) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266164902) (lf 7969903241739952013320) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359083) (lf 130854233178160) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597587) (lf 136348770959400) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 9150422824656682041388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 1130496975696117792) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 141303956185305) (lf 7969741118750436147220) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7526974222789667537028) (lf 112155286634520) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 7114276916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586579) (lf 138004280098878) (lf 6107586579) (lf 6107586579)) (node (lf 3227927) (lf 7674584209669826576410) (lf 3227927) (lf 3227927))) (node (node (lf 10537312403) (lf 1117018059967332376) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 1008918473160212556) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564909216) (lf 6051252706886319079432) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3547567) (lf 999910178957115428) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 1008900880973791272) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 1130517864806744072) (lf 13624729795) (lf 13624729795)) (node (lf 893029) (lf 6124985642184786214924) (lf 893029) (lf 893029)) (node (lf 3424627) (lf 130855172767814) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221568645) (lf 136348770959412) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 1026915279752052780) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 1130507971080994852) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105533) (lf 828747003898052630) (lf 2105533) (lf 2105533))) (node (node (lf 1695889) (lf 94565113888792) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 918836584605384762) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348761) (lf 138004280246352) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326241) (lf 828753601639006240) (lf 3326241) (lf 3326241))) (node (node (lf 48929945346057) (lf 8264916049926136627228) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559213) (lf 125351037190230) (lf 12953559213) (lf 12953559213)) (node (lf 13134604257418382426148) (lf 7674584199774221926408) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178833) (lf 1044931881713664038) (lf 3178833) (lf 3178833))) (node (node (lf 53330676293661) (lf 1008908577555300392) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369609413) (lf 1130517865075179532) (lf 15369609413) (lf 15369609413)) (node (lf 24696946768) (lf 7969732107153134878732) (lf 24696946768) (lf 24696946768)) (node (lf 3473789) (lf 130857454665808) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1630343) (lf 123154362794070) (lf 1630343) (lf 1630343)) (node (lf 102816082649251) (lf 9150620983040286703660) (lf 102816082649251) (lf 102816082649251)) (node (lf 1062963875027697804) (lf 138004682555430) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3227907) (lf 7010501420816051503126) (lf 3227907) (lf 3227907))) (node (node (lf 2214731785) (lf 102261695397912) (lf 2214731785) (lf 2214731785)) (node (lf 97318457409680) (lf 9150611983537613340730) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765561280206010400794) (lf 6051198663690790535176) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3375405) (lf 999917875270189088) (lf 3375405) (lf 3375405))) (node (node (lf 102814874558611) (lf 864776896402423836) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 123152416637018) (lf 35738356162593) (lf 35738356162593)) (node (lf 1612353544697692230) (lf 7305703361494888349704) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3539291) (lf 999917875672842278) (lf 3539291) (lf 3539291))) (node (node (lf 8265006124671624773776) (lf 112157300195368) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15503843527) (lf 138003608666132) (lf 15503843527) (lf 15503843527)) (node (lf 13651122103079349665842) (lf 130856783020044) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 105562176487448)))) (node (node (node (node (lf 1138821) (lf 94567328481320) (lf 1138821) (lf 1138821)) (node (lf 55528894275619) (lf 864785690750517292) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638077577) (lf 1130500273828397082) (lf 15638077577) (lf 15638077577)) (node (lf 974935) (lf 7674566191972782178324) (lf 974935) (lf 974935))) (node (node (lf 80999653353768227677749252) (lf 774704900767711256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 1026932871938015284) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396644407632502292496) (lf 138001461477438) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3326221) (lf 130854232965142) (lf 3326221) (lf 3326221))) (node (node (lf 10403094675) (lf 136347495612440) (lf 10403094675) (lf 10403094675)) (node (lf 12819308711) (lf 8486511185782886891584) (lf 12819308711) (lf 12819308711)) (node (lf 1585320401323032608) (lf 7674521149379438624776) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3522875) (lf 7674638258362913259556) (lf 3522875) (lf 3522875))) (node (node (lf 88521223348365) (lf 1008892085552283676) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933595545760) (lf 1130485978969063432) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712016103) (lf 1044949471886704648) (lf 16712016103) (lf 16712016103)) (node (lf 3506539) (lf 1071967773800349744) (lf 3506539) (lf 3506539)))) (node (node (node (lf 872488965) (lf 1026915282100977708) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 8265006130714777223212) (lf 1368103) (lf 1368103)) (node (lf 113263389532298) (lf 1130512368859136032) (lf 113263389532298) (lf 113263389532298)) (node (lf 1153058410315186392) (lf 972878684514615316) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 385041) (lf 125351036780568) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 123152416636980) (lf 4228259887) (lf 4228259887)) (node (lf 14564352149) (lf 138003609059396) (lf 14564352149) (lf 14564352149)) (node (lf 3195163) (lf 855785094605422618) (lf 3195163) (lf 3195163))) (node (node (lf 47830433718291) (lf 85765396955164) (lf 47830433718291) (lf 47830433718291)) (node (lf 1414164371814629418) (lf 1117004865827717196) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913040483) (lf 7674566185375712411656) (lf 6913040483) (lf 6913040483)) (node (lf 3260741) (lf 1071971071529975844) (lf 3260741) (lf 3260741))) (node (node (lf 12819112095) (lf 102258474123304) (lf 12819112095) (lf 12819112095)) (node (lf 15235375299) (lf 138004682309640) (lf 15235375299) (lf 15235375299)) (node (lf 7315693613) (lf 7010429357724455305228) (lf 7315693613) (lf 7315693613)) (node (lf 3408249) (lf 15571075256) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074183301) (lf 102263910252602) (lf 11074183301) (lf 11074183301)) (node (lf 1333091880732491784) (lf 1008900880974168108) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 100344827939109294114897932) (lf 130852890517540) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 25636552766) (lf 6051252714582900473878) (lf 25636552766) (lf 25636552766))) (node (node (lf 1302663) (lf 123151745187864) (lf 1302663) (lf 1302663)) (node (lf 35737416622121) (lf 102260621885498) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549291054346977304) (lf 16846274782) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3227943) (lf 828759099197227040) (lf 3227943) (lf 3227943))) (node (node (lf 48930482233353) (lf 864776894657495068) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362592315) (lf 1026943867054456918) (lf 4362592315) (lf 4362592315)) (node (lf 128108474425509) (lf 1071946880394756104) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359063) (lf 909828290939273254) (lf 3359063) (lf 3359063))) (node (node (lf 87046201075363972919820304) (lf 918839882200645672) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369543813) (lf 1130485979774369812) (lf 15369543813) (lf 15369543813)) (node (lf 24696717360) (lf 828753600296828940) (lf 24696717360) (lf 24696717360)) (node (lf 3383707) (lf 15973810398) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79790579942186610048679940) (lf 136348770959446) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 837764100167843978) (lf 1008908577555300404) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465227) (lf 1130511270018580522) (lf 5436465227) (lf 5436465227)) (node (lf 3318163) (lf 1044925283570057238) (lf 3318163) (lf 3318163))) (node (node (lf 5436088337) (lf 105559156588568) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 918839883140268096) (lf 1466419) (lf 1466419)) (node (lf 6510321741) (lf 7010429355525432049672) (lf 6510321741) (lf 6510321741)) (node (lf 3522861) (lf 130856783183904) (lf 3522861) (lf 3522861))) (node (node (lf 837756402579759242) (lf 864776897476165660) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 175926222913568) (lf 1117018059967332442) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777095) (lf 999895883426693128) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440993) (lf 7674638261661448142890) (lf 3440993) (lf 3440993))) (node (node (lf 2617548835) (lf 125351037157416) (lf 2617548835) (lf 2617548835)) (node (lf 15637995717) (lf 1130493676490096662) (lf 15637995717) (lf 15637995717)) (node (lf 2023603) (lf 6051207677487115059220) (lf 2023603) (lf 2023603)) (lf 123154362794008))))) (node (node (node (node (node (lf 155653) (lf 7113736203) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 125351037190184) (lf 12013838499) (lf 12013838499)) (node (lf 15638143175) (lf 1130512368188047382) (lf 15638143175) (lf 15638143175)) (node (lf 1859763) (lf 7674521155976508391444) (lf 1859763) (lf 1859763))) (node (node (lf 106507) (lf 136348770959450) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 918839882200645684) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 138004279935018) (lf 14966989007) (lf 14966989007)) (node (lf 3178761) (lf 999890386807996438) (lf 3178761) (lf 3178761))) (node (node (lf 14026940557) (lf 1116998268757737496) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 1008911876090413120) (lf 1466531) (lf 1466531)) (node (lf 15034212510) (lf 999880490263674888) (lf 15034212510) (lf 15034212510)) (node (lf 3309873) (lf 7969741127546529169444) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236557) (lf 8486421093999130017820) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691323553) (lf 9150612004428334268512) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941383) (lf 127555697967112) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424613) (lf 130857454354474) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1204359) (lf 9060401192) (lf 1204359) (lf 1204359)) (node (lf 55528357404677) (lf 94565113954348) (lf 55528357404677) (lf 55528357404677)) (node (lf 1044953874766020744) (lf 1130514567479771162) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 2039929) (lf 6493992585651732906004) (lf 2039929) (lf 2039929))) (node (node (lf 112710479126669) (lf 1035913683047514136) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460010125) (lf 125351037157428) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432081) (lf 16846274744) (lf 14027432081) (lf 14027432081)) (node (lf 3293455) (lf 1071975468637028374) (lf 3293455) (lf 3293455))) (node (node (lf 14161207443) (lf 136347495645208) (lf 14161207443) (lf 14161207443)) (node (lf 12819161239) (lf 1116998268758081600) (lf 12819161239) (lf 12819161239)) (node (lf 141302345490641) (lf 6125012661583527231496) (lf 141302345490641) (lf 141302345490641)) (node (lf 3350935) (lf 972878685588357156) (lf 3350935) (lf 3350935))) (node (node (lf 846763051944411276) (lf 1116978477548781596) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4765294659) (lf 1130496974085505032) (lf 4765294659) (lf 4765294659)) (node (lf 1630362445917274154) (lf 127558248103944) (lf 1630362445917274154) (lf 1630362445917274154)) (node (lf 3441009) (lf 999917876343930928) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483134469) (lf 9060401204) (lf 2483134469) (lf 2483134469)) (node (lf 10847144904496058220550) (lf 918828888023990316) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 51132727140427) (lf 138003608764448) (lf 51132727140427) (lf 51132727140427)) (node (lf 2056379) (lf 999913476418306068) (lf 2056379) (lf 2056379))) (node (node (lf 647199) (lf 837764092583575576) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 1117019159478976564) (lf 11879702695) (lf 11879702695)) (node (lf 118761350267028) (lf 138004280164422) (lf 118761350267028) (lf 118761350267028)) (node (lf 3490077) (lf 6125057710773940551712) (lf 3490077) (lf 3490077))) (node (node (lf 10256777031044682629126) (lf 1026906483658653724) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224227824150620029082) (lf 8486529206778466173004) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369789603) (lf 6125057697579801018376) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 130856783216676) (lf 3260743) (lf 3260743))) (node (node (lf 12819095703) (lf 123151745187880) (lf 12819095703) (lf 12819095703)) (node (lf 1459221259480481796) (lf 1130493675819008012) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 130307430383788) (lf 999880490532110348) (lf 130307430383788) (lf 130307430383788)) (node (lf 3539321) (lf 999913479773749318) (lf 3539321) (lf 3539321)))) (node (node (node (lf 73735) (lf 1026926277217255488) (lf 73735) (lf 73735)) (node (lf 58827831861283) (lf 8412724198492798189612) (lf 58827831861283) (lf 58827831861283)) (node (lf 130305886871693) (lf 138001058676774) (lf 130305886871693) (lf 130305886871693)) (node (lf 17249018049) (lf 7969714098252183502870) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695919) (lf 864793387331960856) (lf 1695919) (lf 1695919)) (node (lf 35737416572945) (lf 1026922976333479994) (lf 35737416572945) (lf 35737416572945)) (node (lf 2040025) (lf 6124949611188743929864) (lf 2040025) (lf 2040025)) (node (lf 3424553) (lf 909828290536620064) (lf 3424553) (lf 3424553))) (node (node (lf 50031738740763) (lf 1116978477548339228) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691405487) (lf 125351439925334) (lf 106115691405487) (lf 106115691405487)) (node (lf 1062977070778040516) (lf 7674593206973476683784) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3277145) (lf 130854233096230) (lf 3277145) (lf 3277145))) (node (node (lf 123708011454623) (lf 105560230330408) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 1130496974890811412) (lf 1630279) (lf 1630279)) (node (lf 958515) (lf 7969786150348663422988) (lf 958515) (lf 958515)) (lf 3539327)))) (node (node (node (node (lf 155659) (lf 774704907143184412) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 1026943867054456872) (lf 15235080355) (lf 15235080355)) (node (lf 15638077637) (lf 138003608682518) (lf 15638077637) (lf 15638077637)) (node (lf 958565) (lf 1071939184618553364) (lf 958565) (lf 958565))) (node (node (lf 1155211) (lf 1117018060974129252) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786292748) (lf 1026926274868150324) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040714443) (lf 1130512369932877872) (lf 16040714443) (lf 16040714443)) (node (lf 3293449) (lf 7674638250666331865110) (lf 3293449) (lf 3293449))) (node (node (lf 14027071633) (lf 1035940071326973976) (lf 14027071633) (lf 14027071633)) (node (lf 29140480991253) (lf 1116998268757917760) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843297) (lf 5903633718300100444168) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 7674611236765148987428) (lf 3424565) (lf 3424565))) (node (node (lf 51129505521685) (lf 1008892084881145884) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115557105825) (lf 9150621013826612281444) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266394278) (lf 999907978054778888) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424615) (lf 972878686393663536) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335435) (lf 9060565032) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 837764094731173932) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 138004279803930) (lf 58829979623499) (lf 58829979623499)) (node (lf 206716307144792) (lf 6494001592850987663380) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 112711552835717) (lf 3489988632) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707655931444491223180) (lf 123151745499188) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 1130517868430622782) (lf 1728595) (lf 1728595)) (node (lf 3227925) (lf 7010483408616565243930) (lf 3227925) (lf 3227925))) (node (node (lf 83417800140907063963435012) (lf 1117015860944044056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107986675349635222) (lf 1035940071327055948) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 141302345441441) (lf 7305604282303086018568) (lf 141302345441441) (lf 141302345441441)) (node (lf 3473729) (lf 999906880422182948) (lf 3473729) (lf 3473729))) (node (node (lf 2214846487) (lf 918828887084204072) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 1130512367248523272) (lf 13624713411) (lf 13624713411)) (node (lf 7315742821) (lf 5682263784414951669772) (lf 7315742821) (lf 7315742821)) (node (lf 3539313) (lf 122058945527876) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9463472261) (lf 136347495333895) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 9150503889449974857772) (lf 15503581351) (lf 15503581351)) (node (lf 51132458688525) (lf 1130496975964553252) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056429) (lf 127558248202260) (lf 2056429) (lf 2056429))) (node (node (lf 1187975) (lf 94564040146968) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 864793389076840506) (lf 12819226795) (lf 12819226795)) (node (lf 12618104419557713788950) (lf 138003609108554) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3244321) (lf 999889287967440928) (lf 3244321) (lf 3244321))) (node (node (lf 48929945346069) (lf 7084324429206577840156) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559227) (lf 9150621000632472748108) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 7010501413119470108680) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 7305703377987562766374) (lf 3244363) (lf 3244363))) (node (node (lf 1318945) (lf 136347495333928) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 138001058463756) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040706222) (lf 6272568601973985820684) (lf 16040706222) (lf 16040706222)) (node (lf 3391869) (lf 130857454616650) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1122439) (lf 112159246434380) (lf 1122439) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 1026915280154820652) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 1130517866820010022) (lf 130305886822541) (lf 130305886822541)) (node (lf 3187075) (lf 6125057705276382412822) (lf 3187075) (lf 3187075))) (node (node (lf 2214731789) (lf 1008908577555300376) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 8412724206189379584058) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558296054712647754) (lf 5534689829625983565832) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 3244331) (lf 130854233047072) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897477251082) (lf 9150422815860589019164) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819325087) (lf 136347495776342) (lf 12819325087) (lf 12819325087)) (node (lf 1062977070777794724) (lf 6494019600652427411464) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3440987) (lf 7969930279830390702118) (lf 3440987) (lf 3440987))) (node (node (lf 864779649745649808) (lf 1008918473160097832) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12027736546106338197510) (lf 1130512368053829652) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 811091) (lf 122058139861004) (lf 811091) (lf 811091)) (lf 94567060045848)))) (node (node (node (node (lf 548899) (lf 94560953106439) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 1117019159478976552) (lf 1351717) (lf 1351717)) (node (lf 15637979273) (lf 1130493676758532122) (lf 15637979273) (lf 15637979273)) (node (lf 8121147495) (lf 6125039689778361270292) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 136348502524010) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 112155958018100) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 138003608895536) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3244301) (lf 972878684648833046) (lf 3244301) (lf 3244301))) (node (node (lf 1812111379) (lf 123151745466392) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461588500) (lf 105560230543424) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332287299617) (lf 6493929528659879837704) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391803) (lf 7010555471708161441828) (lf 3391803) (lf 3391803))) (node (node (lf 88521223397525) (lf 1116978477548650524) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197630113) (lf 16846274677) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870067985174806694) (lf 1071967771115995144) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391851) (lf 7674701315354766327856) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597603) (lf 94567060111404) (lf 1597603) (lf 1597603)) (node (lf 125355399856260) (lf 7527136367765052981292) (lf 125355399856260) (lf 125355399856260)) (node (lf 113813212455107) (lf 1130500274231050272) (lf 113813212455107) (lf 113813212455107)) (node (lf 141303956185273) (lf 828759098391920660) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7527046280383705464964) (lf 5771690008) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 136347495645236) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 138004682752062) (lf 1728707) (lf 1728707)) (node (lf 3277079) (lf 828753601236353050) (lf 3277079) (lf 3277079))) (node (node (lf 10537312389) (lf 1117019159478976536) (lf 10537312389) (lf 10537312389)) (node (lf 16644571321) (lf 1026932871938129996) (lf 16644571321) (lf 16644571321)) (node (lf 1153045214564843680) (lf 6125039683181291503624) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178821) (lf 7969930278730879074340) (lf 3178821) (lf 3178821))) (node (node (lf 4228112407) (lf 1026915279751708712) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 1130522262853320712) (lf 14161600707) (lf 14161600707)) (node (lf 893005) (lf 6272559594774731063308) (lf 893005) (lf 893005)) (node (lf 3539315) (lf 130855441203274) (lf 3539315) (lf 3539315)))) (node (node (node (lf 10000375941) (lf 918836587893719098) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 1035922479141011500) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458639373) (lf 1130514568150859812) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941693) (lf 7010456384819777716246) (lf 1941693) (lf 1941693))) (node (node (lf 1302667) (lf 1116987273641295896) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 8265060181606887161914) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882073) (lf 138004682899536) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178789) (lf 7674593220167616217120) (lf 3178789) (lf 3178789))) (node (node (lf 18143619751945) (lf 8412490002516081475612) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559197) (lf 126450683035734) (lf 12953559197) (lf 12953559197)) (node (lf 13134604253569890156580) (lf 7969732104954111623176) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211601) (lf 855785095410728998) (lf 3211601) (lf 3211601))) (node (node (lf 53330676293657) (lf 1026922976333217832) (lf 53330676293657) (lf 53330676293657)) (node (lf 13758931077) (lf 138003608600588) (lf 13758931077) (lf 13758931077)) (node (lf 24696946736) (lf 999889286625263628) (lf 24696946736) (lf 24696946736)) (node (lf 3506557) (lf 127558248759384) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1122313) (lf 125353386082390) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 1116987273641803820) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062962225558880396) (lf 1130500274902138922) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3252619) (lf 7674584207470803320854) (lf 3252619) (lf 3252619))) (node (node (lf 3288473609) (lf 1116994970222805016) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 9150620990736868098106) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321755) (lf 6124985639985762959368) (lf 6510321755) (lf 6510321755)) (node (lf 3391789) (lf 1044953871543894048) (lf 3391789) (lf 3391789))) (node (node (lf 102815008776339) (lf 8265006121918684200988) (lf 102815008776339) (lf 102815008776339)) (node (lf 175926223028272) (lf 1117015860944044122) (lf 175926223028272) (lf 175926223028272)) (node (lf 1612353544697692198) (lf 7453277314084833198088) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3318163) (lf 1044953871946547238) (lf 3318163) (lf 3318163))) (node (node (lf 1008911880453079184) (lf 1117004865827602472) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1035941177349128326) (lf 138004682407956) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056439) (lf 130857454108684) (lf 2056439) (lf 2056439)) (lf 112159246352408)))) (node (node (node (node (lf 1204357) (lf 9060122664) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 918828887084269612) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638143113) (lf 138001058578458) (lf 15638143113) (lf 15638143113)) (node (lf 7986798679) (lf 7969714097152671875092) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000833945388945089052676) (lf 85765396856856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 112157300195380) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448525) (lf 138001998348358) (lf 14027448525) (lf 14027448525)) (node (lf 3162383) (lf 7969849206241004863510) (lf 3162383) (lf 3162383))) (node (node (lf 12013707411) (lf 123151745499160) (lf 12013707411) (lf 12013707411)) (node (lf 12819308695) (lf 1008911876761583680) (lf 12819308695) (lf 12819308695)) (node (lf 1585320401054597152) (lf 7969669054559328321544) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211583) (lf 7969786163542802956324) (lf 3211583) (lf 3211583))) (node (node (lf 103914654638229) (lf 9150593952646429409308) (lf 103914654638229) (lf 103914654638229)) (node (lf 9445602264933595480224) (lf 1130488177992351752) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16712016101) (lf 1071971069650927624) (lf 16712016101) (lf 16712016101)) (node (lf 3539307) (lf 7969930285327948841008) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1409359877) (lf 1035922481355735084) (lf 1409359877) (lf 1409359877)) (node (lf 56627600613411) (lf 8412580083304722071596) (lf 56627600613411) (lf 56627600613411)) (node (lf 112163810721930) (lf 1130514567882424352) (lf 112163810721930) (lf 112163810721930)) (node (lf 1153058410315186360) (lf 7969849205141493235732) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 253963) (lf 126450682626072) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 1117015860944044084) (lf 3154468903) (lf 3154468903)) (node (lf 14161584277) (lf 138004682801220) (lf 14161584277) (lf 14161584277)) (node (lf 3244315) (lf 972878684917268506) (lf 3244315) (lf 3244315))) (node (node (lf 47830836387863) (lf 864776894657396764) (lf 47830836387863) (lf 47830836387863)) (node (lf 1414164371814629402) (lf 8412724216084984234060) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181475939) (lf 7969714090555602108424) (lf 7181475939) (lf 7181475939)) (node (lf 3342661) (lf 999917875538624548) (lf 3342661) (lf 3342661))) (node (node (lf 14966595743) (lf 105557411659816) (lf 14966595743) (lf 14966595743)) (node (lf 8338874188302428700867) (lf 1130484879725854732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315497005) (lf 7231790286609372577804) (lf 7315497005) (lf 7315497005)) (node (lf 3424633) (lf 15973728440) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221666949) (lf 102263910383674) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 1026915279752085548) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 138004682539044) (lf 114912724082885) (lf 114912724082885)) (node (lf 25636552766) (lf 6493974572352735019030) (lf 25636552766) (lf 25636552766))) (node (node (lf 1433735) (lf 125351036878872) (lf 1433735) (lf 1433735)) (node (lf 3288719401) (lf 1026922976333447226) (lf 3288719401) (lf 3288719401)) (node (lf 1549304248486510616) (lf 15973810293) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3260711) (lf 7969786161343779700768) (lf 3260711) (lf 3260711))) (node (node (lf 1269787) (lf 85767947190300) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 1035951066443415638) (lf 4228341807) (lf 4228341807)) (node (lf 130307497681061) (lf 6272640657369000624136) (lf 130307497681061) (lf 130307497681061)) (node (lf 3424599) (lf 936849888703545382) (lf 3424599) (lf 3424599))) (node (node (lf 87046201075363972919787536) (lf 105558888153128) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15369609413) (lf 1130488178797658132) (lf 15369609413) (lf 15369609413)) (node (lf 202317387923504) (lf 1044926382410612748) (lf 202317387923504) (lf 202317387923504)) (lf 3408255))) (node (node (node (lf 9739988966106397196292) (lf 123154362794074) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837765199679471754) (lf 1026922976333217844) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465223) (lf 1130512369530224682) (lf 5436465223) (lf 5436465223)) (node (lf 3350935) (lf 6494001593950499291158) (lf 3350935) (lf 3350935))) (node (node (lf 5436219409) (lf 1008911876090232856) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 8265060184905422045248) (lf 3959857203) (lf 3959857203)) (node (lf 6510321693) (lf 7305577260705321746440) (lf 6510321693) (lf 6510321693)) (node (lf 3178801) (lf 130857454272544) (lf 3178801) (lf 3178801))) (node (node (lf 837755303000948874) (lf 9150449837458353291292) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691421881) (lf 126450951569498) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407277777063) (lf 1044931879700398088) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490145) (lf 7969786166841337839658) (lf 3490145) (lf 3490145))) (node (node (lf 2885984291) (lf 126450683002920) (lf 2885984291) (lf 2885984291)) (node (lf 13356277897) (lf 1130496975025029142) (lf 13356277897) (lf 13356277897)) (node (lf 2056419) (lf 6124994653782087483412) (lf 2056419) (lf 2056419)) (lf 123154631229464))))) (node (node (node (node (node (lf 286725) (lf 9329000472) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 126450683035688) (lf 15235063971) (lf 15235063971)) (node (lf 14564253833) (lf 1130514567211335702) (lf 14564253833) (lf 14564253833)) (node (lf 1728691) (lf 7969669061156398088212) (lf 1728691) (lf 1728691))) (node (node (lf 221195) (lf 1026943869403299936) (lf 221195) (lf 221195)) (node (lf 59926403964965) (lf 105558888153140) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040730831) (lf 138004682588202) (lf 16040730831) (lf 16040730831)) (node (lf 3211529) (lf 6494019608349008805910) (lf 3211529) (lf 3211529))) (node (node (lf 10805715081) (lf 112156226453528) (lf 10805715081) (lf 10805715081)) (node (lf 1466515) (lf 1026926274868330560) (lf 1466515) (lf 1466515)) (node (lf 123160269275294) (lf 1044916486537379848) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277107) (lf 1044926384021225508) (lf 3277107) (lf 3277107))) (node (node (lf 15944730714125) (lf 9150503880653881835548) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744801) (lf 1035951066711900256) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143297191) (lf 7969849198544423469064) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457381) (lf 882806693846089776) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335431) (lf 123154362794024) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 1116987273641361452) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1044953874766004360) (lf 1130517866014703642) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1693419988264583256) (lf 7305649324896429572116) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 112711552868493) (lf 85769020735512) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 126450683002932) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556881) (lf 1130511271360757822) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326223) (lf 127558248218646) (lf 3326223) (lf 3326223))) (node (node (lf 14161240211) (lf 1026943867054456856) (lf 14161240211) (lf 14161240211)) (node (lf 855785096216887446) (lf 112156226535500) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123710025113761) (lf 6493947543058389352456) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375425) (lf 122058140057636) (lf 3375425) (lf 3375425))) (node (node (lf 846764701413179532) (lf 94561490010152) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5033730115) (lf 1130500272620437512) (lf 5033730115) (lf 5033730115)) (node (lf 13355929156955920744490) (lf 130856782987272) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3457393) (lf 1071975470381858864) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630618117) (lf 9060433972) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 8265060173910305767468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 138004279853088) (lf 44535388921869) (lf 44535388921869)) (node (lf 893021) (lf 1044949472692011028) (lf 893021) (lf 893021))) (node (node (lf 647215) (lf 864785690750451736) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 136347495776308) (lf 12819243183) (lf 12819243183)) (node (lf 14094467220) (lf 138004682817606) (lf 14094467220) (lf 14094467220)) (node (lf 3522845) (lf 6493992592248802672672) (lf 3522845) (lf 3522845))) (node (node (lf 86871553228934) (lf 85769020833820) (lf 86871553228934) (lf 86871553228934)) (node (lf 9224227824150619963546) (lf 1026932872340865100) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15504007363) (lf 6272631650169745866760) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 130857454305316) (lf 3293511) (lf 3293511))) (node (node (lf 14966579351) (lf 125351036878888) (lf 14966579351) (lf 14966579351)) (node (lf 1614019) (lf 1130494775330652172) (lf 1614019) (lf 1614019)) (node (lf 16040902862) (lf 1044916486805815308) (lf 16040902862) (lf 16040902862)) (node (lf 3187075) (lf 130856783495238) (lf 3187075) (lf 3187075)))) (node (node (node (lf 188423) (lf 1035933476472012864) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 8486511174787770613804) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323589) (lf 1130507971215212582) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248821441) (lf 999887088273063958) (lf 17248821441) (lf 17248821441))) (node (node (lf 7600842271574581133446) (lf 918836583665713176) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477609) (lf 1035930175722438714) (lf 4362477609) (lf 4362477609)) (node (lf 16711950553) (lf 6272523563778688778248) (lf 16711950553) (lf 16711950553)) (node (lf 3522857) (lf 972878685319921696) (lf 3522857) (lf 3522857))) (node (node (lf 50031738707987) (lf 7527109337371195686940) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953575599) (lf 1117018059967332438) (lf 12953575599) (lf 12953575599)) (node (lf 1062977070778040484) (lf 7969741112153366380552) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3342681) (lf 7674737338654227218470) (lf 3342681) (lf 3342681))) (node (node (lf 106113677893777) (lf 1116998268757737512) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687883331) (lf 1130500273425743892) (lf 56630687883331) (lf 56630687883331)) (node (lf 974947) (lf 1044931879968833548) (lf 974947) (lf 974947)) (lf 136348502523915)))) (node (node (node (node (lf 548875) (lf 85770967089180) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 123152416636968) (lf 12013887651) (lf 12013887651)) (node (lf 14027366537) (lf 138004279771158) (lf 14027366537) (lf 14027366537)) (node (lf 958517) (lf 6125012668180596998164) (lf 958517) (lf 958517))) (node (node (lf 1269899) (lf 1117019160485757030) (lf 1269899) (lf 1269899)) (node (lf 11068532857727317475340) (lf 1035933474257109044) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972615) (lf 1130514568956166192) (lf 14966972615) (lf 14966972615)) (node (lf 3326217) (lf 7969786155846221561878) (lf 3326217) (lf 3326217))) (node (node (lf 14027202705) (lf 112157300195352) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461703204) (lf 1008911876090445888) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332555800657) (lf 6051207670890045292552) (lf 53332555800657) (lf 53332555800657)) (node (lf 3473717) (lf 7969759141945038684196) (lf 3473717) (lf 3473717))) (node (node (lf 51129505521677) (lf 1026906483659063324) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115288670369) (lf 1117018059967381604) (lf 106115288670369) (lf 106115288670369)) (node (lf 8781695141208057757862) (lf 1044943974328483848) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457383) (lf 122058140155952) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597579) (lf 9329000488) (lf 1597579) (lf 1597579)) (node (lf 94569074278532) (lf 8412553061706957799468) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979639883) (lf 138004682457114) (lf 58829979639883) (lf 58829979639883)) (node (lf 141303956299961) (lf 828753600833699860) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 112711552966797) (lf 102258474024984) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 125351037190196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 122058542325822) (lf 6107619411) (lf 6107619411)) (node (lf 3277077) (lf 6493992588950267789338) (lf 3277077) (lf 3277077))) (node (node (lf 10182728842672787832836) (lf 1035953265466703896) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107989974287171734) (lf 112157300277324) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1153045214564909264) (lf 7674539163777948139528) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506497) (lf 1071964474460110884) (lf 3506497) (lf 3506497))) (node (node (lf 4228128799) (lf 94563771711528) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 1130514566271811592) (lf 14161584323) (lf 14161584323)) (node (lf 7315742797) (lf 5903624713299868942348) (lf 7315742797) (lf 7315742797)) (node (lf 3359091) (lf 122059079745606) (lf 3359091) (lf 3359091)))) (node (node (node (lf 10000343173) (lf 136348502523956) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 94564040491052) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140421) (lf 1130500274499485732) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056381) (lf 130856783085588) (lf 2056381) (lf 2056381))) (node (node (lf 1302673) (lf 1008900880973791256) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 8265006138411358617658) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 138004682850378) (lf 1777753) (lf 1777753)) (node (lf 3277089) (lf 1044925284241145888) (lf 3277089) (lf 3277089))) (node (node (lf 18143619768329) (lf 7527046286976412385308) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685107373) (lf 1117004865827848268) (lf 12685107373) (lf 12685107373)) (node (lf 55531981545509) (lf 7305649318299359805448) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457357) (lf 7674638259462424887334) (lf 3457357) (lf 3457357))) (node (node (lf 35736342732825) (lf 102260353220648) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369543875) (lf 1130507969470382092) (lf 15369543875) (lf 15369543875)) (node (lf 131407076245678) (lf 6493929530858903093260) (lf 131407076245678) (lf 131407076245678)) (node (lf 3416479) (lf 999917878491414608) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1237127) (lf 1026932874287022156) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 9150611975841031946284) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062963875027697860) (lf 138003608813606) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3195139) (lf 6272631657866327261206) (lf 3195139) (lf 3195139))) (node (node (lf 3288473613) (lf 1026922976333217816) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 1008908578226700346) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558296054712647706) (lf 5682263782215928414216) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 3260715) (lf 7969930276531855818784) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897410068490) (lf 7527136358968959959068) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144299262110) (lf 1026943867054456922) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1892455) (lf 7969759126551875895304) (lf 1892455) (lf 1892455)) (node (lf 3473755) (lf 999913477626265638) (lf 3473755) (lf 3473755))) (node (node (lf 1008894837821505680) (lf 1026932871938015272) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027736550504384708614) (lf 1130514567077117972) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 811059) (lf 1071964472849498124) (lf 811059) (lf 811059)) (lf 9060122648)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567060045864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29139809902627) (lf 136347495776296) (lf 29139809902627) (lf 29139809902627)) (node (lf 15638143185) (lf 1130494776270176282) (lf 15638143185) (lf 15638143185)) (node (lf 8121147479) (lf 6493974571253223391252) (lf 8121147479) (lf 8121147479))) (node (node (lf 42334217707533) (lf 136348770959466) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577771) (lf 112156226453556) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 138004279984176) (lf 1712209) (lf 1712209)) (node (lf 3260685) (lf 122058139942934) (lf 3260685) (lf 3260685))) (node (node (lf 1812127763) (lf 125351037157400) (lf 1812127763) (lf 1812127763)) (node (lf 12819308723) (lf 1116998268757950528) (lf 12819308723) (lf 12819308723)) (node (lf 1585320401323098192) (lf 828744803935240200) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3440955) (lf 7305703376888051138596) (lf 3440955) (lf 3440955))) (node (node (lf 88521223397517) (lf 8412724189696705167388) (lf 88521223397517) (lf 88521223397517)) (node (lf 7121298999747529801888) (lf 1130480481410842632) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136904835916005) (lf 7969930263337716285448) (lf 136904835916005) (lf 136904835916005)) (node (lf 3441003) (lf 999907980739133488) (lf 3441003) (lf 3441003)))) (node (node (node (lf 7158066364012550996100) (lf 837764092583575559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 864785692227010604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 138001058627616) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 141303956054201) (lf 7453277320681902964756) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7527046286980775231620) (lf 6040125464) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 1026943867054456884) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 1130512371275055172) (lf 1728659) (lf 1728659)) (node (lf 3293463) (lf 7010555466210603302938) (lf 3293463) (lf 3293463))) (node (node (lf 85771907383428) (lf 136347495776280) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 1035940071327088716) (lf 1531963) (lf 1531963)) (node (lf 1153045214162190496) (lf 6493974564656153624584) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3195205) (lf 999913477492047908) (lf 3195205) (lf 3195205))) (node (node (lf 10805829787) (lf 94565113888808) (lf 10805829787) (lf 10805829787)) (node (lf 15235342531) (lf 138003608567816) (lf 15235342531) (lf 15235342531)) (node (lf 892973) (lf 6493920523659648335884) (lf 892973) (lf 892973)) (node (lf 3252619) (lf 122059750834256) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 102263641784378) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 94565114232876) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947140) (lf 1130517866685792292) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140754267504828) (lf 7969687076654419230742) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1433739) (lf 112155286732824) (lf 1433739) (lf 1433739)) (node (lf 8781505959783715651750) (lf 918836585679126586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769369) (lf 138004682965080) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195173) (lf 7969741125347505913888) (lf 3195173) (lf 3195173))) (node (node (lf 48930482233365) (lf 774704904928591900) (lf 48930482233365) (lf 48930482233365)) (node (lf 12684992669) (lf 7114276950) (lf 12684992669) (lf 12684992669)) (node (lf 107598678076771388835266596) (lf 999889286356828168) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244369) (lf 882806693175001126) (lf 3244369) (lf 3244369))) (node (node (lf 87045020344130017658339344) (lf 102261695397928) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1876165) (lf 130851279904780) (lf 1876165) (lf 1876165)) (node (lf 202317387923504) (lf 1044925282898968588) (lf 202317387923504) (lf 202317387923504)) (node (lf 3539325) (lf 130856783642712) (lf 3539325) (lf 3539325)))) (node (node (node (lf 22541666164741) (lf 126452897726550) (lf 22541666164741) (lf 22541666164741)) (node (lf 783720904639398026) (lf 918836583665713204) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1062963875027648652) (lf 138001058709546) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3260675) (lf 7969732112650693017622) (lf 3260675) (lf 3260675))) (node (node (lf 5435957257) (lf 918839882200645656) (lf 5435957257) (lf 5435957257)) (node (lf 105564995960976) (lf 1116994970223198266) (lf 105564995960976) (lf 105564995960976)) (node (lf 6241869901) (lf 6493920521460625080328) (lf 6241869901) (lf 6241869901)) (node (lf 3440941) (lf 1071975469308117024) (lf 3440941) (lf 3440941))) (node (node (lf 6862900449933387776138) (lf 8412580074508629049372) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028256) (lf 1035953265466703962) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777123) (lf 7674638242969750470664) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375457) (lf 1071975469710770214) (lf 3375457) (lf 3375457))) (node (node (lf 1008911880453062800) (lf 6040502312) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14027382981) (lf 1130488178931875862) (lf 14027382981) (lf 14027382981)) (node (lf 2023651) (lf 5682272796012252938260) (lf 2023651) (lf 2023651)) (lf 9060401176)))) (node (node (node (node (lf 1335429) (lf 102263641554984) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 94563771777068) (lf 55528357437477) (lf 55528357437477)) (node (lf 972891882010476680) (lf 1130507970409906202) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16712130791) (lf 999887088138846228) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017446539126980612) (lf 85767678558232) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 1117004865827602484) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 138002266783818) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211535) (lf 999913476552523798) (lf 3211535) (lf 3211535))) (node (node (lf 14161191059) (lf 125351037190168) (lf 14161191059) (lf 14161191059)) (node (lf 12416508055) (lf 9150593972437638709312) (lf 12416508055) (lf 12416508055)) (node (lf 12986944727638820388896) (lf 999881589775319048) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244351) (lf 999895885305741348) (lf 3244351) (lf 3244351))) (node (node (lf 720662262378037388) (lf 1026906484061798428) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9445602264933327044768) (lf 1130491476527284232) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136355080093924) (lf 999917873659576328) (lf 136355080093924) (lf 136355080093924)) (node (lf 3285391) (lf 999913478297354288) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 94567328989228) (lf 2483101701) (lf 2483101701)) (node (lf 56628003282983) (lf 864785693569187884) (lf 56628003282983) (lf 56628003282983)) (node (lf 113263322349706) (lf 1130517866417356832) (lf 113263322349706) (lf 113263322349706)) (node (lf 1153058410315055288) (lf 7674737328758622568468) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 385035) (lf 7113867288) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 125351439925300) (lf 4228243499) (lf 4228243499)) (node (lf 14564237461) (lf 1130514570432561222) (lf 14564237461) (lf 14564237461)) (node (lf 3293467) (lf 122058139975706) (lf 3293467) (lf 3293467))) (node (node (lf 10256524826167014998022) (lf 918820090991149084) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1414162721943142426) (lf 8486511192379956658252) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181492323) (lf 999887087333539848) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 1044953871812329508) (lf 3162439) (lf 3162439))) (node (node (lf 10671579287) (lf 112155286732840) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 1130485979237498892) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 7305577262904345001996) (lf 15906676941) (lf 15906676941)) (node (lf 3449251) (lf 999913479639531588) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 1116994971229945914) (lf 13221798021) (lf 13221798021)) (node (lf 58827026571307) (lf 1035922479141044268) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724082829) (lf 1130496976098770982) (lf 114912724082829) (lf 114912724082829)) (node (lf 3129406) (lf 828750302432985110) (lf 3129406) (lf 3129406))) (node (node (lf 1695879) (lf 126450682724376) (lf 1695879) (lf 1695879)) (node (lf 35737416605737) (lf 1035930175722405946) (lf 35737416605737) (lf 35737416605737)) (node (lf 1549304248956297240) (lf 16846274792) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3309863) (lf 999895885037305888) (lf 3309863) (lf 3309863))) (node (node (lf 50029725442067) (lf 1008892084880834588) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228341791) (lf 123152416637014) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132901) (lf 6494001586253917896712) (lf 130307766132901) (lf 130307766132901)) (node (lf 3490135) (lf 972878685722574886) (lf 3490135) (lf 3490135))) (node (node (lf 87046201075363972785569808) (lf 105559156588584) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 13758931077) (lf 1130491477332590612) (lf 13758931077) (lf 13758931077)) (node (lf 974965) (lf 7969759128750899150860) (lf 974965) (lf 974965)) (lf 3441023))) (node (node (node (lf 9740061023700435124228) (lf 123154631229530) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417261) (lf 1035930175722176564) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1130514568553513002) (lf 5302214727) (lf 5302214727)) (node (lf 3449251) (lf 828753600967917590) (lf 3449251) (lf 3449251))) (node (node (lf 9731940489) (lf 1026926274868150296) (lf 9731940489) (lf 9731940489)) (node (lf 3557187603) (lf 8412634137495366893632) (lf 3557187603) (lf 3557187603)) (node (lf 6241755165) (lf 7453151213295266594824) (lf 6241755165) (lf 6241755165)) (node (lf 3211569) (lf 828753601907441700) (lf 3211569) (lf 3211569))) (node (node (lf 837756402512576650) (lf 918820091930968092) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691389105) (lf 1117019159478976602) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526599) (lf 1071953477464621064) (lf 131407143526599) (lf 131407143526599)) (node (lf 3514795) (lf 1044931881982099498) (lf 3514795) (lf 3514795))) (node (node (lf 2886000675) (lf 7114244136) (lf 2886000675) (lf 2886000675)) (node (lf 14564335815) (lf 1130500273559961622) (lf 14564335815) (lf 14564335815)) (node (lf 2056403) (lf 6493929535256949604372) (lf 2056403) (lf 2056403)) (lf 125353386082328))))) (node (node (node (node (node (lf 548869) (lf 136348502523928) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 7114276904) (lf 11476983971) (lf 11476983971)) (node (lf 15637995657) (lf 1130517865746268182) (lf 15637995657) (lf 15637995657)) (node (lf 1126035161941164210) (lf 999881590580625428) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 352267) (lf 1026943869671735392) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 105559156588596) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 138001058758704) (lf 13893198023) (lf 13893198023)) (node (lf 3227913) (lf 7969759134248457289750) (lf 3227913) (lf 3227913))) (node (node (lf 11879456905) (lf 1008918473160097816) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 1035933474257289280) (lf 12550824099) (lf 12550824099)) (node (lf 123160269275294) (lf 1071938084301602824) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375413) (lf 6494019616045590200356) (lf 3375413) (lf 3375413))) (node (node (lf 51129237069837) (lf 85767947468828) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557171377) (lf 9150621011627589025888) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805189808295) (lf 7674737322161552801800) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539301) (lf 891813893100847152) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597575) (lf 125353386082344) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 7084387488397454164012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 1130522264061280282) (lf 1663051) (lf 1663051)) (node (lf 206716307161204) (lf 7969732111551181389844) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 95118293049477) (lf 1116978477548142616) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 7114244148) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101206673) (lf 1130512370872401982) (lf 15101206673) (lf 15101206673)) (node (lf 3178773) (lf 130856783101974) (lf 3178773) (lf 3178773))) (node (node (lf 1220629) (lf 1035951066443415576) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270054) (lf 1008918473160179788) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 141302345490593) (lf 828747002958528520) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408193) (lf 127555698196516) (lf 3408193) (lf 3408193))) (node (node (lf 1302559) (lf 837764092583575592) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 138001058430984) (lf 5033746499) (lf 5033746499)) (node (lf 1941613) (lf 130857454075912) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 130856783314992) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 123154362794036) (lf 4630683653) (lf 4630683653)) (node (lf 11745419427) (lf 8412634126500250615852) (lf 11745419427) (lf 11745419427)) (node (lf 51132458688581) (lf 138004682506272) (lf 51132458688581) (lf 51132458688581)) (node (lf 208914994790492) (lf 999917874464882708) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 81605370723245044590002182) (lf 918828887084204056) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 7527136375461634375738) (lf 16040468655) (lf 16040468655)) (node (lf 14497120404) (lf 1130517869235929162) (lf 14497120404) (lf 14497120404)) (node (lf 3178785) (lf 7674584212968361459744) (lf 3178785) (lf 3178785))) (node (node (lf 18143619768341) (lf 1116978477548240924) (lf 18143619768341) (lf 18143619768341)) (node (lf 9224218816401005428890) (lf 9150611993433217990732) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504007331) (lf 6493992579054663139336) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 828755801064947750) (lf 3342663) (lf 3342663))) (node (node (lf 14966841503) (lf 126450682724392) (lf 14966841503) (lf 14966841503)) (node (lf 15369543875) (lf 1130496974353940492) (lf 15369543875) (lf 15369543875)) (node (lf 16040902830) (lf 1071938084570038284) (lf 16040902830) (lf 16040902830)) (node (lf 3219847) (lf 130857454583878) (lf 3219847) (lf 3219847)))) (node (node (node (lf 319495) (lf 1116998269764829248) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 1008900881645305900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 1130512369261789222) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303889002688) (lf 1044923084546768918) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1187857) (lf 102260353220632) (lf 1187857) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 102261695660090) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51133398212635) (lf 6493884492663606050824) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162411) (lf 122058140024864) (lf 3162411) (lf 3162411))) (node (node (lf 85231410240267290920763402) (lf 837755298638151708) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575583) (lf 126450951569494) (lf 12953575583) (lf 12953575583)) (node (lf 1044961022799544484) (lf 999890385868472328) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3359067) (lf 999907980068044838) (lf 3359067) (lf 3359067))) (node (node (lf 123705863938193) (lf 112155958018088) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687948871) (lf 138001058529300) (lf 56630687948871) (lf 56630687948871)) (node (lf 974931) (lf 1071953477733056524) (lf 974931) (lf 974931)) (lf 85770966892568)))) (node (node (node (node (lf 286739) (lf 1026906486007955484) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 1117015860944044072) (lf 15235113123) (lf 15235113123)) (node (lf 15638143173) (lf 138004682424342) (lf 15638143173) (lf 15638143173)) (node (lf 2023543) (lf 7969687075554907602964) (lf 2023543) (lf 2023543))) (node (node (lf 1400971) (lf 1117019160754192486) (lf 1400971) (lf 1400971)) (node (lf 11068532859376786243596) (lf 105560230330420) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714439) (lf 936845487368699952) (lf 16040714439) (lf 16040714439)) (node (lf 3178765) (lf 999895884366217238) (lf 3178765) (lf 3178765))) (node (node (lf 1204243) (lf 1117004865827602456) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703188) (lf 1026926274868363328) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332555800609) (lf 6124994647185017716744) (lf 53332555800609) (lf 53332555800609)) (node (lf 3522869) (lf 1044928583044513828) (lf 3522869) (lf 3522869))) (node (node (lf 51129237020685) (lf 1035913683048022044) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197695665) (lf 1117019159479009382) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076843046387410583718) (lf 1071965572092706824) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506535) (lf 127555698294832) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1335443) (lf 136348502523944) (lf 1335443) (lf 1335443)) (node (lf 125355869642914) (lf 837764095804915756) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979607107) (lf 1130494776672829472) (lf 58829979607107) (lf 58829979607107)) (node (lf 136905775456441) (lf 7453232284685629177876) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6346382602072256233604) (lf 105557411561496) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 126450683035700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586627) (lf 138003609010238) (lf 6107586627) (lf 6107586627)) (node (lf 3162391) (lf 7010501423015074758682) (lf 3162391) (lf 3162391))) (node (node (lf 10182836931262867980292) (lf 125351439925272) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107989973884518550) (lf 1117004865827684428) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1013431976446263456) (lf 7969687068957837836296) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522881) (lf 1071965573971755044) (lf 3522881) (lf 3522881))) (node (node (lf 2080595991) (lf 94564040146984) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 936823497136144392) (lf 15235326147) (lf 15235326147)) (node (lf 7315742765) (lf 6051198665889813790732) (lf 7315742765) (lf 7315742765)) (node (lf 3391859) (lf 127556637884486) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074084997) (lf 136347495333899) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 1008900880974135340) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162629) (lf 138001058660388) (lf 59928820162629) (lf 59928820162629)) (node (lf 2105581) (lf 5903651740395191353366) (lf 2105581) (lf 2105581))) (node (node (lf 1433745) (lf 1026915279751708696) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 9150449853951027707962) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 138003609157712) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293473) (lf 6494001599448057430048) (lf 3293473) (lf 3293473))) (node (node (lf 48930482233367) (lf 774704903854850076) (lf 48930482233367) (lf 48930482233367)) (node (lf 12685107357) (lf 123151745499222) (lf 12685107357) (lf 12685107357)) (node (lf 13134604257418382426180) (lf 7453223270889304653832) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490125) (lf 7969786164642314584102) (lf 3490125) (lf 3490125))) (node (node (lf 53328528777241) (lf 102260621656104) (lf 53328528777241) (lf 53328528777241)) (node (lf 1679557) (lf 1130512367516958732) (lf 1679557) (lf 1679557)) (node (lf 131407076245678) (lf 1044917586317459468) (lf 131407076245678) (lf 131407076245678)) (node (lf 3441021) (lf 130856783577168) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1368199) (lf 1117004867103031372) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 1035922479409578028) (lf 102815948431523) (lf 102815948431523)) (node (lf 936861435992506508) (lf 138004279902246) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3219847) (lf 6493992586751244533782) (lf 3219847) (lf 3219847))) (node (node (lf 5435957261) (lf 1035930175722176536) (lf 5435957261) (lf 5435957261)) (node (lf 105564995961004) (lf 9150593969139103825978) (lf 105564995961004) (lf 105564995961004)) (node (lf 1558296054712582170) (lf 5903624711100845686792) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3309867) (lf 999913477223612448) (lf 3309867) (lf 3309867))) (node (node (lf 102815008792731) (lf 864776896133988380) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581121) (lf 1035951066443415642) (lf 1581121) (lf 1581121)) (node (lf 65427854647335) (lf 828759097586614280) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490139) (lf 1044949473899970598) (lf 3490139) (lf 3490139))) (node (node (lf 1008911880453079196) (lf 1035940071326973992) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15503777987) (lf 1130517865612050452) (lf 15503777987) (lf 15503777987)) (node (lf 679987) (lf 1044943974596919308) (lf 679987) (lf 679987)) (lf 102263641554968)))) (node (node (node (node (lf 1106053) (lf 94560953106443) (lf 1106053) (lf 1106053)) (node (lf 55528357404707) (lf 837764092583641132) (lf 55528357404707) (lf 55528357404707)) (node (lf 14564335753) (lf 1130496975293464602) (lf 14564335753) (lf 14564335753)) (node (lf 974951) (lf 828750302298767380) (lf 974951) (lf 974951))) (node (node (lf 42334217805837) (lf 85764591550488) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 1008918473160097844) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223437) (lf 138004682637360) (lf 6510223437) (lf 6510223437)) (node (lf 3293453) (lf 127555698081814) (lf 3293453) (lf 3293453))) (node (node (lf 10134659219) (lf 7114244120) (lf 10134659219) (lf 10134659219)) (node (lf 12416606375) (lf 8412724209487914467392) (lf 12416606375) (lf 12416606375)) (node (lf 1585320401323098144) (lf 7010438362724686807048) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3473723) (lf 7453277329477995986980) (lf 3473723) (lf 3473723))) (node (node (lf 86322065875085) (lf 8486511165991677591580) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595545776) (lf 1130484879457419272) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638257893) (lf 999913475612999688) (lf 15638257893) (lf 15638257893)) (node (lf 3457387) (lf 1071965574777061424) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1089541) (lf 837764097751072812) (lf 1089541) (lf 1089541)) (node (lf 125355869642884) (lf 864785692495446060) (lf 125355869642884) (lf 125355869642884)) (node (lf 927853687049044106) (lf 1130507970812559392) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835801273) (lf 7969786154746709934100) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 253969) (lf 123151745089560) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 1035951066443415604) (lf 3288719399) (lf 3288719399)) (node (lf 14564352197) (lf 1130517868833275972) (lf 14564352197) (lf 14564352197)) (node (lf 3326231) (lf 7674638252865355120666) (lf 3326231) (lf 3326231))) (node (node (lf 1237015) (lf 774704900767809564) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 112157300310092) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 828750301493461000) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 1044949473765752868) (lf 3227973) (lf 3227973))) (node (node (lf 10805829783) (lf 1116987273641295912) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 138004279656456) (lf 14161633475) (lf 14161633475)) (node (lf 7315693645) (lf 828743704692031500) (lf 7315693645) (lf 7315693645)) (node (lf 3375481) (lf 122060287705176) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221601413) (lf 102263641817146) (lf 13221601413) (lf 13221601413)) (node (lf 1333088032240467976) (lf 1116987273641639980) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 100344827939109294114947084) (lf 138003608797220) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 3129462) (lf 1044919786011836438) (lf 3129462) (lf 3129462))) (node (node (lf 1695883) (lf 5771788312) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 9150503897146556252218) (lf 1450033) (lf 1450033)) (node (lf 1549304248956297302) (lf 15973728373) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3162407) (lf 1044926383752790048) (lf 3162407) (lf 3162407))) (node (node (lf 48929945329673) (lf 9150359765465805717532) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 136347495645270) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382180388) (lf 1044925282630533128) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3342673) (lf 891813892429758502) (lf 3342673) (lf 3342673))) (node (node (lf 87046200935750735069642768) (lf 1116994970222805032) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1613957) (lf 138004682342412) (lf 1613957) (lf 1613957)) (node (lf 202317387923504) (lf 1071946880663191564) (lf 202317387923504) (lf 202317387923504)) (node (lf 3359103) (lf 130857454731352) (lf 3359103) (lf 3359103)))) (node (node (node (lf 22541666230281) (lf 136348502523990) (lf 22541666230281) (lf 22541666230281)) (node (lf 837765199746654346) (lf 102260621656116) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695823) (lf 1130507971483648042) (lf 1695823) (lf 1695823)) (node (lf 3285391) (lf 999889287296352278) (lf 3285391) (lf 3285391))) (node (node (lf 3288604689) (lf 105558888153112) (lf 3288604689) (lf 3288604689)) (node (lf 105564995944592) (lf 918839882871832640) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241869853) (lf 828743704423596040) (lf 6241869853) (lf 6241869853)) (node (lf 3457325) (lf 127558248300576) (lf 3457325) (lf 3457325))) (node (node (lf 711654513434574986) (lf 8486367050803601473564) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1441187619047604256) (lf 125351439925338) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108608643239) (lf 7969786148149640167432) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408225) (lf 130856783233062) (lf 3408225) (lf 3408225))) (node (node (lf 1335331) (lf 123151745466408) (lf 1335331) (lf 1335331)) (node (lf 14564253893) (lf 1130491477466808342) (lf 14564253893) (lf 14564253893)) (node (lf 2023635) (lf 5903633724897170210836) (lf 2023635) (lf 2023635)) (lf 9060433944)))) (node (node (node (node (lf 1597573) (lf 105562176487464) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 94564040212524) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044949476048404616) (lf 1130511268944838682) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 2040055) (lf 1044923084412551188) (lf 2040055) (lf 2040055))) (node (node (lf 81000834017453136398098442) (lf 85767946993688) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130304007577765) (lf 6040502324) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206735) (lf 138002669437008) (lf 15101206735) (lf 15101206735)) (node (lf 3244303) (lf 999917874599100438) (lf 3244303) (lf 3244303))) (node (node (lf 10403111059) (lf 126450683035672) (lf 10403111059) (lf 10403111059)) (node (lf 16577405095) (lf 1026926275271098432) (lf 16577405095) (lf 16577405095)) (node (lf 123710025179345) (lf 1044917586049024008) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277119) (lf 1044931881579446308) (lf 3277119) (lf 3277119))) (node (node (lf 846764701413228692) (lf 9150611967044938924060) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9445602263833815416992) (lf 1130493675550572552) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1630362445917470794) (lf 1044953869933281288) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3375473) (lf 1044949474571059248) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630585349) (lf 1116987274648551468) (lf 4630585349) (lf 4630585349)) (node (lf 10846892702916925472774) (lf 9150449846254446313516) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1679437) (lf 1130522264463933472) (lf 1679437) (lf 1679437)) (node (lf 1121531562716496056) (lf 999907978860085268) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 253959) (lf 136347495235608) (lf 253959) (lf 253959)) (node (lf 4228243495) (lf 1117018059967332404) (lf 4228243495) (lf 4228243495)) (node (lf 14497235140) (lf 1130517868967493702) (lf 14497235140) (lf 14497235140)) (node (lf 3375389) (lf 999917874867535898) (lf 3375389) (lf 3375389))) (node (node (lf 84023517438318590189256710) (lf 85767947091996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 1008918473831350348) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504023779) (lf 1044923083607244808) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 1071975469576552484) (lf 3211591) (lf 3211591))) (node (node (lf 12819095707) (lf 5771788328) (lf 12819095707) (lf 12819095707)) (node (lf 1459208065340948484) (lf 1130488178260787212) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 15906676909) (lf 7674512144379207122956) (lf 15906676909) (lf 15906676909)) (node (lf 3473785) (lf 130857454567492) (lf 3473785) (lf 3473785)))) (node (node (node (lf 7231862348606289805445) (lf 1116994971498381370) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827831877675) (lf 94565114265644) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 1130500274633703462) (lf 130305886871749) (lf 130305886871749)) (node (lf 25636552766) (lf 7010483406417541988374) (lf 25636552766) (lf 25636552766))) (node (node (lf 1433759) (lf 7113965592) (lf 1433759) (lf 1433759)) (node (lf 3288703017) (lf 1116994970223034426) (lf 3288703017) (lf 3288703017)) (node (lf 1843417) (lf 5460866824533992112136) (lf 1843417) (lf 1843417)) (node (lf 3326247) (lf 1044931881311010848) (lf 3326247) (lf 3326247))) (node (node (lf 50031738724379) (lf 1026906483658752028) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893935505438) (lf 1117015860944044118) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 128108474179749) (lf 828753600028393480) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178841) (lf 122058140074022) (lf 3178841) (lf 3178841))) (node (node (lf 106113677910173) (lf 1008911876090232872) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907840311429) (lf 1130493676355878932) (lf 125907840311429) (lf 125907840311429)) (node (lf 958563) (lf 1044928581433901068) (lf 958563) (lf 958563)) (lf 3473791))) (node (node (node (lf 9740061028098951421958) (lf 9060565082) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 26941055131685) (lf 102261695397940) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 1130517867088445482) (lf 14027448523) (lf 14027448523)) (node (lf 3482023) (lf 7674593214670058078230) (lf 3482023) (lf 3482023))) (node (node (lf 10805715085) (lf 1035933474257109016) (lf 10805715085) (lf 10805715085)) (node (lf 11289668610479358230546) (lf 9150503900445091135552) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 15034212558) (lf 7674512142180183867400) (lf 15034212558) (lf 15034212558)) (node (lf 3244337) (lf 7305658340891777351716) (lf 3244337) (lf 3244337))) (node (node (lf 1286173) (lf 8265060165114212745244) (lf 1286173) (lf 1286173)) (node (lf 106115691389089) (lf 136347495776346) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526567) (lf 972878683709308936) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375461) (lf 972878685991010346) (lf 3375461) (lf 3375461))) (node (node (lf 11208532131) (lf 136347495612456) (lf 11208532131) (lf 11208532131)) (node (lf 15638077639) (lf 138001058545686) (lf 15638077639) (lf 15638077639)) (node (lf 2056371) (lf 828744804740546580) (lf 2056371) (lf 2056371)) (lf 126452897726488))))))
set_option maxRecDepth 524288 in
private def p33443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x430c18c8063011231c415b8253216d43a62448508a1cf1f1439e50e58d72438e3e3869ca1c306e432182c507060db205dc0bb1945437e36381d6a1bb190c1b680e506de11dc0ea80c721721b1a86dc64321b302340bc50b5a16a060c0458bd6a19b17fc2f9806d00de0caa05dc64301760084011806b0196036406d909b17720db48678c2d06fa311c85a90d3192d02ee32190cd219e02ec64b837d06da033417650cf8c8606e41bf836c817708c464280bb04fe316c1408bd700aa022c15a90cd0c86311c86190d91772434c0bf80af019a05e418d8319185a303c638811503fa433a869d0930c860db418d831906de303c638814d21a5436602a90d781fa020286ac1bf2135434e12980f72186019c0ea86cb0ce61a1c03f50cd819e03541188c8501760b1464b827f18b60a045eb8055015e0b3c63881fd0566037c18d90cd181d4346033823f0dae19ac34180f32186433c0a6800300f1433602a822d005e426c61681af022a43340cc8c47219e02045dc50cf80ce0534129813d047e1acc3ce86daa19b30b408a81af00ce19345f9819f20422ee40a4803b04a603cc864c13d00f21abc851c7c50d0540a63648b938f8e1aa205dcb9319460df464b80bb214604bc62d824f063231c25c9d0930c860db405d90a3059e0b146388c97049e04bc62d4819988e0dfc651481386fa328a118c643011e08c233bc45d087119be048902884c719e436e40bba12626d432189a7103219bc642826104c6428c5c985ab0a76204c40a8817135e02ec1ab867706da033c16782c518e2325c11f86d90ce61a7c86480c701da03cc5eb8bb92197012c04050c9885a19742cf90c78fb643163e687928cef328c1b789b50c86269c40c866f190a09844098817135e02ec1bf837d188e325c85b80f719a61bec23b842d0cee33646668505094a10e285fc6dd018e19e435150bb8c8642ea337c64304630b2c13b422fa026336205dc0bb185a06bc84a412f845e007411b40bba186311c0d380bb016e428c5c98643011a05e40be819302fe065400d802f021e2fcc5eb804101321a44349866f0ce61bf435590bf0462316c10f812ea17f430c62381a7018202dc32190bf06da0dbc1c182e7192d430e0d38643035206ac6168c0f011a42ea05fc0c1017e43060fe823ea17f069c07190bd8a12336284ad095181d42ee08f817c8df70b9c06386fb21731f1434d50b781f60b9c37d866b0d36031c23c847b215d19de32180f705ce1c0433b86cd19b2141428581d902fe42d40bc8c2ca16b05fc0c0818317e62f5c859c053015d42be662904b1999428e66e90af214618dc65150b180de0b3c0ff824ca15f428c1ab8cdd215e29cc20d85971772328c53889b7063216a430b8c710cb2094c3ef87a58ba619fe33f87a4a15f428c856c4cd06ae42a2855c64b0bf6013c0288568a153184432c8fe99fd21892853c01f006608b2852c6590d031f5c34087c98f92191a851c5fd213d42860828080a13f0f5425f509d892a11b284dc643213302340be4cd5891a14225c9c35719aa29b43088b92a12f0c6465150958636328a66ad09509c20d5c32e87d70d021c9432485f320f218f466a8a3b06360dd4467814f181d425627f8cd8a127071c66c50918b32162a5c9c6590fae1a043db8b930c4d41b6070836c841741b438842098412082c303508f89c642362cc8638a11713ec0e78516a113028c23a50878c261892842c15f0321420e308865aa1031ee483fc7cd0e1141f61e784bea0f7071c838836c8e17191c28c870b0f9541e630f8663066218f283bd02d006941d63408724a0e71c940e98374a0e3038c283470b8f9a1dda33ec70b06ea19f4394506f8fae41b63ec8706a0d70c3c817c647205e1c2a3d8c7b10be11d9e3ec8766a0d307a429a47598fb21d62833c64306860d141838274a0cb1b04831c7bd0e15418601780310a91417e1648274a0bb16f41ed846ca0b713843308638a0b3195c2e890578fae1f643cf50558c4a14543bcc7bb0f7a1de2829c20304024102828c3432082023c10082cb04e9413e035904d820e020221ac3b10869412e0488487076210f2824c1170269411e3308640a08b04d40178232a0871b5c3e286fa868f190c1a68346a083190c1a3503f819a0344280503d86a2195281dc74320731e74359503781ae037401a50358b6240ce30585572063191c3c1902f8f7a1f3a816c203040a181a815c091176a40a6244843ca04f01c431c861d07e5391e24880e49c7f391c70384c91c7d40960dd8500a047187431f5021820a407e035808083eb404c5da41ef83ea03340f7501d89ca190280dc0df03e140660849017871a0bd280ac2c70b9910d604884870869148e2918654a01f199432a450381220eac80744ff8a06038427f501383761494808c4830a09403e22d847f0869403632383730f961f34393500b8b8217f4804c3550ca9401e1a98654a00b13d421585ad200713ac323876720031f643e44fff859a09da7fec5ad0856168a7fdc6090c4e15447fcc7b90f031f343c04ff789ea16ec1448ff58c8e1bdc3d387d09fe717f47f8c5c10ca93fbe30285f7037a06fc1944fed89ea10ac2784feb89e613b27f4c7b71fcf1f643eb4fe5824a05da7f1c4b3096a00d27f0c5b505c2176a7efc4f3095a13aa7eec5b309f211527edc2e10b6a0a22312c6090c49) (ReplayFast.packedGroup 6 0x25145ce84c5034a014441588bd21ae05245ce4bff97fe466685d8c1aa32f186425684cb0cb61d763ae877d0fc145e632189d513fa186432d87db0f9a1c4c8bc518f8f9a1c4c8c751958c1a051c18751938c1a0bec18751918662285445e8611029e18a28c7c64322f227528c6c5ff0be60cba8c5c37d183541d61b990750e21462613586eb0f6a1b648c3d123230b15b42e251838c32196a8c0c2fb061945fe046864304f209dc01780df213545f612d838d21f62f0c5e48283189942ee0de90baa2f70234321803900762f345f48119032e05ea879c0ff21e52eee0a6814917ba43ec5dd517986760bec4e4517785a645d624285caa2e71f643eb9082846f08dc05d5171892e10ac663423785a608dc8b7cca122db12442e5516b856a0adc62e5169874e0052339c04d0ce5459e07e86a4846f08dc05d916709220c6463651678176451e16985caa167046486a5043819a034c8594bc19782410c5dd8181177d410e0c4818317b52f065ee8c11030a2f0240bc60d228d08de11b80bb05a617f4339804d00a21312339c06b010203442e54237a08602ec16990cf046219348a182370036435487e831b22ce19cc1299153173a2e6402a805903422e545cb8189028e226211bc31b0462205c86a90fd01760b4c86791432086459c339825322a62edc11b85970b8d459e5d18c3117f6094c0a688a88ce70b4c0fe913f0ce5205e05d82d3102e459607085ca902f00bc05d82d3219e450c82182b700ce190c1b6836f045a454c40b86fb227f11dc2e5504381760b4c86782b70462193432181a7016e45941b6831b06de44fc046909b02f200bc011801b0232069411690d722a6410c05f514785f6451a89fd13f17ea06a45fb5165834e30c40d481ab182e42ec5fd5151827a04540888bda8dcf1f143734bc3a2a22f0c5e35163838e14228b0c08f0596190c13d81f70ce5457e0639105a20a43028aec7b50db1456e2848bb4a2b32fec5f18ba322af052409e515581e603b45ca5153849e094c5cf5151850e0a04625514f8d961a1e3da868697572eb48258baaa27b019c129913ca29b019406391070285452e2848c6ca29303ec0635147861a082c19d51458fb21c428a1c0f701e62e728a0d0810c4d44fe0d581af18212f0e13f8bc2a27b00ec03c513b8bfe17cc867832aa2731f1c34850018be2191c80087aca26f18243409082a26b3f9c3bf5133997e33546675131820644be02a80aea20b441436c512d83d20e7a87fc1a90306031c04d87478d361f1434746a58116012c057467b8c9a012c02681a28cef11fc33b46798e8e031c33d86a48cd71b5c36e866b0cf21a0c3a290fea2571a7c06350ffa1fe01f2894c7b50e81449e14b8276a24b019c0348c66a24707f41204677811619da890c19903d5447e017827aa23b019c321823f218207dc63982cb04f5446e87d8c32a177023485d5119a096330288bc6b1027944568098c80a2270454885511180f2000c09e46fd81320b9c34887c70df9443e0268080a21b024423f80e4a217440c06351098f6a1ac2883c6b1220b1ed434f51038d4240e409e47038cf21c0a880c1af181543fe00383eaa1fb02140438c16a1eb03ec0798bb0a1e7022c0cc90b2a1d71f1435750d380de020285cc0c7190f42e43414813990e09545d3422f8c86434a05dc64d0c96190c05d90f3011608bc40c82cf10260aa4869c20704f5430e0fd808708ce117465d8ccd00920e9400a5097843e2d6240cc22f18b617f4638881904a22ee466e90958826106c25f4819845e316c63881f900ce02ec13e864d0c96190c40c80b70182069c8618c4721c2325c15482cb06da424e1b790f8a087410c1734819845e316c63881f900ce43cc04590eb0176190c40c8c97058a0a4c642808705764254849836d06fa08fc36c87b5219a1a7c0728477018d42568798819192e438462390eb01e22ee4025901e903308bc62d8c7103f243cc04580bb0c9a192c32182d705520b2c13d802f21aa30b404288190ce603dc62390cf1945206632182cb21e6022c13d802521d611dc84980e48ce70adc03380c70d3e19cc36c823e845f424c87980bb053a325c14b8c85056a021c13e864d0c92190c40c817f21b630b484b9095059e0db418c832306de0e7c6078065035e08ba84ac81902fe43ac6519095188e0dfc0f55095a1a642545dc50a3a1461b5a117d0b7045e334a869d0f300aa43ac80f5097a1e602ec14e8c9700aa43ac84b8c7104a643d2868c1af0279206687980bb053a325c8698bb901e6018c8688c47052e321415a90eb0c8620641b681eb059e06646388bf304a6430401d86d70cd61a0c03c8ca302920c6c6074819a1a2206287dc19521b5434e8688c4721e6015481050d1a1a6036c86890fb1771434686982cf212b31c487980bb053a325c1298297190a07f415a90d1212943ee879805521d6020287cc2e7208608fa87bc7c50dad434e0e590f301760a7464b805521d61934324864306da0e7c86990f5a03e2ee2409c2c50c86424c409836ca1e702ec87882c50c8643cc849836ca1e702ec40990f18c9a192c32182ad0562023c16590eca1d702ec326864b0c86032406680cf06da0bac87582ad21df0ac4876c20104f543ae05d8643019a033c1b682eb192e0dbc06880c904fa193432480a5020603fc07e843919a6311c1cf8bb9199a)) (q (ReplayFast.packedGroup 6 0x237c49a82fb042a1bb45ee8bf5177604f25fac1b321060cec3ed87138f9a1c4a5ddc03b0d5e1f14353812c8ddb018c07881ab03aa04f4117d1090d9508561ae871104ce200446f88030c8623c485d86290c9a19245fb80f1042a2ff41cd825506ae205a10ac26721762fdc046864302f205fc1b786290bfe17cc1be9141065e27f45fc82c3035a0d6c10a821b045e07545fd86ed0d992006326808d0c8605e484d8119034a024c85d88008e230d7413390bb011a19342ff85f30c92190c1cf8329216606fc0bc81a501261c44400cbbb17b2054c5fb47118bfe17cc13390bb06524334162832b21aa00bc126864306ae192447888df05f60cec38887d90f6e200449a85990c752006306919a86bb099c85d85ff0be6190c1ae8329065606fc167836c86bb099c314835d100224045fa837304aa201446f4bf58c8623c45edc7270e5e1f3439887130fc60cec5c8c5e90cb50d7685d835c8ce7033417a435d80e630245d9835d237231121aec14d23723032133c6290c9a19241338c19172230441ae8b9b04a6306c60a8319063a30741cd8bf5029a20021aec35d17b601ac0268081019e19cc6164b9186ba2f6c5c88b9b182701ac02690a097232e4426f91909723099c60c862904aa304c615835d17b601641298c1503fe08cc2af85fd097d099e1ae8bdb04ce2bb6035804d2099099e5cd82672316099c1ae8b910bfe17cc3218aed17ea0ca4198838d18220534478893511be2efe17d830f0e1e1cc43e1919a95db0d745ed806d022e2bb406f814495db099c1ae8bdb022e18a432685ff0be646dc1938c15071a09446098059026a068408091ac84cf099c5768bbf236e17fc2f98327185646e631b8332a36f0c7460d4bbf95da2efc5fa918d029a0b0c608918f82120bd2613c7570e461a625dfcc1d1003190c400426784ce2bb632182c5231e0db2133cc2b06ba2f6c31485fd183a2bb48a88c15231a094415f81171826016409a84bf02fe157c097823304fa0a7414881f7177e305c87e80e90072099c04c86978dde1dcc34b4aed984e1924321810d0212309460885350a262bb41ac8b1aa36b304c8d9c101053a0bb28a8c2c305e91bb63ce86ed04cd44be0458101053a44ba855d0e1183120b63dd8728900b190c47889010e130d6440b435d86ba306c3848332900323c41ac89008e13049c2fe84e309810d763148c1b06ba2e6c40088df0e12304c6158805071a30440aa882c900b306412790ab182920061ae8b9b1836049c314880102521c24609821f100a30641278c15185642ae18e8bf5029620b620d8c26900b01ac326838d020e067c04090ab13391c261ae8b9b1836049c416870890030d745cd864311e2200460a88051826205c1ab8708900b01ac314821f049e24bc60c90ab20992006401864311e22014400835d1736306c0938629063a0c645fa8c1d036645441ad86b30f3a1bb43848c13042a086c1338c172363081c164827a8e13193432491b12042413c1cd435d98360cc40938b910c52190c8d988f11006237c49a835d0f9a1ee48cd435d85f6018c5c886290e121c4c186833b067a085410d825106b60d741338c150dd60c743da8bf50d6245428d9c14902a62fd4608831d071a30541298c18a363049c2fe805d098946be28584fea33f42ec8cf51ad853a0bc28d5c6272353191c3dc87cd0f95469e1ed8568a34b031c643cc8700f530fe00d804b034a05ea604cc0917ee05645cc4c0982a2053c5ce4bb3981230fc0a68bb2a347033406c910ea3430b1c8ba519f8382302a8cec5cb181d1de63bc8516a337184431351978372438486a90fb005e006c878822ca31f071c6145141811a190c0be81790c9a00bc00d8119045a0a740d249e38fb61da63e6876893ab16542b2494585a602ea416cbdb06fe30440a3831b17e918a6321914113aa18a44f1835903960dd48c787268c534504314882d183a0dfc60d482d8c5225148a081cb140e20ac4168643036a05f40bc801b023207a40f288bd141a020427991970a2e05440a58b96a32f1ddc3bd87cd0efa1da43f08feb0bce196a314c945026e45040e58643140e20b42ff85f306ae0ca4198838d117a28544e486090c22465c0da817903d2283427984d50a2e1de431447bb8f7a1eea8cbc64313aa0bec30886090c9a192c60c91970c521ee43e687090e260c3419e821304fe096c15489b4a32f22f44a29141105617f42668151173612fc1eb90a0a2f31a8c0634945928a27224fecc1d217630024a2d1410c86275430682fb22f22ffc18789fd21760c6c45e8c1d02520d644a289e303d246424fec64313aa0bec306917917fe0c3c093830d04264504326864b0bfa2fd40da90fb177a13044fe838d17fa0ac414389b493fb133432189d5140e278c1ac919713f9465687090f0a2f345e45ff519189fe30a28bcc64313aa0bec38387d90e220cec1ac89e30e1e1cc43e1860d228220b42fe8331142a22f43088629099a135450684c1097e078c0f483d702f241245fa51418c862754326864922f20d5c1ac89e307360e641988a151392182430882fb233646448ca9141061d465645e882b0c9a17f4093812902a62514262819f034a015c85d810101022e628c8c331142a182445e89c9232242048ca519b9392304485d8bf723362f7408c909b0382310a8cdc8bd0c9a17f409381290292) (ReplayFast.packedGroup 6 0x9aa38ec0e101be172c38e8c47037633628f1c1bb190147868258cca8e3b038406f85cb01761c741b88cb28e3b00dc07080df0b9602ec606919d196600dc60691cb236230b40d3806319460c741af8c0f0e3a477e0a681150f6a445a376c14d0dd947760a68bdaa3b7331423e8ccca36b1a6c0634a2786e20cdc513519da39a0ae463b403781c2037c2e58036992b32542bc8c8aa32331c415f8cb2806f00dc66c5119a232332a876c0c7217f1a6c3e2868300f9313e85f82408e7b1cf43e28733077d00de0e2803701c2037c8ce4037806e313c87681bb038e30da876c0df026e00dc62790ec8f5f1f343d785f0a1db32bc89d8c42989f04dc2ff85f317c30d5c197424383fa0cdc0e4c27d04c900de01b81c90486071c63646db81e2018c03f46af80b204d2121d1cb034e474c3578c1918360df412146af834e474c0a680f100c604545ed86ed0d5e1acc0bf81830f8a1e7412186830db601e4876837d17c101e60318251007a01e25f0cbcb225e313a0e4c037029a03c48e581a700c607248e98be1183a322408a8bdb0dda1abc0bf81830f8a2f34341807b225e00f46284be1839200dc8e580e101be2f842e58c2c97c3069c0a680f1057e432412881cb01c2037c031864d0c922f6c35887b504861c741cd835f0b960cdc8d941c9839604dc8e581c9006e053407881a701be018c60a8c65022a2f6c8c886ed0d622f140bf81810f6a2f8438e9043236a317415e91d9866e0d7a8ebc0e123ab037c2e551b584fa018c8be829718be312415c8255007a0b9c03c86ff8d0e1bfa8c8d1cb182a021401b814d01e2069c06f80d30c86060c0ea91510d9a0cdc3ce8c5d0d2a09dc13e80390131454608a808502ce312e35c87c70d9246bc0eb403786de053407891cb034e033406f80631896090c60a808517b61abc35987c50f3a1a3c34186a122a2031c01b8c49007a01e412a8c5f18c60bb48c8827d236a2f1201bc0f1019a034c03191d500f200dc01c8bc5225e02bc62f829722d547568e58c15010a0dbc07880cd01be0b6462f912f05da2f1413e80392369454663681c718ca0dc48a88c5e8487472c0d380cd01be474c12182f51831090e0d391d304860534078806317b61abc35987c50f3a1a0c36d8267179243b401c825100f1474e0a680f104a60adc86451cf8ada173a8dac183013146ce6428c0918b5090e0a681a7019a037c03191b517b61abc35987c50f3a1a0c36d824304a6094417a90ed81c2037c62681fd057609142b685cf192d312e1b781cb239619340d091cf236a021432681cb23960684031814d034e46d45ed86af0f8a1a0c359879d0db6090c12882530d621ed435d811502fe037c0b38c4b189a324c12d81c71889312e06f917d2366315c62581c721da3142121c14d01e2069c07080df00c6432403c82b70576001401e8c4d048645f42b685cf190946d60a680f12396069c06f91b521920adc15d8c1922fa305a8dad1cb01be094c12891b518314746031807aa39f04dc2ff85f318da071c19751cd857a0ad464451cb8382472607080df0b9633628e3c0e101be11f46608cd9238b16142e751c38b0a444466151c186de0bd2888c0e101be15ec2e750c980c61a2c3b986dd047e003c00290c88d17018c34586b5222146fe06f82f4a2130dbc13e82eca1db04540d78087066e059c5ed91090d75438e00a80c721c619b2351c6a304ca1bbe3b986ee989b190c6268c73011e43b28dec117236d46c68d88c2c9813080460451bb8582172a8dbc06d038a05128d8c33719094656036811723291cde3da8736a35b08cc8cfc2010559466e0369195836e05128c8c2b3020245f462e82bd18ca0df417a517d8116190c1498276a2a311dc6389141858e172a3a3c747018d439602a8297040208b283ac69d018d413619b80c721ca059a622cc73066e3222606c08f06b93026321808f052209e25d9cc0917652fd619b816697bf018c0748bde97cf05245f34bdf813201ec5eec6870d252f6e08a813c977f13cc5ddc4ad09d92016084880491e3190c0df88d1858a0db2402d0bb0bfe17cc8709151065d200e2e58c9684cf037c3394215810e09920bcc26702f2085485d808d0c9a17fc2f9864b036a43ec8ca880306510d6e304919a82f323c41ad8c4f04ce42ec1ad88f117f208540468643036a05e40c98bdf0292099c0da917f1896237c468917d100923c613388f1045a42ec2ff85f3005e07fc86a832e94ff0b741bc48f1811a1934321801b00b201540bd817d036a0692401c32f06ba0ab4084838d22a11f5e1ac837286b70d6c388c60923361edc3ec87d70c53184432b435b8c5209541098267217602340398643042a072c0da909b21f600bc38888030436204c5178a7306b60cc451e48138c9a192c32182b1055e0b0413d48038c862b1453f8331151e0de41ac8bda8e2317fc2f9832921c2204a1adc35906b50d7632191b086b70bec40b833b04aa41d210ac267042a0d6c0e08c43029a467a1adc267042a07040df81a701c20d74388833106de42ec46f89351886302c32188f10c1a0d6c0888bbe86b703c449088030c8623c40318267011a17f409e86b30f3a1a84376817f02f632bc018811906b610f45f880c719960624214847917a613144868467199d08561ae871106620dbc0318267011a190c0bc909b02fe043c08c880111e2))) (q (q (ReplayFast.packedGroup 6 0x46bc2b6843f085611148f8885b04d2142413e80d1092202cc5eb51ff82ba47ec66691fd892245028fdd1dd057a02140d88063018e1a743e386e90d361f143a8833702ba47e401b91af085609ac28481fd092231c28fcc0370a1247de241849119a546be8d78498a3bb05748ee803721d147b601b8508a3c3038c28451df890614228eec15d238e00dc8ee8cd523b54776642808f06ba31c41ab91910362021403180c70d361f1434191b3192e449e129808f006e018c321807d007200f42848bd718b6038c89351b38d3e1ed436c8c85011e0d7463883572322018c8d9825103f208fa8e5d1cb197a31ec23c871d197d472e23e847b18fa1c7466351c985720afc62f424180c6190c6338c7b1916023c166827b04a607dc12051c7806e470a0e4cc7d0e3a07228e1c4910a11453608a914c82bb057466c517d858245f2334c0370c860b14334836c97f32fe421d51c1a2d2438461e5169812245a28c4c10108e945a623f810d22bf457c21e50c3817632ca49ec06318e2325c65d8253007e01f2375c0390139058e06882f482bb0214031816302ba0244825848b17b210f46608c81075632e401f893d199e19dc5e980e918960acc16382d1192631b414081fd04a6099403e86870dd524f6042806301ea11ec2e582b3058e0b441698c9318da32bc12981b121d905760b1808500c6332c0ae8485127a0acc16382d105a60b346498c6d195e320407981fd04a606c4861842d2311430e242806317e924f68ba815d999602140318ccf01ea11e40ae80e305660b1c16882d3059a324c6368caf1902094c0fe81b117e905760ae85ca8d6711e403183a707d5058603183ea82bb332c66780d7091e33041d391c1195e0574640816121864402335d0c122a219aa0b0cccb074e11e4031816122d119a61be8ca082c3332c23c80f5010a018c3a087430f6a1e7434f86b3018e0ad415d8c9318da43841918c4323ba302a0aec643199e03d4042806306ba09ec63681f70402315c128803d00fa1a0c3e28669002a05840ae893ca383123c66083a701ae11e407a808500c606c40628c81057a031c34f87b50e8245a61f591518ada171a062c0630c860d7413d8c6d04020afc0628c56a17f03cc0748bc897eb461462741658c86023c13d802502c9289e1408a2682cb19343258643011e09dc13d80e504022fd20b1c16302be05948a8916905a642fc6575169981600dc32190bf195e0db41b786ed1886433c650515f804e03928a8c16502c642fc65790c38636328249ecccf010a11e449e8c810576457a49ecccf08f2109c042815b0c9a192c8b08c9322fa43845e984710342111449e50bf810a190c19b8c81011e0d741668bd904f631b466581f704020afc62b8251007a42fc8ba8ccea17f018c07a8479189e031c2b6869d0b9e1f1c247866d22d23302625c48b0b952fd608182b097b3190c04782cd04f600cc245843c8393018c3218c7d198e023c1ae82cd01ea072256ac2b30b951c762428429859a172a0e4c27b18d2080415f8c53018b031c128803d217d00de0e4803701e2475c6234037806e472c07080df2382031461091c523d903168e091cb006e303487e81a701c2037c03180c50e3a06dc0dc81bb0852471c063869d0f8e1ae45ec91c51902303c56a8cb297b3300c63d8ca715ab045419b816c8e3b475c38e81c5038e03148e58037181a43f40d3806315aa303c6598115066e05b435d91df188d2b568eb8037181a321238ec0370e3a475c06f80e1238202ec214471da3ae00dc8e091c7018a472c60690fd034e018c06380bb0e3901ee031800700f51c7634e87c70dd21ae487e81a70e3a05ac640833719651c760d380cd190219c66238cb3216a0cdc13e816d001e0992062c0c5039306ec8e440c5a38200dc0d380e101be47240e381c5018a19c40e491c519660cdc6079151188d07260e281c72382472c01b8c0d21fa069c61c8c03039205346254671981a31ec8e28c84885310a415e8ca7238a32ca214cc0d18ee31ec8e291e88393300c63d8ca7022a2fd2062c1c923ae311c01b8c0d2382321438e91cb21fa03340318183018a05740af8643215e42d45eb8479085a10a413e829d19a62b541348c5b21861bac3da8670839347240e38037181a470c0e48bbda3d232ca0e4d1c92386472c01b8c0d21fa069c03180c70d3a1a7c3e387b50dd21ac4623815f02fe071438e91cb006e303487e81a700c606040c191dd17b22ef489781c8a387470401b80e101be470c2e751c79982471c8f051c1a382071c8e08803006d47068e091d7196547ae87e91eb02da47d608a8c0aa3d70cdc64051e7986206045f15043829201ea5fcc43f093107265fd8bbd17f2410c0fd81c8a3c7018c0a6813ea383472c01b8c0d21fa479c0d3806323ae47a4063869f0f6a1ac48e091e323d547068eb91ed066e472c01b8c0d21fa479c0d3806323d2031c350879d0e3e1c7406680df181a47a48e0835ea3e7033406f82f0a2130994884835ea3e3007412651ef98162fc45e98115030a059a8f6d1cb185947ae01b8c0d1862472c60b81a700c632040e291dd17f547a615e8c84a3cf475c1f18037181a472c0d3847b23b630b464280bb19b2334c33b8cb3037607145eb8337188e303c0c19151829a4542401c31919411c7638e80e101be200a8f2c2bd066e0044009816d085e) (ReplayFast.packedGroup 6 0x1ba4642866b066e430a335c15d010a018c0b68003001e01f416f826482c307242488161189e0c8c880416189220724401848b01c6001c04280631932122c0e48c0d01c6001c042806318ee31cc15c81608393072433588198362430a335c00703921d44335825b192e31c40428063018e1a743e386b90d361f14341815d02b6094c03e8003218646c40b6475190324642335c64b0c9a001c07180d70c8612540e48c8504ee09ec10082b100660f8c0428063018e1a6c3e28683192e19ac249912718e119ae21d8461127907260718007006e018c3218491039203046278c6d19260db4129836f0ea219ac640475181c6035c321827b04ee07dc13e90f883931244003808500c61d446368c9304a60adc06391050391327e8b582bb18bd31360a28bfc8393038c06b8643006e0db41b781c904ee09f42458063018e1a7c3da87410db231342e386fb0ada094c3598c68989b038c06b8c5f189a094488e41c998e6317415b81c899370cdc4e747518916038c06b8007010a018c3218c9b0ea209ec1008c9d18ca322462882b704a600f48764c9d800e021403191c902c1326e24580e3000e02140318c99a39a05860b080c68ea3038c003808518e631dc62e82b90393094c8a880c4800f00dc00382c3039211dc64c8c9b0b9600dc66c8cd50ea1326e64c847705860f8c23e8c9b22d245048ed4c9ba312331a64cc47708f611e48578cc9231232f20e4c007058607242e58c74839307245e791f719b12f3e2488bce9803142462741c98392300463ac037217930068fd8006845f08bc0ed41c9839202ec0e480070632124465041c9800e07240d881af18ea30020e4c1c92186001c60681c9177a021403180c70d421e7438f869d0f8e1ba435c80d1058605748d9833702da003c8844c75863a32620e4c491091e313c0e48cc0989f06c465741c9891612440038c0d010a018c0e480c7195e19a615e8c808393001c1618161a2a2004e34f87b50e821a743e386b90d6605840e48ca8800f001c0098477228202ea009c013000e00dc2848668979700dc162864306da0df48708c348027004c05d8006802700dc00382c50c860db41be8485193e001c87084911796123c32182c5006e0db41be801319352f2e0d48c428027001c32182c5006e0db41be801318c51d2615d90c08027001c2458643058a00dc1b6837d010a004c15d9151193a0e9c3598643058a00dc1b6837d02ba021439f87c70e9210c42228c7522fa2f2a009c063018e1a7c3da87410db2313c0b080130489313e16291508ea311dc01b850523b632fc21cc091094210e2003c751000e47e23a8c75119b2001c5e7c485199d001e5e78007006e47142844bcf979e11dc23d8479228242ba5e7c007006e2f3c2844bf9812210e25e7c0070922464424880dd010a06c403180c70d3a1f1c35c815d006e2f3c19b816d021e04540a28c0e979f02140d880632366031a121c4792231001e0038750818b018c063869b0f8a1a0c03e8005189d001e65780c500c605740038477010a06c48c880c704861a743e387490d7206c423b80d101ae057404290af236610c419b843f088211140b58cbb17ae05fc02b80b084871a743e386b903620574042801102da0cdc8d94007836211dc07180d7010a190c245848f197a319c15f80c70d361a743e287c70d1e1ae43748749048610c400391e518f645f413b8bcf04fa0272121c2bf01a2035c042843f0882111465a8bcf22fa015c63d8243016503160628751a2823362062ccaf08f60f8c24a8085006e018c0d8920d2322124c063869b0d3a1f143e387510d7203148f380dd01ae051490780310a162fe28f3c0dd02ba00dc8f340c5810a06c403180c70d3a1f1c35c80e301ae05740ad80c523d548360d8847b010a018c90680c7057e31b2907c0d10bfe17cc0f9838d064d483624580e308f61a7434f87c70f6a1ae43a081c922a205828f3c1450362038c06b80850c8600bc087811704f605b40b4833723cd07260d8815d010a00441d3816d066e0722905d147218509a60639107027d05760ae803704d21422904ccab202630da903c1012409470616291c0a407024421e50cda19a0392134c26902ba471624890c29873335461c426982ba09a407880f501e648048e29202a40b01bc16180e4a40745046699013188d48066199013192147fe5e8917d18fd47c6642917d17ad471613480f523ee057265bc091091210f41d580370a0a10e48a084a1057a018c6358c91196e094c01f807d0d061f1436b90c084d3057401b90e904d14626048843d0756009c21c864b058645a48c480e484d3057401b826908ee1422664c2d1238901fe01b84770a0a142c0d8806307c611f423d91db198e404c28f91751876332416382d102b23234634825306e201fc8a781da84d309a40ae803723e214228fdc2c30b953256031856d189e094c64a514d836202148a651f1891a1244662456f81a2038c178426982ba15bc13491dd999a46be248885b85a2172a134c15d006e4784134456f90b6477415e80850362018c063869f0f6a1b6434e87c70dd20cdc8fd8c69191a07f4129826b04ca448c2d7853d0b3e15bc3c9c7930f9a1f6c32b485b82ba47fc161826922da3332134c06f23ba0af404281b100c6031c34f87b50e821a743e386e90d361f143a8833702ba00dc32191f90d66)) (q (ReplayFast.packedGroup 6 0x14248815d090a0d74071800e97970014248815d090a0d74247847701c630646118c2518420ae40074bbd995210f42448cae82c32ef401b850902c23362214c64d0c8610a25dec161087242ec32180d7006e05f408790db02fe17fc2f9832901a2038c80c82f506de303c3768c4695ab2fec3768c30927b0524885466988ee018c334885988ee038c06b806300e605b404480c7220e4562003c0f508ee038c06b8063000e05b46028bed10af021c01d8149234919ae32180e301ae00dc0be802f04f6046408790bb0cd61c760d98c0e8cd747a407a847700c63214334c087018e1a7c3da86b100c6303c8ab8bf2887300146164243800a30a20b0c005006e193432182c704860b1c2e5816108722f3a0b0c00509220574247847701ae46841ae82c7006e018c32181611842021c15e90bb02fa031c601810f02321a7c5f587b50292445a21cc4910916332c21c8c0d000a12440ae847701ba035c8d0835d058e00dc321866b02fa00bc126856d0cd2001a335c439181a0014248815d08ee46841ae82c7182e0af400744398922122c66580050922057423b80d7058e00dc321843902fa00bc13d866b057a19e615f8c5c8cd746841ae82c7001d10e6002849102ba11dc8d0835d058e305415f800e8487307404690db02fa008c08c8243092232ba214c08d21b605f401181190487090c072435d800a00dc07880e901ea30f45e890fb1849090e0808109034909062488c808393439c3414161800a00dc3218c2102c231ea0b6c005006e190c6118c7d02c3447c0be415d8366302c85d8c28801f4544003c063011219e43594005806e001407380f101e603d4003800f217e30cc648808b192e0b4c24290cf2199003e003800501e22f2a003c00f000e430a062c7ab00ff1cc43978378800f190c0ae8007000a03cc07a80f100fe4804649407f800a03a48f8800f801e12148a0800501e600dc321815d01ea05840038c88801f001407a80e901e605743218c91195647fc003c337139e00140ae864300ee23a2002c00501760314002c00702ba1934324864302da001464b81c9001e0cdc66c90130736311c1b88aca801f32cc002c00f000a0b4489f4005801e11dc01b8005002714246574005800a0904009816d000e057401b864d0c92190c19b807f20260e6c5658371187101fe321815d02da0cdc0098c6d04a6273a002c241002605b40078477006e11f40028caf195210e42824005801e11f4002800702ba0cdc1218cb700fd090e12d864d0c96190c6658677055a2f4c1408a2a848305b40028037195644cc007847710b6001423e8cc7196e333a009c00f08ee216c0038c8902da00dc1208013191509060078005000e11f46468cb7192505b6003815d02da325c0e4864d0c92430c6428cd9011e0d748098c710736311c129837113b907260028cd282db003c0b291c71901059623b842882c3324463982cd02c9003e00780bb001e03161698005179e172a007c00f000a00dc66990bd09063362007c00502c2021403181c9000e0314606919d018e1a743e386e90d720b44120800f195612142e7857b1961003e168800502ba0214321833710b205b40b5800f022605fc132827d050209fc8ba8bef17a2315442d805901a202ba120c2d1181a31fc24285cf0af6320a062c005018a05848c88007000a334c0428063018e1a6c3e28683127a102c66e40c5800a03140b0c1b10352482462740c5818a058400391cd0392057404280630c86031c34e87c70d721ba41208c65066e21640b6816b001e05fc132827d050209fc5e291311891090634f87b50db212140318253230d05860e4800502ba190c6358161195503160e48241090a1c7456a8c7703620312120c1c9000a190c6358c7f19560afc04782cd04f606c40fb866a8393001c0028c911926120c8f64005800a11ec23c8243238e42ba0b0c253193500160b080bb0009004e66a8c92800b05840028c0d177a021403181c9218606c4063869d0f8e1ba435c869b0f8a1a0c1204005802600dc60081612322021403180c70d361f1434181c918e2094c03e80050cd5004e0b08013198a123466c466b810a018c063869f0f6a1b64129823e8483056c64291b10cd507260038013191607248f68c928393001c2468c9282c3004c0b081c9228d0586009816110b60726248848f1981058600981c9006e215c60080130392215c00380850482319421482b702c231da120c08500c6004c0e482b9018e1a743e386e90d721a6c3e2868304820cdc33542418026072442b85c50ada172c166808500c6031c34f87b50db2001c12085791905215e003808500c6038c248848f189e319c65382bf04a6031c34f87b50db245446338063224609020e4c007010a322464581b1091e10a46648c7318be47240b0c1fd192a1712009c01302c231d2009c161228e058442d80371802001c042806300264734063869b0d3a1a7c3e287c70f6a1a0c35c86e90db20724335833718ca200e12990c0839302140318007239a031c34e87c70d72096c0ae80370c86311442b816d021e04546264013800e072400991c9056e3192009c1c902c2021403180c7018a2f6416691cf002503160428c5d04a6461406241c9800e32246398bd9059a32720b0c1611032001c0e48c0d02c202ec64b8bbd010a018c063869b0d3a1f143e386830d72) (q (ReplayFast.packedGroup 6 0x1e1b7848f224a003c8ec80071829003e247912518ca001e16381fd22a20912002c007000a00dc32182cf06320db4606864d0c92004c007839f21f643c405f8237232e2f0a05fc005000e003c05d803700260234167806f21b6190c1b686490c9a0c641cf81e501ca1244649400f8026001c00280370c860b3c1b6836f21c210a400784910175004e00386d7000b001400380bb000e0b4c6254005800a001c00980ba817b1e743564013800e00dc85d864305a60db489d836f2386003e321808d006e05f408790db02fe42ec60586ed18850016009800f016e03040038005006e018c3218c151832094c05e808f04620b2c13d827d06da07dc84940bd84a60014611800f000e10e460b82d3017e1b742e585c70ee61214247856d0e8a30943598c20801f001c05e8161001e19b405d4161800e00dc07880f50d364704401400f817a024401b8643001e05f4018843d01c611dc24587510d15003e05e8013000e001460a8c19056e003c05d40bd800e02f41ae869b1006468405d40bd800e19ac01b8643059e0c8c18c836d181a01bc326864902c205b404690db216605fc13080bb073e43ec0f280e50d6202f415a8240817b02f4002817917ca31cc5e4803b029209745ef46b197fa0ad45fd42618c8605b4046803702fa043c86d817f000e42cc1b6836f000a05e4326864921c210a44008ad5034a098412e80bb11d2230c8d08491015a14cc472917111d505b600284390b9612446144161800e19ac01b8643059e0c641b6806f00c61934324871d011a436c0be90b3021e05841cf81e501ca11dc35880c7010e02240b646b1800e0c64031869f0f6a1ac442b8be70279215e0038319000a2ffa0b0c643011a00dc0be810f21b605fc00382cf06460db41b78c0d00de018c870842910022b540688477010e4374063816117ed1c76003866b0daf0c640028c1a8cd7001c2ff85f30cd61a6c85d880311e20df4195469b81e603c4003800521563042335c007006e17fc2f986430cd60acc1b6836f0d36023485d90db02fa44ec195817f005e043c1be827b193e2b5234dc643000e00dc159836d000a305415b918b183119ae00380bb0cd611dc8a380068cd7001c33589450d17190c046803702fa043c01790db02fe42ec003806306da44ec13d836f10022b5404380c70d361a7c3e287b50d8e1ac40ea813d17ed19ae009800706ae001460c8c150cd611dc905466b84a600146118089000e018c06391610d3e305c3da86d92181004e0038005006e17fc2f98643058a0db41be91990655001e00280370c86001c60e808d02fa00c45de800700263194334d0c3235e32ba0b0c0632205004e0448005000e27f460e8643011a00dc0be811917d2052486d817f02c2200c8bd8c89227a1a143e38691002606ac6578c37241243ec5e684450135004e0b08007191200144fe8c1d0c86023401b817d02322fa40a48803227a1a0c3e2869b056e022403180c708ee004a003c161000a00dc0038669181a2fbc336866b012200dc321868b087205f44018031023210f423b8063190a303c42b8bf28d1742ec21c466d8916216a335d0e902b919a60b080072392003c04880370c8619a40be8031087a19ac23f8489199d19a68e48439001f001401b806309162f6490180310756426c60f8c19182a305c01f80f304a601f434187c50dae461a003c007087242ec38e8007001e303421c8643011a00dc0be811902c2200c85d91e900c619a46028bed18fa00ec0a480870cda031c23b8509199519b60318c868cd3001c0078c0d0872190c046803702fa04640b08803217647a403180890cd2031c23b90bc8cd3303c34d87c50d06018c42c8bf284870dc40ea400f800e001421c800f02ba24f433591f6801f058400391910872190c046803702fa0464087802f2176200c0078509000e3362007c64301c609ec3344007800e216c003893d000e00dc2848007001e090c04680370c8605f401180310cda319c1f9857918dd19b60b08007001e090c04690bb006e200c321817d004604642e582cd006247245e882530cda2f2c34583f29797300c5e58bea8d17018c2b691230dba302c5f8877302921a2a5e8c161192519b65f18bcb17f5090e01b85090485003e003885b000e003c85d893d02c2200c321808d006e05f408c91c90b960b343368c8d18d230145f6825317970524864493d800a00dc284815c900700dc07880f3223642fa336c3a708fa02248e4803700c6031c34d869d0d3e1f143e387b50d0619b436c893d2296190c046803702fa0464087806303fa005401d880317c924f6321808d006e05f408c90bb18e62f8c5fd8bd118b9003e00380051846216c0b08005183200dc2848005182a094c2e582cd182e07f423e8089057203cc031815d17e9001e0b08005006e018c32180d701c611dc2428491091e0d740ae8bcb217605f4017810f023209ec5f78007197a300c5f580891279001e0b0864301c6035c01b8bcb02fa00bc13d8bef023242ec002849102ba121406e800f049a15b42bd800697df47348ce8c72800f001c66848598076410a007c64301c6035c01b8161179605f4017827b0232043c85d800509220574242835d08ee018c8e48859010e031c34d87c50d062fbc0078c8d18d230145e88bec97df0d746358c0717de32445e8c1492279003e23b81612392) (ReplayFast.packedGroup 6 0x19343218c3e84c3069486d41e5843e3fea0b2d09b021f07045da4007800e043c61682d10b8e15ec615410f821e001c0f28165191200145d48105181a31dc654806f0c9a192c0b6808118a20aa4026804b0cf6014413f8be9179a09ac6524165800a09845d4410f83ca001c0378265021e059465182d122dd059608285f30c92020433d81ef03d60ccc27281bb0c721064296410f83ca09940828439000e30340878bef036201bc1b7816d0102012c21e91d90e361f1c64b8c5b03f6059221ec265000e01bc0f281050c92043c32683970102012c0268c0d06de10e419b8bef036243f4168831d22da476439087730d7a47ba132c265000d10e60f28007181a043c03780051746041463e8c730c9a192c0b6808105520134025867b00a22f8c5e38bc318f209ae239818508922532130c26b00960982135c10905863034326864b04d601bc02790a088530b0c2bd85c684c3042486941e583ca19a400341e5800e07948ee8cca83cb001c1328c0d03ca321419b826119b2434c1aec0cd05ab034428441e5800e0b448ba81e484c3192c321804d009619ec0288bc108e6259c4b4842b12c90796003817905a2043c0d88c0d17de43f442d8491190209840f2869d0d3e1f1c3da86b90dd21d048f285c702f209842b6857b05aa0fac6614265801e46bc05f410f84ca001c08780be84cb099400382c322d90b5623e8479197d09e60028bb684d70abc1784265800e043c007426180d233020bcc48f1991043e3268013020e0b0c606806f0c960bc486582ae8027013c8274007800e043c0098c2c82bb023c7ff410f9852001e00390c3002632ba07dc2cd0b9d004e24891d50a11001e0878ccd000e043c0098179202647240d88085192e31c4669806708f203ec063869d0f8e1ae43748261000a05745dc4261800a2ee408281b1010a32148d881fd04ca09f41408bd70d4a43cc0bf826117e5090627484e720010576082806b011e190c0b68081003a012c40982788027004c0bc81c52319004e0878ccd000e043c0098c9702f2057462391c918e20dc40d880850a12019c047864301c647dc13b827d052e42dc1278c5a82f3043c66c415da3c2023c326864b0c8643bc13b4013800e043c8e481b1010a0b5464b815d017e01ac0bc808b01fa0394241848d224a321419b8cd306461a743e386e9002607f4638401381fa012c045864b04ca09f400980b282f3001c08786490c9a0e6c64b864b0c860ab4642824102ba477c003810f192e32140fe8067239206c404281650f8e1a740bc8cd282cb0cdc04286e904ca0a045eb410f82ca043c166916482cb192c3268007021e023c166864304ee09ec10082b102ca03fc012801d01ca124486b800e82cb043c32182cd011e09ec100827704fa001c8e481b1010a09ac6348c8d18a630ec033824f06e203dc0b286fa84d7001c08782cd22ca192c326808f059a190c13b827b04020ac40fb802504fa47240d88085000a05941ae849101ca03f41358ba486bb47240d88085192609ac07e80e5090a123c8928c6d010a06c48e481e50d3e1ed436c8c57049e08fa135c00517422e748a1915300ce0dc437d410fa3ae043a120cc2f144e2f12087c10f2386332a087c007021e0904809911506ba10a4135842da026003a214c337000e47240d880850c9a192c32182ad17a60a040768a2b106a28bc2168c6d018e07f4351435da026324a120c10f090a14240aec6490c9a001c1cd800f04ba19343258643055a32046498c43144e2f4a087c10f238631b2087c00702ba043c8e18240864711e48a44241848209ae025902084c3044c0b3425d809601ac86b42418c9a192c156847119020cdc5e98ccf0c8611145148281192505b60279020821f001c0ae91c9021e470c07e806703620214640833703fa079434e87c70d721ba4132827d0d4a05b40bf91f502cd0796667817988f2031c07d80f9186505b607e806b0c9a1a940cf81170289043e326864b08e206848e18c81066e043a0aed1c3001d043e3218bd31886333c0c1844512c9001e2f985ff065e001c0709141038a3362003c10f017e001c04786430582057413d416b895a40120b0c10d090603920aec10702c1043e3218007011e0b0413d80052376034408781611735043e00391bb091e0344321808f058209ec002810f02c22ea2087c085021e4684003808f0582190c13b827d22fa302412d9125239605748a080d10c86023c160816104f50576002815d17590586012801d010105760028ba117622e7c5ca82bf0086111407787470139001e003810f103230b2087c10f183a47f40ae410fa3fa313a009c46d08263372003c0072319003e0028bb4800f001c61690bd000e02fc0878007199a001c87e8013017e336466a8483001e430c892847701a20cdc6698161188e03e4063869d0f8e1ae4374867102d5058619b912508ee03440368c71188e07f407c80c70d3a1f1c35c86e904ca09ac13e842b216a059c001811321fe2fcc5eb805321ad02fe0028bb8800f02fc003410f80da051400d90a0817f042416385ff0be6405c1934007a282003c2488007188603e45e74037800a2e7407c8bb0802732140028ba3020e01b4163824101ca00a40a2400f801e0af415d8c64801f19e463b4007891e4494248847721fa031c34f86a10f6a1e7436c871f1902001c06882c705e9))))) (q (q (q (ReplayFast.packedGroup 6 0x460a60cc3cf098d305e2d887c8982b18042b14c1189221732607c54f0ec61e52606c60d0dd9302e376867f0bb530263cd86f91fb5301e08180b2980b1ee41ad4c038bda153a2d1c5a90b4530061ea84c697ff1bb43a685a497fb07a41cc4bfb86ae0d0a5fbc6c30e092fd63bb851497e3150c01a4bef87a211d23a9c71b0ea52fb609984c497d7150c2a0803497d31894416837497cf0a2c338871697cb0d3432a4be389be427a5efc74d0dd92f6e8a2833c97b30d2c32a4bd785f60cf25e8c20104e92f3e3dd8794979b46a43124bcb977e1dac3dd86249793022c07f80e4978f006c1164bc58ca611b25e1c05701612f065fc9203075611d25dec05904652ee60c48098976f07248e84bb5809602c25d8c2c7090b12142e44bad8b8211ca5d5c0d1019e172a478c09911e2075a5d2c109174a44825d4c1c302892e9e08682f08b0700c408d811d04c215f62be85830c0d2e9687982a107150ed68df81ea87670ed41d986069747021c15e904c87170e4c1c586548f8f0a843e34ba18ede1dac2754b9fa04206dc00d8144973b4574033407983f201e485180669737043417a4b9980da070c07245558aaa2e5e0178134870f0e1c32a4b95807211448e88ad597ba026a517c01b203d28ae87590de929b0db41a7894c945313cc3744a27858e0bb24fec2c705e125a606f81ea92cb0e0c162918e929b0c048204161858a071c0b048e5838e23924a2c513093124f61d183e8820f01ac08348f1a2721b22475c48d04c123961698e4691870bec19c485b88a2026a42cc1850259215e28981d6906b15e41304819819e03341b642a3854a0a8c32a438187020cca409c3810ca9201638d843f07810f0e38d83c290071cc486f4801a0a608b23ecc17f02691f5616985cc8fa70ea413047d1804a08b23e7c4fd0f611f3681682348f97013c80f43eb87460faa3e3c46901650aae0dc81ea854f0aac32982a68f8b16c437b47b38f661b2a33dc67b23a11ef62af812e8f6b1a4c3d9c6ab02591ec632383af8e5e0dd21d6c3af075a181a3d6c04d203d1e9e38287570a291e7608b91a302891e5e0768043050e1bf23c8c74f0e091e3608b81448cd3053436c432d80a606643344325864a17e419646fd81061bf23c5c2bf22991e2602c90448f0b190c8284107820e432a3c1c1ab23c51df60d591d28dd7020c375455580b208b203ec06300f9154e3058552847f182c2aa4167810a059a033c067047d0276041809c82d302140b443ed80d20fb21f5c06907d50266041809887d301a41f4424580ce09120a1c065028504fe032813e828301940a0413d80ca04f2218c0890861026e041809a813f020c04f477b892e3f72188c60d06210c3e306830e86271834189430d8c1a0c32313c6090c4d18ae304862a8aaf182c2ab454f8c16153a2a8c60b0aa11dce036910e8edf1ef43d847658f7a1e2a3adc7bd0eb51b8e3de86e28ec71ef43c146f78f9a1bda379c7cd0de51d863da87608d571ed435547318f8a46d2397c7310e5d1c6639887188e1f1cc438746f98e621be2372c7310dc91b1639886c48eaf1df43bd47518efa1dba3a7c77d0e9d1b0e3be86c28e9b1e9c3cb47498f4e1e323a3c7a70e991d063d387848ceb1f6433a473b8fb21e4239ac7d90f111c8e39187648e431c8c3ab471f8e461cea17fc79d05fd1c763ce87628d9b1e74366471b8f8e1cd236ac7c70da9191e3ea86468e0b1f4c32346f78f96191a376c7d10c8d1ba63e786468be31ecc2f846758f5a17c217fc70505fd005633a80148dbb019c3a446d9822a019486846d78c1a460235cc61d211d1ace047905e816b022c05a40b3811602ca21bc091086d10ee048843a849b01bc126427b811e09ea139c08f04e509d6047827484ef023c13b43438c860d0a058c08b016102be04580ae828b01b40a243498c860d221a2c64306890d0632183408d6302347f24177811a05da0bac08d02e905ee046817a8d5b00145d546a9800a2ec2352c00517491a8e0028ba28d4300145d0469f800a2e7234ec00517311a6e0028b948d2300145cd468b800a2ea233dc6850f8e1aa409646798b7a1952339c70d0ce31e9c37b466981fe022c05880af03d619a42e08351055119ae0f6842903d519a607f808b016202bc0f681eb0b820a8c80745cf8b820aa221ec2b901ee0dc417344298cca0fce1a88ff0873b033c2e643958b8211b2191c1b100ce2f6a132c0530269098603883f283eb06ec284417d8a4240920b2c7730e41043e1ce86510729031e21c80070c860b141be867306d9020604180ed050e010c04c40078852001c04680050c8602040da817d0046006c8508bad175202240da90db032605fc87d90bb000a2e945cc9155172a2e5c15c80650366010406380990d221f1c34e832303ea2ec2063c00504fa0a048bf8ba28103001c0028265000e00141308429087a30345f78007010242ec0028ba522862e645ce81b306e205945cb8147021e001485d8b9900ca022486d817f03aa1b343ce86a1018e11dc8ad4165800a04640b2426581022ea2130cbad0103173c132806b0c9a020486b80cd04c1173e08c91a3213510a600390bb0bfe17cc2148329071a2012274c2af02020bd2214c43d00de001c214810704ca0202214c43d000a2ee42148278887b001c85d918c887300145d3426b823200d2132c04d011a) (ReplayFast.packedGroup 6 0x18ea412cccf04651fe683c88470ff221c424a807100d6209421180db0196005c012886d0fe2166c17a82331bf60b947ca486d81b2032c0f98017004a3b541288d8b2229211e3fc806b22023672412c49500e201ac41247f990e21254038806b0ff22096412841d079e125c41047f9a0f221c424a80d9019601c4037806b002e00940f98847084621b410f859b04663d2c76191030a261fe2423c7ed108e1344421486d892a01c40358423083a166c4428497079e21b27a5c21f0196036c17a849500e201b4035841d077a3d2c6a38e6f02a21fe428690349e9701c4036806b04a634347a58d4ca20b0b941bc4e6b899239aa7a5c4c922093bfe77f82551e954476037806b1ac63c0412a8f4ca237093c1288d76a233331c186511787460efa88ac06d00d639d46a9814d1d91443e678814b1a19442612981571c45441e689814b19e9440e00b802504663b546a1910309a22094423821f11093b56037806d00d63594740814d1da937ee3f687e900de005c01282330ffa087c7814cf380de01b40358cf31a1e055c6fd4cf380de01ac0a8814b19e5350e037806d00d6350a881c017004a08cc037806d00d61fd4411884310e6087c6a1cd4302a239aa438d10110e13e561288f1a90e3440c19888709b17166c119487189c6362c0368e9f1f9a21c469e80d9019607cc778814d00de3dc406d87e904a62e6c7d14d8b89c621c40368d8b1d3a3e5469e806d00de3a0c06d80d9019607cc73281590fd2094c5cd8e8e9f2b0cc48814f678c3a42326c5d103066201c443884c91f86138c69e81510fd201bc0388f6701b6094c5cd8f949a7b01c4036806b1b3a34742648d8a90e3440c4389107066221843fa80d9019601ac0e981f31a79441e881833110e2218488387f501b2032c03681d303e63992883c4e310c221c406c80cb03e61fd40e981511de144161728860a207138c8808fb50c3e3edc0388fad00da3a5426480db0c7a198c4308b9b10460b947c6510181ba036428350ff9afe053c68a50fd828e345270bce17029a054c6ff4e179c2e052472e50fb829a3b9a87cc14d1ded340e036806b1a3a34f40a38d028eeb30a43ba4be58c862f92877c37321db1cbc3f14d7b849e35ea615c355185543a683f830ea1bf036c06582f4a1bb0d2c1cd50db8436087c41c50d784a6094478850d38b7e15aa868c017004a08ca03dc6890e8601ec1f450cf8c02181410850cd8602432e1a683428e9706f40a2443188f2110421883bf0e6e1d2a861cedf04a63b5a860c0e101a207ca1cec0d1073942fe1d58436a17b02bc85bc34f0ca91a5e15a8696a16b06bc08a8142a1670ee430342bb803a04d2122c2bb048942be25e8422a1570f8402c8568a1431bb43a6859e8edb1d343b6509b828a0cba617c34b185d389e713882704362122713c221043a206a712ce251c4e13246fc50938f721e042a74bd98c862f6281ec6652079423e271907ca0bf17b418850518a76153a826d04d0e8215442f285ed0c4e4204188504d8e1a1efc18885e90c4d41160dc8c48a08716a482185eb0bce1e4e3c9859ea08716a461b902e9c9306840cf805301651d1e29f8e4888b31bb43a384589807418c3b18c03061d303e2d8853b181e167a817c4f309d51e4662f853b0efe1cec2cf477b89f21e443bd50178a7a167a1ecc3550b8202b415643c7878e0f6401a4cc38c1a330a807c7630f45400630e863b8cc618ea2eac7a10ba93ffe374906306193f961ea84209fbb138431e4e498b2e158a723cc4f0a2d382e250853499b33f9c32c4cd385ae0a2a668c70f0f861892667c5bf0ca9333626f84be99931544663c7410e1932f61a9808b011a32f2662d0630dad330e81786d699831ee483f86d6997f18248d54cbd83d2068265dc53b0aa132de21584ea996b049c0d14cb39bea36a40c18df69963022c04681a0995f12b47f64cab8dda19fc2e84ca98b5e097c19e85a10e2f1d3438b47a58f4a1bb2653c6ed0e82153a652c74d0b41327e1568c9d81aa032417a4c9b803200ac1194c9997be168241ec5a90b6a20f264bc2fb20d52f7601c91d117ba1baa3b7c76f0fb9325606a80c905e1324e33f86ec85930b24103824c99230b0c6424c8d8b5e097c3e4914506710836106820f0c0d322e3288649060e181c107904099133f7c26787690eee145a643c087056a45e2642c1ff0499320e6038355016132062838c7f819a12a263ec10d095131ee07980f51e3131e60df833f02e931de30b865898eb06e4072445f88be1952639c10918e306ec0724c6f85820bc2636c5b1184531ae8b987b698d314ec7fd4c678aae31967fc862698bf14ec11f4c5d85c2403262dc5d318af19fc3df4bb7976e0fa262acc550292055c7514c559c9205447054c539b8205446d449e393c613b2628c039088a026a34bc28101321a5c10a4167835e04540b34c4f8eae1c12626c0470259312604782cb01c9311e08881151b5509a60328268988b017401a41fb83f60a0c10a4c438a8a30fe3108606987b15a42de85bf016930ee2d08c3986ae096c1a04c378ea21f843b6874d0b3e30ce2f2865685ef040405942ef85ee033c1774c31a0c61ca2617c361185b0c041a04c2b815a0692612cc25073d30a67f38656984b058429a4c238a72154239ac5730e6a1dfa610c7570fc1307e3318654983b04640ba4c1b86ae)) (q (ReplayFast.packedGroup 6 0x18243749063097e13142668127220648da3bcc7790c49462683187630622462411f52799ff218924dec21d1379470691b86e90bd2470293bc5f50c1e469c312821323b149d610d8a0aa4e7494c62f5271843a270a8c4c3bd231133266648312a4df0c041b48340a4db405c5c3526ba4d613e427d8980a4d72cec27e8994a4d3017402c84c4a1071dac3ee91a517f7420c0ad8bfaa4cf405c8638c76a4cb190c180861f0c0d47368e6827498cb16ac6329050a4c7405c86391e4a4c316e437b49a98442087c4d45031a06241428e6c5432399497e2d7870498730be461c525d81c600cc13a525b82b60d1292cc221245d495e07f80aea4ab0c0461783610c3e0cc43598326a44341fc8629221061d2fc62b5856507be2fc2929ccc7062549463089236a49f0c04926c6210655492e3978a7ea4930d5c85250b78c8642da923c6b322fd491661c8658a48707440e688d8a483184c313523f8c1a3012859c3b7216544c68988646948f16ac523523d8e1e0c4291dc34b06020d841a14b45968a16e42db8a48968b29ac2dd8b44948f16bc2d68a46a47307443d850938b6e424a91bc60d179948d6321830118850ebe1d787e2a4670c04918c36b068148be29d85ab20621542850c53b0b564282916c3b7024a40dc901445b88b611fc25f922b8966480a914c0d12405489e0e881cd124948965b884cf16a9488e8ec8624a44317b42d2521f81223f8c25f84c1075648760988034a43742a45624b1f8c3242924cecb1f133930866108514a433480c23f8474a36b46d44ba48a583a22292135c091097e13041d5826a963f2c7c6448b62a42f0f745f6521586a2307a909c11902694846304860b157d483e160827aa41b00bc018827b01c6480a905d20116ed482616581bf06d91cb6396837897eb1da45fa4bd782b62f5a900c5b1235147fe093830ea3fb45ec4ee51f589460392013c02723e947ee3308654a3d747ac55d51f9824e056c0d151f782de06828fac0dd240547c61dc9202a317082c4614c978c1a325a2f0d18b0bbe17842d291ef8eda13c28c5c7c917fe1d9c8c551ed87a21d1a0dec1bd023e05da6fdcdfb0c5547ae8218ab2a3d31bdc37487b920c6440c31351df8b2a14fc8ef51e78a7216c4653513b8b2a44ea8f2c6170cad478e29d917aa3c331b42e9824f0ae5477e30e8588a3bb418c18951dba03e10728ecc5910f7132260e88c88a3ab007c11951d3804a036c13d51cf81be07ca8e6c2010ad1472e06d8034a3931284272852ca38f0f7c8e2c22b0ad1470e3dd835aa383418c187508784260c4a602c6f718092f3e2d886468b47168c5e79086a37f184465f4bdf8b4616a45ef51bb85820bd28dac1cf11f9226e0e9889aa36717bc18751b18b622e328d4d1a90c5546be2d885a9157942f632190bc91e303ac4784ba383622e8a37ec0ed0df925260788948a357185c2b8407b81ea01ea3c8c5ab0f2110c61d284308d2f03b434b504d8b624132640c4831901160e2478582a2f716c48bd48598226216204ec043013930de2d48c3690b703bc42d4bb980822ee28d2c4f309dd2e560778b948a3313cc28c475383821d4a8cec1c102ed4066163901898bf16ac62f474b823e1d2a8ccc5a9202d320e0818c828f8f040c3e346eb81d21baa815c00520554076330901ca1b3190c0bd803121b2038490181bf000d465e06c806b01ba14240075191838244828c6c1c10d61462e2f584f09ae7124416680e49a9f35cc6a782531e2d35ce12782511ae5462609384c4a30f0884146518589be14b28c0c1e90a6545fe1808326a2f7087c2a85179a18a45ce3d085d0a2e3186432b516f897e17dc31c516da18a45ae3d085d2a2d308742dc8c22a2cb00bc00d8232a2c316c42a74c578bb6315c3154ba58c0a0caa196cba50659457624580fa848b07f4122515b8b5216cc2d88b44a2b3188429f8588a293403c2e95121824a4262842c1f9057e019a5dac0fd17693bfe0e08c1c990f13dc8424a2b8a8e00d24afc611190d1ace10386b292a73bfc1299148929306bc0a68a2b0cd124e60db80ff22411d4e24485048b8f171c3a98949043e254a3a9c21b043a257a2e3c9371286088449c45c58b8a038c2e347358a721cd4636473d88a2011423d83a30ea61cf449e475388a2011407784d1077e1d4c24c515783da40f40f550938c2614e484986269fd312a420e4c879fd2195a627c5b10aad1bbe1c383328a3b313c28e4215842a1bbc64351558ff2201a8a9c253105d1cb63ab872ca2a3049c263514d8bee18141974c6b86ae31aa8a5c2e106f145261288f148fa3005c3e84859808221628a1c5f709813e5602080eb1f2945062b1913f8c02131289ecc570ba10276143809ca27714fc2b14387871e0e1a899c1f900cd44c63878312a24f185431250818c4e42041875123998e155a03cc25100f1447e170881e98d731ac1ad5115829e06ac0ed4cd199a2464a881c5e9061d44060a784c90fe9002e3a19129207244ac005813ea19314ec2d585509af714fc2b24d699af635a281ac5390a9d3ffe15f90c88b2341fc189458d8b2217d42c64f9583121ed27a5c5c1015a11d2445c83f109a08844454dfb8f72367683f830c9b17060c6764ccf844216e42ab47b58f6a026a442c67d232521c610d85af1ffd21b62d88e468ff3138c3fc484780ea438a31dc61f0662) (q (ReplayFast.packedGroup 6 0x16a4532843b148a0edc1dc84f524ca470a532c5a90b7a0f6c32a86672276498c53250e98c1a16bc87486ed0e9a1f247f3834f2386109c8ec920b86ae41328e1c60d0dda1d3432184270cce19542de843b076e0eac881923524d943a62d7834f0c86109c7c090e905c2412c8e191d98c3e0c045d1c34f1745470e213835706d20dcc62587270e4a477c8628fe72332460c5ad4729869e1bd4394837306f20d5c0e58341034a096c049828aa1d34a342de83db2276498c58c50bd87b644ea841cfe7209b167c2f286589ff70b841a786f50e523f6c147825b01260d040d2835703960dda7c0c027084e199c32a85bd254a2fe421d928d0c22038c068848b0066007c1db83ab05c202cc179921f098a48846f384cd024e0a0c9114cb58c1a1ba437690630ce20c4414680931969333e37b872706f132262da8a7297470d0c1a0816f02e24a825aac6010c0a0edc3c2843b0b7a15a24aacc2f06c2491a448c61720b11ac611084f18c22333a04ac4270d6202542788bf9087611fc019801f046a29ac448899d12aa297c5bb8b55166d2556535860d1ff612b45b18a5516aa2cb2448c60d209a2dc2278c3cf0d6202542788891098a25548478b7e9493073c7234955824e29ac213908f09e618345398b8d04421ba43e490630ece4a24188489194d6109c259920301c603444488b7f14be2ddc110925505e62c4c170812f1e392246255860d09e63fea278c6b117122244278920307724992448c6b1171212cc90184f181c60344245925514ce2c6c17982e11f4d025604a83db09630eac21d4095a096109c64484f117f210ec071847708fe122c019899d0c1a02545bf845723be420a04ac2750c1a025422bc5b30b6a292204ac7c91fce1d9c7ef809523be47945b340958e0a1d3c3e4876714e622445a68497205e469422b8f810bce12c404a809717464292278cc8912aa16f430684f116fe297c89d85b52107322c5bd44f192aa13c426284bf024e42f42da9082a17b138c53950838c1a1f243b386e920c6109c8d9902e89e316f4013904b0122109c25585f70c02181425985690ac6480c07180d108fe122c8e6847500aa02bc7f190bd069e07fc82983410b26056c0cb835709e2131c3a886310fc231dc5c749558b7a13cc957895516fd3226306842716e2299c5c485b51912413659f84f516ba367625690029913299c2da8b710b7a32244cc84f722762e14645c6f70fb64792644c5bd12ab0d3c85b8955097e42b4318856292ab18042cd85628d6332246ce86b112a92d5611084971e6929ae2da85b114d525565aa8955097e13343068c8b220525564aa8b55069618342138605209a470c841504da44a482a7fdc7050ea240ba5aac64509e6297c5bb822116aa1854667495592aa32261d583cf087525564aa915b087626741db910292ab18344aa84c5097e049c2668c8909e64704645d2010b6a29aa644ca5f16ee08848264955884e12cc90180d108fe25542d3923f09e64abc91292a292ab11d464480a900a6131c26689549913188c6444a3d8c2a48da358cd9d19163fec2de83db06961ac426284bf024e133451e90ad87b613142de80270c06150c1dc82cb24060464070847f242e05da358c5bd07b60d2c3008605096615a4901878501c6038423f86b1239a11d40cb8341215a131a645cd9d19163fee21d899d076e0ee41d58dfb898a12fc09384cd147a169c8e04a3d947a15a2645c5bd07b6322c90183b70772131425f8569024e133451ec2131479322e1ed85bd08fe11d421980d1004e02446fd84c5097e049c02984cd24ee42f40578131032e322c01a4dfb87b616f423f847501a2188c30091d90ad136768748c66999f0d6c7fd87b90bda3672633ca67170208842da904d024e319c1de8dfa98cf08842da8c67199e17a488c4dfb898e13345ae8dfb0c2a17b47fd50e9a1d24ac45fc843b01c600cc13a8c2ea56316f495892030066007c1dc822d234d4ac62de83db01c64734617525180a602ba874ca670b6a2dc4874843b167e0edc1d584f5220543a65338b1b05c216d4874849508b6133462b50e987b616f453385b516e2188c23a90e924060edc1dc91030ad213dc8ec9089133143a61ed85bd0c46299c2da80e301a247348ec91a70c0214fc8818b8509ee184c8748998a3b30154644c667217928f68ec862a933b13e42798b3692ab4abc92892af133a16e451e8a5f12aa322452a499da55e26745bb52af89f613cc4c852a38c2212cc90180e1096a18142fb84f316aa18943db92a318373f9c60d52ada3062d52955c1cf03212fde3068bf6a55313e42798b32a54f088410f89b0a54b4a9427a84f316814a965b984f916714a8e1a7834125431acc84d529f88c2131a94ec6210a8e181a94dcb7909e62e0a94cc221043e26da94bc4ad16d14a5694a8b7309ee266a94ac4f309f6264a949ca9709ea2aaa948c6b3068149fe30085f724fd485e0489217006a0eac23a819709890b2e8208343059609d2947d28f12ba13dc555528f89e613ec4ad51c18c124702946d28b15f613d4586528b89e613e457c52898bde40ba943cb3b09ea2db2942c221135d4a0e2f79188a50313cc49f497392e213cc4b952218c8a12fc26284cd024e189491087b8a4ff09242c950e9869e12fc26284cd024e065c31290410f720be4874527d82b649ee1ab8344a207) (ReplayFast.packedGroup 6 0xb7c5c2521b85be0a2290cc2dd06e5485e18c9216a02f034c80b4021811a00848e1521780de1acc905c309068147ae3338b54a39b023401582ca812b0f5404a4ded9566133c54f426b8a7a168204ac09504d6133425f86010b3620043278562982b12fc3278c1484d7025427f84e30b363f4a04ac09504d637b48f591ff239a182494991a8a3ff47b446c84d3154147b626a84cf11ad440e1a79103068606e40cf51eb958a2acc54e842b23d5473654a8609235109ae1a785bd239a09ac2b1856b0c0615048f6426b96aa199c8e691ff097e16f420a826b08d947fe2de834f0c02181425991a723db1e140cb90aca39b16f404a834f098e131426686010c0a12cc8d385630f0a42b420a80a908da109c916820106820d5c90d90a923d52a5627c84f31529470e1a18345011e0c228d9c92309a22d5a8d2c0c901a607cc658516f869e0c2401a913d82e20b2a89bca61177e295a184c307061200d2889c543042141ae306906aa207067c0d180ff03e543a61708a60a15b48642394a6794ce2c6c1708372a0df0b0413a502f877600d2760d291065d322627a8906983f1f243b38fec97eb125c27c87a6948341bc187409589fe025243fc42b205d20f621590429003138c2cd916e8c632fd47ef450580ca444a04ac3d50129115e8d984ec889714f461d8c76812b0254282844b0c52115c2d485b514bd115e2d3834f0c8619548568133107a19143fc91a50ac615a4318822d097e0c1c82982010956056c0cb834109da11cc1ab875108ae1f842d685af23062902314c5a91911112e3148505089618341a78643100221fc30c86570fb61f7c37b867f09f24a9460f864f1d82175c28684e30d7217147ea4ec189f2290c16f89e8983f290c60f913b15f217148e1487f8c1a2c9452684f9092e1bb433f85d705be27d2400c095069e16f45aa8473011602a443f87f9100121fe3338881227920068d290ad234e065c40046298a0a112c04a84f30c1a0d3c37687c90e0a1d347f387670eae18a443f86570cba17945a4c5e706ae16847f5825b24b521fe279860d0f923f9c8f287670c8e1c3c1a78c051fd6056c5a4849710fd37ee33186b8969313cc30687c90ece191c3878c051fd6056c3828757069e1c2c28a81cb099a067c25f81270c0a0c3c1a185e9249121fe5a68b490a7e16542b383010f0918a61a785bd20ba11cc24a8515099a12fc26386010c0a065c3c291a68a0b112c04a834f0c86188c28285a70caa199c314887f1bdb16a422b487f8b4e11cc2d4887e8c5319146f64505889614146fd86110c1a18a43ed87dd0dee1eec27c8625099e2c926fdc4f30c1a0d3c32387c9226e1c3c3b3835709e6440c6028605167e3faa282c0950a0921fe05485bd10fe44f26f6c34f0c22189c3dc87b720fe1da47f3865b06ae30147f5815b068618143018dfa980b12ac2f790e8967f056c1a1444b967e3b041ea844b16e62cc492a8b0c966329641708b4f10f718648ec83570b4743bc32c444b8b5229643068c05161a112c376874d247630bc0b7817104b61acc2d0909b0a7a18845b7444b812a16a452c887b180a4a34598923b185e05bc0b8825b0d66426c2fb8621097e13142e28b6f099a065c2d1844b088e37b284dc3610602426a43dc87b10fa16f482e8473092a024c05491a5234e084c2e887a10de60a3c16f8a00a34b18042a18541243a1312760cec107b62cfc38885a90c1a0d3c8e683db2349477e10d830c9d832cfc38880951d8216a4306834f234a473637687c90e9a3f9c3b391cd22e22c9a8e6c42b1ffa41342cf825b06ae17ac1a2815b1fd9469627a92a5234a495494651a5964e186432b87e30e5e29141708a6506e53b06306905d0b7a11cc8d2849516aa16a47608197215a416430c8b5e9d833b0465551a59896171289ec08b247630bc0cb91cd098a09c47f14ec19f92139c76050ad898e13143188c1497bf10ac27a8bdf0dda1f2412d874d1fce482c1a05087895612fa602c2e1170b316c1ad4b3f812a2dc46028b8907aa299c2da860d16ba18645c28b1b0cc62d5459f84f5210730a43e44b8596ba186453385b5069e2e1459f84f520cf29948524b8585c216d42de905d08e644ec24a8093170a175c3d0879f0de63f9c1458c7704b60d5c6164c0594ce16d43068505167e13d46024753824e421a282c61120ba189c24a913c812b0d3c048809509121d4c282901781be071c8334c4b8b7a47b25aac5bd216d29961ab91d8812b0254213904b14ca312c80b8b5517f2122c8ef904314ba16a493150179896299404a908314c2405c5fc8a4308fe122c24b8fcea02f16a421385bd07b60d6c3dc90c5202e1d1c52e5083884e410a625ca65189602525aac34f0c8616f41ed90ad0caa158c318845b097e131c23a819716a940be27987c90ece1bb43a691a5205e056c2f585e70b4a429412d927a9f03133c4af4c4b8b5e1834213826b1f0247641ab8369189647fc37687c90e9a420a8ffc4f32096477c2d7842724ce2c448e1c2e105de3e9a7c0c26b060216bc1a7860d0c86199c32a85bd17f210ec0718033076e0ee413a86070682183c1ab8f812149299604a826b14c943a68ff84c484d730bc1358bf924ba10ea856c601215909ae1ed85bd004e48ec6178171239a038c1389203003e0edc1dc826b242e10542b14a65869e190c21390e914b2)))) (q (q (ReplayFast.packedGroup 6 0x32d412085ab0c1632ee27991a8996b09041bb809514d632d4308895f099e489429d81e513e932d66f6895e8bcf13141de8431a232317a120c43109e60ddc613860b069e090437487c90ece179c12d8cb502b644dc7f58221095617ac9414cb58c161bdc3ed834f06860d5c58f865b14ae17a465a4729877a131a120c4f3184e182c5628a25155214ec92f875104823f7a218c43106ee309c7fb8b7f0a7648ec0b78c2f04b61acc84d862116fa306c8f24431812a0ddc613843116fe2c5427f8ab314c208843948ab3069e190c093813303260c4c49191b30e1a1c1c0e98ef10e9a3f9c76584b9089608d494e8b7c88630ddc613834f068641041ab825b08622dfa5e5c4cf179508fe1de8763047d29160a28b0b148a0d5c760472986ee2dfc5308b15184e282416e87290ec632ea613c5b90b5629ca60dd0c70b412f366138498969308845e64b318b72182c37b87c9245e1e8439d85d304fe4b3a584c1fd042b0ad410a487b8b562c2443d4b2d8c16480243dc6251ff232ea3add2890e0d0dde92a8377012a1d6c43d8b1694cf33643cf487b8eb60ddc04a8a6305c221ec5ac475ba4aa0ddc3ad8b5d0c3247641ab865b0fc61cbc5334b09844249c254ac5ab05ca452465d475ba4aa1d6a522c619095a241e4f1865a8eb716ac3058377069e2d2418091d906ae2cb454a9293166213d45228b2704421864256865b0fb61f743f1907f0eb61cbc584890696632d241bb91d906ae182c2d58b2d06ee2cc254ac5ab0c161f247f38a95163e2f7c5934b2da51a2cb25a4c3770a7647641ab8c1b1692419c52786190cb61f6c3c0917b13612c261ba83131612051c265506784420b84592865c969328845a482e121dd3fde1a7802f2279306e2d58a3916062a2411086190a352d268c18aa0965b2c7c5814b258a7616ac3ed87df0f021bcc862867f18be0a3c2cf8c1b0bad2a568c18b4e94cb27ac27a8a00948702448af499d8ec631b21bbd25506ed245e10f928490ff056c0cf451b8cae44d465d4431a59e431c32e4377812a0ddc21892a9148e245c28d887f0c1a20f455e487f869e1bdc43f87db133a2d8a28dca4716522a6430c851a922f2d4430c8aad0a371834833424189e61f243b386f70fb618648c18bbf04820d5c0ad82f9068510c604a8377148e146c48b84308bcf13cc1a0904106ae056c85285e71fd5245e279860b069e245c5a48a550c32419a48bc4f30c160d3c1708b490dee1f243ed87671486125c38581d311be08847fb825b122e2efc93e918294872cb44ceca65230510c604a83770a36291c94584f9133a2a545928a430a76088430c82e10cae1f6c3ef87810de6431433f8c5f051e167c21885d6a517182c95f451b948e0d3c28d4b0982aa0c4a28dd28b0c16146c3058b49259a2c22968c4970a390dde04a8a6b06ed2d26279860b0dee1f243ed87670e7614ec32e8b490cad10c60228430a5970b942e952598dee47f6393914aa2070524746437786ee0254881815b23fa4964279809525a22a8c30692bf8dee47643ed91daa4b302541a78a5b16ee2d4455682e10c32183432b830123b21f6c3f18c3b06ae4b2c37b51fd9516183492c51db86ae197260dc093077a109c95f451b8d024b4a1bbd10302b60ddc60d91db09e6232c5268a5f03a6134430c853b0cae1f6c3f08781218a1d5c2cf851b20a215440248430a3b7476c8fe87db0ed23fac255908ea3fb299432e51db919629340e9877589a218643ba8516983728d49688a3686ef182c881815b23fa4b5c27982e1183624440e991d906ae1974876837698370b84279861923b624840e983790e4a306c8ec51db869e195c3ed87df0fc6431433f872f259e175c12d851106ee0d5c8ed8340a5af1f243b386f70fb64b5417086f70fb61c9c90f9171122147f696b84f316264b4c29d87db0f0247f454352d78c161bdc3e487db0ece4b4c96acfeb0bce195a969d17116014b4630c8bbf0ea21f8432b52cd8c32420a92ccb05161e18642799082996b088465a5103a206476e302908ea207440c8474b91a59e1e543a690630fbe2e441875103a2060d3c16584b90976476c92c80d101c2126c0f9846d0c9e1ae496652cf8a761682966c5c509fe3f3c77c85131fa94966881834f059600cc25d8343208200941b59258a3b700cc00e904b2406116c06891da94d716a453552cb8bae1cbc2888376a593087445552c784424b1688c8cba818b03142ed4fe185c23f84961d2b706e54b0680785daa57f12542374ca58dda14ec65252bd98620c3a859c48b2166480a8fac49b23e94aee3b6859ea4b3480c62480a3094611ba22ac42b08a92d163059258948f291c5a243b38766098295cc60b245d4ade33f872a979718545e552b5821607cc07084a8970b16d45c2509d884e4272959c2e105be2772948c5d30f424a443cf524b83a6492c32352b189122fe2957c2df0ba54a8e23f8bf8a543109c1de846ca52343147f3844aa5131d9c276527b83a6391a93bc2e5135d49b690e926780ae068a931c3c70ac54976359925b86320d02924c2e10ba5491e91a923f94720b944d8523585c20b7c4ef4c3b8f421e7c8628fe70cae19742f28c3aa45b122421b5223840241ba910c53f0acd487e0e98378a43b067c0d180ff016530fe29f8c3e979b191c387830d0bd22f321efc5bd003e02a41ef90ac970b) (ReplayFast.packedGroup 6 0x378e1ab92189a9302446a44ddd838e0d0a6e8cdd11ef6378c1418f1a9ba3374413f82871bb937466e882811e1936161ac833a85830b0413b423784be0ce2118c231046e0a04351485b808a216a5e3c02f178d35261d580349a7710ec2a083ab0ad1336666c8e1b1a0205347024cd999aa346c0a98e6299ab051c0a48d3a973b2e745124cc9806600bc84c90d501c233069018006876f0edc21b4ba986562ea4193467d8cfa0c32647c6191d811df67d38ef91eee36943be8ea698d30d641ba4c67a43230c436b487b90f638ea62fc25f0f0930ee3108b630c0d2f8639d85a0909f213c6a490d71df92f7e10d86d697830cac5d1c1230c0d2e76540825f15892d8e1818b9c85ab01bc06d82d4909f2d8c4274b9d860a00d25c8c2d104992d8e12a824f1abd2d266c18f8f167f094c7b04b1f9fc600d409884c094a302b42384a458c0a0c9a43dc87b1d35224e17289c290f705246c2484f9e92435c6b7484b838a0c9208dc11b023a181a3d2c1b906d91e1636b835923151d760f9819c8d7733041ad4697866e3ada32bc35918ed11a633382a2885f13d458f42f3991e302a16ac06d01b20db419242cb8b221e8211fc5b3181507de17287a4802b005426681f6846b0884664422388e22f04219866e83cf448c18640158c8602541a780150cca19542e1809509be190c04a834f0cca19540f485350a6211a45a481e7034100564af801483ef02540f0c3cf094241f426384b303c2193c23a846d033219bc29741e18a6a14b40cc866f08dd059e12d8cd8802b0c0466a8a6b0c160d3c00a8b3f0602005466a8a6b1c16182c1a78bdf16c6059c26383bd18be1d043b186ed18ce13d45258ffb15fd059e1a78cd514d60054180860b17be2d8c2e18ff71c160254093813302ce07840ad816f028a07dc7919273046a07fc1de832b042f17dc25f41f786023fdc1a791cd0c160c4c93987070e1e41fc1de86470e4e12fc2fb84b31746291490b835706e643a427a8c6883c30c041a7834303420dac60380b305aa14ba0b3c643012a0d3c32a83010a4e064c3c28f3a802b0c0466a8a6b1c160d3c00a8a73158a2c8c5b582210c32059c1108313061a049c2f684c7047e3fea0b3c70d0e0e19c47f392451fb500567058c1902ce02545358cd50602294400a8e0b024e07840b7819703ce41f425984bb2159079e327887b187507861a7834320820d5c12d8b9082cf29ac66a830114a20054705833306023fdc04a81e1028a079c1a791cd02fe0cd474981670326065426084c71c7237a42fb84b307ba01045d1889306d20cfc8b782f31efe07dc34b8f8a82cf0c041a7817f066a1e141a182cb20823aec791836903ee1acc0b3821f05e63d7435d8f8b056e2e7200ac53b0c160cd45488a251096213c5548619095a2f8432b875d0f26238411182170fb610bc09c80150f5d2f7e5598bdf1539431e259908d879212fa66ac095069e190c8fd85c30cc2382c8ec836b211a02541a7864323f6170c8ec836b19a9423643d853099ab19841e791c90942131c66a8c130839421e5a5906788562df280bc92309ea243a760c61716d1382e26f809499b3109c2d24c1b94e208845614b3f96fe2dac59f8b4c96c7182c60d822114ae2cfc5304893984e224c4338b63107d30ee61d81930a61306e60d8a4a997714ec2cf4cb58916290a634cb2f14ab186452a4a4595fe2c5427a8a4498cf2c547fd8a609877131c232852c983f18842c54c1b843a27ca604c78122e52d8e1708c3b0ba52a5610f8a94967f13d459f4b49869e05bc80b4b25a5121f223aec6190eba195a528cc27069e2c545308b5705c218645598221164a19641ab834104b6302496749e3a1da19623b6c61d0ed921ee284849d0a691db633084e52119183e30c84ad13c6195a17fc66109ca382a00ac2ff00290dde1a780950c86170c8fd41e5894a12740724095812a0ddc0f2860f17061db404a81e506ee183c4af8b828edb24942698b588c1f07941bb80950c1e2e3443d876d09e62dda43dc4cf16c51db604a81e50c1e2d8c04a837703ca183c5c68615157a29ac91b460f8602079404a876d09e6183c7c08b508edb183c0f28095069e1db42d78a5114b618442678b488edb46fc307c30103ca0ddc04a8a6d157e18342d7834f16f24a6c59f8b6483cb0c040f242418b3e1db427741e590f6090460f853b03ca02545358ff7185e48ec12d86b302de426c3078c1b0cad079643d824103ca307e1bb8b89012a319a5fdc4f5183d07965fd887b048216ac29d861103ca26c45fd861110f608842d58c68945715145154bfb84820ddc5b9887b14d2088458e860b16be12b430c900516822f861708b250cad2cfe2568705163e1d441ab8b3f09d929563ac8fe7095a132c32d813717c123261de908690f721ec8ff88c890f7090455c88c904822884550861510f528f61e484c4919309041bb8aba8ebb1d742654241869e090465a84f3197628f426788c914aa184430585b904424294374870506ae418c3a88343061a056c2f784ec9193090451e84d5099e32ec65a84f3119216ac266860b04421ba483187630626317c394c1270e512d262568bfa947b336465d8cb5048202542798b4914aa29ac51e4b498c1616e45a44bfb8c4a1ee43db87691fce2fec2764ded90fe2efa65dc24123da32d4120860b19b2288c2dc8cba99b3)) (q (ReplayFast.packedGroup 6 0x5fc909411f8a160dbc075871f194a016c25e84dd19a230a45cc85a70cca072c2988483031a060c0bf810d023e340c344921306de1b340ed81ad0ef20df468e47798f66394226ec17f2426381a08fc665039614c4285811f06fa484c693411f86de13746948d17023e04d226ec1ad03b61b2c3b08779237e13723bccd2f0ef2346a668cc29194a12f402d817f0e3e0dbc285921319a134ae26484d899a306ac09b805b030603ac7038cd103b61b2c34387611a06136426483f51a552e6661486650396329425e853100b6060c0bf80eb0e3e0dbc2858bd91dfe1a4432a8e0707ea2e646688d3d222a1b2c34387611a0613642648d2a973305fc82447b386de1b340ed81ad1d7207141b287b3173134f61b78e07030605fc0758d091a061a2436681db035a34f47284e07830605fc09a811719da334269ec37b1a3b41247294d0380724742676c159029e3422668c0eb1a5e395401c81ab029a04e40ed4ca5994a32ce26f84c0994b072c075871f0312060c0bf80930cca0dbc28584b7096a14c48c68ced1c1e00e40ac91d10d121b3488a81db1966069c0a24c298396199437d4997812e234a3d9c0d70a111bee26f8534845f04440d58147031201043d981da827b06ac117813c810f021c15a827f0df51c7e0e58665081a104429a46998e3e1a624bbc04f046608b42df85629147265c45181d312ed2f2e330853490af03e442b49d58a7e2752082c10503e5121e24383b104c1295663b82e521dd290652081d303a22272520c8f7039e25ba4f8c2c702c640524afc3ab24591dbe3b7865a8d6316d4358488998124322440cfe3097d21de3a487de90ab13dc37b48478a761d043a6913d0aa121168bc859e8fcb01746a447d98c1632923e0c5a90b6627c23bdc47b099224f21d3c47d074e0fa23bcc11f233919ee01d867a8e8f125c38543e787ce1c9a35ec14d1ce90d7e1ea85bf0e8d05960b2835f099713344af435f89960d7c3fc884c86bf1af48aa816501ba0364283807700de01b403584e30ef61f041af87791a3a3a0c74a838d105e094c74747798f8201bc036806b029236041bf832f0c0a457c6d1435f8f821864037806d06be0dfc3bc832e8f8301b468187c11c3a053470347c18292054c732477b91120364065806d03e6219c68181d31c3a052473246bd82ca455409384cd00ee22243fc884d0c321af406c806f00da008c84d83011102219c1978a5506ae41ca3bcc3010d7b21748c98c290e0d0d7e426806f00da0c94195835705f229048c1416582ca257c3e081659112059426584d122a905960b280dd01b2141c1af84cb8ff221da1afc07100da1fe469e8e9f1c7e052440341698b661dea0b2c07711121fe40b2884310ee1844093806f00da05a41ab832f060221543f28cd082d31f94854416581ba0364283816501ba03642838d3d0ff22224065806f00da05a440384d11ee23a7c0a68ef103e60e348a98fa282d301c40368e951f6e13247d641658046005c3ec88450046005c09a8889099e01bc7b8806d1d3e34f40b2814d01e206ac3fb84cf0c3242a415f84ca82cb186444484cf00de3dc40368e9f024e03640658ef103e6064c1b78ebf035e04543bc81690d7a42a40b28cd1057e0d7a3bcc4cf0c3213cc3bc48459a7a18643fc888900da213442284cf09e63a7c3f6814d0ef11f0642388888eb343b463444cb8c4a1f043ab87b70eb21ee43b484f3095a2f2c7ef85150996021423c850490e73a5487d8d8086770d3c1a140778676257c03b433b80ee2224267833b0c4221d2423c4cf0fcb13543fa43e78e2608ea1f2c15f177d0cee2fb80dd019601c403584cd20fa21ac7f483bd07aa08f6849887284770bec19d413b81e2075409cd14f23a101de3fc807701ba036c06c806f0c42141c2e68f7680ef20bc8d388770fca037406d80d900e201ac0308621111a201c28385cd047608f409c813b1f8a36941f283e700ee211a8d3c0dd01b6036403686210a0e1734753518ba32e03640118bd90caa0d4c0ba51818292051c69f517380de01b430185f5065545be17d8674980b41fc17d8c050ce9457e20784c4a27b43f4109825b0551222638887f9111144de29c85b10fb61f743ef87810eca19fc8f051238b7e44fc2b451198c42164a885c3d50e8d1cd630b8734a21302b45d64cbb8b5632ea87ec5ab259d43a63329180a1c317048e350518b564142076c5bd234d0276076809c977303ac5dc4ebb8b7e3aea86bc60d242133263218cc890db182c43650d580ca442a005c06500152ede12891088f0700fc8e8407b829a01ec81c87830022000c5db50658c164982820c60b0ded3fee27a86e89fef137c2984c87990e41948c94c73858e31ca7bfd2bd18d138e62d485b3169935fe71c8d7f02923a4a7bdc3590b452536045809108e51d76046808b0192034c3ae4021869e023404780d301aa253401040fd81fa02ca7b9c541079a158a0cec19d019a02ca79ec0d523953c8e8708006991f18446474f0d86a607a40d24ec18c42163a75dc5430452159275bc0cf239d398e0da90989c7713fc2494e1b806a05c48e14e179e7a367c1288f729b0b097c144469b9c2e34dc87e8cf684631a94118869a98cf0bec6c24ae18436319a318c4f30c612b4e1e684b309892b465688ae109ea2b4a568c4f309f22b42705c25b118537a6046808f2081) (q (ReplayFast.packedGroup 6 0x1f2783c48924551b9e20c8dbe887b10f41b881ad0dcd3b962898eca9cbb233c6fbc5bb1211231e2db88c69a6f3b9469b81511cb937360a8815702b237da6e4cdc9050609fc6e64dc99b920a047374f059e0a3c1c15c8f089e0b0ad415e8f12828306ac264814097bb03a45ee4eff891e0982134c269001600441f44ce99e4e3d841288d8280eb379403a8ce89d7f430c69f493b9d7e3bfc0e981cf12753bfe4ef81cd12813afe45b88af03a2225a396c9bb1352278228bc1d30e5a145a75cc35920192fee2d68bfa9d3f13e496846c3839a1c1436181909803137c6004e9b8c460cca74ac42b0b5a4aec2754e9389ea220a747c60b21412f862e090088de3361412f8be10de13a362d4889498bb16d462e4e8789f648e2741c2fb1efd38560e681291c2939d62df903c9b1716f41e8894c99cf023c0468301068d33966c58cee99c3339473a8ce104fe339a73ac2810506351a732c0c90032407a6b5c18303ad3516047808d06960d12672cce51a8a0a1c6b54e5785ea0a9a5f8c5bd17e139562718c189ca716f42b14e5187b644fc0764e3fa4f2414270ec64518f111c623a8471077a109c607497392e613ec27b8b0c9c27423c1e784b32159383e2df83e1238938362a1822901d9381e2df83db015a3d2c884845b215a10547b949e386b2278c6344e0589f61bda1f3c3e718d137d67fc8c6c9bbb270c55a821d1441376e953927514c5364610f89469b1b425c4fb4d898bda0c320e4c1c9074d35b60f485309ad311ec24c4d5ba1ce1cca69ec467178534be29c8ca69a4f03d43c14d1d8b6216cc5944d1b8b5640c2688c1c70a61342647082211261340602391168bd718841974241848210ac7fe85eb23dd09062d6842b09ea090219ec2fb04be0cf235dc21f0d75211e16b884699f708748644cb7823600d25e0c3270656070c5e081448643181c1908592994b09bc1a340b580a602d263cc21f09e131ce29f8c1d8b7a2ece1ed8562948b16fc2b24a2d87b612fa50bc49118e5202e0e08ddc8f671ecc6b48d568f671ecc12982511e3d1ece78282551ea10e0631a83808f2f3cbc23d8f388ef3194c0d0471f806600ac012801d069e482a381c1ff17791c0630a905481fb012c07e46fd80aa301a367ca2d142e087c4d346c999820eac003456b80b612fa2aac4ad196d11962de856a88bf17dc52242e781d201f214cc2cd04f507ee2d481fb0e9a167c82685df0d0107ee3ef86ed0bba19620eecfe70ece4b520ecc52d021614c209dcdb11c1a060c709411f9422272c11089b68107086c10e8abe80eb094c6ed4043807a4742000c1cb0cca0dbc28580eb0e3e047c09d84bd0a6a14c43bc81dd176631bc0fd83530caa117c00086bd00860df467680810f2e1a5412a86cd03b206ac680404381d61c7c09d84bd0ef2077408f81fb03962ecc33283530caa14c422f80010d7a010c29a846506de142c1ea840b00ea170c13e80990d2a1b340ec81ad0356345a03ac14d1a1100060e5866506a61584000839b053e04ba000cc6f0396199429a80eb06de142c1be831919da01d413e800103b203040d58d010072056437e82531d01000614c827d19da03ac36491390002026415a82b70072356a03ac56108ca170a000c6cf0e061b2489c86c719da03ac041827d01320b9c000807508160fd4652814f1a3d07ee38f813b097a1de40ee81cb1766047c1b7850b0aaa09f481e85bf03f61e2435e46e783b21b3438041fb81d6010c04c868f0d2a1b9c36681d9034e03040d681a903561ecc08c8c1d066a07ec40581591d0e0cfc74d480b9a2e31e468845558e3e04ec25e877903ba202c2aa86bc98df43fc0ac814d1d25202e33281cb027612f429a840b0a160dbc38f811f027612f40e586650a6a14c43bc81dd19f6010c4058283021a346c0a6814f18de35b268dcd0918de3442684c1591d41202e0758809101602640b086950d9a07640d681ab1a2e056474d4cfb83ba1de40e58665027612f429a811f0e3e0dbc2858ced19f6155435e879704aa34062058d1e8aab04ec02d855499f703ac38f813b097a1de40ee805b023e0dbc28581ab03b21b2489c80810aaa1af2676cced02b205347464ced99f6344a35ecced02b21af23cbc0eb01021e5c34a80c10d9a076267dc14f1aed33b66a9814f1a193346126831f041130a601c80988ec3045409f41dd86de142c08f80eb03ba1b2c34387790396199409d84bd0a6a1c7c20583f51a06142c1b781dd0d961d846144ca59a3636246c881ab08fa1cc2614cd1f1b3e34ac6c6489d823604d242cd02d17791de60e5813b0cca12f48de8530845f0d4c0d0413b8e3e072c332813b045e055426f85350a6230a466c445f88be257a117c0eb0e3e047c0498f0d0276142c1b7822f113a072c33281dd0d961aac42c84df0a6a14c43bc8c291a112276285836f01d604ec08f815303ba1b2c3438d028277072c33286fb0cca1c7c08f80931e1a072c44e80391fee0dbc65281cb0cca147c61487791c0a37d40ac81a9027532960d5814d027522760e58ff70a3e30a444e83f519f522766808ceb029e132444e4c298a3e071426084b502892e66103857b04991bfe37f82e68f6733b4697814d1ca91de6298918d098113760d68e52873f4364348411f9732194c61486650396060c668811f07360e7c18d84dd0816395a26ecca500b6) (ReplayFast.packedGroup 6 0xe41734021805a00825d2c661239103fe0cc80fe8b1f17cc2fd85c50b1e123c8259147000d2b160818d3c95830d3c70d4abd8b564b1228dc5ab0a352ae630e9090956316bc9634aa78b72461a54dc14b19a9008600c8020951f0c0c94e4a238c12183455949c980b241da4bcc0eb1ad51d860d7876092030a0461441bf837e3122166c2cd17a1237e2fb8ba4914b1384330852c900304cc0988a2a8d031a040e781d312f11a0645289008a2b145484e84ea8c4b2a9c340862515891a063408f73157213cc558468190021a042d991af1536237c2e28f7f0b363f6246fc64f21791a0640088df0d02193c88546819efe2b042e291e519ae1a0246fcf7315723eb479c8a8f157a21b40e988de90033dcc55c88011536125c2d984f909c6272430f863893933ce4547859b13922af417289618c16302a400c96110022af430591af13923dcc55c8f39151e423c558900b11be13cc9258a229feb3fd404a480187a220024b0c9610b360f447298601211d25864b08abd1e722a3c7b98ab903a213ec4368fad9f5a2a9a7fac5c1216d3df61728cce9e733ce41988fa31efe1c062e28fba8c4b18547b98ab9099e2ac42798ff51536189438087b9092a1da47ef842720ba3df27facf7315722ac427984971ee62ae455384cf0e013fa6338828e9f5b3dcc55c84d111bd3e8e2cc90009eff3dcc27f4db18b6636c27bbc24904213dce5538711158a3ddc82d859b157a27243b68f7315813df655e91af20813dde388861f15893dce30d8f71a26e4792612c6191ef52e663328353184a2e62592c4f702be2c9262dcc5b0c4d21fe093887e9ea314fc0764cbf89ea32fa79cc7111589372e2e08be48c77165431d4cc78b6a486a2acc2050ab22ef2188c551198e0c4204bc09709fa3fd41474db585be36d243bc53923ca21dc8d54c098b6230248284a6794ce17426e4c19b071207ba6e1cdc31b92372a277c4f509dd3cbe08481f286230bec1884a4989f62922611d25318453c3e9298c6c9d9f087c929917a859f0ca419582cf02d93b0e7688e7d029a357a03fc2e500fd08fe27c8497047d3a1610f8dfe8d3301141df8699013537fe30686ed0c8e1d043878dfe9cdb16e4110878120fe37fe6c485509bcb087c4d64ddf899e449a6eac3592305371e09984bd205d01ee23d807a9b8b06ac0eb42bb98ea152483082ba8be314e430d85f083cf0bec0f34dc38126372473682871d0925a606789689b8319945ec4c4d82aa215c8148c4c8cf7044c33d4c7f81c231fa6dfc1a100a6067a6dec0c901a607c23c1c25f0f051c5e2d087170671158e2b18541215903fe07f8dbb80a602c26dccb390b7629826dbc5f3085134ce6db8d331a6a09447674d3384aa093c6994db79d8a34c41298ec29b6b16d48a491689b672fac2b34db1892e17426d7c78120fe417c2a84b378b6e16ac59b47d98b561f626d6c60d201936ae503853b140536a655689c1143e45a455747cf839a1f3a6bfc4fd0c8d34de1aa819e9a2b16c463c4cf7a586174a66fc6b30bd531d6018801f026931c653484971495314e048848918e10fae1f58de51baa09fc6ef43978c9e194c1cb4c47894211d25fecd7f17fa37fc0ab8d1497fb05440a58cf6974717dc3028328973f3a9c6d281491c992e66332835317f9294630f874b065113be2158c3709dd24f62d885390ba2403c2a7426980de09a23c5cc6f1a6d1e0e2d4826a8e8b16fc2b44723877a109c88446f1838e141a373c103015d1b762e08a508d6f180c2fa83268d6b16d429e86f08cd30b4c63a44b188c212c22c3c35307350fae1f58f7d05063c7a1f5c28705023c3a122c521048909a60ff83ac82db0824126405180a2407a006c47b0356053c264816d001a09a20b6c14f035613240b6426388f60faa122c48920490336066824504c5136613d90cb04e90c8e2c085870c0d050e0a1903b074d098e2848dc2848b3cbc6e3417d81e205648e8416d80160fa2066c2451b7e05f40b68dbd1b8607140e081bb1b5236ac6d680cd19be053433490391b8a1a2413140cd82da36f419182451b7e370c0e38db9038a36a40dd8dad0382311c0be8513029e04f406680df06de0dc417a8db4864710146e042638f060fe46dd417d81ea03e45cf416d82fa09146df847b0e8a36c40d3816d1b822e646d680f91b86071c0e08db91b56311c15f808521aa053466f841b1b8905b61228dbf08f61d146d884c904c636b40b681b50372337c6d58db901ea1e2a131c4c9048a36fc289814f02821adc39184d8848b09146e24141829e0502122c2450832337a122c93d02fa371412284150dcd09163a28db1048a0c8c6d581c11b8509163a28db101c2037c35a82630dba09441298daf1b6a2e9c1488db3048a15b480a8dc68dbb1d146d881a701be3ffc84286dd01e636bc6d98db505222e9a106c20d04f52e7e6d6816d19bd2e660dd8dc2927b36e40e38dc28e8b371c8888dc48dcf37046298159036e36b20becda9038a370a0b6cdc5080e36f46e38ba302da11ec373416d882636ec5cf8db11b8e2e640be893d0e8a098c0b68daf03f2019c1278ba39b6e40646da412182422e8a622d0a300f90eb61d68c4497330acc15a82b71b6636c45cc8dc69e1300f47844b9f9b8e0b442bd824d003a40820becf2f02fa2e7c6d4417d899237040be8dc29e5f12446e14f0981ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c432825304aa350a013c0db111a0bfc5f4918f00de01b403580271a26343c1278d0c804f036c44682ff01b22fa45fe918f019607ac0cc819302fe059416a87f100e201bc0358061004e35746b08d2319c6350c17182d9010a06bc040868f0e6211ec43a85252239009e06d888d05fe03645f48bfd231e032c0f5819300e201ac65f824f1ae234942648115035e01ac0388d7105fe050c0138d4e997f036c44682ff17d2463c3f8806b05ca351a5fec2d505fe036c036806b19e632fc8c78bfd049e443a65fc15702a209446fc4c6f82ae05446fe4bfd80da01ac8834be9804a005c11982ed17d208f2446c2ed05aa08f4036806b004a31bc5fe9015111931be86f82d505fe01bc036806b181f34cc6768159029e1af41278d0e97fb2ef45f4c59b0665237e69a8e5b02a23b6a432c2d505fe01bc43281511e3609447a7486580de01b473787f984a239ea17acce11ba205446e142ed804a005c17a82ff00de01ac06580db05da08b43d947f5a0b613848a147f380de01ac7668d3f04a23b5a17ac06f00d60bfc06d80cb05ea0b5411e87f100da0b943fa83330fe63afc4328cec8fe7465c06c80cb03e61fcc0f547f585fe01bc03580db01960bd486887b285ab237c3fc8be920b608f446f87f505fe1fc431b859921be0b9416a4be98c3e237a43ac06f00d6359a2c6c5bf20110bfe0b2887505fe139441742ff8b1a0bfc41488750b3220ba2cbc5971051237e199823c8b1b237c06d807100de163406e85ca91bf20a417fc8df104e0bfc5f48bfd01b615b406e85cd01b2032c30f905b03e63bea5fec0db01960bd417f87f100e201b403587e919da108c30b85b106e240ea5f4c875105d0bfe43a82ff105d2236036806b1b9a342c0a58cee85ff237c11e919701b2032c31988270a72223440a8be917c207ac17f87f8911b16c406d80cb05ea1fa43f8807100da01ac88f888d19da031439384950f0210741de916097d3208446f8827105616c4305807100d6111c3d085d1092a10741de91e70886303a46fc87511be166c41748df80e201ac7f2488d8fe201b403582e119da452a43ace9b0479219e037806b04aa093c6b2485d8b3a1eca40fc78120fe36248bd47ff8a76189c63287b91b0a1eda3fbc355015a170415847f386aa16fc8fd42d581ba036c038806d0b9a207a11ec86700e201ac11e880702ca137c3fa861505aa107425087f70fe616cc65f42d590ce08f440383bd07aa0f3c3fe87f321261ffc037806d249e0b5211ec8670fe201b4035823d109a21ac5fe8c6f024e3a0c42e806f00da0c949278357075e223211ec06d00d608f43c5886b89be059211ec0d9019601b40f984df039601bc19288df05aa0d5c25f907d249e0ef41ea861117d2134c43a823d10d52fa65f487f090cf01bc03688df22e6499416a486589c2059240fce911f2e13247d247f18fe2036c065806f00d6005c012886510ce3aa42cd881f05ea4076119884e9d5340740b248659d5221943f8806f00da49043db8fe7064a3f1e1ab8c769d533aa43f880db019601bc035881f05ea2d22754c0db0196005c0128597103e0bd411987f110c301bc035884e8fe305943f888610665218e12a8d6490c3037406d876d09ca21942e6861710c63f5a3f8c7f11d52219a3f8c86109a61fc2754c86101ba036c3b688650b9a1864038806d10c63f1c2648ea890c7166c4318f71103d427602d9266a12f3c4431b8f1aa12316f41ed9140982b166c1ea84e3182a18e2227c44f0ba142162fb84e3213d41de08d84bb139137762a090a7079a15a26edcddb1bb93af637c8d3c9ab7114402283a304c6356c1e04505810a14121dbc489076d060e7738deb03063af282fc34d0681410626f84c68b033f8c262457f85ca3092027c04f203e033c642905f03fe16042bd857f12ed160682084070b014106027901f019e32140ff904104651606027901f019e321482f81ff0b0225da839c5c1188d3f0623d84791f8127964db82e113c9417e02781ff07aa08ca826c535037614b2755c4f50a7a3a522f8c60d043e48f42f84e5f8c4e1ee48628c5b04fe1682223c781218a1bdc82884472331393e02a823289bb054477a41b389ba06bc0d581b31d55137626e81a90362397a26ec4dd1c9d41062cb91589ae7023c6b945538a72087c2a9444f889e11042cf4cb780d6013465b43af875e31da613cc2714da16bc5c6503b892a299a818c5b30f9140be25a8134945b28b430080ec87cf056c1f347c58c161f1268dc60b1a3540a624b85daa03318248f44e018a6e38026bdc5971af538061de874499f333e40a88e00a02b37340aa8ceb829e33aa416c375105a0d6a807c5a90c4940360148134a01716a465550018b623a120ecc531036e07627ffcebb24c51d6e0af875b23251afe10f81e688af13dc0c886c10d7e418c3b3845683b307640f585309ffb07446344e1f9c3e46047334ff98c060b3a7d6c2fb157b087c55e4f7f8c060c149314f738b6227b279cc0ab026926662d88908857b0afc15e8f468d031a0458d8999039a24a2384c2130e11386e0c08c689b0b0ef46024979835225e26b6c5b52491003607c800c9ad716a42d04d3d8b5e36122aac4f50aa9340e2d8889097df16f45f740158a9600520f0c4df03c1289e3328d6c821b04345134231a1e208c266ac08b240d30a60748d0285cf) (ReplayFast.packedGroup 6 0x1d6a426c6d718621f5a424c5b31ff5211e3a5832e90870924760483f8262160241dc5b31d3d20e61ab825b20bd20de1b380e490670d54417c0ad034120ae33281e90b0d20a62d891be8fe307a465e87f1144d209e156902d1c9d20960de832e9047182c653482184be43f240ec77f0e7643f225bc607216612dc236481b819e406a40bc0d101c207aa40ac4c1096a01c235ec6bd102a3b240a88e58902b1af4698481185f62ac2038c0710345203e84c822e901b301c29a413b86aa04ea274c4e9055120261ab8dac8003000483b458180021602403c0011ae5200600089c88fff00047ff47fd80023dfa3f9c001100106fe00081be8fe300045cc47ef8002371a3f6c0011b651fae0008c528fd3000451547e7800244321d6c00107591f9600087e48cd3000433447d1800230ea3d9c00117d51e2e00088808d770004905469b8002285a347c001158117ae0008d488b2f000458f41e580020792210c00116c50f1e00091f48613000418443898002470a1c3c00117e10e0e00083c685ff000482242ed80023122171c00117910b6600088e482c300040b040e58002039201ac00100690b560008fe284e70744882423d88563a3a0d9cdcb002905960e68129110904f61b9825b05ae0f6208ac115219104ee2e080ad055d048633f85b1108e174a08acebd0f0d03760f4822e81b70f8485584c481b3014c26240cb8f4235b203bd14b256e35b2038ce63034901be2de847480db06d40c981ea80d7000404580351fc64232013c0ff033204d408e907c804704248dd40178492307a001c12102890006435800120f2009a000c1650006009c037806d00020e341c183248003000426f80270cca1fa4417800305ae465c036806b0f1614d41c384950b4e315c26988228007005c0018001105e21ac40d807100d610841de8165094220841ea88272126036c41440178006105400b8165000220bc01383530cca07a4635839a802f000c0118017026a102c26340038002206c038806b000621ac21140038002032c06c8027232e03742cb85bf0c26189c3dc907f022a2074001903d00ed04562df802706a20cd436b821323a60aa206ec0cb0002209c2ce80db8c42000c40e86090c221ffc41540d9902a21ac038806b083a1ac41ea88268197000441740818cca0d4c8964025888213aa001c02700de01b41808361065d00060b280270cca142c06d80cb00de01b40358017004a000c00082f1045a02043f587ed0fce0b7c10d81e90b0e39bc6a38d3306ae0d844a488170fdd020600180010102037440840818102049c06c8809101a1ac4600880e81b3049c0128017045a036c06582f1004e07a426f813c8103036c06582f101ba009400b822d0046202409a880d04360b8a000c027232e40f40138665010204541a8800301b201c4037806d00d6169c2df813b071a0a541508c2f0366068489084df097e14d420587f30002385c6e791011bdd06ce408880f18f2203209dc0270cca045406e813a827b01bc0358d3300da33b435e8cd9049e33ca06ec02701ba036426f8509144d04ee2df806f00d61ecc2ce86210b82009c06c80cb0046005c05882a72136474a08ac02706a2465c00b8025104902060138665232e01bc0358017004a04541a886550b7e020480e411581b6032c037806b002e0094178822d109d02068b980dd01b601c4037806b053e172c67491190b39000e09e80030ffa201c68a87ec8007000c0408027022a04f400b802302fe04d4036806b036604ec1718df919e20e340a68e10836704a4820884d1092210c1de861502eb3194312413b802e009c0bf9197019604ec21480b08277009c011817f01b201bc036806b036604ec0ba8c2f06020d8414a85eb10b904ee00b8027004605fc09a80cd01b601bc0358025247609ec09d82a68367009c8cb903c82770e3409d413d802e008c0bf823c827704ec1288ce4822b005c011817f026a00946008232810302040018025002e009c8cb8e75046502060bf886100d601bc013806d0046005c192838306c204d434d88070fde1fb435d8c010ff9000e06d80cb00de01ac17887d1109e1f44001817f0102036c06582f100da01ac0118017107e222c16f8e6f1a8e04d408a8806810301ac06d80cb05e201b40408e27027a1ac416a8e6f1a8e1fb40a482d8827b389c036806b0046005c16f8e6f1a8e04d43fe811582920b8a040c8331a2a20e2001c06f00d6036c06582f10fa2020400b817f015e009c332850b232e01b40128d7b0caa2f648c5838906f609cc69981b300060bb441f4003804e0dbc036806b19c2370c08a80f1027a076c001813885db20cc41d88370c260bec3f58129210102062d380db01960bc40bf8023002e0094040822d026a0bb41718129100e300463c87fc85db005c040802302fe04d460090da85c701bc0358e2119e2094c711408181b6032c17882e3024e1fb442682d509be0204269884285c705fc16cc0db01960bc4037806b0046005c012822d05aa04d47158cf504a2388a16ac2df106508f609a8c008287139483c4027847a0bb48dc8026822b01b40358dc3029a3382013cbe9004d0206036806b1aee01868818e36804f009c17f806b00c2354c43390df1aed018603082ff04a6437c4324061804e0b5417f80db00de3b54781918f10ce3d3a013c2d505fe036c4468be9231e)) (q (ReplayFast.packedGroup 6 0x6be0d785048d7f16c435f47fd86061ff272ec2df012d2576256895c9cb7024c7864def8cca42dc1b08def185d202e4058506930324244c08a3f1651396616f90289b070b4c1cd48c79cba360c4634e57a32a46dc29848478602211c1a144e989d22f22301c6030a69212e28386f11095393e071906c9c6f092419749a98c0226a42624e318c0217ec7fc47458e8a103c5224071803604cc0384ac19582203a1bec00706fa10e250bc1e906a6285a69ac30106960d8461786b31a6938ae18b85928a6719942994d3b86063dda2b2c5650bf61952629cd3b000d203e0f48c53101d367e2078d9e81430c242cb8035097a02821e6ce0f0799389e205840f0a59388e3a289a9224538862d990289c3f3fa43864e1b83820392274c2c9048e13a2412c8252195385e513841521d13846164925a947f134484549e5947e27925c6cb6516f22e342aa8b46842308443034e09811e022c06480d51cad084610882d48027097400982ac9737204c5cd4dfd924610ac4874def852a20aa6b8cdef117e27fc2688a0e9ac3254c6b0824f1ae137e624b88b0947f0b9451f481d903a432217bc05505ed29962d98b3a93d327a45324a3f85be28fa6fbc5b31ee526166fb899309ea26126fbc4fd09ee2ce249bc93709f626c26f7cdef09aa133c4594def93ee134c45b4d579d9a39e40a68d5693d313cc27c89e89b67304c6d9901e983f16d42d98a4a932b307c4ca46b585be1ad2531c5b114c537462d491b0933b267437440af803a02ba6e7c9a109fa2d2a2f0c42b0bc11b9e85680530dce02bc23680d123e134d669a83429af7074c6bd4941892a250233ac67508d9298e2da8a629b87232c27b88989af707344a8499b9af6370c0e9899a9b8f182c6974dc3920635ec4bd4d67914e13ec4954d49a0ae35b26a1cd67114d34166a48d431a0936ce25385349b3f102c29a4d85a09a07ac29a43bb8c0a0eea6c1c5b91bed35ee0e781cd163935ce2d985b1168d359e49581d112053596330863c933316cc4cc48ff924e23fa6aec2610839354e27f8fb69a9f185c5334393872608ba679cd831dd2053474b46c98c96001c3648cf28d3b06a40d5869121761a726a4ce1f02a605347044d319a6222f20e1c53f0385350e8c08d1e9a6b1d2c1924d31916e22c441e88b49a4b3d740a88e7c9a473bcc6cf814d1d41218e431911b1aa6094c78d48639e9e218c78140619a46094c0304d239c6205247404cf388ea2fe2148c2912445180e24185308777180c1dd4cbb821612a259ac2e505c226aa081c1031ca114be1ae852e93072cd44c1497f89f213d427e898a8207362c1ed85bd15a642b402a85811c1a02bc0688103240641724b6ccf315f213dc4b649418f02431482892a119751f9627b84f512fd1b764a084f714011a3e62187e90fa101763fb83d91e961b74100808f00ba0eac3f2868f2419319e6338e1b2325121e243846c88b30ef422c49758c4e1eec4ba4c9f811e022c64f4d159ca20f6c706822b0b0133d6047808b055d33ce27e84f512e1312617c8c48932b2db427b8994919316fc33390088ceb121c20e454f8a76153c464867499e316a437b438387061d1251cc1cf147128d616f8a3480471fdc011813a99d30abc90782b099cb144488249a9826604c43d945eb9e9617ac36e44d993521cb410e8a18869313641a4489ba486226a671c2d504de433a450c8a1244e46d458b4173805205ca670c60d22dd337e30b8f70920303a4480494581f2251203dc0f100f50e1e1e58386997f199483440178a8e005a2a0c5b120690f2e2a083ca947b12cc51e451589e61452602c60d18091fbe25c87ee94a30cc452849758c161ba2422c5a91089158e2de85628cf7055c33d443d81ee10f24aec4f51d29090627a8240928b11ec4a248898b6222220b3c13b02ce4422450c9751142074c4ca489b9136257263cc01f0156016c8564c6ba5524a1a632c35b02421efa62bc4bb0c0d017e054805e907f20fc01a4c5383d23c3408c822e9893096c1a34c3b924a13ec4504c078c9e194415442f7853a0bda592c4ad16492ff660384fd17f930c627e84f713d1307e27984fb13191aee1e785c120fa306425984b51e7242b2295c3cf08e90e261eb8059098d0bfe09a8035078a16020b9c34d0062006c35d838904da05cc07240a186aa05c434781a3068e067c050852b070a430417f453386ba14ca603c98d09ea26025fec4f716652fc60ad8093045d2fb60f48094879b0f342cb43cb8796394a5e4c2c917912fae27c92cc97d319948034bd9800e3c8c11847ff8ace180425f46b78b7e1ffa167ce532122070e2fa86030bf618041678117028a037c0e186b69793093416182a89027033c07184a886f70dec4094b3589ee13f459a48e591ca001a5d1ca7906b22a2235bc543049a1ada5ccc48708dd249e45181cd03a2249a1f0c3e10f652d8e1618cd083e3034407081f08237418408d4b1f878a165a560c01b016528ae5d1816c85770aec44e4a179b7e02cc11749c9922e27024a4c30106c2025491d8c2f037a337a472c0c7046122361f7888b85aa1f42442c3d7084a01342634881a15e107a1b4c36906d6039243ac0ab215921ae30087f30981219e1548e4f055915ae2b584c090cb1844279905482f704640bd48618c0a108442ec3d717d91d6e256875a812f16ec04b475b89ee) (q (ReplayFast.packedGroup 6 0x2cc53885bf0ac902ce38a829d15e6464c10580b28acb2fa42e280bb017e2fcc576882a873716a45c7410792661c541a98127158618340838b8716fa2da4268839b124e2d2c31885b514e10e6e27987051c8e1d440e58dec820f049c0838b7d0e2a0d4c0f4819f02b62da47868ac3053a2bcc25684ed0c8a13d45a580ad0b1a29c41b38b8f0d22342c5c54107824e1c541a981e9033e1d2c7868665053a2bcc56182fb1266223c3b5877120c61c64186887f04260d5c1cd810714262a6c8ef821f14e22e2c1508e23081e159238ac9a115860a7457982fb171e16a438a906b025224ca38ac4f716f90a766178b8f04b61c545618a1312662e5c2d4829d134204a46e08bbf1b9e16f46db8b8b136629c25dfc60d193217b4835429d86c248ec6178b970cca056c5c7864317d220ac5be829509de0a745a54b9796d22e1c91d815b22e21f6c3b48bbf16f91c56617811f86c20b2408f4691958619945c78b5515e60bec059871520c6477c50940b385f6097c19e833902b60d5c059458d958620ac16b81e90cca0d4c0d28c2b012629c45c785af053a2bcc12f8be706790a765aa8015171502ce41581e906a6067c5768127034204040498dbf05ae199414e8a71016616d42c68b8b0442387c189458d96aa19e4579869122fa0cdc351429d905607a41a9819f15da068433280ad053a0a845cb858d0aca001c9588e16972f09e45f44b1f9fce45c2431c5690c96181a3fcc7f910c51f1e61091708a47012c3e385230942320a536c01d172d1ece3d98e52823f2f7c58f40838106047a508c13305a9115e0e7845681072844041929914492846508808314d9319e2d98bea8bd716d495743df84da09bc1ef81e50bd52e862568ba08eb31d646ea4bdf869628ea55cc129039e321a51dc3011c22211a339c21f1a25032e73680ca8baf0b7c339459f8bae110c2cf49b3843e331c37a90630ec6477c2f6917a8ce7086c69e867317bd09a64d982688193166406448158c0a17dc71b426993c20b7c51d40c9819212d430286010bfa17dc82d90c103de138c31c84c70c9e194440a81a302de07cc79780cf0b96025455c8269056103263b680d3019207ca58cc72f0e1e1c646334a458c3e0cca50dc2b7049e44ca451c64f08e91cb66ed81d309b313643968a8b043628ea282c8a30a0a073c58c49bd8b2a29124bac975137a286a4bac6b112e934fe3f984c49a5f053c0a88d3e933b16c44ce40dd812603720b3c5ab0c16346c95c86ed077a084c3a681669a2f34bc8f24d1385ca2132687c6650cf1343630691309a17088417d853b02b6448419e91890e2933e626f8c1899df234c12f88f299d7015464186fd054a148a4a9c2df05ca23123fcc7f912a633ac1278d610992343a675cd4d099234324a9c95304aa094c7354cd9a1820e748e785cc953733646e68ceb153605546854ceb9b9a33ac67747f99fba132473787f91a2514b620e852d091a0eca520ca411225303e6078862946b28d44d682e113b528d61728a3482c7038c0b1487b90f633e40ab814b1a2d3f8e79780df231d3f766b08f149acb187c6b2405f8266017a684cd0911a52f062fb8bc09f6f12e425d841c94df182c53742798b3a09e24d9c2e505c226ca7d2c74b232a1de27cbc8a905c222ba7bfc5431c1e33327bbc26f1a753aee2719078870f13fc3be422b9d7600d411583868a8716fc2a182290ad1383e3008e0f05a929262688a48908b187c4224f738b6a28927b8c53d19313d3e3d080930de60a3a649c5b519264aba1f0c3e113513ce630689c49d7f22fc5078947147e27fa604c59d1e3d2ea67f791208c630f3c7a59109092a18c2422c6611fb91c8e60487231089287e10f92b89393185c30c89fa936b189410f89b4922f272448b821d143d0c165d490b1190a0ca406f81448607181418183050ad613043c58134936b189411089b49457187c515832491833afc454821f11812fc638687070ce245141478bf104753c1e0af8ab29e07000c830814494a30c041b08a5124753bce63a8a3c8cb7323c32d4ee9826642742624ee5970e13e45a54bc18c0218145e04edb8c1616c430d4597a18e165c1ee8133098d186e30d90828c63109c3184d2fa26a15021b4d0cf097d05ce1b4817294df346c8198d2f0c4a08845374ed59dca3cd2764c5c51fb1017e1ee805e9d83225c27b88b49d7f088496444cf9362133c4d644d98a96136275ec08f01160ab2754c1c10a113a86053807087a702ac1e990729d3f4ae43124b1f86c245fa3c5cb1f0f153a6e83e902f18313a5e83f871310fd311e1e78c469d2b03a434c4a67894642224a0c65914ce25043ed4ac18066475243fd19310fe08ea50bca1715824262748c40b082a12fa1ddc3ef07753a061e78bf4994f12841e7918509be333482085351e0e43cc2374bf586a219947f98ccc8c230d6c3dc87810d62189429d90c90c222fd236ec6dd09f64a023e1c7b90f8641fc389872f18cd25d68df8e1d13551efe30489750bca329a227c7b90f7e431433f844e9cf316c473c4e7b976a2f0c20e4e798b662a621bfc4df0cca0dfc0e38e638a6a127c2844d3b8a8e34ea3f2c4f30fc930568428c149cbf192427f853509424a8c003849f22c50b3e1ed82ce97eb16bc72f44478b6e111a493c5b317e91fbe09887ee80d7014c035450586de249a013c053004d) (ReplayFast.packedGroup 6 0xd741cd81b712722fd40f6439b9abe12c469243379abe055c2588f5c85bb02740a38ed106ba318c16e8e2d02ae0f8216ec0ff033243cc2359157036e12f4692409d87360cdc73e809d1eaa0b746af439b813a3d54028c35d00a10cde1cd83371abd0e6e0a38ed1036e051400d85a4866f051c76891951c5a02747aa815709da3d72166cf5d1a4a055c8ca8e2c813b376422883bd092a051c768809d066e03544b282cd231d0cde0a382e787363b42166cf53011a023c0488d451d663d1c237833710a502762c68d5f1bb23d2404e87370b1a357c7a48dd905ce027622886930dd6027413e82811dfa0b347b142e79e92357c2288045028e3b4434382e707ee213c2e78e2d222e3d5c8ca84031a49173e0a38ed102ae05247ae8e7d0b9e100c7ab45cf87460f042a59165233516366ec8f610836101c7ae873d1ead0e6e7b1869b1ebd051e1ae839b1abe163473e81470f5a38b22d2c35d203d16361cd8d5f06ba28bc2b2d1b71ebd0e6e0e5807307363d7a2afc451179a216a03dc4c900f50b76692814905b9147623c8f5886bb0d747af450592be3d62276c40f1ec10e6e768839b1abd12c62018f6088b7465473e44559abe213c7848efc885b0fec6af43f7967e0b9a1f3c4351eb10f861fb8f5c87bf0fe47b043d1a33a3aca1cfcbdd013a09f41408efd059b0b347a3439b9d86054c8de8e2c867310547b042fd9d661d2c73e42dd897a38b2169c60b182d0a7605685c1188d0a6629d80ad08e2125439142158c8a0ce438b87190bca0852142cd3d198a1bd208ac2df043a045210ac7e30cb1082e0d1825b17ad07f63ed81cb1d2d06c609782ef1e3d031e10d82dd0c8a1e843d187ab0de641fc371872f051e477c189825914fe0bf40a98f948177141447f404f8b52326201bc5fb0b7e2ecc32185bf006e0294114855f052e0a640278474814b17fc2fd85f30bfa0f4443140378bf643843268e070b7e00dc1578c3d0b9e12c420980c6806f19342df855f006e0ab423a91a1009f106405f4037806e013c20c842c809f00dc0528e07225e16fc2af894d0bf6438413e846d009e407c8259125084e0e7c35186a50d521ab487a86a1017e11ec0fe848b0cd21a2c19b81b1042900de05285fb21c200dc80f82d2806f381c89785bf0bf6438410580a504fa0a1405d855f08da412c213804f224a407c352839f0d461a2c35480370d5a1a8419b847b1611013e336804f017d02ee2af846d053a02ea169c69d0d3d0a761698cb4850b19dc20c800722ee02fa105c5bf0abe038410580311982480c0e3846d0832003a105c5bf0abe253411485fb21c2381c17f410782b64332059c29d050a2bcc321820b069a041c7f880b30cce041c105888f1c1a383c1ed8ccc853b2e2c2d8839b04160a145798301068e056c0b489a116fa13dc3078b68820f041c5c78b4b16d205ac5be420b82d2268453880b3164224cc0e6807682d30a14579829d012a02cc14e828515e6190c0b4866717c105a65c7829d170e2d2c10583bd07be2e2c30581688417082c1f04169a0ce05a2105cf4b092a442414e8b8708b6133410583df171602cc2d8860b053a2e1c590851d03a624ca1f0c3df1716182c059829d170e2c845a58b691266074c268883a87bf0a745c383df1696125c27683e7050a2bcc04a83e104b6041c5c785a916fa1c143a7842b08aa38045ff44ed850a2bcc14e80951c0e3b921f3c0b316420a14579829d012a284c1728ac304260f8412d8107171e16a437b86470f921c9c387873b06f20c4c18681cb024e17b461590870b490f861428af3053a025470380b3053a2b0c1f38b8f0b522c84772880907c10f9e059856516410f861428af3069e30b21efc28515e60a7405991ea853b0a74561439b84b62e2c50980b316422e3c172916d21f90a761428af3069e223c14e835716fa0c041a1834102e20e6c27a8b4b07c22e2c1ef826f00290f8644783e101da08041efc4df0b2d0e6e1428af3069e0a741ab8301068605bc0b88341111e0e6c2d985b50b622d2c53883df17150e6e1428af3053a0d5c1a783010686056c5be860d0f921d9c94b84ec853b2df414e839b07ce2d2a2b2c2e514250f9e5c781fb885607ea1cdc29d0c1a02cc5908c5d14e20e6c1ecc60d0f6236b432381cb05ae1c3c61587530fed0a7614e8a7101662c8417083730e4a3f9c32d429d8d222d2c2e086451c0e2e2c5c78c8f128104f614e812723261c1c83f91450e4e04f4461429d815a0d5461581a303960f9a142cac301662c8414282d70b1a1b5c3c2906304b615945a5829d07b21c222c6c28501662c8414e858d0e130b84538458d850a084c16b87f70b190a160598b2106b20dcc39782848b1b02cc5908359053a0d542c687090e5e1c646348713839621fa384c0b316420d643f1865a850b18340598b2106b20dcc4268727042641fc38991931186049c12d87090c8e0a145388715169616b45c7471582760a72384c25b04260a74384813b183639445c5470996961a4627a8b7c8b1b2d2c8318565958618342d98ffb16f90a760598b2106b22b0c4d08165126508ee1ac80ad053a1c9c83f8713232647e411d429d98d21f5c0e582d7105e1fdc0ad8708820f183456140b381662e1c1cd8107053a2bcc56182fb20d6082e2798b7c81672b0c08380b317162e3c29d8ecf142502ce38a8ac3171e)))) (q (q (ReplayFast.packedGroup 6 0xaf415c8f49052602bc13a412b808638b404d8ed102223acc0c081a9022602147af80f5016e11747ad843f00ae3d54048801b06ba31847a5819f069e047415980e5038e3d4c15e815d1ec5047623d83a300d203e402387312256438c40186a70e6644a4288812b0782098c10c899c822303d47548f5e81eb12247af40b7a5623d7a04dc0b701d1015e07480431c5a015c6ec809b0082062476880b7848a3d7a02bc0e9008638b400d835d08c2015c058817f0222357c01d84091eb603d48e88685172602da088c41101d33d7c02180e91bb24a7c1db8043098103a602180e90a06131a074c0431c5a01040bf81851d663d7c8ce80310cdd030e24683b12405026e2058f608083010c716809b018603a4020843f12be3d7a020cf5b01de010c716804100361ed2074cf5b01de010c716804100363d6422287b481873d6c0218e2d0082006c7aa885b0d261aac05bc12d008638b404dc11102260bf2046c47f06ba12a428f8f5e80d710047ab405181ee090a021c043011a3d5c63185831ec5010e02180b71d6601ac0288d5f009a04d2028ced100a23d540228f5d00860f84285801b007e1a24366897904ca3762035c0511eaa011402183e106ba318c7af8527037614947ad81c91826357c04d8dd924a236ec7b182a3100e0da403540b79ebe01440228043231a12fa01fc03f02f9023602880451eba010c1f0850b003612fc08e80c31cfa1324695875f21d61d841e88f5e80a301447ad840d1abe010c5628dd907be3d5c00d8c290d121b3438e80451eba010c1f0850b003634ac73e8117232a3d7c8ce808c80a30f7c028408d9d6625e47684051808a010c1ae808d00620eac8638f5917863764222809b00a2357a046cf570086006c1ae80511abe02343aa8687185237641e78dba811b03d40228f5d08f60f84285808d0932376421f80b68137006c614868d0e421a243668685227203a402183e10a16126423c8f5f1ec63d648ce8091073e3acc7a4897905cd02360218ac51eb60d746dd83e10a1603d4046404589be0f82021c3e10a16006c0bf80451bb2014c0cc81971da23acc0d480431eaa026c7ad80f903ae1b2c3438d270b4a357a04dc0431eaa01146ec81991da2065c75981a907c205fc285801b010e357c01f80f10272075a021c0451bb2066476881971d6606a40bf83e10136010c0a4c40d1abd010e285801b01e2075c36586870292010c77e414988ce318c6758f5e813701146ec81991da2065c75981a9010a05fc1f0850b00363d6c07c81d70d961b44343872101363d5c034847b100605246af86db0086023416d8efd05ee3d220a4cf5b01363d5c23d80451bb2066476883e10a16006c0bf80f906ba104416e8f5c813710b40228dd903323b440cb8eb303520f84285801b02fe3d6c07c81d70da21c84365868700e61b6c0218efd011a0bdc1fc8b48811b10fc230851d093101160bf80451eaa05246af81eb1da202347ad81e31ebd023604d8eb303d63b440a48d5f07c20234074817f0a16006c1ae8c290d0a1a2489c86cd03ae06b47af8f53090606fc0b08f4712023d2204dc1eb1da205246af83e10a16006c04d897883d705240c98eb308b607ac6af801b0d0630a20f5c01b21d61b620a4c14905363d6c1f080451eaa07ac1ae84111eba05fc285801b07f63d5c23d82dd859a1dcc73e42cd8356371426480110d8d0a6e022840d1ea907ae077840d1eb5011602280e901d605246af404582fe0f8428580451eba030c73e81eb082e10147ad8f5708f6157a0f5c17f0a16006c6af8b951eb614a4768809b1b89030e08b856481371b2c3438c28808b026c73e817f008a10fc22884491eb64a8c7ac4045808a006c1ae813f0ee6357a04dc0c309923d5c7af848d008a05fc1f0850b003607ac21f809a83d712341f0804502fe142c00d829b0137026c34a86cd1b8a07d476840c387c213343f8804502fe07ac3a186950186026c7ab843f053711241f341eb82fe0f84285801b20721b343b08dc51d66064c76840c387460114285801b0ef60fb41f483a71eb63d7c2b680c31eb214947b18ed111e209f40868f49050245747a3413f985203a456a4011a1ce43ac1f48011027d078e07c801b007230a434291390136314421f850483930d7421f84511b76376205bc01b18521a3439080b709923d7c73e91951da22514222922d1eb102de00d80b71eb248b47af414787fe3d8205bc1c91851006e0a38ed1016e357c166801b06723d6a05bc01b1eb6105c05b414998263b4205bc1471da202dc6098e2c818304d408e84be816f006c7ad840d22a102767ad808788323d8200dc337013a051c768835d18c60fdc0a4846b1abe006c1ae8337028e3b441fb814903d6021c05b80c10cca0dbc631809d08d609f48ab82a305423d2442786ff08a9052604e825d028e3b440db8d5f09be3492043c3f7066e02740a38ed106ba318c0f1846b1abe021c00dd0f324ae38b400d8149028a39f2043cc6306ba051c768809d066e0fdc0f1846b1abe03d4332836f05ba3d5c23d80690546455c77e829b0542021a235cbb50cd6459a1fbc1471da20d7419b81ed03763d7a19bc33707c313fc7af40879e92213c0438f46866f02740a38ed1033238b419b8d5f02ae3d741cdc5211ebd0cde12e809c85bb027412e809d028e3b4419b8e2d21e6066407f8d5f05ba) (ReplayFast.packedGroup 6 0x66618b8e10832f07a41b08c2f1bde20ac8378271174e14cc178418f825213ec955418d8b2a48820c4c1d30eb105d601b83f282c3086c8ee40bd85ca02f20a4c6250292058475d8aba82c305d455a814702920d4431181610b8231920bac14902ea18ec3888aba82eb051c2df814902ea2aec19885c5194648520bacab70c2605d20a4c62502922a5c555842b1542060661b8554829318942d48147151206042e98cf70f420d5c5d190c5069a0c041a0825b029235aa0c0c893151105f650881a2828f05f455d8a2113860b7c31285af0ba61e843c08cfb028d0116862804482fb28845c289c282eb189c3db8fe723ca2ada0b0cabb1542185454b81610c4905a67478cab0882208a0b0c53b0b66189c2278174829314ec29e8ab518962ada0a3cc15156904ee2d88a64827318342da8704825b04b42dc822105c20a3c3068139062606240c7925882731c3c83f86470e4e06348a5412d844216e430686f50df219c4831872b0626452c0c586468257497442341238b6a0bca08ec3cf0942137c65388a324a243cc297411392a63e5a088c3cb0455043653c871115de04340938c151caa2bac4e88ad1200104363888aef021a3054575410d8e222bbc0868ebb1599043653c85b113a2087c1728daf22d503f60768333038503e610f82e504b2207c37040f5a0022822075c21f141103a63068923013a3672035c4e3099624d403584df09c6132c4958919099a03a4491809d095a13cc31883cf012a234c47980eb0f321cec3a8875705a614542de893081d71e0c0b48c4b104224c2074c4cb09c6137c4959043124501ae26584e309be24646b3806b126216c430592cc80d7132c27184df1ace24ac48c84cd124612b405b860d124e243c03585a9126901ae801806b0f4d02de05b88ab01d2125460a88db01d6236424b8cdf11aa23742718599079e1ae4212825d114503ae4558c1511b6337c3b688dc81d303a460a88da81d316c446b80e58c324162061c2e51d7102f63238c0b0e5e12541bc81cb179502de38888e081630f5460084df00b3016406040af8bee181425a8304813b37f449a409b8602209204cc4fd0b761ba2047c90f132e229a034c8c100d102360418f268113170414c408784be08546464085869609b41b1834480f71294844406b892a109c82e406382b60d5c866405780a604640cb813480a30d54056820b0275012e3c681450246130a024c2ef025e0144024805700c61ac402582e105be26ea031c051009216c402b8063025e0bbc1998f1105ca13c450c406389e2269202bc4d900ae0b84028804905ca26b448b806309a62302031c0510c561eec0318ddb009216c486b8ffb165a25d427b81e10b8d018e26c805705ca0b8402480510a1626b42678ddf0f721edc30a850b05c20b940318e3f1369018e4d283bd0a9a2cb449b8c05012a269a02bc0630092014402b86b11bc9018e02880490b62185462d4057937e087450e404985de09a402b80630b3a15b4035812f06663c4476c8069009235bc0a881571d124654719404988261064203804880d7015c134812f05de0ccc788806902aa05640a78e331ade1e747444069919e236c10d88b880cb3c6478a807b1cdd01267888f851f123e1c0248d5b04c60e8c6f0873f100a03f2031c26905de018a02bc26905de015c2ce806386663e3a02bc26900ae0bbc2b683331f1e3e2c2078403082a3e147c38f8900920e8c13183c30e7d015e134812f05de012a028c2ef025e2794041804b86663c42023cdff1d3d01163d085ea80873ea46d382551e890106045808f192a0fac420403f9f7e37cc2248fca803722a462e88ae80130024768801b07360f8200dc04318c62f0426040118992474400886828013015c7ac800908fa11e47ab81471eb500267b1803f1ea606b40228f5d1ebe015c7ac8089008638b41ae80091abe00ec0788063057a201c0e08eb3030219ea004c087008638b47af8f6306ba00fc7a9804b0012010415e880703823acc0c08113038a39f40d680451eba006c7ad8513189a0b347aa83fb1ead002602b8f5900ca00240348e7d1eae01447ad83fb1eaa1104023405180d201aa025cf5f092201140218c6301f203ac07b8f5b1bb23d242918c1918f901067af8f63092200fc7a981ad008a3d7402b8f590112010c716801b06ba44ac83a87310e6e44e436380411bb2022c025805102fe06040588eb3087e070407282c71e920dc40ed85131eb610042068f571a023d52028c1ad00ae3d6404487310d8e006c42b809c808306b40218e2d003606240208bb900a2075413e8f4906de0432031c063217205f2023c0571eb20e940218e2d008e006c1df8739017a04b40bf8181037a3aca01fc0451eba3d7c02b8f59008638b41ae80851eaa011c1d280991abe00fc342871b077e11240464099810e026a042c09b029203c40218e2d00763d7c0e3835d0136120c1768f47008a3d740be8685227202146ec81890132240413e8f49058a2e9a042c35d0109026e7af835d008202366ec808581160b647b14041808638b40c4804080af02146ec809b1da2010c71681890082015c7aa804701d2006c046843f082e04fc6af40859ebe02140618f56810b026c76880b708ba3d6c21f80431c5a015c7aa801b18c204447598085022606a40c0811d02563d7c07a809106ba0acc07281c71ea6)) (q (ReplayFast.packedGroup 6 0x15842ad830d05f20d846178d3524ba0a44100882b12ee078c872808f00e9116e04e8dc112050f96109809d120602dc2df86d707ca0872208c213016e477404e890308220d4422d80371a1d116e05b89350b52183422cd0170dd1112604e89030b7e0f92208c76b042624d404e890311a6104410e86430696343c487844917d207a422a80930ef2056c4918caf1231115604e89030dea24d42d4828d04b630ba224c90f016e24d42d4860d114e13f4374441191a61bd449a82131a7a0b7c45f42858dae090a04ec935016e1124498809d0822234c68482e1025a0a144538015043902762248931126a405c04e8e8e8823112449889351246104427b8089114d104622484111261112649a85a9124602dc306844908aa381c45384f70dd2418c12c83d9124602dc22484551c0e229c27b89350b52096483585e905f217b430686ed0e9a1bdc3ed8d6b1072196222ac4490b7e24d405b860d121e405c04e90310e76466488580b2889f090c2eb88be8893234c48c842d9a9245c2208c0b7200222fa028c12700a1103e70291fc8133026445341fd83fa278a204c06b1831100e48c8935121e248c04e818088030a4c0a781591a4109ae2d7826a87f7383c61f43f78c162f3a1f9c4df0f150fb630f8a3a87d712cc21d43e781fe20321f2c64320790f862bd8b9087bf04bc7144019803240321b2c365106d0f6605b919304850f468d687f68553209c15443cb8b8231e21e1cf0715010f068cf82b0805300ac0148134861300d41848ca4877f49a411943ab843e3cda1c0cbc907020cba1d3ca7b14fa337c4dc43a5a34a36f209ac035234a04d21cfc149016e226c0e789588737266c6a142e79a4634bc17343718c8e41ac38782fb0626275c10d8a3086d3374471c8e070c510d8e0ef858686bb3f047e743459b2e3db41298f9c8673376c03481cf0b8d0cde263804d04150c2e1ff8b98860b12344758599204d0bf612e8c13234644840d042f38c1a249a173cd1f02b2399a16ec0b7043e242216dc561025d0b661de8d1685970b2c2f542cf95b60d6458242cd8c163ce2162c6491cbe14c215ec70b0f4e072c26681a5098e024c22c42b985ca23f2030c061220e35da030cc6f00c10ace49d8efa853726ac17089d884c70b7c1314299a46a26c2149cd4109ba39a2132cd330ff22902131c26304c909c67668ed7049e3b7a132c899118a074446642639af628e44a542458dae04320afc5c1015a431c85640e582be16cc24b80e482bf091427d861902be16a48b890830fb6182c306876907ca2ab20afc24509f6098c2d88b7702be183a131c62504c618345244263924224bc12fc60b1649091660a824518963e0405991e50fc21d5c51f87db0ed20f944914259824e070a122c25f04b2091413184fb04ca13440e7886d1bf62d0a132cdfb1215098e27d82631baa2bf43e28777147e23d2131c4fb0fb61f8c3e2872f1ffa2bf212fcc1504b33e0427d890f039e1dd2122d1e50fba1f843dd87571bbe28fc48784fb1db605fc8f287e10eae30544c04243843a090c60a88ec8487090c05b90010035090e121810d09e623a2121c21d028608743b688ef048623b429c80b711c616c400d917b05ca4522121c21d02071394330859b0c722914320405987b6040c02c8a2c843b08743db8fe722e2239a115ccfb003508761ad88f284330b94710420b8182131a0e0c1c1016d07ae3068dad1986191c16b82130e32382c15441c1843e006a0b3c5b709f23a12012c6610d7200944f78c1513da13843308d171a0621dc1de849507c6131c0d4841c804b13d44fa8a0709ea009429e8dab04162812012c6190c8a1e4c22190588037078c00d81eb1172059c45884f9004a22dc3b688ba82cf006c76081e302ce198445e80b703d622e40d988ad102202244544167803622dc27988b48037059c26681eb1172006c45885b7016e070445f90190e521efa0e0c1eb1172006c45885b70c16009445d86f70f421db46d888b682cf22cc0f588b90c1602dc00d88b10b6e08643e486e902ce37fc18587630c3222f4698860b09c207020b3c167117e07ac45c801b1162009445d861d0b6e182c2cc905b116e37e43d3416783d622e400d88b10b6e470405b401b82ce006c10cc8bf03d62cb445c4167899a059c0938c1882cf07ac45c801b117e02dc2d890188037059c45780b703d622e4305801b116e198410c8dcb115a0d6409e889716322f3a10cc0b703d622e445480690b7237fa00dc167115e02dc0f588b90036225c10c812d115108660b3801b112e22bc0f588b90c1616c4743835706b222b4180905f117a096c0eec53b009d006e0f588b90b62059c45780b703d622e430586e90dda1f248318671043222b41a7801b07b20d5c86688b502b6077200dc8af016e07ac45c860b115201a400d8fdb18720c3210cc0b706b2330c1ec806882cf086445f8167112e07ac45c860b116a22f42d58a51115a2c94459421983d620a445c4167816e07ac45c88bd0b56059c0348015198622b20b3c1eb117222f429d8166842b464c05b420b8c3a165482d41eb982a078e38888be804b22cc45a84f5095a340c8f287db0f021da4012854083b70f547bf41d786aa3a820eac5f51c6107262a38842838f14fc4de41c39b1634520e0c5ab0a9d06fe63982ce835b045c72b41a9809a36ca0cfc5b31cb1) (q (ReplayFast.packedGroup 6 0x29da063c07f037a05944b38987018e30920b2c1cf03a213ec30681e302ca07c40ee847a83e3126457441dd8b660d643e18e8303ba20b45308259167107761ad8b7882cb07440ee85a70b522b9c3ac82fb06b211840b2867d04262d444ea891e83bb18340e884fb08f638143938273139d073e0e884fb0c1a16c423d9001139d06f60a4804f00fe0434586898b06b2059448d4125963e1c1a03fc71100fe262c4c9804f12e2256c49f82e5113e487c39384b1182a2632063c2e5127d01fe0278711018e07c4306807f162a25cc51b812506ae2c4c306804f0b52429430c8b00824b0c04027905f024a2c4c12d81dd161d01fe38880c70602013c0de8a5906522db41d6905f16e2096c87e879b039e01fc50043ad837a07c41ab860d075a12f43ed865c875b2d3c30c85a305ca1b72194c711018e06f452c887d16e607c430683010c8604941ab8b710b520ca45b78375864a0fea194c61714aa1b7485241bd83e2183438880c7060213ec1fb84c306ea0d5c82f825b024a2dfc2d48cf119321f6c61941258602417c13790cb037a16fc673834d0c86187c04d83290332275461f913b024a0eb21bac1d106ea3a1c39285a91fce4ab2261c1d109f6130c1bc872719e2297a261c04f04390fde27d83f714b640044d743f783a213ec3068301098616c416983f70f621cec36283572196417c0ad825b031e43f449044c389f618345bb8cf10e4e09cc50141f1809e2a1c0a481d1251e18942d481f10dee1c9c88289c083e3013c27f8c4119ae206c0f885ca818f013c0638ab302922a1c0f1860b182a2ab2063c5b5009e130c4b9897f2492031c36e44c3809e183426984c3099d134e58a81e316e5133e2da860d0dee1c9c02781cf2296132e60a8b0e8987013c800812d13b912f66788b70809f3aec388804e8963087c40f44999f022b62241d001123904860728a9e809f120c0278ae909320d444c98ab31446023c09491930e1a1c3c22d8b390b820c445bc812116fd120e5b9804f15d2264c0728b56809f1264254836116fe16a4180905f04b6190c511804f0fb217945bc8e75090512a64c292950b823702252c5d71411126624c84a5023a2612252ca0914c2288c649449994c2288c94a8c931411120e94a9082823b047467c447fa1921d8c22c447d811200521dac48f1069042608483b480f303c40ac807888f70d643d8447982c63f8c4058ef088d716c4172881f20021c9c3d08ce50bb50e5e6aa8ecb029a39da0fec61703f903de29c864518ee0ebc67b8d4f0fb61f743ef80f7072e14443c087650dbe40d48d58721089a35a2233c2e11ef5118632b8b190fc507f61ac81fd0cad05a629d816888bb17a410f851a88b716cc6bf44598f2a1f7492290fc88ab16cc3a3408d825e0232122cddb048a0522163c2c71b05113e7f88bfc88230f3c23743b187ca0ec460a8b6087630ec44fd844f16b62a942089000889f0e645838aa5089e21142d8867305ca2b741a683ed06ae33da227caa5089e2d84529839901962c1a227cc1507c9112630f840f8b36416a1ccc9fb154a2d9c1cc8449081e113c50f8b60889f2d6c5b383e50cc605d45a9883d1655103e5b3840f154a18344388a528893050c1f2439987ca41e41cc841189e62d4a207caa507ca0bec5288adc8807131456980a087cb1c4405943b181662a941ad87b90f0227ec10f90c916cd0e662708b5a872f185c29c87410e9231b450d857286cf16d410d8cc2867b0d5c43f43358b16475c001412b82562552192c2291eed0c4601b8e7482570c041b0834b02550c3640c86c8853b194c3278397073247cc0849204851b3cf4126428599da237a0c5c5b30c1a13e424b8caa81d3087c29c90011d9e31b40c580e884d716fc01b8c52839f09ac0e781cd161909ae47c81d1123503f607e8e50846f478c504422b96ea1db45b6421da56649dc51b4215839612545e541e38b6a0744207418787620ee42c940e980fe1e1a052c4831c3502763328ff68133037c1b38c850649023e49a80751256023c48784f90b5a02dc0748918811f01d449a80b70c1a16a404789310132359c5a28cab1a363a3c469849503c50266047893100ea24d404480951a1233bc40e408f80ea24d405b808f1c0e234c04a844e811f01ac02c4075880624d405b8099053a234c03a8931002a023a03ac09d120601d404c83530cca029433c4099813a240c3328187043a372c49a8187043a190c04e89030696343c4988099016e234c68483130e1a1d0411541878132229c03a8935016e0cd411b88d319de0a1410a870d0e0e19c43a6914504d60cf405981871ea22a9c498421581320852142c9350b5e325c05b4237813a3a044814099824e102203ac0990806170403a845b043906160568f0c80eb02dc17d809d1206199404c835108063fcc0c28127126a01d449882130bcd06162018185043a190c04e8903085202620f1c427077a0e520c2c0b7042624d403a89310a7616ac188409980ea04ba047c811048501d6109809d1206104409380750e1a1c1c8318671228a023c10e86430696112468788d30132396c22a4099921e234c05b860d0131023e49a85a9016e1834047825908b1023e05b82fb066a24d404e890311a633bc69e833d046e0a3416b8357030a20ac4534075842602dc14280b707ca084c04e89030c860d2c687845b0aba) (ReplayFast.packedGroup 6 0x26c2729079009e01ec4ee805909ca41e4027876d19be2c4204dc07b009e016404d8ebb11f1026e027805901362c041988fa313ea337c1cc409b89fe013c02c809b161a134427189dd19be3f4c2cc8b1081373aec02c407b809e016475d8b0e809f013c03d809b155901ee02789c10b624b2c3cf8fe722e22a7a03bc4b105ca1752027c0bd009e074c03b80ca809f01ec027805909c2032c110854b04fa02f41b7861f20b604bc10e82ef1cda3c6c3938379039605645e584191a8d013e0658221009e0b84426810d069e0c0450089b30962096c3938de30681032e07480cb013602f407a8b6d1402087c07b84b1062603e43938153220903de38687410136032c5b691e316e103d6065836f009e03d405e807b03a613fc306810301ee084c10f89f50b62134493d8ef1004627a2081c0bd03a6040c083c21f08d5040e4fa8759139d03de02780cb06de03d41aa91a5017a01ec0e9860d060203dc4fa85b109a249ec23c89e9015a17041e0859681ef11ac03d40f58196026c05e8a5b14b213fc52684d101d2245c0978f3a81d3138c02c40cb8136032c52d8059017a0dbc30f80e914ba416c48b812f135e08741778f0f0e6a03e484b8127176d03a63b68058819701642728d650eda01ec027835501960d5c1ac83ed15ce2a544e740cb80b2013c03d80cb166e1db430680e9200203ae4e490a481d3016403d876d01d203dc5bd845d140903a602c876d00f603dc5bd8abd1409032e05685c1174a128411140bd817a232c02c804f124201ec2a5822118be090c00a8376817b248402780bd120a381c044891c817b248448885ad0c1a0dbc02c8beb123602f4081891c817b248430685ad17d6246c05e8059087e1db448f84470f424b2c01240bd8b5a18340b4807a81670d640f5407b80b201ec22480b280f72d44059807b14b62ddc05e8b330b5a280c065857f15c5032e02c8a03009e2ddc1aa850b06020b94948822a817b013c1aa80590cc208ec6e58ae28167026c05980bd0b522dda05ec60d0f923f9c8b88b508167013c03d8a5b18d602b42e08e1300b101ee03d809b04fa013c501821b1a260254571409b982a016203dc0590c3e103c170805904fa187c1b7891d05de139482d8a03025e032c10d8f1b02aa0b2a03ac85d07e5018e6fa835a80b31c44559806316f203d45bf806316f20164180804f069e2acc5ab861908b21d8c11b405995662ba40318b7900b21c1c07586d680b3018c5bc8059254a2dfc29d8b570c322acc57482fb19c212ac66683bd01d610c2031c063009e01d402c8b390b7e190c03d8be916e6125c1b485d10f3e3f9c8b88b5680f7018c02c888300f6013c58a8369144607dc504407580b22ce42d9806300b2220c03a807b83b64a9203acae914122acc51180630b7e013c1aa805916721f243748cc3228a418c10980c3162a062c5b9903d03d20cf4135406394c2018c03a8ae880c72984027806300de2c5417085a30c322d5a031c04f00c601be0cb809480c70d5c027834f06020d043598a61162a0b845bf80591b72018c94880b280c71884199832680b301645bc83db009e01645bc8883135201bc0318ae880df01ec02c8b790b7a15a4109804f1c0e29842da8643012a2fa424e8b1500de0b847a78d6c80f701645bc85bd0ad2084c0278e0714c216d404d8643069e02545f4807b162a0b846b687a10de60a3c144809304b611cc93792331485026e574804f00b22de47038a6100eb2dfc2528ab280c701645bc85bd0ad2084c5bf804f1c0e298462580b30d6a282202cc063009e01d402c8ae914c22acc17d8ab116fd01663d0804f00b202b400a405981360164327847116fd026e2d884950ba101fe1a781df23ed01d60448b7e80c72acc2588a0880b3013c0d98b5516f1013e031804f0b522482027c063009e02dc47c807f0e2201d402c860d0036138405e405980c6026c48e807f0e2201d444f84fd09c20164482409b80c6013c47c871100fe01d42a58661113e02dc00d8483025a19cc6e184fd0486372c48240638e22041c07481210136013c0748a870252018c51b807f020e1db458882211e1d03a607485b10a96026c0e6806300fe041c3b6804f122e08741bc87270f0241fc2a88d891b5103a604d81cd00c6041c03f80cb0c3e416a065c59b00ee296a04dc063020e253c03f804f12e2256c06584491319018e03f81070eda1394027810300c626344b8898f0b62185c04d896706b2278c10a8d4e8137041c031804f00fe1db44c78103131a182c2d889710cc2372c4be8991088e1e84965893e80c7013c03f876d09ca018c5438aaf039a185c1d789e306ae29dc1a6861f1aca066404d4063809e01fc08186610a1603a41158063161e11842d98ae31b962cca031c04f00fe03a408181290c1a198409081cd1d062b8c321834d089e018a090c04f099503a62d8807f02521db40908165039a3a0c57280e9139d05960278b110a723b3c4ee41218c1a01fc330804f1b9604844b68af902d22c4a090c07f0cc2372c094860d0eda018c27e898301d230c2083c07f020e04841e984df1d35018e0e687b100c61b0a090c107023a01fa083cab3009e2c544c98129039a3a0c5748a23130a2ce422d85b30e5e1f3c361914b06ae041c53040c7a36e076203fc1bd018e013c03f8acb12e2039458040c7837a01fc063895b0242))))) (q (q (q (ReplayFast.packedGroup 6 0x1344554406b809e00dc20a84cd00aa3aec02384a1092a01ac613886514c501ae86b806b009e13cc3d3406b89fe04bc6ed8f4080ab00dc1e7807100d601541c484150ac501c61e78a2d082a1192035c0370946407c24d8d8b06ca3aec02384a1079e08b45e381ff0f66105425f914d09fe012c0db80df0b961c440478fd51b4a056477c405f989600dc1e781bf082a12fc0578a2c808f00dc250804700be138c20a833309fe3ee202fc3cf1832057c0354047879e17044a6835100be011c25f85fd1fe201c4056859707820e3c5d4839280e3017c02386ba80d70f2c74d405f879e17044a680370936128c91d8173185e09b413783c702de3bcc43a82fe808f01ac01b8417008e128402f80ad06a2170427f81d7001e3fc41e8800f071e0e2c1c9874b10e5017e03d817b079e00dc2508ebb008e105c035841506a217044a684a309360d947798cc11fe2017c21f804f023a13fc0458bad0562109c1c7838b00e237ac0c18d811f5612bc74a408b80f629b41e78037082e01ac20a83510b822534251849b06ca3bcc6608ff101560bfc08b8fb91b463a941c890f880f70f3c01b84a11d76011c03583fd082a17044a684c5009e047427f84ab096a01c4213847301560bfc0e48ec880bf1e2427f8fb91b46392c1c881531ded011e01b84a10b820f3c4a684a309360d941af85430386383c83e841521a6044460e87fd0b8a045c2fa832f190a037c8088fd8806f0f3c02385c11e962534295825d0156017c33a80f709c601ac26f841f1de603642ce854303860bfc08b807b06a205d40458391006e1d142fa8380806f167401b85c10dde070c08b80ab04ba3d2c2ac889d063e024204ccaa913122ae456f40918b8a0e1a045c037038609740ea80ed052e026419684ff10e501ee023805f0b820f3c295825d0cea138c07b841f0b3a00dc26f846901f9017e62580470b8214ac05583cf072a25347a58ef301b2017a038c4eb0ed61d9c3dd835b05a6267c55f8b8315722bc202fc20b09c609748259203083e038c070848b017a01ec25c805700e2017c91d833280f7131493f858080e312e4536827b00be0ccc1a8886720561bba02fc439249a15dc3e84047813601c4090810301ea0f3c0238c4b0b7a2fbc82e920301c6038405e805f190a01ec26285fd178245341bd833280f7480c2b790f3070d017e2de8d8b079e03b472889a90dcd011e04d8071024203d41e7807b0122412c901841f01c61674024812f1292011c13b805f1a7620fa03dc09b00e2048408180f5079e11b4208864b0c9e02fc03d808b07e238ea045c4b5011601240978949008e028c054836505aa205469d82c106c60512023d0d714d604748df8083008e03a203dc621079e022c53580f520fa1314547807b00d6014c87980cb023a41240b240bf879e11b42088a6b013601c4090810301ea013c2ce8425083e01ac475826101c60344070856f017a02fc25c8d0503da07cc5f6812f21ae05a41ad80831e8102fe2ce864b098a43cc6798cd1070d026e04d85bd1bb9026e51e809b21e612cc00f80710242040c1e7815d08da412c1dc841f0b3a18840c3824b021e0c5c05f8606821f18841e784390642012444e810f14ce0bc20aec09b0966048408180f5079e192c231802d0b3a13fc7ec402d803e00c401683bb0d1d026e259801f006200b4038812102060f3c2958bef08de192c82583b90866107c2ce86210b260c843478317053a0122038c121020603d41e7825d0a562fbc23785a70ca6109c03883cf04ba11bc901801f203e40fc259809a80e3097402780e301a2407c00e804d04ea131402490d7185e12ac038811d200504861e78e55211e12cc090804d04ba407c914846e8243423c2598ebb05de305453584e31caa03d402783cf084a10742cc88eb0616098487980e1017a04b414281210c1609a2096c12f05de01a40898f1c824304bc17786bd050a376c3968a3509e613447234103879e040c84784e30c3e17f430290b308da193c7b385c4820703d41e78121025a040c26384c50812106c2fb85fd0c02181485984b720ba10442d3859d025e022c2bd894902ba475c5d58211017a02a408e81ed02cb46fc0b24103825a048407a83cf0b8a312c31085750af225240ae812f1a76040c25f90c7083a17f47328cb6820704b407a81210b8a312c86b812f129229ac2bc8575009e0f3c21f841b020611bc5d584ff091627f490183a11de605fc0b4835b01063cac6aa8dd318f61a620b4c7b90f7641fc5148244820701ac26690f304ba022c53585c5024e013c02b923b02ba04bc69d91d7175602f492887ef084e05941ad87b920fe1da41228fdf09e64704081416589fe04bc0418396825b17146258048824304841e7812d083e412c82e8048825b09745f7804882430484096804d1756407a096c121079e109420f84b92096123c0bc846d08222f142c7864f0116014c8798583058e17243f48a8f111904861e784c5147a17dc2fe86010c0a42cc208825d083e3bfc1f88585228e0cd48a6411d8dba4a549478e1d1329040e50e86111545036630280d9084103e65548129131103de1e783fd090d03d60f0811c81d32d9494d92cc8197017c3f9888a817b1e340a284b50989026e84a8fd880f749a43e6405983d219941a885c11b9606145f080ad106631e4664823319d1013e02c8c1500b2) (ReplayFast.packedGroup 6 0x1e6c0ad822b0df202bc06e828a828f01440a3816b009d081e23383590bba17a404341bd892e065a0c7c60d045903a607480be830b13e40b0417b879a12fa0b5c83d004e065a0b4c4f50bc105969228d6a82bf009c10341539286271445c8a0b1572274a09cc11d00a2022c0ee8fad02bd04d60b0810f1572061205fc0270205025e2d5818b17d606f2028c16500a205ac04b8135184a0b9405f4097812e04e42df805117ca199c0b4813903b6025a09cc139004e063a09cc08b0c4a03a480080be812f04e40bd8027031e054c028816b05c21894306822f012d04e609c8027031e078c31281650c1a08de217804e8273009c0c7805102d60d6409a830106ae013c27a834f0686056c0a98625027205943a88bba845f086c05f40818e220202045c71101150266388809881f31c4407c408d8e220232047c711011d08b6388837084571c441e142298e220e6a020c7110081020e388808284471c445ce42218e223dca10ec7111d7d08563889298840f1c444c241f78e22307a0f9c7111ae507c63888c7083db1c4474941eb8e223a320f1c7110c5107863888dd083bf1c4443741dd8e2221420ecc71110f1075e388886883ab1c4426b41d18e22136a0e7c71115bd07263888b5e83871c4455441bf8e222b3a0dec711163906ce3888a4a832f1c4454e41918e222cba0c7c7111699062e3888afe830f1c445a041858e22251a0c1c71112ad05ee38889a282eb1c4454841738e222a020b5c711164505a6388889482cb1c445b541618e22283a0afc711106105763888a6882a71c4453941358e222bd2096c71115ad04863888a30823b1c4442f41138e2225ea088c71112d5043e38889d682071c444f940fd8e22295a07bc71113fd03d63888a2481db1c444db40af8e22258a055c7111395024e388898880a31c4404980ab1712036402889a3015e2bd4027889503b62dac12f808a81571c4405580518c4a1c44027809300b22e242798369015e2bd41a8860d0dd2191c8318719232601440938b4d092e0af206cc71101960c446e840ab934602bc0558af481971c4471c40af8e221894321804f012630bc91d836102b6023c05789a301962e2433280d90396437414a903c81b31c44049804f0c4a48ec0ad808f015e268c0658b890c8610a471c812909522fdc0c840cb8252115a057c7112476056c049805917121c4402784f30c1e2daa055c0e516d5024e388862514e6024c0458c27015e2bd450a900105be1afc25887a10bb6113406c40938e2202ac31480cb03d202bc57a862505f629cc0498357142a086c16f8bf123bd024e38880ab0c52032c0f480af15ea189417d8a7310560b5c8f98a150436477c3868671051e024c117912117c502ae0558711171213e406c40ab8e22189453980af01562bd2065c711134602bc57a862505f618340478129061e1c3c22d80d8815f1c440578b890696190c53986250c1a02fc10d80cb1a1e2d3472e806f134503a627a804e81971c443128a73017e086c30680cb1346397406cc0271699032e38880af171219943218be9002a170a05fc71114290056388801516aa022a057c7112476056c2858095134629cc04786250252063c50a81610d8102ae1b38a1481530cfc90440a581a2190c18640a39a7e181a050caed04ba0ac204dcdd5152501ae1e4806a8123326c70440819b22258a02cc059197a076a02cc66500b2097478684df0351016602c882b01220dfc040409180b220ac65e90e9094e127c1b240598286016417480910be617ec13c809b014243a470b83fd22ea1622050d2b106f9026e0f48e5f144d024617482eb197a07a41a9903d0542068426f8cbf014a289a045cabf009e009c5a384f50c1a40c43b38b8c80f70dcc2d18dad0e4e1cac2f290c50cfe167a038c02700e201ec5518a99092e13e43e384d1016d01ee01380710c1a16a40278c6b107a4b34594407196762d640a4860d02d6013a035c3dd0141018e2df834d060208a41379113185e13a202fce0f0b7e100c85b405599ce0c043218374808f2a6c0894037806e2a1402a80631606017c3b6804680c713e4542805f160a40044ed405f982a015602a8b0a80a31b5c8c9821300a101560138af706b61eec3048849009d011e4ed8b05043e0ec402380631615011e33083b1160a087c2708047024e131c26083bd0bee154c31e877f0f0e3f9c38786d711ee2b24094896f069e3f1c1f64047960a087c2d88b0518460ec201bcaf7004f017c023803700aa128c1e7802700923bcc72a84e324a201ac7b3864f215901ae013803700be0154023804909c6128409781ef09fe1714096806b1e85017e02a805e804f0154013805f982a0ccc02f4027809e011c01b805505de12842518495009204bc72a908f09c604c409986050966407c27f812d00e2072c0138193033646540f9813503720cec8a6820714d60bd403d8ddb09b21b3c2798359195a1c2a03dc4ff025e355479d81511ced01c602380370942015425180491caa138c27f812d0266407c097806b1d9635540ac8f3a80d70bbc6ed872d1de23b742688a3480ab011c01b84a1092a0f3c75d805500d612fc60c8071012a0d4c17e804f024e04bc27f807b011e020c6aa8f3b02a2056473b91951d9501ee1ad87b920fe09141ec84d510c901c6093871109fe04740978c27011e020c6868f3b0292)) (q (ReplayFast.packedGroup 6 0x10ec2158f3102e605d2016c051087610ac665400f8086009c0f9804f02d6040427f802d1972003c228825d17a500b6021802703e6013c0b58101023e023c86b808b003e188402881390a7610ac016805f0146287c09a405f85f2218409f8099039100b6310802d0a8a0fbc62180631c55014e0b08d71030d010e885801e807f13fc7da4031810203dc0b080e5021d007e2e2801f011a009c1f2804f0c2e032c021401f8b8a0f9430b8031003e00fc013866509be300402983e6807f009c0fb805e803f007c053803e815f12cc25f40a78062429c2ae80a703c22fa405840a787ca009c0fb861700bf013c021c4ff02d6335c8414041815e013a01fc02707ca014429e803f01fa06cc4ae804e807f0f94028853d004e07dc30b803f0b421e5486287650f4215cc02085d3006201441f2802703ee0f5414380a718b23cb42298f708083014401381f70b421e6c37c8bd51bae334c6f3824f01d2326201fc03f1bae09fc6f391f30ade14246f8403f85060a0479091f30ade14247a1401f804e07dc01883d507ca01442e2853d19b6007c01f80410ffe159c7a284df0c0226a4262815f016a326402f82831be500fe0288027214e010c7d4856f05ee0a4421b803f185e03b2021cfbf004e010c21b8fcb014e00fc22086fd1fa1029e01380bf05be06ca021c02701c603440708bd11f06010c37e87e7007e37cc14081b280871f2c20f401f87aa17147df83e500a214f4013861707c610d42b88fcb0f1e1d243ab87df003e429c13084811fa21104053401f87aa171402087ff0ace007c26f8405135215bc021821c83d34004045403180620f9404590d719be03dc0b08c67017d07960558cc3021d078626f80270bfa0b14260843b18262f620efc0df20e107760868497025906f6688806a83270d64323847b0e1e1c64389404580a2175c02241878a1605ac3d3417d9f5a040a0bdd001021d05de10f82dd047e24920b8c86703fe301a042c1ef056501765288c2f015a014412d923b02b6057c0278241004e021202ac055011601440f083010c1601740af87c90fb23f9c12d91db20bd0156043805d0c1a057c1a6805102e21bdc3e4830100aa1f6c39d844b07c905c62d4805082cb17b417c85e902c900be017830720a60804918817682df07b40ef4169816e23044638dfe82a707bc4508d3302a5050e6868ead09ce3c5a08fc1bd029104060818197025a05cc66140ed8366040c0cb85d70259036e0cb81c3011302bc0284015802a0222035ce630a610056035801500ba170a035c64317d201aa00ac64f00ba005203dc5b3069e01ec1ab83430682056c027825b02d102b602e806e8113017404a406b80ba012202fc1f11955017602880ad009e017402c805f011601ac057847d031501ae044804f015a12b4035805f011601741ab815b0c162fec01380590c3203b42d140ad80be022c0358357009e040423e819080d70224027816f02b6017402c802100be022c05684ad0b620144180905f04b601ac0b48190815b0d3c616805d00b20224027816f02b6008402f808b04b601440f0853b00d616843cc874d0ea21f7c7f680a7a2e20642035c26f04da17040568dcb03ca01ac23a408980ba0164010834f01123ba40538309006601d2053c02f00e90226302805d00b200841a7834704de05f405382d480bb013c044834f01b617040568ff50cce0e4c75e805c81b7022402f808b02d6014406d823d030d036e028805f011614ec305883d032212b430c91710fb643143d78c491ad5022602f808b01b6022402840db82b6036c0c384ef00a1036e02f808b02b6014423e805109e620f4042c60f032101fe41e805080bb02b403f8ff5106602141c98385078e017202fc64300be232402f802103b5017e02c84ff00bd018e2458bf880bf017c6178055023d017e2df834f0bee17e42fa80db1bd20d7c2e28c2f2476018c164816f02e205ec02f86b70706106c0c9878d05221df2076c18b05ca040a01ac4df071207fc01a408d806216fc1a8808d19ea076a046c03100b202c2018c0310b3a023421485c519b902361f2808b013a023410a8f0e811b022c1f280ab1b6a03d2018c08b03e600c402c815f0c16322c1f24031813a022c1f2853903e6020c076859d025e00c478780f505be3024576808c81db022c0768235015500c62ce808307bd007e13087d30062007c3f6408d828647cc04e808f01060234714838d0f1a355a0c1c09d0b4e37042da818302421d6c07e40f9808a03d204ec143024e199482084df196612d407c809d1b3e14d404791b7081a0b9a07cc1e90286049c04780f902be009c60081f321ae4b320c0c33911420e7c939868082eb02bc07b41738116087c0438082829b10041498ea3029a36820b5c4f309ea061a0a3c15f010e03d40228dc10b7a022c5988624827f18645d0411583963b52080c4f503f5018e192806281bb13cc3854039807204fa043c04f010e03740284087a01e021c86b86f70fb645c40e140dd810e022c0af84f50112065a057c42b0301021e0138197010e052427c84970386023c26887c6810f07740ed404580a205cc1038175028e01440b980ab022a022c16f82230442037402285ed010e0d5c080815f015e1f241158bda820319941a9882b23e60b04407825d02021a8c33c8a16808b01146b540dd82e6177c2f18d6b1952) (q (ReplayFast.packedGroup 6 0x1e8483f87a3007e18dc01385990c6618bc002807318060c3c04483bd05f214b44f440898b622582014c02904a601fc044801b001e138c04b80939e66024c0a891951ce5025e12980f3007a311450d40939e6605647634089801e01542718c15000a01cc03f803f177a326c5609165025e080c1028089148a1e2440080011f6e10941da86330b320a8c804852d04c23e9404b40898052094c00d4029801e01fc2718c1500521c0c047801b001e305401f870309c62b0416b800500e63dbc317863310b23edc18283448053003c079807f0052095479b8f010b320b2478582b5012600cc1e280888127003c2cc803f0c6618bc2718f33000a024c2b584bf041202341fc831d07c2046473987971d6205440d74093801e138c0398fb7060a3cd2014c07f0052003c02a8599007e18cc31784e3000a01cc00d808f062e0c7404984bf083a14b425983b504c2025e860814c8127003c02a84e3000a016c1e284bb02da023406781311b0a0212047cf6b02b2054476991951cfd0236104828c810b015400d893b209207bc77681511cc100a6007805509c60014039807f084a108c44283c50976187c82d86390036194401483030c0e02342be87f30109023602a87d31dfe43047eb81591df5022e13080e304990226007800500e600fc12a8f371e0218dc3178599049a0c5c20e80e3076501fe722800f09c6131c1fc8e3d082633fc2cc83bd182a02241d8807f127a245203fc00f09c6130425a8e4102a201fc8cd8e028113003c27184c1096a39042648e03236e390a043cc15001d020e02a8108806f015401b40819ede09441278d9915da3e7a03fc15902ae386203ac9c51a06271a037c3f9097d00fe037803e80e3138c007406f908a003a032cd65001d018e10782a680bf0154541809b14e9017602a881703e9016630b86190761015675d800e80a7245461d861b12590146007821f042601441a783ed012a003c0e3807117010146007821f0436084c180864305ca18340298051038e22845c091050b521cbc4ca864680a307bc10982ef1bb625440288e1480a7003c1f6834d182a376a028c00f0c3a14fc62b818c8093182c30682cd0ff22a8a023c3b3083901160078a4720f209a4305800f20f2011c131800f20f20b7c172923f008a28ca023c93b05360a64022c49701b9010e007907905de2a6c02380691a8e3b140329096805b006c007907903de099200fc8231cf204ec6fb821f1d96045479d40158f1a4532007c02d002a007c0ed801f010e18340078055002a362c0eb81d902de04740f5861906b24292016c02d001e005400f88c90666018a016c00f002a007c1af8333045207bc2e28eea803f003c00f802d004e062a016c051003e003c0208036803f013c0f18027003e00b427a842d032100b601380db004e007c30686ed0cfe35b200fc0fd01ea06cc256860d0059005601380150092022c0288fad00a6022c02480450c160164007801f06aa014404b81f3002a010c0c94059811606442db800f00a60054022801f06aa0124045860b006e06440e484f90325014e045805d00a601641f24053804e003c045860b00be00dc029818a80bf013c00a8359004e012417d8045003e0d54045860b00be192c02881f3016614ec27a81910c3212b43b7405f80ba009c00a8045003e0d54024808b0c162a3c0f9819302de01d202ec027002a0124045860b0956013c028802d02f9016616c8ccc802b011400a8059004e04b202cc045002a073c045860b00a7013c256802c8093012404380f4809309f4022801501f1011600f8055004e057c045860b03e61f247f38045010e01240bd808b0c162c64323404980aa024c6ea8110808b003c02a81f302be044c0df8087192e04a4047401f8092003e027800f00a6007c043805901b218340af92cc803f014c007801f01ea183430c8045015a37040af85a72105011600f800f00a603d404e8121024a464a00fc05f00de007c02280f900ba084c7a8808280bb003c029809d024a0c4a022c05d025a0114081405f80ba003c04e801f02be1884095805f03ee063c0cb405f803e003c310812b02be027403f860d00be08b203fc147001d017e0c1800e80bb0224029c05301fa007c310812b039e011407b405383861834007809d06a2016406c805102be024c64b8855181a073c83587db0e9a0592018c1df0fd5003e02e800f0b4e00c42de85bf00a2017c07c860d0dee1f6c029917101ed014e00780310b7e03e42de805100be03b402984970c1a402a02fc0ed008613e4029c149021a175c0ae4031804e014c045800f0062010c0b9888900a100c686b86530b4e040402f80ab02c2043c0f28c970062049c15e405f811607a40a4808701ea067c83287a080a7022c00785a7004e047c02880530202017c0b98cc303b9014e0ee8fad00870614081400f804e010c86b81f3001e018c02984ab009e05ac01681008063022c0b9803080c713fc6504053804e014c007804303e6007c547804f09fe05ac1df81011e4a05cc02fc49702c1014e0278027008605ac0f98052801f009c02181f3001e013c0b580538202023c0f990d702d6014c0b9805f198601fc086405f8386052426887a6801f009c02181f321ae013c0b58101001e12ac016d00500a1003e021802703e6013c0b5810109fe007c00783d7078a00b4547823300a2) (ReplayFast.packedGroup 6 0x2601380a90012320438040099aa602a406080d5007e00cc00482b70e0240fc02a8fb3006212240738507001a071474c40338066077c1688fba806702a412680330b8a3ecc9168fba81cf30d47738ee303be122406cc6f10a0e071409140d59f1a01547c840c19f5e3ec403e85c4815727ac17280aa815301f406c40a1817e14c202ac1df182101363e080ea8017132401b4001809a01c403f8001182603f4005801b0f5a40fc7e6814f1ddd013603f80010f5a03440388c1301fa1e748d185011d39005e2e580168003000403f804d01523462026c001001601fc026805502f2366a02ac07f010e00fc38186a900e2108c7db80b9018a01f45b180d4809b01c46ca804d1a72053c00d404d809a04dc038803f012e372407a80ed027e0c0c19781b90a02365a026c0711b2a021c01380f1021e37dc44883b109920302005c00100fe0154038800b1b2a02a468c804d0a1603c408780fd014203066c380af891a0292050c4c903aa1d7c8758d9b216a34b41ce806c809b02a468c804d014234e2054c117236e365a050c071014202a4052848d1b2d02a603e8d98814b09843e980ae814336540a78d87099207443af90eb028101366b186a900e2021c01f8dc902be03d409f8135060636646ba807d049e0ecc6a88fb710b1002e038802700aa01fc043803f18261eb457691a304ba1e74732813f01fa034407380a506060cbc0268bbd0f1204bc42c820106aa0ab425d83eb0c9e140407287d507660d7477780a11f9a3e747e18e9d1eda3ef415b84c907460fa40d5800a81433f340a78e9c809b015401f807f027e1e740388e6506060cbc3d6825d182603f40268aed010e028407b834f0151028603880fd0416028420982708153068405482a701290286038820b028e046420983aa80ab01fc02a87ad04ba03448d18aed1826021c381807101fa028416482a70a023bbc79a816f00d1028603f8c1300e203f43d68e65009a1c0c07282490c9e19443c5903f014203041de81731ddd015603f8001010e00fc38180551b3202e4062807d01ab00fc18b82c9000235d40388d95004e1aa403f831d1a3203a406a80cf01c6091c1d98d87083a132402d81650f1639ec15340e9807e01c4354800100fe093466880331f6e05846cb405580e236540138baf010e00fc3818d5105ae0b0c18e8d1901d234e407e814f02ee02da028c05500a105d602a924682e701540c0415380aa054a052c0550149024602a809082df015439640c780aa031a05dc0550175003e1f6800e82db0154727416b80aa0aaa0b2c055146902a602a80a882c7015475b4161860a003a0afc0550749057602a82b882a30154167414780aa0e7a012c025001d03260078055019104fe02a8a448273015495a413580aa3f8a096c055036104ae02a81628253015466c412580aa099a091ca2b001d048602a8c9e823f01543ae411d80aa2e6a08cc055114101b602a806c822b01543d241138fea003a088c05511a1043e452800e821301544b4410580aa1362081c05513e1040602a810481fb2f2c00740f9a0b6003a010c055004103de02a881881eb015486040f18eda003a076c055234903a602a918e81cb1ae400740dd80aa41ea06dd047001d0366811800e819718e400740c58c66003a05fc661001d02e6317800e816b18b400740b38c3e003a058c61d001d02b602a8ac68157015457d40a780aa2762051c0551505027602a8afc813701541b6409980aa2c5a04bc05503dd024e02a88f4811f015447e408980aa23ea042c0551519020e02a8a8a8103015458d407d8b32003a039c05505dd01be02a89de808f166c007403d8c6e003a014c63f001d008e31e800e800b18d4007400180fe01cc0028001004600a40238055001e00fc5228087007a2162033c4bb0849011e0408f368053003c014800100fe138c00780550c3e416c0028073084a108c02d84bb075232740b180850842181c3f983b2805300a40008f9e8047003c0008029000a01cc03f803f1f3e008c5b1803d897600f2011c00100fe00fc0028073001e0c5c011803d89c61092011c4bb06462202000c00f005201fc01f86370b36166400080230e060b2418b831d0632011c78c8f791f2600f4034905f054e090c02b8696808f0154002807302c60b0c5b1824d097600cc6ae403d9f3605447454023801e015401f85990c5e18dc7a68163007a023c011403d800a01cc30284bb008d008e0078055007e02dc00d8f4d04ce166c317800510b23c0410f88fd00461e3401e402380aa3d341778ed3018a020c0118998807b003c73f8005007e18bc2cd88591e0200f431b8f6b01e2474434190eb028201bc7b24001805201fc033807d04a2003c02a859b0112024400080b681130154177812f1e3100060078055007e16642cd86330c5e18dc002807301260c0c1518ac110b215643c480011f6e40242968261053e3e94860828480fb019c128802900f901e68048a4680cf003c2cc859b0052019c03c807d8b221e842ec4079938e27142d892c118d9019e01e81f900f21b4c36a90f70d0a01f405c806680f3015400781f9007a166c01f8637005201e411389e104fa16d41778123018a3e6c0e5850f1796376a03cc00f00aa07e401e803f0c6e00a42d88089044a09f41778f9b0bb61eac39789bb1fc20de415f80788113003c2d880290bb6)))) (q (q (ReplayFast.packedGroup 6 0x31d4038800501ca12fc19b800d04c2022c070816d0029005e00280b300e2032c01380e51d22102c4098c7f0c0a131c025809b065e29b412640138c1a00dc4fb835915c2293c09e8355164e2d7427a85ad0325004603880050832103410b80ca80131bec002c027017e13fc00b80330012016c05f800500ba1344008812b18fa2214827804713d601045064011810e002400b803300ba134403080bf002218642d8860b0ca2193c0028051071208cc100804f0026018c014908280a3021c004801700660174268806100a202fc00885b10c16194402d864f0562097403182e501563bdc13e84d1039a10f411b40639dba05646bc4061817e0524039812f02ea4a9c78e405d80b600147e94011817e03d400840518066005c004860b017e0144053806f09a2249a028c033002e02fc02e84ff00a1017602e8495001200cc043865100b602fc32780050292087c442804704ba413c03091ad0561018602d80bf02ea04b2023c0bf0292194402d8047000a10941de80070d7e0b9c086803f00ca211a02ec05d017e13fa02ec009002e00cc05f80510292087c444808080a3016c00284d11fa500ce004801b016e02fc019808902ce024a019c0170c32002400d81c1016e194405f80051a26041c08687fb060611fc4944017801202fc01b8017016e244c083801a802f00dc05f8017029226fc54981d3092e08643d487570a32013a00bc037001216c404380bf002e27dc6c68b2700ee4004221844d0f222d7200bc0370012182c0e9810713ce13e422a4009810e02fc0048037122a2ca45518b591a3a27e427c860d03a63df2004c0bf001202dc00d8909124a0574306823e801302fc002801709a205244438099141604ec306830305ca30940868051199e36b40aa83570012343200bc0bf002e026404182f30139005e05f8017138a052454c82e509f2145a00bc0bf0c1a005c505813b16760b94612810d0602014466780330231014659d926b006701ec5c040178c1a074c41d89ed05ca145c279804e8023194402d80bf000a005c65d8097014a00cc211400b948e01a403f4007800e009c1eb801700a2002c07a90bf025203d4812802702720d7402e81a7036e408409a80108077070403f40119b4a3f145cf8e4d1faa3a9c7d380f30076004202ec4c101ea058c01384b5028a040417180f5204a025c0bf8139173e00e66d28fcf1be200e47e4400b800e014426085f7096a12ac027802707ae0f141ea83bd002e02fc07c8e27082606ec8db805d0a1211dc24890370256002c11c81ff00c60b2438f912100c20234012809100fa02da048cc551a0e34840a58da0804b456c01282cd013d02368ad804f00fe023430585570f0e1b940488025013f2724841409198aa095a046c1511c4a3cfc0ab8d5880ff02dc12181e7198613d4484406190f602dc00d806100fa3c146a58f131ce203cc0d7407d843e0b744978eab125901866948eb504aa3aba005c007098217dc07c8027002e013c05f8e2700ba06ec284812b092211dc07180d702fe0edc25a91b70826102c28580510c0a18042fe84ab07ae0f141ea83bd065e0d5c08a90b700fa056c19f81950422084c16d827d011a01fc04880a3189e002c6be8de71f42018401cc4450071002e04f82e51b1e34840058da08147005c3bf8fe700b2197a04fc25302ba055c7ba40919f323da41298d9280ff033403f8091088a33f471782531c6902460778bcd013d023601289c9120d01f61a78309243901461e2801704c20fe408980f4800f0f1400b800704c20fd4475810f01e9001e609800680130144004400f801e0022033c1990011019618e800880c70c64004405b818a002202ac0b90011011e05a8008807b00f4004403f86360022002c0050011001e0048007007e03142058125026a04ac2849184807f005c857901317623f62003c007215e009c05980f90271001e0048027078a03fc00380870976016c8ca80170172031408d808d007e0aec0cd832f0caa218404885c2807f002442c80ff002e0aec0cd83150caa181c2e180630a91001e32485f30876032c0038f23082608c200bc07d002d00ce12e8c13020206d40d1401780e2005a018cadb20022732014c4f50155005e01480b1019619443278121017e025c43580f502c6192401383030272181c442801705a900a605880cb017e1944324815f012e21ac0138303027200a43038c1300cd00a626384c124da06540644023892e028a006c009083a00f420f400980e2002400680bf01b6008c20585f71999003605485c50012009c6408fba801302a401f800d016601940148d53008e04bc00485c5014a123407a80311bb63ca2004c00d016600a4023812f00ca01cc01f800900663e347928175004e041424b8b34806702cc011864900ca077c06c400980ca00340398033084e0022019c5c50926019427f400d806603840598029008e02a40118649001a01540b683011e060caa02ac0b3004600cc09580e30052011c32886490c9e00348bf845f041a0aa2019c03300aa3eea019c0a9020600ca02ac065001a212a019c0b30052011c05480230ca21924327800d0faa03ec22f82a88063144c773400d801a00c4092812b19a900c601880b3004619443278029008e05c2018c0b3006200a2006c0b3004600a43278651001a00c603e82c8801b0abc156807d1921) (ReplayFast.packedGroup 5 0xf425f84b50d5e00243028055004e0014072800114da0cdc20e800d01be0dac63f824d018e0cba006c03d066e107425f804f0c0a001c02a8027000a039404380bd00d604743f28813049a01241978357005a303c0264009807a12fc2598007000a03942038261015e0ed4070812b017a0024045877c801329b400e803d097e12cc00280e504c2038405e83ff000e0ed40578027086a101c25a800102fe002402b800b829a00e2004c34f01a2035c1848e48800f0014072803d00aa00043218007097e131c30284b318260024006852d01ea0982004c03d000e12fc25984b50c02131c02a8027010e00043218005021601b4004801d00560c242e190b71139002601e8007098e042c03684bf0c0a0004004816b02120d22004c00100422842000c087000a039401380b300e200240008007199a17f430284c7035214b424a915b00b24162004c001000a02cc03880cb004e039404380090c0602846cf80111d2246441db84c70956181425a804f0966049c0d68509037a034c06f8125065e121401a915b004a053412180b7192e01f40a184f502ba3eb4486400180e2006c25f8007000a021c013801522b6002c093801701ca000400f804f09e6006408684ad0025007e0028087004e00548ad800b002e049c072804f20d617bc00c4001810e01c400a800b024e001405980cb00363a440008017004e03940a48e790046074c00f814900e20014072850d0b8a3bd200dc017002a002c0938027000a039404384ab0bfa013c00d8019029213cc00fc3a70292007c04181891545007e0a482d31fce017c00f849700e9007e30580c319be021200cc01f0032043200fc4f3192e183401884d124f6249c056401b800a169c03c4019a326418c17d860d02763fec4f58b27167a17c459d4017802a002c0938027010e090c05b8999192e013c2798c888017001405980710196009c0728087009e131c26083bd000e0f5c20984b5002e2a6c12180b70016266401d8355011e07f449640178e96051469b819c802b001405980710196009c0728087012e005402784c7098213fc3f283bd082612d400b8a9b028a037c07085cd0032006c8ad8dc6803713fc04b80bb1df1006604b81191df1005e3f280b7003626643068e8500a5005600b8097000a02cc03880cb004e039404380190f120c0c00a83bd09760f5c209904900520cbc07b816d01ba013c3ea8bc30fca42fc01988e5024a181c0a98537003d00ce3f2816d01ee025c1768111054e054c0a681688053005c00a83d72092001405980710196104c1de80870f1229b404b802701ca093416480cf05862f0c153804f008a0a14005401594da)) (q (ReplayFast.packedGroup 3 0x21c0068045148e01cc2e28a6f02323b82006c03d0012131c1eb84c105aa003400280e500020d340338ce2801b002c01e8009098e0004017834d0f79002e01e8007000a00242638d9f07ae13040728001216e0d3c08f81a500ce003415287bc8013002c00280090002190c02a808707ae039415d400b80020024205803d000e00146cf8413078a0f5c01380e502fe0d3c0988cb1001e025401f85c50612015c27f843b001500260938007000a039401e8001097e12ac0278009216e0d3c0998cb1001e019c16a8357037a0034109905302b6001407280590cb21f6c3b485911fd60522006c027010e000467185c28013) (q (ReplayFast.packedGroup 1 0x4321803d00aa021c0038009098e13041fc840b0826180400580d319ce326c0018042801700f4004804f000e00142638d9f004e002c3f283bd01ca) (ReplayFast.packedGroup 0 0x100e2001405980ca8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33443 : (runProg 6 (evenMask 217) (s33443,get4 s33443 0) p33443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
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
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h47 h52 h55 h56 h63 h64 h76 h84 h90 h91 h100 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33443 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4033 u76 76) u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),(R (R Z5165 u84 84) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1851 100),Z6200,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2961 121),Z7044,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4642 u109 109),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,(R Z5338 u90 90),Z1079,Z1079⟩,⟨(R u71 Z2010 71),(R Z6484 u47 47),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3341,Z7223,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4834 u76 76) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5617 u107 107) u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6744,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3548,Z7496,Z3548,Z3548⟩⟩,⟨⟨Z653,Z5006,Z653,Z653⟩,⟨Z1639,(R Z5839 u117 117),Z1639,Z1639⟩,⟨Z2655,(R (R Z6845 u28 28) u47 47),Z2655,Z2655⟩,⟨Z3776,(R Z7679 u47 47),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4146 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z882,(R Z5201 u90 90),Z882,Z882⟩,⟨(R u100 Z1868 100),Z6268,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7082,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z287,(R Z4745 u76 76),Z287,Z287⟩,⟨Z1118,(R (R Z5383 u90 90) u107 107),Z1118,Z1118⟩,⟨(R u100 Z2067 100),(R (R Z6560 u28 28) u47 47),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3386,(R Z7288 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1378 91),Z5645,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2487,(R Z6763 u55 55),Z2487,Z2487⟩,⟨Z3611,(R Z7521 u55 55),Z3611,Z3611⟩⟩,⟨⟨(R Z702 u110 110),Z5049,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1659,Z5980,Z1659,Z1659⟩,⟨(R (R Z2741 u55 55) u61 61),(R Z6880 u55 55),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,⟨Z3827,(R Z7726 u55 55),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4248,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R Z5259 u107 107),Z940,Z940⟩,⟨Z1925,(R Z6337 u47 47),Z1925,Z1925⟩,⟨(R Z3123 u122 122),Z7163,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4768 u76 76) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R (R Z5408 u90 90) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6644 u47 47),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3454,(R (R Z7396 u47 47) u55 55),Z3454,Z3454⟩⟩,⟨⟨(R Z518 u27 27),(R Z4914 u84 84),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1495,Z5736,Z1495,Z1495⟩,⟨(R u121 Z2541 121),(R Z6792 u55 55),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,(R (R Z7564 u47 47) u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1735 u36 36),Z6044,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2818 126),Z6897,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3863,(R Z7822 u55 55),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z88,(R Z4434 u107 107),Z88,Z88⟩,⟨Z1038,(R Z5290 u109 109),Z1038,Z1038⟩,⟨Z1957,(R Z6409 u28 28),Z1957,Z1957⟩,⟨(R u126 Z3302 126),Z7197,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4797 u76 76) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1197 56),(R Z5559 u109 109),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u106 Z2280 106),Z6717,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3509,(R Z7443 u55 55),Z3509,Z3509⟩⟩,⟨⟨Z612,(R (R Z4948 u90 90) u117 117),Z612,Z612⟩,⟨(R u91 Z1580 91),(R Z5802 u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2605,Z6811,Z2605,Z2605⟩,⟨Z3727,(R (R Z7595 u28 28) u52 52),Z3727,Z3727⟩⟩,⟨⟨Z788,(R Z5121 u84 84),Z788,Z788⟩,⟨(R u106 Z1758 106),Z6120,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u57 Z2936 57),(R Z6982 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4054,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),(R (R Z5170 u84 84) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1855 100),Z6220,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7051 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4666,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5345 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2018 71),Z6500,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3355,(R Z7238 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z368 71),(R Z4853 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),(R (R Z5621 u107 107) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6748,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3564,Z7503,Z3564,Z3564⟩⟩,⟨⟨Z663,(R Z5027 u107 107),Z663,Z663⟩,⟨Z1644,(R Z5848 u117 117),Z1644,Z1644⟩,⟨Z2660,Z6865,Z2660,Z2660⟩,⟨Z3784,(R Z7692 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4170 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z897,Z5224,Z897,Z897⟩,⟨Z1873,(R Z6284 u47 47),Z1873,Z1873⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7093 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z291,(R (R Z4751 u76 76) u84 84),Z291,Z291⟩,⟨Z1124,(R (R Z5388 u90 90) u107 107),Z1124,Z1124⟩,⟨(R Z2080 u120 120),Z6580,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3413,(R (R Z7292 u52 52) u55 55),Z3413,Z3413⟩⟩,⟨⟨Z452,(R (R Z4885 u76 76) u117 117),Z452,Z452⟩,⟨(R u91 Z1390 91),(R Z5719 u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2498,Z6770,Z2498,Z2498⟩,⟨Z3616,(R (R Z7530 u28 28) u55 55),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z707 7),(R Z5060 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z5996,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6884,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3831,(R (R Z7732 u52 52) u55 55),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4290 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z958 91),(R Z5264 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1931,Z6352,Z1931,Z1931⟩,⟨(R u126 Z3195 126),(R Z7169 u55 55),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4775 u76 76) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z5512 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z6660,Z2198,Z2198⟩,⟨Z3470,Z7407,Z3470,Z3470⟩⟩,⟨⟨Z548,(R Z4921 u90 90),Z548,Z548⟩,⟨Z1499,(R Z5743 u117 117),Z1499,Z1499⟩,⟨(R Z2556 u117 117),(R Z6796 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3663,(R Z7578 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z754,(R (R (R Z5084 u84 84) u90 90) u117 117),Z754,Z754⟩,⟨(R u106 Z1743 106),Z6060,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6903,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3873,(R (R Z7841 u47 47) u55 55),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4464,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,Z5296,Z1047,Z1047⟩,⟨Z1966,Z6428,Z1966,Z1966⟩,⟨Z3317,(R Z7201 u55 55),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4818 u76 76) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,(R Z5564 u109 109),Z1210,Z1210⟩,⟨Z2313,(R Z6729 u52 52),Z2313,Z2313⟩,⟨Z3519,(R (R Z7451 u28 28) u52 52),Z3519,Z3519⟩⟩,⟨⟨Z621,(R Z4975 u117 117),Z621,Z621⟩,⟨(R u91 Z1590 91),(R Z5809 u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2611 u122 122),(R Z6816 u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3735,(R Z7622 u55 55),Z3735,Z3735⟩⟩,⟨⟨Z800,(R (R Z5140 u84 84) u109 109),Z800,Z800⟩,⟨(R Z1787 u36 36),Z6136,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2941 57),(R Z6997 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4114,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,(R Z5181 u84 84),Z859,Z859⟩,⟨(R u100 Z1859 100),Z6236,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7068,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4713 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R Z5350 u90 90),Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z6516,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3373,(R Z7247 u55 55),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1312 u28 28),(R Z5627 u109 109),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2469,Z6752,Z2469,Z2469⟩,⟨Z3589,(R Z7512 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z5032 u109 109) u117 117),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1651,Z5890,Z1651,Z1651⟩,⟨Z2664,Z6870,Z2664,Z2664⟩,⟨Z3801,(R (R Z7696 u28 28) u55 55),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4184 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z913 u84 84),Z5233,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1893,Z6304,Z1893,Z1893⟩,⟨Z3114,Z7103,Z3114,Z3114⟩⟩,⟨⟨Z295,(R (R Z4757 u76 76) u84 84),Z295,Z295⟩,⟨Z1128,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1128,Z1128⟩,⟨(R u57 Z2102 57),(R Z6596 u52 52),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3425,Z7315,Z3425,Z3425⟩⟩,⟨⟨(R u106 Z473 106),(R Z4892 u76 76),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u91 Z1427 91),(R Z5725 u109 109),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2503 u110 110),Z6779,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3620,(R Z7554 u47 47),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z719 7),(R Z5066 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),Z6012,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6888,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3837,(R (R Z7753 u28 28) u55 55),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4308 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,(R Z5279 u107 107),Z973,Z973⟩,⟨Z1937,Z6368,Z1937,Z1937⟩,⟨(R u126 Z3203 126),(R Z7178 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4780 u76 76) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R Z5534 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2249,(R Z6684 u52 52),Z2249,Z2249⟩,⟨Z3475,(R Z7413 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z555,Z4930,Z555,Z555⟩,⟨(R u126 Z1541 126),(R (R Z5790 u107 107) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2582 u52 52),Z6801,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3689,(R Z7586 u52 52),Z3689,Z3689⟩⟩,⟨⟨Z774,(R Z5108 u84 84),Z774,Z774⟩,⟨(R u100 Z1750 100),Z6084,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),Z6955,(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64)⟩,⟨Z3877,(R (R Z7848 u52 52) u55 55),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1060,Z5305,Z1060,Z1060⟩,⟨(R Z1974 u110 110),(R Z6448 u55 55),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3321,Z7206,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4822 u76 76) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5575,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2320 u61 61),Z6734,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3527,(R Z7483 u47 47),Z3527,Z3527⟩⟩,⟨⟨Z631,(R Z4983 u109 109),Z631,Z631⟩,⟨Z1614,(R (R Z5819 u109 109) u117 117),Z1614,Z1614⟩,⟨(R (R Z2634 u52 52) u55 55),Z6832,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3741,(R Z7627 u47 47),Z3741,Z3741⟩⟩,⟨⟨Z808,(R (R Z5144 u84 84) u117 117),Z808,Z808⟩,⟨(R u100 Z1797 100),(R Z6160 u47 47),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7035 u47 47) u55 55),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4124 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z873,(R Z5195 u90 90),Z873,Z873⟩,⟨(R u100 Z1863 100),Z6252,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7077,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z268,(R Z4734 u76 76),Z268,Z268⟩,⟨Z1109,(R Z5367 u90 90),Z1109,Z1109⟩,⟨(R Z2052 u36 36),(R Z6536 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3380,(R (R Z7256 u28 28) u55 55),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4874 u76 76) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1372 91),Z5633,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6759,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3596,Z7517,Z3596,Z3596⟩⟩,⟨⟨Z689,(R Z5038 u117 117),Z689,Z689⟩,⟨Z1655,Z5964,Z1655,Z1655⟩,⟨(R u100 Z2700 100),(R Z6876 u52 52),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3808,(R Z7722 u55 55),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4230,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,Z5240,Z917,Z917⟩,⟨(R (R Z1921 u109 109) u117 117),Z6324,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z3118 u122 122),(R Z7133 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4762 u76 76) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R (R Z5399 u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u106 Z2166 106),(R Z6620 u47 47),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3443,(R Z7353 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z497,(R (R Z4905 u84 84) u90 90),Z497,Z497⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5730 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6788,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3637,(R Z7560 u55 55),Z3637,Z3637⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5074 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),(R Z6028 u55 55),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2790 62),Z6892,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3859,(R (R (R Z7766 u28 28) u47 47) u52 52),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4392 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5285 u109 109),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1950,(R Z6397 u55 55),Z1950,Z1950⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z7188,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4792 u76 76) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1187,(R (R Z5551 u107 107) u109 109),Z1187,Z1187⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z6708 u47 47) u55 55),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3501,(R Z7434 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z564,(R Z4939 u90 90),Z564,Z564⟩,⟨(R u63 Z1557 63),(R Z5796 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2590,(R Z6805 u55 55),Z2590,Z2590⟩,⟨Z3716,(R Z7591 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z782,(R Z5116 u84 84),Z782,Z782⟩,⟨(R u100 Z1754 100),Z6104,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R u56 (R (R Z2903 u52 52) u55 55) 56) u64 64),(R Z6961 u28 28),(R (R u56 (R (R Z2903 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2903 u52 52) u55 55) 56) u64 64)⟩,⟨Z3881,(R (R (R Z7852 u47 47) u52 52) u55 55),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z162,(R Z4616 u107 107),Z162,Z162⟩,⟨(R Z1074 u117 117),(R Z5333 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1981 7),Z6464,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3326,(R Z7213 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4830 u76 76) u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R Z5600 u109 109),Z1235,Z1235⟩,⟨(R u62 Z2362 62),Z6739,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3534,(R (R Z7487 u47 47) u55 55),Z3534,Z3534⟩⟩,⟨⟨(R Z649 u109 109),(R Z4987 u117 117),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5826 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2645,(R Z6836 u47 47),Z2645,Z2645⟩,⟨Z3760,Z7638,Z3760,Z3760⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5159 u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1847 100),Z6180,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 Z2957 121),Z7039,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4035 u76 76) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R Z5166 u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1852 100),Z6208,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 Z2962 121),Z7048,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4644 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z5341 u90 90),Z1082,Z1082⟩,⟨(R u71 Z2012 71),(R Z6488 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3351,(R Z7224 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z364 71),(R Z4836 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5618 u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6745 u47 47),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3550,Z7497,Z3550,Z3550⟩⟩,⟨⟨Z654,Z5007,Z654,Z654⟩,⟨Z1640,Z5841,Z1640,Z1640⟩,⟨Z2656,(R (R Z6846 u28 28) u52 52),Z2656,Z2656⟩,⟨Z3778,(R (R Z7687 u52 52) u55 55),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4154 u84 84) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,(R (R Z5204 u90 90) u117 117),Z883,Z883⟩,⟨(R u100 Z1869 100),Z6272,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z3071,Z7084,Z3071,Z3071⟩⟩,⟨⟨Z288,(R Z4746 u76 76),Z288,Z288⟩,⟨Z1119,(R (R Z5384 u90 90) u107 107),Z1119,Z1119⟩,⟨(R u100 Z2069 100),(R (R Z6568 u28 28) u55 55),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3388,(R Z7289 u55 55),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4881 u76 76) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1384 91),(R Z5648 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2488,Z6766,Z2488,Z2488⟩,⟨Z3613,(R Z7527 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z703 u110 110),(R Z5052 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1663 1),Z5984,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2743 u55 55) u61 61),(R (R Z6881 u47 47) u52 52),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,⟨Z3828,(R Z7727 u47 47),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4278 u90 90) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z941 u27 27),(R Z5260 u109 109),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1926,(R Z6340 u47 47),Z1926,Z1926⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7164 u47 47),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4770 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z5410 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6648 u52 52),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3456,Z7398,Z3456,Z3456⟩⟩,⟨⟨(R Z519 u27 27),(R Z4915 u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1496,Z5738,Z1496,Z1496⟩,⟨(R u121 Z2542 121),Z6793,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,(R (R Z7565 u47 47) u55 55),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5081 u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6048,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6898 u47 47),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3864,(R Z7824 u47 47),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4446,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,Z5292,Z1041,Z1041⟩,⟨Z1960,(R Z6412 u28 28),Z1960,Z1960⟩,⟨(R u126 Z3303 126),Z7198,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4813 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1199,(R Z5560 u109 109),Z1199,Z1199⟩,⟨(R u106 (R u100 Z2282 100) 106),Z6718,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨Z3510,(R Z7447 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z615,(R Z4950 u90 90),Z615,Z615⟩,⟨Z1581,(R (R Z5803 u107 107) u117 117),Z1581,Z1581⟩,⟨(R Z2607 u122 122),Z6813,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3729,(R (R Z7596 u28 28) u55 55),Z3729,Z3729⟩⟩,⟨⟨Z794,(R (R Z5123 u84 84) u117 117),Z794,Z794⟩,⟨Z1765,Z6124,Z1765,Z1765⟩,⟨(R u57 Z2937 57),Z6988,(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4056,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z5172 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1856 100),(R Z6224 u47 47),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7052 u55 55),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4686,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1100 u30 30),(R Z5346 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2019 71),Z6508,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3357,Z7243,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z369 71),(R Z4854 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1296,(R Z5623 u107 107),Z1296,Z1296⟩,⟨Z2454,Z6749,Z2454,Z2454⟩,⟨Z3566,Z7507,Z3566,Z3566⟩⟩,⟨⟨Z665,(R Z5029 u109 109),Z665,Z665⟩,⟨Z1646,Z5855,Z1646,Z1646⟩,⟨Z2661,(R Z6866 u47 47),Z2661,Z2661⟩,⟨Z3787,(R Z7693 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4174 u84 84) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z909,(R Z5227 u109 109),Z909,Z909⟩,⟨Z1879,(R Z6288 u52 52),Z1879,Z1879⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7096,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z292,(R (R (R Z4752 u76 76) u84 84) u90 90),Z292,Z292⟩,⟨Z1125,(R (R Z5390 u90 90) u109 109),Z1125,Z1125⟩,⟨Z2083,Z6584,Z2083,Z2083⟩,⟨Z3415,Z7298,Z3415,Z3415⟩⟩,⟨⟨Z461,(R Z4887 u76 76),Z461,Z461⟩,⟨(R u91 Z1391 91),(R Z5720 u107 107),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2499,Z6772,Z2499,Z2499⟩,⟨Z3617,(R Z7543 u47 47),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z710 7),(R Z5062 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z6004,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2777 62),Z6885,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3832,(R (R Z7745 u28 28) u47 47),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4305 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z961 91),Z5266,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1933,Z6356,Z1933,Z1933⟩,⟨(R u126 Z3197 126),(R (R Z7170 u47 47) u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4776 u76 76) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R Z5513 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2212 u47 47),(R Z6664 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3471,(R Z7408 u47 47),Z3471,Z3471⟩⟩,⟨⟨Z550,Z4924,Z550,Z550⟩,⟨(R u126 Z1530 126),Z5745,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2560,Z6797,Z2560,Z2560⟩,⟨Z3665,Z7581,Z3665,Z3665⟩⟩,⟨⟨Z758,(R (R Z5086 u84 84) u90 90),Z758,Z758⟩,⟨Z1744,(R Z6064 u28 28),Z1744,Z1744⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6905,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3874,(R (R Z7842 u52 52) u55 55),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4518 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,(R Z5299 u117 117),Z1049,Z1049⟩,⟨Z1969,Z6432,Z1969,Z1969⟩,⟨Z3318,Z7202,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z336 7),(R Z4819 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,Z5566,Z1222,Z1222⟩,⟨(R (R Z2316 u47 47) u61 61),Z6731,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3521,(R (R Z7452 u28 28) u55 55),Z3521,Z3521⟩⟩,⟨⟨Z623,Z4977,Z623,Z623⟩,⟨(R u91 Z1591 91),(R (R Z5812 u107 107) u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2612 u122 122),Z6818,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3737,Z7623,Z3737,Z3737⟩⟩,⟨⟨(R Z805 u76 76),(R Z5141 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1788 u36 36),Z6144,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2945 57),(R (R Z6998 u28 28) u47 47),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4121 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R Z5185 u84 84),Z864,Z864⟩,⟨(R u100 Z1860 100),Z6240,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u57 Z3020 57),Z7069,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z247,(R Z4714 u117 117),Z247,Z247⟩,⟨Z1105,(R (R Z5364 u90 90) u107 107),Z1105,Z1105⟩,⟨Z2024,(R Z6524 u47 47),Z2024,Z2024⟩,⟨Z3375,(R Z7253 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4869 u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5628 u109 109) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2472,Z6753,Z2472,Z2472⟩,⟨Z3591,Z7513,Z3591,Z3591⟩⟩,⟨⟨Z679,(R Z5034 u109 109),Z679,Z679⟩,⟨Z1652,(R Z5950 u55 55),Z1652,Z1652⟩,⟨Z2665,(R Z6873 u55 55),Z2665,Z2665⟩,⟨Z3803,Z7700,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4190 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5236,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1898,Z6308,Z1898,Z1898⟩,⟨Z3115,(R Z7118 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z296,(R (R (R Z4759 u76 76) u84 84) u107 107),Z296,Z296⟩,⟨Z1129,(R (R Z5395 u90 90) u109 109),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6600 u55 55),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3427,(R Z7322 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u106 Z484 106),(R Z4896 u76 76),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5726 u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2504 u110 110),Z6780,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3632,Z7557,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z722 7),(R Z5067 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z6016,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6889,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3841,(R (R Z7758 u28 28) u55 55),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4380,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,(R Z5280 u107 107),Z976,Z976⟩,⟨Z1942,Z6380,Z1942,Z1942⟩,⟨(R u126 Z3208 126),Z7179,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4782 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),Z5535,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2252,(R Z6688 u55 55),Z2252,Z2252⟩,⟨Z3488,Z7418,Z3488,Z3488⟩⟩,⟨⟨Z557,Z4931,Z557,Z557⟩,⟨(R u126 Z1542 126),(R (R Z5791 u107 107) u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2584 u52 52),Z6802,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3690,(R Z7588 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z777,(R Z5109 u84 84),Z777,Z777⟩,⟨(R u100 Z1751 100),(R Z6092 u47 47),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),(R Z6956 u47 47),(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64)⟩,⟨Z3878,(R (R Z7849 u47 47) u52 52),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z141,(R Z4598 u107 107),Z141,Z141⟩,⟨Z1070,(R Z5308 u117 117),Z1070,Z1070⟩,⟨(R Z1975 u110 110),Z6452,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3322,Z7210,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z340 7),(R Z4824 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1232 u120 120),Z5579,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u62 Z2351 62),Z6735,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3528,(R Z7484 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z637,Z4984,Z637,Z637⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5821 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2635 u52 52) u55 55),Z6833,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3756,(R Z7628 u52 52),Z3756,Z3756⟩⟩,⟨⟨(R Z809 u76 76),(R Z5146 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1817 u107 107),(R Z6168 u55 55),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2954 121),(R (R Z7036 u52 52) u55 55),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4126 u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,(R Z5197 u90 90),Z875,Z875⟩,⟨(R u100 Z1864 100),(R Z6256 u28 28),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u57 Z3032 57),Z7078,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z269,(R (R Z4735 u76 76) u90 90),Z269,Z269⟩,⟨Z1112,(R (R Z5369 u90 90) u117 117),Z1112,Z1112⟩,⟨(R u100 Z2057 100),(R Z6544 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3382,Z7261,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4876 u76 76) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1373 91),(R Z5634 u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6760,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3608,Z7518,Z3608,Z3608⟩⟩,⟨⟨Z690,Z5040,Z690,Z690⟩,⟨Z1656,Z5968,Z1656,Z1656⟩,⟨(R u100 Z2706 100),(R Z6877 u55 55),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3809,Z7723,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4234,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z921,Z5241,Z921,Z921⟩,⟨(R (R Z1922 u109 109) u117 117),Z6328,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z3119 u122 122),Z7141,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4763 u76 76) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),(R Z5401 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u106 Z2171 106),(R Z6628 u55 55),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3445,(R Z7358 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z500,(R Z4908 u84 84),Z500,Z500⟩,⟨(R (R Z1470 u30 30) u61 61),Z5732,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z6789,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3641,(R Z7561 u47 47),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5075 u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1706,Z6032,Z1706,Z1706⟩,⟨(R u62 Z2792 62),Z6893,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3860,(R (R (R Z7767 u28 28) u47 47) u55 55),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4408 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z5286 u109 109),Z1023,Z1023⟩,⟨Z1951,(R Z6400 u55 55),Z1951,Z1951⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7191,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4793 u76 76) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1189 56),(R Z5553 u107 107),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z6709 u52 52) u55 55),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3503,Z7440,Z3503,Z3503⟩⟩,⟨⟨Z599,(R (R Z4944 u90 90) u109 109),Z599,Z599⟩,⟨(R u63 Z1568 63),(R Z5797 u107 107),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2593,Z6806,Z2593,Z2593⟩,⟨Z3719,(R Z7592 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z783,(R (R Z5118 u84 84) u107 107),Z783,Z783⟩,⟨(R u106 Z1755 106),Z6108,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z6969 u52 52),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,Z3882⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4622 u109 109),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1075 u117 117),(R Z5334 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1984 7),Z6468,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3328,Z7216,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z344 7),(R Z4831 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),Z5601,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2364 62),Z6741,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3545,(R (R Z7488 u52 52) u55 55),Z3545,Z3545⟩⟩,⟨⟨(R Z650 u109 109),Z4989,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1633,(R (R Z5828 u109 109) u117 117),Z1633,Z1633⟩,⟨Z2646,(R Z6837 u52 52),Z2646,Z2646⟩,⟨Z3762,Z7639,Z3762,Z3762⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5160 u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1848 100),Z6188,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2958 121),Z7040,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4024 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4036 u76 76) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R (R Z5167 u84 84) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1853 100),Z6212,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2963 121),Z7049,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4650,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1083,(R (R Z5343 u90 90) u107 107),Z1083,Z1083⟩,⟨(R u71 Z2013 71),(R Z6492 u55 55),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3352,Z7227,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4851 u76 76) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5619 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6746 u52 52),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3559,(R Z7499 u52 52),Z3559,Z3559⟩⟩,⟨⟨Z657,Z5010,Z657,Z657⟩,⟨Z1642,(R Z5843 u117 117),Z1642,Z1642⟩,⟨Z2658,Z6852,Z2658,Z2658⟩,⟨Z3780,(R Z7689 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4162 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z885,(R Z5206 u90 90),Z885,Z885⟩,⟨(R u100 Z1870 100),Z6276,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7088,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z289,(R (R Z4747 u76 76) u117 117),Z289,Z289⟩,⟨Z1121,(R (R Z5385 u90 90) u107 107),Z1121,Z1121⟩,⟨Z2071,Z6572,Z2071,Z2071⟩,⟨Z3390,(R (R Z7290 u47 47) u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z431 65),(R Z4883 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1388 91),(R (R Z5717 u107 107) u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2489,Z6768,Z2489,Z2489⟩,⟨Z3614,(R (R Z7528 u28 28) u47 47),Z3614,Z3614⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5057 u84 84) u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u1 Z1666 1),Z5988,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2744 u61 61),(R (R Z6882 u47 47) u55 55),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3829,(R Z7729 u55 55),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4282 u90 90) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z943 u27 27),Z5261,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1928,(R Z6344 u52 52),Z1928,Z1928⟩,⟨(R u62 Z3191 62),(R Z7165 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4771 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R (R Z5413 u90 90) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6652 u55 55),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3458,Z7400,Z3458,Z3458⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4917 u84 84) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1497,(R Z5739 u117 117),Z1497,Z1497⟩,⟨(R u121 Z2547 121),Z6794,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,(R (R Z7566 u52 52) u55 55),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5082 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u106 (R u100 Z1740 100) 106),Z6052,(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6899 u52 52),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3866,(R (R Z7831 u47 47) u55 55),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4450,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,Z5293,Z1044,Z1044⟩,⟨Z1962,Z6416,Z1962,Z1962⟩,⟨(R u126 Z3306 126),(R Z7199 u47 47),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4815 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1200 56),(R Z5561 u109 109),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u100 Z2285 100),Z6719,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3515,(R Z7449 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z618,Z4968,Z618,Z618⟩,⟨(R u91 Z1584 91),(R Z5805 u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2608 u122 122),Z6814,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3732,Z7613,Z3732,Z3732⟩⟩,⟨⟨Z798,(R Z5125 u84 84),Z798,Z798⟩,⟨Z1779,Z6128,Z1779,Z1779⟩,⟨(R u57 Z2939 57),(R Z6990 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4058 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R Z5174 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1857 100),(R Z6228 u52 52),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7055,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4702,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5347 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2021 71),Z6512,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3359,Z7244,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4855 u76 76) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5625 u109 109),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2465,Z6750,Z2465,Z2465⟩,⟨Z3568,Z7508,Z3568,Z3568⟩⟩,⟨⟨Z667,(R Z5030 u109 109),Z667,Z667⟩,⟨Z1649,(R Z5858 u117 117),Z1649,Z1649⟩,⟨Z2662,(R Z6867 u52 52),Z2662,Z2662⟩,⟨Z3789,(R (R Z7694 u28 28) u47 47),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4176 u84 84) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5229,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1885,(R Z6292 u55 55),Z1885,Z1885⟩,⟨Z3104,(R Z7097 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z293,(R (R Z4754 u76 76) u84 84),Z293,Z293⟩,⟨Z1126,(R (R Z5391 u90 90) u109 109),Z1126,Z1126⟩,⟨(R u57 Z2095 57),(R Z6589 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3417,Z7309,Z3417,Z3417⟩⟩,⟨⟨(R Z462 u42 42),(R Z4889 u76 76),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1392 91),(R (R Z5721 u107 107) u117 117),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2501 u110 110),Z6774,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3618,(R Z7545 u55 55),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5064 u84 84) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z6008,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2780 62),Z6886,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3833,(R (R Z7751 u28 28) u47 47),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4306 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R (R Z5277 u107 107) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1935,Z6360,Z1935,Z1935⟩,⟨(R u126 Z3199 126),(R (R Z7171 u47 47) u55 55),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4777 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z5514,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,(R Z6672 u55 55),Z2242,Z2242⟩,⟨Z3472,(R Z7409 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z551,Z4926,Z551,Z551⟩,⟨(R u126 Z1535 126),(R Z5748 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2570,Z6799,Z2570,Z2570⟩,⟨Z3675,Z7583,Z3675,Z3675⟩⟩,⟨⟨Z770,(R (R Z5106 u84 84) u107 107),Z770,Z770⟩,⟨(R u106 Z1746 106),Z6068,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6906,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3875,(R Z7843 u47 47),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4530,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,Z5301,Z1051,Z1051⟩,⟨(R Z1971 u110 110),(R Z6440 u47 47),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3319,Z7203,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z337 7),(R Z4820 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1229 u84 84),(R Z5568 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2318 u47 47) u61 61),Z6732,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3522,Z7479,Z3522,Z3522⟩⟩,⟨⟨Z625,Z4980,Z625,Z625⟩,⟨(R Z1603 u127 127),(R Z5817 u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2613,Z6825,Z2613,Z2613⟩,⟨Z3738,(R Z7624 u47 47),Z3738,Z3738⟩⟩,⟨⟨(R Z806 u76 76),(R Z5142 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1789 u36 36),Z6148,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z2946 57),(R Z7015 u55 55),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4122 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z866,(R (R Z5188 u84 84) u117 117),Z866,Z866⟩,⟨(R u100 Z1861 100),Z6244,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u57 Z3021 57),Z7071,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z263,(R Z4716 u117 117),Z263,Z263⟩,⟨Z1106,(R (R Z5365 u90 90) u109 109),Z1106,Z1106⟩,⟨Z2030,(R Z6528 u52 52),Z2030,Z2030⟩,⟨Z3376,(R (R Z7254 u28 28) u47 47),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4870 u76 76) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1368 91),(R Z5630 u109 109),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6754 u28 28),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3593,Z7515,Z3593,Z3593⟩⟩,⟨⟨Z680,Z5036,Z680,Z680⟩,⟨Z1653,Z5956,Z1653,Z1653⟩,⟨Z2694,Z6874,Z2694,Z2694⟩,⟨Z3805,(R Z7715 u47 47),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4197,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z915 u90 90),(R Z5238 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1919 u109 109),(R Z6312 u28 28),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3116,Z7122,Z3116,Z3116⟩⟩,⟨⟨Z298,(R (R (R Z4760 u76 76) u84 84) u109 109),Z298,Z298⟩,⟨(R u7 Z1132 7),(R Z5397 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6604,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3428,Z7344,Z3428,Z3428⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4899 u76 76) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1447,(R Z5727 u109 109),Z1447,Z1447⟩,⟨(R Z2506 u110 110),Z6782,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3633,(R Z7558 u47 47),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5069 u84 84) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),(R Z6020 u47 47),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6890,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3854,(R (R Z7760 u28 28) u47 47),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4386 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R (R Z5281 u107 107) u117 117),Z982,Z982⟩,⟨Z1945,Z6384,Z1945,Z1945⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z7184,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4788 u76 76) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1177,(R Z5538 u117 117),Z1177,Z1177⟩,⟨Z2261,(R Z6700 u55 55),Z2261,Z2261⟩,⟨Z3489,Z7419,Z3489,Z3489⟩⟩,⟨⟨Z559,(R Z4933 u117 117),Z559,Z559⟩,⟨(R u126 Z1546 126),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2585,(R Z6803 u47 47),Z2585,Z2585⟩,⟨Z3691,(R Z7589 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z779,(R (R Z5111 u84 84) u117 117),Z779,Z779⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z6097 u55 55),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u56 (R (R Z2901 u52 52) u55 55) 56),(R Z6957 u52 52),(R u56 (R (R Z2901 u52 52) u55 55) 56),(R u56 (R (R Z2901 u52 52) u55 55) 56)⟩,⟨Z3879,(R (R Z7850 u47 47) u55 55),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z155,(R Z4602 u107 107),Z155,Z155⟩,⟨(R Z1072 u117 117),(R Z5329 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1976 u110 110),(R Z6456 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3323,Z7211,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z341 7),(R Z4827 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5582 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2356 62),Z6737,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3530,(R Z7485 u55 55),Z3530,Z3530⟩⟩,⟨⟨Z646,Z4985,Z646,Z646⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5823 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2640,Z6834,Z2640,Z2640⟩,⟨Z3758,(R Z7629 u55 55),Z3758,Z3758⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5157 u84 84) u107 107) u109 109),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1845 100),Z6172,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2955 121),Z7037,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4134 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z877,(R (R Z5199 u90 90) u107 107),Z877,Z877⟩,⟨(R u100 Z1866 100),Z6260,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z3046 121),(R Z7079 u47 47),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z270,(R (R Z4742 u76 76) u107 107),Z270,Z270⟩,⟨Z1114,(R Z5371 u90 90),Z1114,Z1114⟩,⟨Z2058,(R Z6548 u28 28),Z2058,Z2058⟩,⟨Z3384,(R Z7284 u47 47),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4877 u76 76) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1375 91),Z5636,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2480 u64 64),(R Z6761 u47 47),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3609,(R Z7519 u47 47),Z3609,Z3609⟩⟩,⟨⟨(R Z700 u110 110),(R Z5043 u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1657,Z5972,Z1657,Z1657⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6878 u47 47),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3823,(R Z7724 u47 47),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4240 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z924,(R Z5243 u117 117),Z924,Z924⟩,⟨(R (R Z1923 u109 109) u117 117),Z6332,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R Z3120 u122 122),Z7153,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),(R (R Z5404 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u106 Z2177 106),Z6632,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3447,(R (R Z7359 u28 28) u47 47),Z3447,Z3447⟩⟩,⟨⟨(R Z514 u27 27),(R Z4910 u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5733,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R Z6790 u47 47),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R Z7562 u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5077 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,Z6036,Z1712,Z1712⟩,⟨(R u126 Z2815 126),Z6894,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3861,(R Z7809 u47 47),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4414,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,(R Z5287 u109 109),Z1027,Z1027⟩,⟨Z1954,Z6404,Z1954,Z1954⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R Z7192 u28 28),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4794 u76 76) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1193,(R Z5554 u107 107),Z1193,Z1193⟩,⟨(R (R Z2268 u36 36) u42 42),(R (R Z6712 u52 52) u55 55),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3505,(R Z7441 u47 47),Z3505,Z3505⟩⟩,⟨⟨Z606,(R Z4945 u90 90),Z606,Z606⟩,⟨(R u63 Z1569 63),(R (R Z5798 u107 107) u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2599,Z6807,Z2599,Z2599⟩,⟨Z3722,(R Z7593 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z784,(R (R Z5119 u84 84) u109 109),Z784,Z784⟩,⟨(R u106 Z1756 106),Z6112,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u57 Z2933 57),Z6978,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3883⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4624 u109 109),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1076,(R Z5335 u90 90),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z6472,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3333,(R Z7217 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z361 71),(R Z4832 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),Z5602,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2368 62),Z6742,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3546,(R Z7491 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z651 u109 109),(R Z5004 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1637,(R Z5830 u109 109),Z1637,Z1637⟩,⟨Z2651,(R Z6838 u55 55),Z2651,Z2651⟩,⟨Z3763,(R Z7641 u52 52),Z3763,Z3763⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1849 100),Z6192,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2959 121),Z7042,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4042 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1854 100),Z6216,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7050 u47 47),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4652,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R (R Z5344 u90 90) u109 109),Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z6496 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3353,Z7234,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z366 71),(R Z4852 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R Z5620 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6747 u55 55),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3563,Z7501,Z3563,Z3563⟩⟩,⟨⟨Z661,(R (R Z5021 u107 107) u109 109),Z661,Z661⟩,⟨Z1643,Z5845,Z1643,Z1643⟩,⟨Z2659,Z6864,Z2659,Z2659⟩,⟨Z3783,(R Z7690 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4166 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z887,Z5222,Z887,Z887⟩,⟨Z1871,Z6280,Z1871,Z1871⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7091,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z290,(R Z4749 u76 76),Z290,Z290⟩,⟨Z1123,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1123,Z1123⟩,⟨(R u100 Z2074 100),Z6576,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3412,(R (R Z7291 u47 47) u55 55),Z3412,Z3412⟩⟩,⟨⟨Z440,(R Z4884 u76 76),Z440,Z440⟩,⟨(R u91 Z1389 91),(R Z5718 u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2490,(R Z6769 u28 28),Z2490,Z2490⟩,⟨Z3615,(R (R Z7529 u28 28) u52 52),Z3615,Z3615⟩⟩,⟨⟨Z705,(R Z5059 u84 84),Z705,Z705⟩,⟨(R u1 Z1672 1),(R Z5992 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2772,(R (R Z6883 u52 52) u55 55),Z2772,Z2772⟩,⟨Z3830,(R (R Z7731 u47 47) u55 55),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4286 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z954 91),Z5262,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1929,(R Z6348 u55 55),Z1929,Z1929⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7167 u47 47),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4773 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z5510,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6656,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3469,Z7406,Z3469,Z3469⟩⟩,⟨⟨Z547,(R Z4919 u84 84),Z547,Z547⟩,⟨Z1498,Z5741,Z1498,Z1498⟩,⟨(R u121 Z2548 121),Z6795,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,(R Z7568 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5083 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1741 100),Z6056,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6900 u55 55),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3868,(R (R Z7832 u52 52) u55 55),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4462,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z5294 u117 117),Z1046,Z1046⟩,⟨Z1963,Z6424,Z1963,Z1963⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7200 u52 52),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z334,(R (R Z4817 u76 76) u107 107),Z334,Z334⟩,⟨Z1203,(R (R Z5562 u109 109) u117 117),Z1203,Z1203⟩,⟨Z2304,Z6720,Z2304,Z2304⟩,⟨Z3517,(R (R Z7450 u28 28) u47 47),Z3517,Z3517⟩⟩,⟨⟨Z620,(R Z4971 u109 109),Z620,Z620⟩,⟨(R u91 Z1585 91),(R (R Z5807 u107 107) u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2610 u122 122),(R Z6815 u47 47),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3733,(R Z7615 u47 47),Z3733,Z3733⟩⟩,⟨⟨Z799,(R (R Z5139 u84 84) u107 107),Z799,Z799⟩,⟨Z1782,(R Z6132 u28 28),Z1782,Z1782⟩,⟨(R u57 Z2940 57),(R Z6991 u55 55),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4098,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z5176 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1858 100),(R Z6232 u55 55),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z3018,Z7064,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4704,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z5348 u90 90) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2022 71),Z6513,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3372,(R Z7245 u47 47),Z3372,Z3372⟩⟩,⟨⟨Z387,(R Z4857 u76 76),Z387,Z387⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5626 u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2467,Z6751,Z2467,Z2467⟩,⟨Z3570,(R Z7510 u52 52),Z3570,Z3570⟩⟩,⟨⟨Z670,(R Z5031 u109 109),Z670,Z670⟩,⟨Z1650,(R Z5864 u117 117),Z1650,Z1650⟩,⟨Z2663,(R Z6868 u55 55),Z2663,Z2663⟩,⟨Z3791,(R (R Z7695 u28 28) u52 52),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4182 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5231 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1888,Z6300,Z1888,Z1888⟩,⟨Z3106,Z7101,Z3106,Z3106⟩⟩,⟨⟨Z294,(R (R Z4755 u76 76) u84 84),Z294,Z294⟩,⟨Z1127,(R (R Z5392 u90 90) u109 109),Z1127,Z1127⟩,⟨(R u57 Z2100 57),(R Z6592 u47 47),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3422,Z7311,Z3422,Z3422⟩⟩,⟨⟨(R Z465 u42 42),(R (R Z4890 u76 76) u117 117),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u91 Z1393 91),(R Z5723 u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2502 u110 110),Z6775,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3619,(R Z7551 u55 55),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5065 u84 84) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z6009,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2781 62),Z6887,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3835,(R (R Z7752 u28 28) u52 52),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4307 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,(R Z5278 u107 107),Z971,Z971⟩,⟨Z1936,(R Z6364 u28 28),Z1936,Z1936⟩,⟨(R u126 Z3201 126),Z7173,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4778 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),Z5519,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,(R Z6680 u47 47),Z2248,Z2248⟩,⟨Z3473,Z7412,Z3473,Z3473⟩⟩,⟨⟨Z553,(R Z4929 u109 109),Z553,Z553⟩,⟨(R u126 Z1536 126),(R (R Z5789 u107 107) u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2581 u52 52),Z6800,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3677,Z7584,Z3677,Z3677⟩⟩,⟨⟨Z771,(R (R Z5107 u84 84) u109 109),Z771,Z771⟩,⟨(R u106 (R u100 Z1749 100) 106),Z6076,(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6915 u52 52),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3876,(R (R Z7847 u47 47) u55 55),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4548,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R Z5303 u117 117),Z1054,Z1054⟩,⟨(R Z1972 u110 110),(R Z6444 u52 52),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3320,Z7204,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z338 7),(R Z4821 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5570,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2319 u47 47) u61 61),Z6733,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3524,(R Z7480 u47 47),Z3524,Z3524⟩⟩,⟨⟨Z628,(R Z4982 u107 107),Z628,Z628⟩,⟨Z1606,(R Z5818 u109 109),Z1606,Z1606⟩,⟨Z2633,(R Z6829 u28 28),Z2633,Z2633⟩,⟨Z3739,(R Z7625 u52 52),Z3739,Z3739⟩⟩,⟨⟨(R Z807 u76 76),(R Z5143 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1794 100),Z6152,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2947 57),(R Z7020 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4123 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z871,(R Z5194 u90 90),Z871,Z871⟩,⟨(R u100 Z1862 100),Z6248,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7072 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z267,(R (R Z4733 u76 76) u84 84),Z267,Z267⟩,⟨Z1108,(R Z5366 u90 90),Z1108,Z1108⟩,⟨(R u56 Z2044 56),(R Z6532 u55 55),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3378,(R (R Z7255 u28 28) u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1369 91),Z5632,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6755,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3594,Z7516,Z3594,Z3594⟩⟩,⟨⟨Z683,Z5037,Z683,Z683⟩,⟨Z1654,Z5960,Z1654,Z1654⟩,⟨(R u100 Z2695 100),(R Z6875 u47 47),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3806,(R Z7717 u55 55),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z35,Z4198,Z35,Z35⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5239 u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z6316,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3117,Z7124,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4761 u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R Z5398 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u106 Z2164 106),Z6612,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3430,Z7348,Z3430,Z3430⟩⟩,⟨⟨Z493,(R Z4904 u84 84),Z493,Z493⟩,⟨Z1461,(R (R Z5728 u109 109) u117 117),Z1461,Z1461⟩,⟨Z2507,(R Z6783 u28 28),Z2507,Z2507⟩,⟨Z3635,(R Z7559 u52 52),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z736 71),(R Z5071 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),(R Z6024 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2789 62),(R Z6891 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3858,(R (R Z7763 u28 28) u47 47),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4390 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5283 u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1948,(R Z6392 u47 47),Z1948,Z1948⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R Z7186 u52 52),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,Z5540,Z1182,Z1182⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z6705 u47 47) u55 55),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3498,(R Z7421 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z561,Z4935,Z561,Z561⟩,⟨Z1553,(R (R Z5794 u107 107) u109 109),Z1553,Z1553⟩,⟨(R Z2586 u52 52),(R Z6804 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3696,(R Z7590 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z780,(R Z5113 u84 84),Z780,Z780⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z6100 u55 55),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),(R Z6958 u55 55),(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩,⟨Z3880,(R (R Z7851 u52 52) u55 55),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z158,(R Z4614 u107 107),Z158,Z158⟩,⟨(R Z1073 u117 117),(R (R Z5332 u90 90) u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1977,Z6460,Z1977,Z1977⟩,⟨Z3324,(R Z7212 u47 47),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4829 u76 76) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5599 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2358 62),(R Z6738 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3531,(R (R Z7486 u47 47) u52 52),Z3531,Z3531⟩⟩,⟨⟨(R Z647 u109 109),Z4986,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5824 u109 109) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2643,Z6835,Z2643,Z2643⟩,⟨Z3759,(R (R Z7631 u47 47) u55 55),Z3759,Z3759⟩⟩,⟨⟨Z811,(R (R Z5158 u84 84) u107 107),Z811,Z811⟩,⟨(R u100 Z1846 100),Z6176,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2956 121),Z7038,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4018 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4138 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,(R (R Z5200 u90 90) u109 109),Z879,Z879⟩,⟨(R u100 Z1867 100),Z6264,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7080 u52 52),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z271,(R (R Z4743 u76 76) u109 109),Z271,Z271⟩,⟨Z1115,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1115,Z1115⟩,⟨(R u100 Z2061 100),(R Z6552 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3385,(R Z7287 u47 47),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4878 u76 76) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1376 91),(R Z5639 u117 117),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2485,(R Z6762 u52 52),Z2485,Z2485⟩,⟨Z3610,(R Z7520 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R Z701 u110 110),Z5045,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1658,Z5976,Z1658,Z1658⟩,⟨(R (R Z2740 u55 55) u61 61),(R Z6879 u52 52),(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,⟨Z3826,(R Z7725 u52 52),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4246,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u27 27),Z5245,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1924,Z6336,Z1924,Z1924⟩,⟨(R Z3121 u122 122),(R Z7155 u47 47),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4766 u76 76) u84 84),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1146 7),(R Z5406 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6636,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3451,(R Z7392 u47 47),Z3451,Z3451⟩⟩,⟨⟨Z515,(R (R Z4913 u84 84) u109 109),Z515,Z515⟩,⟨Z1487,(R Z5734 u117 117),Z1487,Z1487⟩,⟨(R u121 Z2535 121),(R Z6791 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,(R Z7563 u55 55),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1734 u36 36) u42 42),Z6040,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u126 Z2816 126),Z6896,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3862,(R (R Z7817 u52 52) u55 55),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z87,Z4416,Z87,Z87⟩,⟨Z1032,(R (R Z5288 u109 109) u117 117),Z1032,Z1032⟩,⟨Z1956,Z6408,Z1956,Z1956⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),Z7193,(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 Z1195 56),(R Z5557 u107 107),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u106 (R u100 Z2279 100) 106),Z6713,(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,⟨Z3506,(R Z7442 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z609,(R Z4946 u90 90),Z609,Z609⟩,⟨(R Z1574 u27 27),(R Z5800 u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2602,(R Z6808 u28 28),Z2602,Z2602⟩,⟨Z3725,(R (R Z7594 u28 28) u47 47),Z3725,Z3725⟩⟩,⟨⟨Z787,(R Z5120 u84 84),Z787,Z787⟩,⟨Z1757,Z6116,Z1757,Z1757⟩,⟨(R u57 Z2935 57),(R Z6980 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3884⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4634 u109 109) u117 117),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1077,(R (R Z5336 u90 90) u117 117),Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z6476,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3335,Z7222,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z362 71),(R Z4833 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1256 u27 27),Z5606,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6743,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3547,Z7494,Z3547,Z3547⟩⟩,⟨⟨Z652,Z5005,Z652,Z652⟩,⟨Z1638,(R (R Z5833 u109 109) u117 117),Z1638,Z1638⟩,⟨Z2652,(R Z6844 u28 28),Z2652,Z2652⟩,⟨Z3775,(R Z7648 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5163 u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1850 100),(R Z6196 u28 28),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u121 Z2960 121),(R Z7043 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4030 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33443 ok33443)
