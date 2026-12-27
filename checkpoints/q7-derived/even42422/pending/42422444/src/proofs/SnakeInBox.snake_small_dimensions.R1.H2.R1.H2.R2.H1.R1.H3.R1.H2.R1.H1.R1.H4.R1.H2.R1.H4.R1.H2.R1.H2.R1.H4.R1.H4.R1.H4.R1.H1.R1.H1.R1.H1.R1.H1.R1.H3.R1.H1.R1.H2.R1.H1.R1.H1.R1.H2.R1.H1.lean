import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s29427 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033491552) (lf 155653) (lf 155653)) (node (lf 97318390292645) (lf 1144024264971190312) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223433) (lf 9150539933640156676168) (lf 6510223433) (lf 6510223433)) (node (lf 1144050661371723958) (lf 108864402407486) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1302673) (lf 1117015861950873696) (lf 1302673) (lf 1302673)) (node (lf 65424633159703) (lf 1026915279752085548) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769369) (lf 9150621011627589025888) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522841) (lf 7674755338759085572108) (lf 3522841) (lf 3522841))) (node (node (lf 18143619768341) (lf 1117009263874179096) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691405495) (lf 15301640278) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007363) (lf 1130514567211335702) (lf 15504007363) (lf 15504007363)) (node (lf 3408215) (lf 972886377069330464) (lf 3408215) (lf 3408215))) (node (node (lf 87046201075363972919787536) (lf 954848888681562140) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 47833655337027) (lf 9150449853951027707962) (lf 47833655337027) (lf 47833655337027)) (node (lf 17114718415) (lf 114359142055956) (lf 17114718415) (lf 17114718415)) (node (lf 3506559) (lf 972888576495386698) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597603) (lf 900819990092513334) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488437388) (lf 139646433312808) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 1026930673317609544) (lf 1744981) (lf 1744981)) (node (lf 2089211) (lf 6051198665889813790732) (lf 2089211) (lf 2089211))) (node (node (lf 5436088337) (lf 85769020735512) (lf 5436088337) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 12214517814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961290) (lf 16442884116) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3408169) (lf 101165002129428) (lf 3408169) (lf 3408169))) (node (node (lf 837755303000948874) (lf 136347495776280) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 9371810785588751548574) (lf 126459138850916) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 61029808136231) (lf 1103490771363348516) (lf 61029808136231) (lf 61029808136231)) (node (lf 3514795) (lf 7969885242734605287460) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 1116978477548650524) (lf 1351717) (lf 1351717)) (node (lf 1477229061188665412) (lf 1026922976333479994) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1007735) (lf 118757322850326) (lf 1007735) (lf 1007735)) (lf 126452897726488))) (node (node (node (lf 1105927) (lf 109957203165195) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 7822239236948668891180) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406036) (lf 1144030862041104468) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826975096895) (lf 8781343810401557757964) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10403111059) (lf 704536) (lf 10403111059) (lf 10403111059)) (node (lf 32439015923739) (lf 12483117114) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304989) (lf 16845766704) (lf 15101304989) (lf 15101304989)) (node (lf 3424567) (lf 747680004065984534) (lf 3424567) (lf 3424567))) (node (node (lf 121506572230797) (lf 109961632350236) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115490054320) (lf 864791190053584950) (lf 106115490054320) (lf 106115490054320)) (node (lf 1892553) (lf 1130534360165761072) (lf 1892553) (lf 1892553)) (node (lf 3285391) (lf 855785096081817648) (lf 3285391) (lf 3285391))) (node (node (lf 100617059360931) (lf 1026915279751708712) (lf 100617059360931) (lf 100617059360931)) (node (lf 13624688778) (lf 8412616123096857378880) (lf 13624688778) (lf 13624688778)) (node (lf 2023635) (lf 13556596768) (lf 2023635) (lf 2023635)) (lf 109960223064104))) (node (node (node (lf 1155085) (lf 123151745466379) (lf 1155085) (lf 1155085)) (node (lf 106114751766673) (lf 900814489246040108) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882133) (lf 1117019159478976598) (lf 66526426882133) (lf 66526426882133)) (node (lf 3547567) (lf 7305676342096147333132) (lf 3547567) (lf 3547567))) (node (node (lf 116558232961156) (lf 105558888153112) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227823600260169882) (lf 123158724870216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287299617) (lf 2056286) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408201) (lf 855768595756744730) (lf 3408201) (lf 3408201))) (node (node (lf 6375596059) (lf 864776896133988380) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 1008906378532274230) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315742821) (lf 96766418878476) (lf 7315742821) (lf 7315742821)) (node (lf 3506553) (lf 972888582535184458) (lf 3506553) (lf 3506553))) (node (node (lf 102816082665643) (lf 17046683688) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 1026926274868363328) (lf 5436465223) (lf 5436465223)) (node (lf 8523817079) (lf 12349423658) (lf 8523817079) (lf 8523817079)) (lf 12214919222)))) (node (node (node (node (lf 1138821) (lf 15301959780) (lf 1138821) (lf 1138821)) (node (lf 95119232770189) (lf 1035944469373550632) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206729) (lf 109958277021768) (lf 15101206729) (lf 15101206729)) (node (lf 1693419988264583256) (lf 13154107460) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433739) (lf 1117019160754192486) (lf 1433739) (lf 1433739)) (node (lf 11437512780695877238806) (lf 1008900881645305900) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762026697) (lf 9372063005305799114848) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293467) (lf 6493929535256949604372) (lf 3293467) (lf 3293467))) (node (node (lf 1261056275853262868) (lf 125351037157400) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115691372719) (lf 17046683734) (lf 106115691372719) (lf 106115691372719)) (node (lf 13134604257418382426180) (lf 1130534358420930582) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391835) (lf 6272640672762163413028) (lf 3391835) (lf 3391835))) (node (node (lf 2885984291) (lf 954848890023739420) (lf 2885984291) (lf 2885984291)) (node (lf 113812943986883) (lf 8265042167208377647162) (lf 113812943986883) (lf 113812943986883)) (node (lf 16040960209) (lf 84672461881366) (lf 16040960209) (lf 16040960209)) (lf 9060024344))) (node (node (node (lf 2483134469) (lf 102263910252602) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 105564659515436) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400518164) (lf 9371981927318366765128) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1711434936395595868) (lf 7969660049559096819724) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14027202705) (lf 123151745089560) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651826838) (lf 126456051843126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 16845553686) (lf 1810525) (lf 1810525)) (node (lf 3195179) (lf 972858889278324756) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236557) (lf 819740897712603164) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 15435907174) (lf 1581121) (lf 1581121)) (node (lf 13208400242012120989734) (lf 1130500274633703462) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3457381) (lf 7969759143044550311974) (lf 3457381) (lf 3457381))) (node (node (lf 125905692565667) (lf 1008892085552283676) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311039013063) (lf 8486511182484352008250) (lf 119311039013063) (lf 119311039013063)) (node (lf 1007715) (lf 12349292570) (lf 1007715) (lf 1007715)) (lf 10469212171))) (node (node (node (lf 1237127) (lf 1117002668079775816) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 837764094462738476) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 9150621005030519259220) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544902398014) (lf 855760899175350284) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14161240211) (lf 15435874328) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 116561118134336) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701915) (lf 16845881406) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506491) (lf 7969732112650693017622) (lf 3506491) (lf 3506491))) (node (node (lf 990878240020267148) (lf 123155772080156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033746499) (lf 900819987072614454) (lf 5033746499) (lf 5033746499)) (node (lf 16711983305) (lf 1130514570432561222) (lf 16711983305) (lf 16711983305)) (node (lf 3359091) (lf 7969885249331675054128) (lf 3359091) (lf 3359091))) (node (node (lf 1035923583015338118) (lf 12214255656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6241738821) (lf 9371846814931498893376) (lf 6241738821) (lf 6241738821)) (node (lf 2056371) (lf 93469494558756) (lf 2056371) (lf 2056371)) (lf 9329000488))) (node (node (node (lf 95118293049477) (lf 139647037456470) (lf 95118293049477) (lf 95118293049477)) (node (lf 864788446912544912) (lf 9371846803936382615596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348761) (lf 1026943867054456922) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293453) (lf 765688908775505932) (lf 3293453) (lf 3293453))) (node (node (lf 30238247673875) (lf 1116998268757737496) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953559213) (lf 136352864600136) (lf 12953559213) (lf 12953559213)) (node (lf 123709890961617) (lf 1130496974353940492) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293515) (lf 6272631660065350516762) (lf 3293515) (lf 3293515))) (node (node (lf 10671579287) (lf 864776897476165660) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 1144014369366655030) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693613) (lf 82473304375316) (lf 7315693613) (lf 7315693613)) (node (lf 3375485) (lf 7969903271426765963326) (lf 3375485) (lf 3375485))) (node (node (lf 837765199746654346) (lf 1035927976698888232) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6375989323) (lf 8486511185782886891584) (lf 6375989323) (lf 6375989323)) (node (lf 8523800679) (lf 11409276970) (lf 8523800679) (lf 8523800679)) (lf 12483387450)))) (node (node (node (node (lf 1204359) (lf 1106026) (lf 1204359) (lf 1204359)) (node (lf 130304007577741) (lf 126450683002920) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 1026930672914874440) (lf 1728595) (lf 1728595)) (node (lf 136905775325369) (lf 13288325190) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695879) (lf 774704900767711256) (lf 1695879) (lf 1695879)) (node (lf 101717107957911) (lf 9371972904725949218860) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354476007636) (lf 9372063007504822370404) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211553) (lf 6125012668180596998164) (lf 3211553) (lf 3211553))) (node (node (lf 85231410240267290920763402) (lf 136347495645208) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200686117023) (lf 868442) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789637) (lf 137999044821018) (lf 15369789637) (lf 15369789637)) (node (lf 3162463) (lf 7305703376888051138596) (lf 3162463) (lf 3162463))) (node (node (lf 12013838499) (lf 1008892084881113116) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177416278150) (lf 9371846811632964010042) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040730801) (lf 93468555034646) (lf 16040730801) (lf 16040730801)) (lf 1138712))) (node (node (node (lf 4630814725) (lf 105562176667712) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 11543461932) (lf 7449468971) (lf 7449468971)) (node (lf 121510330785989) (lf 116554273046612) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007277) (lf 6493947545257412608012) (lf 2007277) (lf 2007277))) (node (node (lf 1812111379) (lf 1035922479140667416) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 105565599039546) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869853) (lf 2056224) (lf 6241869853) (lf 6241869853)) (node (lf 3391789) (lf 6494001592850987663380) (lf 3391789) (lf 3391789))) (node (node (lf 51129505521677) (lf 1116978477548240924) (lf 51129505521677) (lf 51129505521677)) (node (lf 175926222913568) (lf 17046683754) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040911015) (lf 1130512369530224682) (lf 16040911015) (lf 16040911015)) (node (lf 3408231) (lf 7969849215037097885734) (lf 3408231) (lf 3408231))) (node (node (lf 125355399856260) (lf 1026906484061798428) (lf 125355399856260) (lf 125355399856260)) (node (lf 972891882211819716) (lf 1026922976736215098) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 679987) (lf 10335535130) (lf 679987) (lf 679987)) (lf 1008892087498440732))) (node (node (node (lf 106507) (lf 116557292978260) (lf 106507) (lf 106507)) (node (lf 26941055115281) (lf 837764095804915756) (lf 26941055115281) (lf 26941055115281)) (node (lf 47834326425623) (lf 123151745499222) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204511707326) (lf 972854491231813644) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 83418980732527781374738436) (lf 837769590141796376) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911276715) (lf 125357211287616) (lf 105015911276715) (lf 105015911276715)) (node (lf 105784551419033653416149022) (lf 13288562758) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375425) (lf 972878684648833046) (lf 3375425) (lf 3375425))) (node (node (lf 990895282651824268) (lf 136349911810076) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 13624713411) (lf 900819988146356278) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801099) (lf 1130534361910591562) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506547) (lf 104465953439806) (lf 3506547) (lf 3506547))) (node (node (lf 26940786663461) (lf 14227767336) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315480589) (lf 9150539929242110165056) (lf 7315480589) (lf 7315480589)) (node (lf 9224480056518695862450) (lf 118758262374436) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 11543085067))) (node (node (node (lf 774704907479523466) (lf 9060565082) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12282388643) (lf 9150539918246993887276) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 1035953265466703962) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260687) (lf 882806691430170636) (lf 3260687) (lf 3260687))) (node (node (lf 84023517438318590189256710) (lf 1008916274136809496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 123159530176596) (lf 1564735) (lf 1564735)) (node (lf 15101264080) (lf 972858891627593748) (lf 15101264080) (lf 15101264080)) (node (lf 3178833) (lf 7969849208440028119066) (lf 3178833) (lf 3178833))) (node (node (lf 35736342732825) (lf 900805693153017884) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377182341) (lf 8486511180285328752694) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676909) (lf 91269397528596) (lf 15906676909) (lf 15906676909)) (node (lf 3473789) (lf 8781587035567761784900) (lf 3473789) (lf 3473789))) (node (node (lf 26941055131685) (lf 1008911876090232872) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1035933474525855808) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 12752191550) (lf 7986798647) (lf 7986798647)) (lf 14228185172)))) (node (node (node (node (lf 1335435) (lf 16643981323) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486564) (lf 136347495645224) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151123) (lf 8486511190180933402696) (lf 5839151123) (lf 5839151123)) (node (lf 1040507) (lf 118761215164496) (lf 1040507) (lf 1040507))) (node (node (lf 7600842271574581133446) (lf 85767946993688) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669463) (lf 102266795671606) (lf 135802102669463) (lf 135802102669463)) (node (lf 52233044189259) (lf 2056309) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211559) (lf 7305604288900155785236) (lf 3211559) (lf 3211559))) (node (node (lf 102814874558611) (lf 1117015860944044056) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200551833775) (lf 126458870415456) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369543845) (lf 16845094944) (lf 15369543845) (lf 15369543845)) (node (lf 3342687) (lf 909828290805055524) (lf 3342687) (lf 3342687))) (node (node (lf 15235080355) (lf 1008892084881145884) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964805) (lf 9150539925943575281722) (lf 48933166964805) (lf 48933166964805)) (node (lf 1712305) (lf 107762206408726) (lf 1712305) (lf 1712305)) (lf 116553869885451))) (node (node (node (lf 11074183301) (lf 1116998269764829248) (lf 11074183301) (lf 11074183301)) (node (lf 11879702699) (lf 11543593004) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237781) (lf 1144030862041071700) (lf 121510599237781) (lf 121510599237781)) (node (lf 1941693) (lf 7305604284502109274124) (lf 1941693) (lf 1941693))) (node (node (lf 10134659219) (lf 12482723864) (lf 10134659219) (lf 10134659219)) (node (lf 16644571321) (lf 12482986042) (lf 16644571321) (lf 16644571321)) (node (lf 761941) (lf 16845684774) (lf 761941) (lf 761941)) (node (lf 3244337) (lf 792714904586289172) (lf 3244337) (lf 3244337))) (node (node (lf 86322065875085) (lf 9150359765465805717532) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194305118384) (lf 837769592289312822) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870067985174806694) (lf 1130507971886301232) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391851) (lf 855785095679164458) (lf 3391851) (lf 3391851))) (node (node (lf 56628540153895) (lf 1144000075715657756) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979639883) (lf 7822320312737077985344) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007267) (lf 1507360) (lf 2007267) (lf 2007267)) (lf 94567328481320))) (node (node (node (lf 1155211) (lf 116555346771979) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681310224) (lf 8486367059599694495788) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511432038939215151126) (lf 1026943867054456918) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3252619) (lf 8781388846397831544844) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670533) (lf 864793387331960856) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150620029098) (lf 139650862661696) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690051105) (lf 16846028880) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522881) (lf 7969903249436533407766) (lf 3522881) (lf 3522881))) (node (node (lf 4228128799) (lf 8486322014807327686684) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 8265096208204882935862) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133265261609002) (lf 9395503116) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3408249) (lf 972885284000301124) (lf 3408249) (lf 3408249))) (node (node (lf 1400875) (lf 15301640232) (lf 1400875) (lf 1400875)) (node (lf 12249124504285399777292) (lf 105560230510656) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2040053) (lf 108862791794726) (lf 2040053) (lf 2040053)) (lf 1008900883591462956))) (node (node (node (lf 385055) (lf 139647305891930) (lf 385055) (lf 385055)) (node (lf 837769598262853778) (lf 1035922479141011500) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972287513) (lf 139646433312858) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227925) (lf 972878683977744396) (lf 3227925) (lf 3227925))) (node (node (lf 86871553228934) (lf 1144024264971190296) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823216705591) (lf 136353669906516) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181492323) (lf 1130494776001740822) (lf 7181492323) (lf 7181492323)) (node (lf 3473749) (lf 108863999754272) (lf 3473749) (lf 3473749))) (node (node (lf 53330676293657) (lf 8486403079600620503068) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670170696942895236) (lf 1116992771199942710) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13503584176538449985582) (lf 104463537258516) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3383707) (lf 972886377472131142) (lf 3383707) (lf 3383707))) (node (node (lf 11068532859376786292772) (lf 1008916274136809512) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893198023) (lf 954873077937373256) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 13960151120) (lf 16712130743) (lf 16712130743)) (lf 1138774))))) (node (node (node (node (node (lf 286739) (lf 15033524320) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 116554004594728) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502259728) (lf 9371900862525073948744) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 108864805060676) (lf 2039929) (lf 2039929))) (node (node (lf 1433745) (lf 1144037459110920203) (lf 1433745) (lf 1433745)) (node (lf 11437260579116744491030) (lf 1035922479141044268) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426767385) (lf 9371981940512506298464) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162395) (lf 909804096851623948) (lf 3162395) (lf 3162395))) (node (node (lf 48929945346069) (lf 1144030862041055256) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691405487) (lf 15435874390) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007331) (lf 1130517865746268182) (lf 15504007331) (lf 15504007331)) (node (lf 3424599) (lf 972888576092618784) (lf 3424599) (lf 3424599))) (node (node (lf 87046201075363972785569808) (lf 954848888949997596) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 56630687899719) (lf 7822320309438543102010) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114718383) (lf 118757188632596) (lf 17114718383) (lf 17114718383)) (node (lf 3539327) (lf 1071971067906211920) (lf 3539327) (lf 3539327)))) (node (node (node (lf 7158066364012550996100) (lf 100064618528822) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 1144050653250650152) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 9150611991234194735176) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056379) (lf 828743704692031500) (lf 2056379) (lf 2056379))) (node (node (lf 5436219409) (lf 1144000075715018776) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 12214550582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 9933119508) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3424553) (lf 855765297221861396) (lf 3424553) (lf 3424553))) (node (node (lf 837756402512576650) (lf 139646433312792) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9371810785588751483038) (lf 15301689444) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13208400242012121219142) (lf 1130514568150859812) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375461) (lf 936838888755429412) (lf 3375461) (lf 3375461))) (node (node (lf 55528357437477) (lf 1144000075715526684) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477229061658452038) (lf 102261695660090) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 974947) (lf 10067099670) (lf 974947) (lf 974947)) (lf 136348502523928))) (node (node (node (lf 188423) (lf 1008916276754251848) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 8412535047308448284716) (lf 12819226795) (lf 12819226795)) (node (lf 9002984002601856041108) (lf 9150593983432754987092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826438225983) (lf 738667307118886924) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013723795) (lf 737304) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 136351925076026) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832803997) (lf 2007224) (lf 14832803997) (lf 14832803997)) (node (lf 3522871) (lf 101165136347158) (lf 3522871) (lf 3522871))) (node (node (lf 103914386137229) (lf 116558702215196) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 9150449851752004452406) (lf 1597507) (lf 1597507)) (node (lf 16711999689) (lf 138001461477438) (lf 16711999689) (lf 16711999689)) (node (lf 3309935) (lf 972878686393663536) (lf 3309935) (lf 3309935))) (node (node (lf 127005875298467) (lf 1035922479140667432) (lf 127005875298467) (lf 127005875298467)) (node (lf 113263322349706) (lf 8486403099391829803072) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023603) (lf 13959299104) (lf 2023603) (lf 2023603)) (lf 9060401192))) (node (node (node (lf 3020136461) (lf 126452897726550) (lf 3020136461) (lf 3020136461)) (node (lf 12953460909) (lf 8265042159511796252716) (lf 12953460909) (lf 12953460909)) (node (lf 48934106603545) (lf 1144040757645852758) (lf 48934106603545) (lf 48934106603545)) (node (lf 3383707) (lf 7453250294686092181516) (lf 3383707) (lf 3383707))) (node (node (lf 954848892909928580) (lf 1008911876090232856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559227) (lf 125357748158536) (lf 12953559227) (lf 12953559227)) (node (lf 12986944728738600517712) (lf 16846274670) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457353) (lf 882790193923620890) (lf 3457353) (lf 3457353))) (node (node (lf 4228112407) (lf 864776896402423836) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 1026920777310191670) (lf 1613893) (lf 1613893)) (node (lf 893035) (lf 12349177868) (lf 893035) (lf 893035)) (node (lf 3539321) (lf 118759604600920) (lf 3539321) (lf 3539321))) (node (node (lf 102815948431523) (lf 837769590141796392) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 105560230543424) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 108863060230186) (lf 8121147495) (lf 8121147495)) (lf 12214951990)))) (node (node (node (node (lf 1204357) (lf 15436144742) (lf 1204357) (lf 1204357)) (node (lf 130303739125901) (lf 1117009263874179112) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399313) (lf 1117002666804428872) (lf 14027399313) (lf 14027399313)) (node (lf 206716307144792) (lf 111063962566726) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1695883) (lf 136348770959466) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503480342) (lf 9150593961442522431532) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136904298930377) (lf 9371981942711529554020) (lf 136904298930377) (lf 136904298930377)) (node (lf 3375389) (lf 7969669061156398088212) (lf 3375389) (lf 3375389))) (node (node (lf 1261056276323049494) (lf 136347495612440) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 106115691372703) (lf 15033172058) (lf 106115691372703) (lf 106115691372703)) (node (lf 13134604257418382426148) (lf 137999044313114) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3440987) (lf 828755800930730020) (lf 3440987) (lf 3440987))) (node (node (lf 2886000675) (lf 9150539909450900865052) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 8486403096093294919738) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040960177) (lf 10066591766) (lf 16040960177) (lf 16040960177)) (lf 2684551179))) (node (node (node (lf 4630618117) (lf 102263910383674) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 109962706092076) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237843) (lf 1117002666804592712) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056429) (lf 6272568601973985820684) (lf 2056429) (lf 2056429))) (node (node (lf 114361021636748) (lf 11543085080) (lf 114361021636748) (lf 114361021636748)) (node (lf 9076653868811560468630) (lf 12214681654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 16442933274) (lf 6510321755) (lf 6510321755)) (node (lf 3244331) (lf 7231862348601457147924) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 864776894657396764) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 136354877866086) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007367) (lf 1130512369261789222) (lf 15504007367) (lf 15504007367)) (node (lf 3506533) (lf 855785095410728998) (lf 3506533) (lf 3506533))) (node (node (lf 125905692565637) (lf 9150593952646429409308) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399367) (lf 1008908578226700346) (lf 14027399367) (lf 14027399367)) (node (lf 1007699) (lf 104463939911706) (lf 1007699) (lf 1007699)) (lf 10470121500))) (node (node (node (lf 1368199) (lf 1144024265575612488) (lf 1368199) (lf 1368199)) (node (lf 16040583343) (lf 837764094731173932) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 1117009263874359380) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204511772910) (lf 882782497342226444) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1220629) (lf 868376) (lf 1220629) (lf 1220629)) (node (lf 105016045559979) (lf 12885606464) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701911) (lf 16845930564) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277119) (lf 7305658333195195957270) (lf 3277119) (lf 3277119))) (node (node (lf 990895282651873428) (lf 125354795368476) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5570650179) (lf 8265042165009354391606) (lf 5570650179) (lf 5570650179)) (node (lf 2040009) (lf 1130517868967493702) (lf 2040009) (lf 2040009)) (node (lf 3391859) (lf 972874282844225584) (lf 3391859) (lf 3391859))) (node (node (lf 1035927981061849222) (lf 12482723880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315480645) (lf 954868679890862144) (lf 7315480645) (lf 7315480645)) (node (lf 1859795) (lf 12349374500) (lf 1859795) (lf 1859795)) (lf 136348502523944))) (node (node (node (lf 6346382602072256233604) (lf 139646433148939) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 954857684774584364) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 123152416637018) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 8781415867995595816972) (lf 3162383) (lf 3162383))) (node (node (lf 30238650343447) (lf 1144019866924613656) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559197) (lf 139651399532616) (lf 12953559197) (lf 12953559197)) (node (lf 123709823844560) (lf 1130500272888872972) (lf 123709823844560) (lf 123709823844560)) (node (lf 3375437) (lf 6493992588950267789338) (lf 3375437) (lf 3375437))) (node (node (lf 12819095707) (lf 9150449837458353291292) (lf 12819095707) (lf 12819095707)) (node (lf 6778691653) (lf 1026920777310224438) (lf 6778691653) (lf 6778691653)) (node (lf 892973) (lf 84672327663636) (lf 892973) (lf 892973)) (node (lf 3391869) (lf 972881979425620030) (lf 3391869) (lf 3391869))) (node (node (lf 837764100167843978) (lf 864793387331960872) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731147) (lf 1008911876761583680) (lf 7449731147) (lf 7449731147)) (node (lf 8523800663) (lf 12349472816) (lf 8523800663) (lf 8523800663)) (lf 12886007872)))) (node (node (node (node (lf 1335431) (lf 868363) (lf 1335431) (lf 1335431)) (node (lf 103915460010125) (lf 7114244136) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 109958277054536) (lf 5839167571) (lf 5839167571)) (node (lf 16711884985) (lf 130855172161606) (lf 16711884985) (lf 16711884985))) (node (node (lf 1433759) (lf 10469212184) (lf 1433759) (lf 1433759)) (node (lf 105015777091751) (lf 1116987273641803820) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354006204616) (lf 1144040757645885542) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244321) (lf 828747003763834900) (lf 3244321) (lf 3244321))) (node (node (lf 85232590831888008332066826) (lf 139646433181720) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551866551) (lf 16643981402) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789605) (lf 138000118136864) (lf 15369789605) (lf 15369789605)) (node (lf 3211615) (lf 7969786163542802956324) (lf 3211615) (lf 3211615))) (node (node (lf 15235063971) (lf 85769021210652) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 8265096210403906191418) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941713) (lf 96767089967126) (lf 1941713) (lf 1941713)) (lf 109960223064088))) (node (node (node (lf 10000375941) (lf 105558888153099) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 123156845821996) (lf 4228243495) (lf 4228243495)) (node (lf 121510330785941) (lf 1008922871206690900) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007261) (lf 828747003226963980) (lf 2007261) (lf 2007261))) (node (node (lf 5570207763) (lf 1116987273641295896) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261814) (lf 109963645616186) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321749) (lf 16443015204) (lf 6510321749) (lf 6510321749)) (node (lf 3522861) (lf 8781397857995132813332) (lf 3522861) (lf 3522861))) (node (node (lf 10478164982626875817996) (lf 94568469331996) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691421881) (lf 139654620758136) (lf 106115691421881) (lf 106115691421881)) (node (lf 16577781959) (lf 1130514568553513002) (lf 16577781959) (lf 16577781959)) (node (lf 3424615) (lf 7453367402570055188518) (lf 3424615) (lf 3424615))) (node (node (lf 1026915284114751620) (lf 9371972895929856196636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 1116994970223198266) (lf 1663051) (lf 1663051)) (node (lf 111830139851395718072385586) (lf 11006148640) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1116978478823964700))) (node (node (node (lf 221195) (lf 116554273030155) (lf 221195) (lf 221195)) (node (lf 91880723694654925561987088) (lf 864785692495446060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641372183) (lf 125351037190230) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 828752500785184780) (lf 3187075) (lf 3187075))) (node (node (lf 10182981046450943836164) (lf 864791188308672536) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015911276699) (lf 126456722931776) (lf 105015911276699) (lf 105015911276699)) (node (lf 105785658228184424664121374) (lf 16845946950) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408193) (lf 101165136855062) (lf 3408193) (lf 3408193))) (node (node (lf 1302559) (lf 139648446742556) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 9150485880549023481910) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 81373255860236) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539315) (lf 891820490707484740) (lf 3539315) (lf 3539315))) (node (node (lf 162730472685604) (lf 704552) (lf 162730472685604) (lf 162730472685604)) (node (lf 7315529797) (lf 105559156768832) (lf 7315529797) (lf 7315529797)) (node (lf 991349) (lf 96768163708966) (lf 991349) (lf 991349)) (lf 11543863340))) (node (node (node (lf 774704907278172292) (lf 136348502523994) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388627) (lf 9371900847131911159852) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 125351439925338) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293455) (lf 891813890684928012) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546408279848181766) (lf 1026930672914726936) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35738356244535) (lf 125358553464916) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709823844560) (lf 1130488178931875862) (lf 123709823844560) (lf 123709823844560)) (node (lf 3375445) (lf 101166075904032) (lf 3375445) (lf 3375445))) (node (node (lf 53328528777241) (lf 900805693421453340) (lf 53328528777241) (lf 53328528777241)) (node (lf 1026937276696404162) (lf 8486529194683838267446) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1957999) (lf 93468420816916) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 8781623064364780814404) (lf 3506557) (lf 3506557))) (node (node (lf 26941055131661) (lf 954873077803057192) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 1116998268758081600) (lf 14027448523) (lf 14027448523)) (node (lf 7986667575) (lf 13154844740) (lf 7986667575) (lf 7986667575)) (lf 14227767307)))) (node (node (node (node (lf 1597579) (lf 16644137080) (lf 1597579) (lf 1597579)) (node (lf 8707655931444491223180) (lf 1035951066443415592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916739) (lf 1008916274808094792) (lf 14295916739) (lf 14295916739)) (node (lf 1007723) (lf 13959413840) (lf 1007723) (lf 1007723))) (node (node (lf 2214731789) (lf 1008892084880637976) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841255) (lf 105565330604086) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905995) (lf 137998776573974) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227943) (lf 7969687075554907602964) (lf 3227943) (lf 3227943))) (node (node (lf 6862900449933387776138) (lf 1144037459110920216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200551833759) (lf 15033253984) (lf 140200551833759) (lf 140200551833759)) (node (lf 9003074083391570215076) (lf 1130496975964553252) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408225) (lf 972878685588357156) (lf 3408225) (lf 3408225))) (node (node (lf 12013887651) (lf 1026906483659063324) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852103) (lf 1116994970223034426) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857723101360) (lf 108861718052886) (lf 130857723101360) (lf 130857723101360)) (lf 9060401176))) (node (node (node (lf 13221666949) (lf 1144019867529101376) (lf 13221666949) (lf 13221666949)) (node (lf 11879702695) (lf 136350985551916) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 1008922871206723668) (lf 119311307415701) (lf 119311307415701)) (node (lf 1810621) (lf 7453178237092054122508) (lf 1810621) (lf 1810621))) (node (node (lf 10403094675) (lf 12885426200) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 123157785346106) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 16443064362) (lf 6241820701) (lf 6241820701)) (node (lf 3309873) (lf 7969885233938512265236) (lf 3309873) (lf 3309873))) (node (node (lf 103914386186389) (lf 100066027552796) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115624304824) (lf 9150422830154240180278) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892581) (lf 1130512369932877872) (lf 1892581) (lf 1892581)) (node (lf 3441003) (lf 972878685991010346) (lf 3441003) (lf 3441003))) (node (node (lf 88858040197222780681601030) (lf 9372062967922403770396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 900825484362317888) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007219) (lf 12751192096) (lf 2007219) (lf 2007219)) (lf 1105960))) (node (node (node (lf 1269899) (lf 1144030862041055243) (lf 1269899) (lf 1269899)) (node (lf 106114751783085) (lf 864785693569187884) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 1117015860944044118) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 747674510265991180) (lf 3318163) (lf 3318163))) (node (node (lf 85771907383428) (lf 1144016568389681176) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029082) (lf 116561655005256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690018385) (lf 16443441240) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 7969930271034297679894) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 9150404801462079504412) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 8486457137089800208438) (lf 15235342531) (lf 15235342531)) (node (lf 109412288167125515646877738) (lf 90169349013516) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424633) (lf 909835988728627270) (lf 3424633) (lf 3424633))) (node (node (lf 32438747504683) (lf 15435874344) (lf 32438747504683) (lf 32438747504683)) (node (lf 12249124504285802430476) (lf 1116998268757917760) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 2007269) (lf 114360350015526) (lf 2007269) (lf 2007269)) (lf 1008900880973791243))) (node (node (node (lf 81605370723245044590002182) (lf 1026943867054456843) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 94565114232876) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 1144050653250650202) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227927) (lf 7453340366678639755276) (lf 3227927) (lf 3227927))) (node (node (lf 100065692762246) (lf 116554004594712) (lf 100065692762246) (lf 100065692762246)) (node (lf 69823216705583) (lf 139652204838996) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504023779) (lf 1130496975025029142) (lf 15504023779) (lf 15504023779)) (node (lf 3490133) (lf 12348801056) (lf 3490133) (lf 3490133))) (node (node (lf 87045020344130017658339344) (lf 900805694495195164) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1026937276495052932) (lf 7379562422871689527354) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114718439) (lf 107762072190996) (lf 17114718439) (lf 17114718439)) (node (lf 3408255) (lf 8781623065464292442182) (lf 3408255) (lf 3408255))) (node (node (lf 11068532859376786292748) (lf 1026930672914726952) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040714443) (lf 8265096218100487585864) (lf 16040714443) (lf 16040714443)) (node (lf 17114783975) (lf 14497022040) (lf 17114783975) (lf 17114783975)) (lf 1106010))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 15301927012) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577771) (lf 1008922871206674472) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448521) (lf 1008916274136924232) (lf 14027448521) (lf 14027448521)) (node (lf 1693419988264583256) (lf 114362363281476) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695889) (lf 125351439925259) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578662) (lf 94565114265644) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709622493385) (lf 1117015860944126048) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195163) (lf 8781559983183671934988) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233367) (lf 6040502296) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691405471) (lf 868438) (lf 106115691405471) (lf 106115691405471)) (node (lf 1035953273856082082) (lf 1130522263792844822) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490135) (lf 111056983244832) (lf 3490135) (lf 3490135))) (node (node (lf 1335331) (lf 8265096193911231774748) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 900822185827434554) (lf 56630687883331) (lf 56630687883331)) (node (lf 1144045712428351662) (lf 9932881940) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 9060024331))) (node (node (node (lf 1089541) (lf 1144014369970962486) (lf 1089541) (lf 1089541)) (node (lf 3288719403) (lf 100067101294636) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632852) (lf 9371972920119112007752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007725) (lf 7010429357724455305228) (lf 1007725) (lf 1007725))) (node (node (lf 11879456909) (lf 327704) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 123157516910646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 16845537300) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3457321) (lf 882786895388737556) (lf 3457321) (lf 3457321))) (node (node (lf 1286173) (lf 1144050653250650136) (lf 1286173) (lf 1286173)) (node (lf 9371810785588483047582) (lf 136354743648356) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 13208400242012121219110) (lf 134701181026340) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391845) (lf 972867685774458916) (lf 3391845) (lf 3391845))) (node (node (lf 88255274378863047984037892) (lf 8412724189696705167388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1477229061658452036) (lf 1116994970223067194) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 974931) (lf 10335027226) (lf 974931) (lf 974931)) (lf 139647037456408))) (node (node (node (lf 319495) (lf 1035937874518523976) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 7084387488397454164012) (lf 16040452267) (lf 16040452267)) (node (lf 9003002017000365523092) (lf 9371954912317672259668) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902529118) (lf 765688905285763084) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161207443) (lf 15033171992) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 139650460008506) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123160135106716) (lf 2056376) (lf 123160135106716) (lf 123160135106716)) (node (lf 3359035) (lf 972859988789952534) (lf 3359035) (lf 3359035))) (node (node (lf 121506572181645) (lf 10469687324) (lf 121506572181645) (lf 121506572181645)) (node (lf 4765294659) (lf 7822320307239519846454) (lf 4765294659) (lf 4765294659)) (node (lf 2040037) (lf 134704671424600) (lf 2040037) (lf 2040037)) (node (lf 3342703) (lf 7969849220534656024624) (lf 3342703) (lf 3342703))) (node (node (lf 127005875364007) (lf 94565113888808) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436432453) (lf 900825485704495168) (lf 5436432453) (lf 5436432453)) (node (lf 2056419) (lf 14496235552) (lf 2056419) (lf 2056419)) (lf 123154362794024))) (node (node (node (lf 80999653353768227677749252) (lf 136348502523990) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686289) (lf 900814490588217388) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348809) (lf 136347495776342) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178765) (lf 7674611223571009454092) (lf 3178765) (lf 3178765))) (node (node (lf 116558702747780) (lf 1035933474257109016) (lf 116558702747780) (lf 116558702747780)) (node (lf 12685107373) (lf 126457259802696) (lf 12685107373) (lf 12685107373)) (node (lf 12986944728738600517664) (lf 1130485979237498892) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3490121) (lf 891797393312579610) (lf 3490121) (lf 3490121))) (node (node (lf 6375596055) (lf 8265006121918684200988) (lf 6375596055) (lf 6375596055)) (node (lf 5704851525) (lf 1035927976699150390) (lf 5704851525) (lf 5704851525)) (node (lf 7315742765) (lf 108861046964236) (lf 7315742765) (lf 7315742765)) (node (lf 3187075) (lf 1071975470918910040) (lf 3187075) (lf 3187075))) (node (node (lf 6862972516324592599178) (lf 864791188308672552) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 1144019866924826688) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 111062083518506) (lf 8121147479) (lf 8121147479)) (lf 12483354682)))) (node (node (node (node (lf 1335429) (lf 15435874315) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 1144030862041055272) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206673) (lf 1144024264971305032) (lf 15101206673) (lf 15101206673)) (node (lf 16712130777) (lf 114362497499206) (lf 16712130777) (lf 16712130777))) (node (node (lf 1302663) (lf 139646433312779) (lf 1302663) (lf 1302663)) (node (lf 105015777091763) (lf 1026915280154820652) (lf 105015777091763) (lf 105015777091763)) (node (lf 1117015867454554312) (lf 1117018059967381604) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3522845) (lf 675621314274443284) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 139646433148952) (lf 1269787) (lf 1269787)) (node (lf 140200686117047) (lf 15301640282) (lf 140200686117047) (lf 140200686117047)) (node (lf 107598678076771388835266596) (lf 1130496975293464602) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473755) (lf 7305676355290286866468) (lf 3473755) (lf 3473755))) (node (node (lf 11208532131) (lf 9371900838335818137628) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 900822187169611834) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958097) (lf 90170020102166) (lf 1958097) (lf 1958097)) (lf 94560952975371))) (node (node (node (lf 2483200005) (lf 1116994971498381370) (lf 2483200005) (lf 2483200005)) (node (lf 3154468903) (lf 116559775957036) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 1144024264971468872) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056413) (lf 6051225687487578062860) (lf 2056413) (lf 2056413))) (node (node (lf 1204243) (lf 837764092583575576) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 136351656640566) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869909) (lf 16845586458) (lf 6241869909) (lf 6241869909)) (node (lf 3309867) (lf 7674584206371291693076) (lf 3309867) (lf 3309867))) (node (node (lf 18143888187405) (lf 900805692213231644) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028272) (lf 139653412798566) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007335) (lf 1130500274902138922) (lf 15504007335) (lf 15504007335)) (node (lf 3539301) (lf 972878685722574886) (lf 3539301) (lf 3539301))) (node (node (lf 94569074278532) (lf 9371954881531346681884) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270279) (lf 9150593969139103825978) (lf 14564270279) (lf 14564270279)) (node (lf 811091) (lf 108861986488346) (lf 811091) (lf 811091)) (lf 954848892238331932))) (node (node (node (lf 1630343) (lf 116557292945492) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 8264979109117012951084) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1144030862041235540) (lf 48934106488855) (lf 48934106488855)) (node (lf 1148555360443678910) (lf 891789696731185164) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 46731190542357) (lf 16643981336) (lf 46731190542357) (lf 46731190542357)) (node (lf 105016045559963) (lf 12885639232) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451415) (lf 13288513606) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309887) (lf 7453232285785140805654) (lf 3309887) (lf 3309887))) (node (node (lf 990895282651873420) (lf 126454307012636) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 6644392003) (lf 8412616117599299239990) (lf 6644392003) (lf 6644392003)) (node (lf 136354878750920) (lf 1130534361642156102) (lf 136354878750920) (lf 136354878750920)) (node (lf 3424627) (lf 909831590682116158) (lf 3424627) (lf 3424627))) (node (node (lf 1035927981531652230) (lf 12885426216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5033730061) (lf 8265096213702441074752) (lf 5033730061) (lf 5033730061)) (node (lf 1859763) (lf 108862657576996) (lf 1859763) (lf 1859763)) (lf 136348770959400))) (node (node (node (lf 702640716170477700) (lf 123151745499147) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3959873587) (lf 954857685043019820) (lf 3959873587) (lf 3959873587)) (node (lf 48934106505241) (lf 1117015860944044122) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211535) (lf 7453277316283856453644) (lf 3211535) (lf 3211535))) (node (node (lf 47832447000599) (lf 954873077803057176) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992669) (lf 14227783764) (lf 12684992669) (lf 12684992669)) (node (lf 15101296856) (lf 134702523645972) (lf 15101296856) (lf 15101296856)) (node (lf 3457357) (lf 7969732114849716273178) (lf 3457357) (lf 3457357))) (node (node (lf 12819095703) (lf 9371810766343270563868) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 1144014369366687798) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941733) (lf 9932374036) (lf 1941733) (lf 1941733)) (node (lf 3416479) (lf 8781623061066245931070) (lf 3416479) (lf 3416479))) (node (node (lf 837765199679471754) (lf 900822184887795752) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989319) (lf 9150593972437638709312) (lf 6375989319) (lf 6375989319)) (node (lf 8523800631) (lf 108863462883376) (lf 8523800631) (lf 8523800631)) (lf 12885426187)))) (node (node (node (node (lf 1597575) (lf 1138794) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 136347495612456) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 1117002666804461640) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521802424) (lf 118760812511306) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695903) (lf 900805692213133336) (lf 1695903) (lf 1695903)) (node (lf 105015777091735) (lf 1144008871808679980) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354476007624) (lf 9372063008604333998182) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227941) (lf 7010456383720266088468) (lf 3227941) (lf 3227941))) (node (node (lf 85232590957989897477251082) (lf 1035951066443415576) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200551866543) (lf 17046683738) (lf 140200551866543) (lf 140200551866543)) (node (lf 15906676933) (lf 138000520839200) (lf 15906676933) (lf 15906676933)) (node (lf 3277151) (lf 855785095276511268) (lf 3277151) (lf 3277151))) (node (node (lf 11476983971) (lf 1116978477548617756) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 8412670162993851039802) (lf 1646665) (lf 1646665)) (node (lf 1941681) (lf 12349259798) (lf 1941681) (lf 1941681)) (lf 109960491499544))) (node (node (node (lf 11074117765) (lf 105559156588555) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 125355869110316) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 116555346788436) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007229) (lf 7010456379322219577356) (lf 2007229) (lf 2007229))) (node (node (lf 1812127763) (lf 1144008871808172056) (lf 1812127763) (lf 1812127763)) (node (lf 16644513974) (lf 116560715481146) (lf 16644513974) (lf 16644513974)) (node (lf 794717) (lf 16845668388) (lf 794717) (lf 794717)) (node (lf 3178801) (lf 7969759133148945661972) (lf 3178801) (lf 3178801))) (node (node (lf 10478164980977407000588) (lf 7379472334386467536924) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691389105) (lf 7379535399074901999670) (lf 106115691389105) (lf 106115691389105)) (node (lf 15503777959) (lf 1130517867088445482) (lf 15503777959) (lf 15503777959)) (node (lf 3457383) (lf 7969885243834116915238) (lf 3457383) (lf 3457383))) (node (node (lf 125355869642884) (lf 9371981903129110954012) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107553867) (lf 1144016568390074426) (lf 6107553867) (lf 6107553867)) (node (lf 2023669) (lf 11140382752) (lf 2023669) (lf 2023669)) (lf 1144000076588236828))) (node (node (node (lf 352267) (lf 116557561413716) (lf 352267) (lf 352267)) (node (lf 11215841098488869093392) (lf 8265006130714777223212) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 65426780905495) (lf 7114276950) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 7305649320498383061004) (lf 3195139) (lf 3195139))) (node (node (lf 10182981046451145187332) (lf 900819985864507416) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 105015911211163) (lf 12885770304) (lf 105015911211163) (lf 105015911211163)) (node (lf 105785658228184424395685918) (lf 16845979722) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3440961) (lf 7969876227838769135638) (lf 3440961) (lf 3440961))) (node (node (lf 2214846491) (lf 7379517370382741323804) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 9371846809433940754486) (lf 15235326147) (lf 15235326147)) (node (lf 58830516477995) (lf 82472767504396) (lf 58830516477995) (lf 58830516477995)) (node (lf 3252619) (lf 909834889216999492) (lf 3252619) (lf 3252619))) (node (node (lf 162730942472230) (lf 737320) (lf 162730942472230) (lf 162730942472230)) (node (lf 5436383245) (lf 1008911876090413120) (lf 5436383245) (lf 5436383245)) (node (lf 958565) (lf 12349390886) (lf 958565) (lf 958565)) (lf 94567060389932))) (node (node (node (lf 253969) (lf 136348770959450) (lf 253969) (lf 253969)) (node (lf 12550824099) (lf 94564040491052) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 1144039658134208602) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326223) (lf 909828289194442764) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279781031942) (lf 109958276907032) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956091) (lf 126458065109076) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 137998775877654) (lf 6913040483) (lf 6913040483)) (node (lf 3391829) (lf 909817289648668704) (lf 3391829) (lf 3391829))) (node (node (lf 53330676293661) (lf 8265042150715703230492) (lf 53330676293661) (lf 53330676293661)) (node (lf 954873085387358340) (lf 9371972910223507357750) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 69826438324327) (lf 96766955749396) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539325) (lf 1071964470836445252) (lf 3539325) (lf 3539325))) (node (node (lf 24741897609229) (lf 109956934729768) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 1144019866924957760) (lf 14027448519) (lf 14027448519)) (node (lf 17114800375) (lf 13289062470) (lf 17114800375) (lf 17114800375)) (lf 1106006)))) (node (node (node (node (lf 1335443) (lf 17046757502) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486540) (lf 1144040757645852712) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 9150593976835685220424) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 14496284760) (lf 1007707) (lf 1007707))) (node (node (lf 3288473613) (lf 1026906483658555416) (lf 3288473613) (lf 3288473613)) (node (lf 100617327796375) (lf 109963377180726) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 16845471756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 738671705165398036) (lf 3309863) (lf 3309863))) (node (node (lf 711654513434574986) (lf 1117019159478976536) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 7084410014100092207262) (lf 136354475212896) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1892455) (lf 1130500274499485732) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 101166076379172) (lf 3440993) (lf 3440993))) (node (node (lf 15235113123) (lf 1035913683048022044) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 1144016568389910586) (lf 48933703852101) (lf 48933703852101)) (node (lf 958563) (lf 111060741341206) (lf 958563) (lf 958563)) (lf 9328836632))) (node (node (node (lf 13221798021) (lf 109960223178824) (lf 13221798021) (lf 13221798021)) (node (lf 12819243183) (lf 139649520484396) (lf 12819243183) (lf 12819243183)) (node (lf 121510330671253) (lf 116555346821204) (lf 121510330671253) (lf 121510330671253)) (node (lf 1126034063100707004) (lf 7969687071156861091852) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 12013707411) (lf 13422362648) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 125356808634426) (lf 34638576115755) (lf 34638576115755)) (node (lf 761885) (lf 16845717546) (lf 761885) (lf 761885)) (node (lf 3359031) (lf 7969903248337021779988) (lf 3359031) (lf 3359031))) (node (node (lf 121506572230805) (lf 102265050841116) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115624304816) (lf 7379562420672666271798) (lf 106115624304816) (lf 106115624304816)) (node (lf 16711999717) (lf 1130514568956166192) (lf 16711999717) (lf 16711999717)) (node (lf 3457387) (lf 7969849217236121141290) (lf 3457387) (lf 3457387))) (node (node (lf 88859811084653856798556166) (lf 11543085096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113263322349706) (lf 900825484630753344) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056439) (lf 13153894432) (lf 2056439) (lf 2056439)) (lf 327691))) (node (node (node (lf 1400971) (lf 9060434006) (lf 1400971) (lf 1400971)) (node (lf 11879702701) (lf 9371810775139363586092) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348821) (lf 1144037459110920278) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 828755799320117260) (lf 3449251) (lf 3449251))) (node (node (lf 954848892909928580) (lf 900825483422728216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150619963546) (lf 13422477384) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690018337) (lf 16846094424) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227975) (lf 738675003700281370) (lf 3227975) (lf 3227975))) (node (node (lf 2080595991) (lf 7379535384781250838556) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 954863183674900534) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176132714901618730) (lf 91268860657676) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3449251) (lf 972886383511928902) (lf 3449251) (lf 3449251))) (node (node (lf 58827831877675) (lf 868392) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 1144019866924793920) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 118758396592166) (lf 2007253) (lf 2007253)) (lf 1116987274916986924))) (node (node (node (lf 1187979) (lf 1035951068658057312) (lf 1187979) (lf 1187979)) (node (lf 30239992635415) (lf 1116987273641639980) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 8486529217773582450784) (lf 66526963769417) (lf 66526963769417)) (node (lf 3424537) (lf 7969885229540465754124) (lf 3424537) (lf 3424537))) (node (node (lf 100066162565254) (lf 1008922871206674456) (lf 100066162565254) (lf 100066162565254)) (node (lf 96111964126363120197550110) (lf 737366) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789635) (lf 1130500273559961622) (lf 15369789635) (lf 15369789635)) (node (lf 3539285) (lf 972881979022753824) (lf 3539285) (lf 3539285))) (node (node (lf 87046200935750735069642768) (lf 9150485866255372320796) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026937276696404100) (lf 864793388808405050) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040911055) (lf 108861583835156) (lf 16040911055) (lf 16040911055)) (node (lf 3441023) (lf 1071965570348073030) (lf 3441023) (lf 3441023))) (node (node (lf 11068532857727317475340) (lf 109958276907048) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714439) (lf 8412670170690432434248) (lf 16040714439) (lf 16040714439)) (node (lf 17114783927) (lf 1507422) (lf 17114783927) (lf 17114783927)) (lf 737291))))) (node (node (node (node (node (lf 1106053) (lf 15301640203) (lf 1106053) (lf 1106053)) (node (lf 103915460059301) (lf 1026937269984591912) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206735) (lf 1026930672914841672) (lf 15101206735) (lf 15101206735)) (node (lf 206716307161204) (lf 118760409858116) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302667) (lf 1117019160485757030) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578646) (lf 1116987273641672748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930389) (lf 1144037459111002208) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244315) (lf 1071933684510867468) (lf 3244315) (lf 3244315))) (node (node (lf 48930482233365) (lf 123151745466392) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200686117051) (lf 16643981398) (lf 140200686117051) (lf 140200686117051)) (node (lf 1876069) (lf 137998776385558) (lf 1876069) (lf 1876069)) (node (lf 3359067) (lf 118753564753952) (lf 3359067) (lf 3359067))) (node (node (lf 2617548835) (lf 8486457122796149047324) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 900822186095870010) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958125) (lf 130851816718356) (lf 1958125) (lf 1958125)) (lf 85771235328024))) (node (node (node (lf 1409392645) (lf 102260353220619) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 102266124582956) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726246480931749908) (lf 1035937872572366920) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 7305577262904345001996) (lf 893021) (lf 893021))) (node (node (lf 14026940557) (lf 105557411561496) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 125356540198966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584816600607743361050) (lf 16442900502) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3522857) (lf 891794094777696276) (lf 3522857) (lf 3522857))) (node (node (lf 18143888236565) (lf 10469310492) (lf 18143888236565) (lf 18143888236565)) (node (lf 9371806279240076607646) (lf 139653278580836) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 13208400238163494748198) (lf 1130496976098770982) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424613) (lf 7231889380094826070054) (lf 3424613) (lf 3424613))) (node (node (lf 10773348923200854310916) (lf 8486511165991677591580) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490512069) (lf 1144016568389943354) (lf 13490512069) (lf 13490512069)) (node (lf 974899) (lf 93468823470106) (lf 974899) (lf 974899)) (lf 10470088732))) (node (node (node (lf 581639) (lf 1117002667811340360) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 7379535393577343860780) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834291348) (lf 9150611997831264501844) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884496544902529086) (lf 101164465258508) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013756563) (lf 15301640216) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 109964048269376) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690034775) (lf 16443228222) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391803) (lf 7453223278585886048278) (lf 3391803) (lf 3391803))) (node (node (lf 846763051944411276) (lf 10469720092) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033730115) (lf 900819986804178998) (lf 5033730115) (lf 5033730115)) (node (lf 1876169) (lf 138003206307928) (lf 1876169) (lf 1876169)) (node (lf 3482023) (lf 7969876242132420296752) (lf 3482023) (lf 3482023))) (node (node (lf 819750800901554310) (lf 1144008871808172072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436432397) (lf 9150485886046581620800) (lf 5436432397) (lf 5436432397)) (node (lf 2056403) (lf 770080) (lf 2056403) (lf 2056403)) (lf 123151745089547))) (node (node (node (lf 95118293082253) (lf 136348770959446) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460881) (lf 9150485875051465343020) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769431) (lf 1144050653250650198) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195149) (lf 7969759128750899150860) (lf 3195149) (lf 3195149))) (node (node (lf 1237015) (lf 105560230330392) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 13422641224) (lf 12685107357) (lf 12685107357)) (node (lf 12986944727638820388896) (lf 1130493675819008012) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3195211) (lf 972862187813208090) (lf 3195211) (lf 3195211))) (node (node (lf 6375858207) (lf 8486367050803601473564) (lf 6375858207) (lf 6375858207)) (node (lf 6778593349) (lf 1116992771199778870) (lf 6778593349) (lf 6778593349)) (node (lf 893029) (lf 111060070252556) (lf 893029) (lf 893029)) (node (lf 3219847) (lf 7969885257028256448574) (lf 3219847) (lf 3219847))) (node (node (lf 783720904639398026) (lf 900819985864507432) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 8412724209487914467392) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 118758665027626) (lf 8121147447) (lf 8121147447)) (lf 12482723851)))) (node (node (node (node (lf 1597573) (lf 868359) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 125351037157416) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322158224) (lf 1008916274136957000) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130745) (lf 118760544075846) (lf 16712130745) (lf 16712130745))) (node (node (lf 1433735) (lf 85764591550488) (lf 1433735) (lf 1433735)) (node (lf 101717107957927) (lf 9150611975841031946284) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159866671304) (lf 1144039658134257764) (lf 123159866671304) (lf 123159866671304)) (node (lf 3178785) (lf 6051225691885624573972) (lf 3178785) (lf 3178785))) (node (node (lf 50031738724379) (lf 123151745499160) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117039) (lf 15435874394) (lf 140200686117039) (lf 140200686117039)) (node (lf 13134604257418382180388) (lf 1130500273828397082) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3490139) (lf 7969759141945038684196) (lf 3490139) (lf 3490139))) (node (node (lf 11476967587) (lf 85767947468828) (lf 11476967587) (lf 11476967587)) (node (lf 1035937878814244998) (lf 9150485882748046737466) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958065) (lf 91269531746326) (lf 1958065) (lf 1958065)) (lf 1105944))) (node (node (node (lf 4630683653) (lf 1144016569262653498) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 11543429164) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 9372062992111659581512) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056381) (lf 6272586616372495335436) (lf 2056381) (lf 2056381))) (node (node (lf 1543675923) (lf 94564040146968) (lf 1543675923) (lf 1543675923)) (node (lf 12886417590) (lf 139650191573046) (lf 12886417590) (lf 12886417590)) (node (lf 761947) (lf 2007072) (lf 761947) (lf 761947)) (node (lf 3326251) (lf 7969732111551181389844) (lf 3326251) (lf 3326251))) (node (node (lf 51129505521685) (lf 1008892084880736284) (lf 51129505521685) (lf 51129505521685)) (node (lf 175926223028256) (lf 16643981418) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040911047) (lf 1130507971483648042) (lf 16040911047) (lf 16040911047)) (node (lf 3359079) (lf 101166210596902) (lf 3359079) (lf 3359079))) (node (node (lf 125355869642914) (lf 8486529180390187106332) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564270277) (lf 9371954898024021098554) (lf 14564270277) (lf 14564270277)) (node (lf 811059) (lf 111061009776666) (lf 811059) (lf 811059)) (lf 85771235835932))) (node (node (node (lf 1138699) (lf 116554004594699) (lf 1138699) (lf 1138699)) (node (lf 35737416605737) (lf 8486340038001930223660) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641470487) (lf 9372062998708729348180) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204511772862) (lf 909804095509102604) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 10182728842672787832836) (lf 17046683672) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399583387) (lf 123158187999296) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364451359) (lf 16443293766) (lf 69825364451359) (lf 69825364451359)) (node (lf 3350935) (lf 909828289865531414) (lf 3350935) (lf 3350935))) (node (node (lf 8117414155484147122316) (lf 10469851164) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13356277955) (lf 8486403093894271664182) (lf 13356277955) (lf 13356277955)) (node (lf 59930564976683) (lf 1130517869235929162) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473779) (lf 972881985465417790) (lf 3473779) (lf 3473779))) (node (node (lf 8486322024707295297670) (lf 13422362664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241738765) (lf 954868681233039424) (lf 6241738765) (lf 6241738765)) (node (lf 1728691) (lf 114360215797796) (lf 1728691) (lf 1728691)) (lf 11543830572))) (node (node (node (lf 774698310208405636) (lf 125351037190155) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550856883) (lf 954857686116761644) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882073) (lf 1144037459110920282) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244303) (lf 7969786150348663422988) (lf 3244303) (lf 3244303))) (node (node (lf 84022336846697872777953286) (lf 109956934729752) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864795044787617948) (lf 14227816532) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101296848) (lf 138001058529300) (lf 15101296848) (lf 15101296848)) (node (lf 3490125) (lf 7453250302382673575962) (lf 3490125) (lf 3490125))) (node (node (lf 35736342749209) (lf 7822320292945868685340) (lf 35736342749209) (lf 35736342749209)) (node (lf 125908377215173) (lf 8412724203990356328502) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941677) (lf 90169885884436) (lf 1941677) (lf 1941677)) (node (lf 3441021) (lf 7969930296323065118788) (lf 3441021) (lf 3441021))) (node (node (lf 1417261) (lf 900825483422728232) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1026926275271098432) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 118759067680816) (lf 7986798679) (lf 7986798679)) (lf 13422878792)))) (node (node (node (node (lf 1204363) (lf 16644104312) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 139646433148968) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107619411) (lf 8412724213885960978504) (lf 6107619411) (lf 6107619411)) (node (lf 2056315) (lf 13556760650) (lf 2056315) (lf 2056315))) (node (node (lf 1695919) (lf 85767678558232) (lf 1695919) (lf 1695919)) (node (lf 135802102669479) (lf 9372062976718496792620) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454554312) (lf 1144050653250650218) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162407) (lf 7231817312605183361044) (lf 3162407) (lf 3162407))) (node (node (lf 102815008792731) (lf 123152416636952) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200551866527) (lf 125359358771296) (lf 140200551866527) (lf 140200551866527)) (node (lf 15906676901) (lf 12349038624) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 882806693040783396) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 1144000075715493916) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 8486457139288823463994) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906513073) (lf 104463671476246) (lf 15906513073) (lf 15906513073)) (lf 116557292929048))) (node (node (node (lf 13221601413) (lf 1008911876090232843) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 126455380754476) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237829) (lf 1117009263874195540) (lf 121510599237829) (lf 121510599237829)) (node (lf 1941725) (lf 7231817308207136849932) (lf 1941725) (lf 1941725))) (node (node (lf 3422773267) (lf 12214255640) (lf 3422773267) (lf 3422773267)) (node (lf 136352328261814) (lf 12482953274) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321693) (lf 16443031590) (lf 6510321693) (lf 6510321693)) (node (lf 3211569) (lf 7969786154746709934100) (lf 3211569) (lf 3211569))) (node (node (lf 10478164982626875768844) (lf 774704903854850076) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115557171377) (lf 837769592020877366) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 138000118562858) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359083) (lf 7969786166841337839658) (lf 3359083) (lf 3359083))) (node (node (lf 1368103) (lf 1116978477548781596) (lf 1368103) (lf 1368103)) (node (lf 7181393995) (lf 9372062984415078187066) (lf 7181393995) (lf 7181393995)) (node (lf 2056437) (lf 11811553312) (lf 2056437) (lf 2056437)) (lf 94560953106443))) (node (node (node (lf 614411) (lf 1026937269984591883) (lf 614411) (lf 614411)) (node (lf 11215908654132681342992) (lf 8412580083304722071596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151174) (lf 136347495645270) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3219847) (lf 7969732107153134878732) (lf 3219847) (lf 3219847))) (node (node (lf 117108525670547) (lf 1144014369366392856) (lf 117108525670547) (lf 117108525670547)) (node (lf 102816351084699) (lf 136352327729216) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 16443375696) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 7969885235038023893014) (lf 3506497) (lf 3506497))) (node (node (lf 2214846487) (lf 8264961085922410414108) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 954863182601158710) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133265261609034) (lf 84671790792716) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375481) (lf 936856486981271620) (lf 3375481) (lf 3375481))) (node (node (lf 162730942472228) (lf 15033172008) (lf 162730942472228) (lf 162730942472228)) (node (lf 12249124504285802479684) (lf 1026926274868330560) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 958549) (lf 107763280150566) (lf 958549) (lf 958549)) (lf 94564040146955))) (node (node (node (lf 253959) (lf 139646433181707) (lf 253959) (lf 253959)) (node (lf 12550824083) (lf 1026915279752052780) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 136347495776346) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195157) (lf 936849886958714892) (lf 3195157) (lf 3195157))) (node (node (lf 819742003734659206) (lf 1117002666804314136) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956087) (lf 14227947604) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181475939) (lf 1130493676490096662) (lf 7181475939) (lf 7181475939)) (node (lf 3424597) (lf 90166262005792) (lf 3424597) (lf 3424597))) (node (node (lf 35736342700049) (lf 8412616103305648078876) (lf 35736342700049) (lf 35736342700049)) (node (lf 1026930679425286276) (lf 9150620988537844842550) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13503516619794991923246) (lf 12349243412) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359103) (lf 909835982688829510) (lf 3359103) (lf 3359103))) (node (node (lf 26941055082509) (lf 109957203165224) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 9372062987713613070400) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 13557497930) (lf 16712130791) (lf 16712130791)) (lf 704523)))) (node (node (node (node (lf 1597587) (lf 17046683659) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 136347495776296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 116562394103954) (lf 9371954905720602493000) (lf 116562394103954) (lf 116562394103954)) (node (lf 1007675) (lf 130856380121176) (lf 1007675) (lf 1007675))) (node (node (lf 3288604689) (lf 1035913683047514136) (lf 3288604689) (lf 3288604689)) (node (lf 135801968320663) (lf 116560447045686) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 9933070356) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326247) (lf 747678904554356756) (lf 3326247) (lf 3326247))) (node (node (lf 837756402579759242) (lf 1144040757645852696) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 9371810785588751548590) (lf 139653010145376) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 61029808365607) (lf 101166076616740) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490145) (lf 1071957877390688292) (lf 3490145) (lf 3490145))) (node (node (lf 8338730055520019054755) (lf 85769021243420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101460473106039095364) (lf 1008908577555562554) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 958547) (lf 114359276273686) (lf 958547) (lf 958547)) (lf 123154362794008))) (node (node (node (lf 882795696851353733) (lf 109960491614280) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 16040468655) (lf 7379517379178834346028) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406084) (lf 1117009263874228308) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089087) (lf 693631314737446924) (lf 2089087) (lf 2089087))) (node (node (lf 14161191059) (lf 14227767320) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 126456320278586) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 16443113520) (lf 15101305045) (lf 15101305045)) (node (lf 3408183) (lf 972858889681436692) (lf 3408183) (lf 3408183))) (node (node (lf 103914386186381) (lf 105563585773596) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115624272048) (lf 864791189785149494) (lf 106115624272048) (lf 106115624272048)) (node (lf 2040039) (lf 138000521216048) (lf 2040039) (lf 2040039)) (node (lf 3244399) (lf 7453367404769078444074) (lf 3244399) (lf 3244399))) (node (node (lf 88859811120685952352403462) (lf 94564040146984) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13826089098) (lf 8265042170506912530496) (lf 13826089098) (lf 13826089098)) (node (lf 2023651) (lf 13288128544) (lf 2023651) (lf 2023651)) (lf 102263909990440))) (node (node (node (lf 1663115) (lf 123154362794070) (lf 1663115) (lf 1663115)) (node (lf 12953460911) (lf 7822320301741961707564) (lf 12953460911) (lf 12953460911)) (node (lf 48934106603593) (lf 1144039658134208598) (lf 48934106603593) (lf 48934106603593)) (node (lf 3514795) (lf 7010528436916257636364) (lf 3514795) (lf 3514795))) (node (node (lf 116558702747794) (lf 954868679756480536) (lf 116558702747794) (lf 116558702747794)) (node (lf 9224218816401005428890) (lf 13422510152) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332689952801) (lf 2007134) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342663) (lf 101165404782618) (lf 3342663) (lf 3342663))) (node (node (lf 4228112411) (lf 7379562406379015110684) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 9150539923744552026166) (lf 15235375299) (lf 15235375299)) (node (lf 1941613) (lf 93467883945996) (lf 1941613) (lf 1941613)) (node (lf 3473785) (lf 936859785516154954) (lf 3473785) (lf 3473785))) (node (node (lf 90068884478223274941366282) (lf 16643981352) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 1008911876090445888) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 11140841510) (lf 2023543) (lf 2023543)) (lf 1144008872681259052))) (node (node (node (lf 1187975) (lf 123152416636939) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 1008900880974168108) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287234073) (lf 1026943867457142880) (lf 53332287234073) (lf 53332287234073)) (node (lf 3490073) (lf 891789698342109196) (lf 3490073) (lf 3490073))) (node (node (lf 819742003734659206) (lf 116555346771992) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 96114251527134608588390430) (lf 15033172054) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789603) (lf 138001058545686) (lf 15369789603) (lf 15369789603)) (node (lf 3359063) (lf 972885277557686304) (lf 3359063) (lf 3359063))) (node (node (lf 87046201075363972919820304) (lf 9371846795140289593372) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 864793389076840506) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 111060607123476) (lf 16040911023) (lf 16040911023)) (node (lf 3473791) (lf 7969930299621600002122) (lf 3473791) (lf 3473791))) (node (node (lf 11068532859376786243596) (lf 1117002666804314152) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1712209) (lf 954873079279550536) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 15973417070) (lf 16577781943) (lf 16577781943)) (lf 1138778))))))
set_option maxRecDepth 524288 in
private def p29427 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a1454a84cf19c10f9612c815319c606dc81f85c50b7a195c2a9865920c2406400e800b035a41a41f2465984b2054c0918cad02c2055468c465782a6344c0aa81571a1a048c67d43e5938614e47e38cd484b30934671825907d60fbc82c425999c64104658809f008a08ac6988cbd00aa01ec12c866d0cde195c32c86a90d360f9482a81f3193a01644e35055808a338c115805500f619bc32c869b0cda195c354818b0c4618840ef855320b214840df827b0cb60ca418f49c7a0d218ac01a89c687cb062c02a80450456188c31081ef20a2077c2a98cd520b2339c29083e520aa06fa698c62300ba090c0f481ed03de4144104801d030a41a482181bb0d6b014c65646539a663f1c6984259808a08ac03d866f0cb21a6c33586530d6a188c3108259206941be0c58521037d41b63aa869aa0d7027464e506983a232d282ec16d052a03f602480fca0b333547e38cd2a0831a5c65c425984f60c7c194825881eb010c03d906301e91b163bc86c4a063027482e8ce719393e9604a83269a7b017c1df4d3b813e32c2037c05900dd199e3b3866684ab40c412a4d2b8b6618a47d287488cc7198c3244d238ba6198c8074d1d8a1616cc82087229a371a643b386a899cf0fcc6734d0f87d60fbc6a44d0b8cde01ea36ec7550db933f602280471a5533de0c581bc99cf01641df46bb87d60fbc69e8fc71a75048e02d81228d2f338c34b8ce719890f9635d83e519b133ae1ee865a99cf414481f8247009618bc31686230c420a4c19381c7010e02540a9816b004206140c6814d078633dc6738d151a1e33ac68e8d2d1a7e34f4094849d03ea24da673c0431a36342c67e81f103e6339a685c0431a16348a68dc62f0c5a05346748d1b1a1a344c6998d3703ee04a424e893699ef05b4043903f19ee33ea34bc24700961a5c0c69058a0cf418c03d50658eaa19ea831c67b0eaa19ba35dc22b20ba196e03d867304ae196c35d5061a0c234440b28cf2a0c305740b08d06a0bf014c02a8d0ca0bb028c66c505b8aea28da34bc697048e012c82cc1c705263312822c0432089415e123804b0526071a685c1f119aa33f6118805507d6154c54281df0d52195c336807b013e342c24e8d1899ef00748218021012a05b41e18cfd19ee33cc6808d0703e2154c24e8a848d2f18bc315824700b21a5c10c9056a04f18bc31186210102409a82bc00d00b218ac4e3c59b014e01ba4e1c621138a271c2ba89c28d2f188c0ca81ec84a71a5c12941bb844e0114311862100f640cc33783290cb20c7c34d827b03754156194827b063d414e02c806c8d0b1d9c34250518c5e18ac311821d04420174121904ca09f0884826c18f03d9412e3b3866ca093016c08f5047810209a2822c0b500f619ac336866f0ca6195c32c868f0d0a19ec0be8113098e03c2821c16b203119de34887670ced41063bc8748a07f188c81bc05d206d40f63bd87398eda1ce281dc29501ed40e634e807b0cb619ca091c623024540de12181e8835f06bc00681b480f3016c091407780f201dc81ac18b0375048e0608122a067094c818c07b0d6a1d94335502f8c461884816c08101060c9a815c04b048e06340e350298096091c0c681c8a04f0d0419150258bc2191c811cf970c094086026834f071d407e0078021035940762f4901b8c8e198e3bb86630ed31da431450198c463e6602d8122864317847cc431f8642024c18f50178c4618841258585202b025419146c38af61932330c6610d8506660cb81990ba1182621286fb0c12197e32f8760a02712dc0b984e4a023178c302500f8bc23ff232ec75b0cba1b54196500d8bde0e0c22b500b8bf217641568614a0131c7c32f86d7065d401e7da8022a00b17b4324500382f20cba800c6d10d7b1de435e4fff89c61bd43b6871a9ffb18643244ffb8cba1b527fcc0ed050d1d363a685b28def1d7437b47078e0e1de43454ff78c4217d4326467f8cbe19fa7fac46d1b413fce19a859b0c6e184c27946c98e1e1c843644ff18de63fbe3bc87069fdb1c1c3bc87568d83197436082869fd71bcc37fc7790dfd3fa631182db05ba09d40f34fe78a0a17427f2c26704be02627f1c5870c79141600e801f0a093f862f984691fbf03b422c4fdd85d618f27edc24103cd3f663028fd789c63f563ad875d0e393f4e2eb845f0826108a7e8c00b003e0dd27e7c03b06f906460c8818f1f7d3f3616d8fbf00ba063c12181e6840f063c10381e49f970c1c16d4fc9817a036a7e3c05f07f20d5c1e14fc58172036a7e1c0db003a06c27e0c2550d2f1a5c3b286b485bf188c17282de9f7f188c16f4fbd8c423eee174863c8a6701341c5452b8a5614cc2e84fb98baa143c7dbc6290e4e1d743b74fb58322064c2e84fb3809a0fe41c547118eca1c427d8c5d90bea18527d7ccd5093a33821dec05f06a20fcc1de4fad8c520cb43b5876d0da53eae2f384810c113ea6257861d076e158c2508fa78c521c1c7d2c7790ed13e8e12281e89f43174c303850b1f3f1d64392c76d0e493e762e785c102d205ac1524f9b8c3a12bc1db84a69f33181c3238f978eae3e563bc87769f27174c2f2846f0c110326064811c9f23174c23e860a9f1f174c2f386089f1b106c20e80229f17187c13682f30585073e0ca8241039d3e26255861d098e105c2504f8788ca10047c246058ba618127c2c383073d) (ReplayFast.packedGroup 6 0x294c52e8a450a9e155415e8ce087d7134c09185c90b7a0aac3178003067a0aba17fc0af020203ba001ccc909a6000c0868659168240ec66a811f997a163c2a98ce2800709ec5a0903b09a6048c3108cd5196232a465e805702b2010c117858f19c60fac2a98ce10c860bfc08f8bf503de15e439f87430e8a1d5438b86cf0cf619cc357807b03be05dc00180ee85ff154c1f5822f024632a40218cb102b2015c31082ff124601ec080809b194a1ddc64e42ff8ce21d04365822f1962056413d83290c820bfa5a0ccc909a6048c2e485bd05562d025b6c043008a33e25a0c10d0cb2048c3108cb919aa32a413f858f19c60edc5b686418c863382269ccad19922e9c15f8b4109a640ec32084d320763304317862b0c4634540c68cb5043207c41f28a4a9a2b09245f2c04b1a5d2e9e269903b19792d06269858f20761902336c7670cda01ec2cc8d388d7701747d144d3995a134c664464199c632f41f28ba719c1134e66a86411682134c3178641067a2d043108ce319620f94670832b0c862f92269c62f067a34a468a86bb1a8201142698d3e8e2b0174317862b0c46413c0f444d3a136057c0298621093a190c5f2891302f205dc269807b1a321c525a0c64116820174122862303d207b40c781ef1a9a426c0af8053198232e46588d3b20d201141959032968318bc320833d0c4632f46608cb107ca0afc5a04641995a332466a858f0c5e18b467183e519c232c45d38cbd040605346a58c9c8937105c7d442bd8c820af424d4d399962028466c4d2b8132005c07c4d11a0ea422419a82a69a133444684449b893612646954d2f8a620722696cd391a5e34b2688c55319f52dfe0b181671a0e048c6884b4186562dfa59ccb3916811aee35d8d409a9b0f74848909907bd2e9e3108623057e190c5d34d4b82523532373c7670dcd3526132809887cf01ec83180f08787017c1e143df87ce35241ef858d1a950f9e1f383e10b1a353a84dc229046634a284cc621048a14bc2c242038472080a84bc5f31a5542561f98d3c877f017c04b83bea12707c403a50918c46423e02e824503da00841fd83c2a11b017c1fd83be8ceb19d403d4d019a0e12746804d518876125a036c081010e01b26a6c6210c8612744d14d0f9a1e35341f38d50a11719ac03d4d2f9a7208a46974d35a07206f20c2c093010e188c0c2818b03da33ea34ec76d0e9616ca334c0650cd21a724f1c2f513c52ce6310862316720bcc17b8ba6968318843118b4117ca0be45bf4d338072036a689c2630679339e04a80930c4214fc2c248618a3a1612329c62d00aa014402b8d1319d234cc3298ce708a613bc69a84df10c134e611782251a712ce6310862316da0bd459c50898c42188c11e8890a097001403d904b0ca9413602e904ca10f0a544e3507f831e41fa07dc04901f50bf60af805305f91b7e0c7821c8d9b02e40dd46898d9e1b7a101c0590c46080c0f443af875e124a17ec2fd02221b3438b8688a10b00d4104818f0359420e336807aa103016c0568120a077017481d507f8c46017410081eaa0fb0a4c19e5057831a415a686cd0d19b941ee30182b481ef01240b680f6a0f3180c15c50778956105c26384a2a0eb1884311816b047a0c8a4e2c5d31389047e02d862f0c5a188c11d82690102029408f9073a03202ec0a84ffb849e0cc2351cffb0d4541c617a832ca077188c81d46c78eda1b1a82fd0650d25415630982b8871701341fa834f071519a638b8668a0831d6c36a503b832a09040f64fc191962bdc066894e9a6308ec0e34d278c0e33ae31487590eda1daa352c7470d49196632c8ceb0c422aac17c8b309a331d043384d0d995204146584cf7809202e407d46098ba6105423d84ad0c11197e32f86fa8cb31964675c6231581271e3108623066a0c7a32cc659155527162f08606937f1dec384c76d0e1119664df8617138a401432c877a938b2c444e1c4cd160919663b686c70cb126fe3108b308eb71d743ad48b58ce601ea457c40909e51c1638287210f011bd63b686f4915b18843118a51152a0bd452d46498bd6132c32447b780b6188c3db489182d60c9a3dbc1eb03d200740499018824705a4091477780b6188c05d81390241196613682f90589195e3bc8777201d01d603a8cc487cb3ebc656425587ee02620a9c225044e349a03ac07502a601d41269041049618843118327012a16142988cb8836b1884311816d052a0c9a0a9c293197101de05d904280eb01d41f2903f0c5e18b469d80770016410c82f81bb197a054c8348cb1195200d401c814d193a32940968101112101de03b81b5037701240b6903a836b40fc03b904320be0f941258d3b00ea15cc113804505e232f40a99069193232c46548cad0376041466e8613036a0ae4194853b0c42094e6758584837718bc31685b70c2e188431185c7116a22bc4568321021e22cc4488613029603840da8519087d054e1258227008a18840c581bb07ba161428e8fc119ed01de69d8075044e011481f801d002e007c03b8095078605ac82f81ad20d226fc4e282550772335203bc01f002e00741f2824b1a7601d411380450c42188c1918329035a41a44df89c50f6e40cc1ee83b90786335203ac3e50496089c81f86210c46054c03a8657064e0c8c13d82950652418480c801d001606b4834825300ed0f9612c862107ca)) (q (ReplayFast.packedGroup 6 0x41de2ec837d85da15bc31e437386e6003c1be5075806e0d441ba506f8d9e19a2831c69b07b1417e264904f89561392822c5611a1d40e637a87250a1216b421142c785ea0b1a81ac36f0885409e1b286f70845409632c86ad0ab5401622d84ea9fb70bc416d4fd58ce61baa7e6c6f509963f2e38d84e29f933f543024fc3899212927d9c6cf0ec218127d1c05300ae33cc20a870b1a9f1bdc2124d4b8bc218126a4c2430645350627f84fd004534fe12e8d489a730b9431e4d359a62153a679c4ad19e534c62c18581013210342774d2f8b060262696d041065d34a635686589a471a6c3864d1984c6166a688c5d50c361da2687c05700aa33d2684c75b0e75341e67586049a071924680c70b19f31d6c3024cf589ee156a679c415094d339612182d51121326e00581ac8c9f1494354864e993300dc8294ba7807206c25d1c5db0361058e260815081df058c13f80ee96ff00dc0374b4182da03e2107c20f0c792ce6261863c94eb17f4269435b86b60d642e84a5d87ea0e32522c0e1098605324e3c6fb0e1612824b1c58109a522b600e80da8ef30cdc31e47778b2a18f22d9c5b30cc20a1a3b7c323064a0b9c3b745978b2e18f23bac097081d1dce01990528ee30c943b7c26f1f7d1aae176856f043d0c161828098834b06240ef86ab03491db60b687368ed70fd429947678a5e08b23b2c3f5081d08562c9863c84270854109863c8ebb15140d7475580420dda3a9c5d90c791d4626e844b02fa417c078421b84360c723a7c01303591d3601a90528437092c2694217843618e410b474b9f6e14320d9c01d03651d260b680fc8e8f00d43a2c0a720a51d0e053806e8c5300cc03943558c521b64197435386aa0d4c2e846ab8d2a1aaa3a0c6690dca138a39fc3d70e7b1b2c3344737817203e2154c39504050a8615085c305511cd60b0904480f7014403d4733808a34d2331c6190cc51cbe023906e8e53186469143218c320c82393c0391f851c863118fcc85ff055c17f471f807206b238cc61920491c5e30c90048e1f020c81347038c463f2a2aec61b0ab9156e30d855a8ab3186c2ac45578c36155a252c61d0949128630e84a08a1b1754286411180a604420efc05503bd044e029811280cb01440324387808e0e1a08ac053022906fe02281be837b01140de40f1808603c2079c04301e503be02180ee8853175c21444278bae109a212c5d708490eee02b83ba8c0f174c30346458c321912161c61f0585129e30e84a68947187425142c98c3e0b22163c61f058d0b1630f82c48c17174c30544238bae108a323c6190c8d143e2ea850e8a131754284450b8baa142a37dc75d0e991bbe3ae87328ddb1d74381467d8eba19f2374c75d0e4d19963b686648d631db435846958eaa1a5233cc7550cf11b6e3b2908a8db31b6c36c46b38db61aca353c6db0d4d1a3636d868c8d031b6c34046e58e421c7a371c7210e1d1b3e39086fa8d971c8437746c38e421b92356c7470e791aa63a387348d371d1c37646838e8e1b8a33dc7470e5119363bc864c8ce71de439b46718ef21cba337c6cf0e8919b636787188cd71c5c3a140058ece0012314c7750c5119a63b986288ccb1dac31446598ee218a232ac76f0c5116ce3a985b28ca31d442d9464f8e9e16ca326c7490b65001632a8004857b055415e43df87be343a325c04b1a61192630e90768c83186432446158c421b0a2dec05d1fb515e601c8fc8840f0174103407380b201ca0e3c04b038d0f0602f83c08397012c0e541c9809607220e6c04b039907b602e81ec83cb01740f241e780ba079a0f4c05d03d107ae02e81ea8a9f1884328451b8c42193216dc62305b5134e310864a888f188432744418bba11021c6c04d071903fe02480fe80d70164035407180b201c207cc04901f111162ed851a88871774223443f8bba110a1f5c5dd087d0e4e2ee84448723176430a42e18c460b8216ec62305b90b6631182d88193016c064411d80b6047208dc05b0235048602d8120871f01341c7434d809a0e4208fc3b3023d057e0af8b7e86970d5c7d941cf8096073a0bdc69302f50af602980b1024e04420a4c2e90431051e0a4863b028d08b602683928407184c24a411f800617242de811f0246344208fc003023e271c6624185899629d208fccc504f6000c02b908720c20614101827b023e000c311823d0c420cd41918081210e41845b680571972338465e83e9045a062c13481ef03be19b4354411f830a000c843906100ae047c101d07f040640fc0f78cad19620f9465a8c9d016a00a4094809b00ca044c33287650d0506160018623047a188419a8323012a0204843906116da093402b82f10c2e33e46798cf5193606146838d0107d209a40f783eb19f60af41168be303be31e45d186ab0d5a0b0419687550e2e1b4c34d86e90eda06fc1dd874b0bd20d2c1a685b287d7000c843833519e6340464d8cf5049a0bc4317862d0c2e080c0a68ce50252258c1e883cf1f590af602b862119f6342411685910b0a340c28e80a1207206fa03dc227013a40d40f98668800733146648cd500060fac81d8d2d0c5e0cf426980570246330469d8ca91962010c0b1832b057a3294057810119c20fa403d866b0cde1d943aa868f0cf6060407780f104f6131c59c42bd997a330464c862f0c2e188431586230eee327410e81f3115a) (ReplayFast.packedGroup 6 0x45b46be51879102461c2758e1b1f0211241cd885f09ba370a8c3c395012201fc276840e90c714844314f818092371470c8da109be114c42f4e1b809a01246df8e0f1f02366c225885e9c13004400382ed01b5220670d88811c1236128c2c6571389460e6fa8dfb073637e28c0cdad22ff0b9408d517380fe001c8b94ee580fe001c772517d811e004c0f781e522fa356c0f88d5ea2fb07cc0fb8dc8a2eb005400385dd0bb60de2704c395009a387470883991c1213b400a8007087a0dd270dc8811b0a386c2748dfd19c2337c82a859322d5386e6c291751c360e5c8b08e08a29b0e548a65093a12632f28bdc011000e45ea8bcc08f00fe0044003826922f245ac8bdc5dd01c145e6048804b002a0f0c08fc11f19a945de25687aaa2eb01347085161887644ba8a6c015000e0dd2440d14d110238723ecc2ed0fb122068b0913b110211ac42f5173a18e08528b8c015000e0ddc29d87a0a2df11343cd516d9b060e6c6c0516189ae45828b5c011000e18f417580daa2d313dc2b0850aa2c30e54048807f081e45828b3c60b22cb0e948b1c6c30ec145862008e1aa2bf165431e8337057144a617582b89dcb050c0354e4d8a3244a271cce391dca04ac7264e39825a049c71c515d8bb641fa8adc5e10c8903ce13f823301e5456617a900ea2af024400a83c2a2ab023c04683330649454e17582b2a2a345446b68d53025235aa8a8d1511ab204ac6d25151825a049c6ab514f802a001c28a8376a29b0e5489d8494846b08d41138dff0b1e37aa876c56921d9452e17482630681452602691479afa0e5c6bd513ba276184c6fe51458956198a825c0eb01d2412a8a1c1b1228315c431e513ba276387289fc4130845210e89f884308be217a89fc45d08e220f289ec1d11bdd44ee2a5879f8f3e44ec42f847f107944ee234846d10851e7e3cf879308ca1e6a89cc04d009238746d1844d1c2144de6fd81051b2944d66dc8d77009244ce0808d94a263367c0808d80a25f004400380e0a25b01246d18dc7020236123c1c32d0db21e0a895c2f11fed201618382e306791e9e3d3878e8f9f20143e747a18f421e4c1c1879aa253001c00981b0a24f024403f840e8e67089c3995001a0020cba892c5cb0b9e067a891c26f22430b9416d511f82d203e288ec4c307d5446e0078015003600847c6843e8d5f0ff41c6469f86a20f0a337c5fd0a3515de1af85d084a3011c29080570aa6062c12881bd0aee1a7a128c25103be1abc2bbc66f0aed0946128866b8cd615da88cc3710072111288bcd2d0c154456176814d02c602ec7cc51138cb21ab42ab51118d5a1c32887c0f90555428617190a0a21b231c4a580cd15e51e9e3d380cd0fe1201640281a30f7534ae0248d2aa2171d6439285088e0f1c1c09951098c460b8c31e51078af617ec26950fd8ace43f2882c369220713dc2845101898213ba87fc5fd061a111a87ec3670a1143ee27a85670a120f5c87cc6cb0e550f6e32c869b07b543de25584c9094143d601b8072a1e717d422350f18976033487050ef85e218562fd8614a1db068c287464f8372193a875c58f09a543a613c85d0a1cf42c427250e58eb21812328c65121c71b3c2114ea186d6108a749c7d30cc9388e7508e930252388a86ec0590012017400c81b1043d436624283ea916b0ba402c805d04c643623ffc2eb00b2016c3ff466b8cd622d2710ce9d02523882774c4f70a1538c602c805d00b6043c0318ee91c6207c471747ff898205323c8c79105d629123f4c3b70aad1f8e1db84a08f5710542124791a1ba1eac3f187910fd21ffc08790e301da1fe2871c05b1b113fe62f98ff8a1c3104c23184249fd712ec2f980ed08c6033422c8feb0849437e25a86549dd70edc2ad4a4580b2005c004805b148a051a774c05900ba016c7168ee903e63baa86ec087002e03fa86cc56f04393b8632c867b0a113a560048019036134a669485588fa71f4c2b288148d8b187c3624e259c4a3a52751c4c91f5139262f390d89c4b3894751812b1c911b06360877c9d2b3a5477050db8cc20a1a86cc2870c0a19863308762a1af1d847c750d58992128a869c6fb0ef9353e6a78654a1a341bc21150cf8c760d0274ace95025a38d2712c12702523892728c12b1ca143361208195039127ce503836713e5407630c85650aea4072362c56503ba1da436282c2833b066c0ce85d0a19717440ce8fbea19306340e450c78e860bb482943e7816a0f9a862c05707d21b6a861c09d013e35627c0c4dd09c2386a782cf051f02137c7814f0589b6138478250c18bd2191a685c3fd06990e1605a815d0086420c68580f5000a41b41c281be8caf195c3ab50bf9f3e181a85ec4f70a1942be857809900b63efa85dc5d3217333ac7c750b79a12156285ac9bf09450a2e157839085070a0c2d3828a9d67089c1158eb2a16700e407050b18dca19a2857c05d04860262856c247038d031e0638f9887cf010c1f350ab8a02419e2ff85d087f305a406080fe86af0fe41ab40f382ae419c07950a98ab2429e17881d905b142962d18644a147029403750a1860209bc16c4f9785f23e3c7cb8ffca13f08f4193509d85e20cea795c1b91e55426e27a850aa133104c22e8424a11719c43914d1d89ea3472844c4bf0c79039625f83ea81bf039400580de86af0d5c1c650878dd21cea83fc56d0c79))) (q (q (ReplayFast.packedGroup 6 0xb2c3cb811b1aaa012411a80050062368c8c583ed1b1600ac013809b025a0102059c49d1b390106024804b1b1e01042cc8d93044e420c333843900ca36340f780f0805b0e5431c914f0fa9001611a8049006246340028e4d1b19001602482351b3e0e5428f8ca9006246348ba827d0c2600ac8af8d9301460f840258d8f08b60104016818703a21e243e587850f86089c1c183810bca1ccc0de86050d321d5c3b080050dfe19fc059810b02b6116211ac3850056147c018823502020aa430983950926177425f8cb1012200546e3845310ba412c31e91891b4a12741e18dc0846b0e140188395046a218c24a4235870a147c11a86130f4508d611a838508b600c401580cb072a013402586030f361e84249845308aa12fc1c986050b82172c3ab85391f2a15cc322857b0f4908d61c2845b0a3e00ac1b184e90c2608d408091670f4508d61c2802b0062147c2748235072a45c2227c4ad082a108a11accb1072a45d405780cb012201fc6e1914f089e16646ac8db72186103c0258db5044e0144658804109ae0b2c896816507da114c11a80f50cda09ec13f84d51b7618fc8aa4863a2c244ea3bcc759095a10543bc485fa0461912274c39510be005400384e906ed217e1c2914d086e0ffc27748438cba182a3cfd0b109cd13a6018840110be0e0c29d887c859713a431e42078596081a167c1ad0889046e029805100aa023c046801100261e5c6ab8d5f059e0794176811a8f2f01fc00390c6889f45d422747798dea108a3a7c12d024e38f21c2c02b070a00c4081916e870b00c41c28e1c8d1317042e782aa8a3f00ac06591350a3d19d6662863c8a3f01246ca80310f36114c6fe444fa29e024403f8007081e431c13e863c887307dc03243e780fe001c037428185ea46120bec4010f6101ae046807f0022001c09f917f00d503c6003874e81df023c03f877904d100c60268cd3005601246678d9b015e03bc1408e0f1b7e04040ab80f120ca1a4c01883e71c1a13a40be809b087105f627484d7009a01246cd81570202333c669817d025a10e68b98d6487cf135c02680491b36055c057810101e24194349807f000e02841f342ff80aa062c0024281809a01246cd81030f3509f600a8007097e0dd2077c04d005601246cd80ef020236fa077c031050212fc015804d1bea00c426b8dbf04fa383405080ef199e334c1ca863d229e455c70183c51c1503be02680491b36055c057804b1bb2023c0468041087205f4349869120ca1a1417f80ef04f63804199831d05760b3415e8dac887301340968d65011a01fc0268011000e0494093918100d50a063cb8395009a0054003837506ca380a13ec02b009a01246cd80311b7e0ffc26b804b1bb233446668df5199e334c2cc858d1bda384c21c827b04fa09fc1408e010cea116c27486130746384410a86e10d06113c8aa869d0ebe441c28f8605110d19d602680491b3638442258e0e887301340248d9b00fe0104003810102ae027c17f90650d260f9e0be8125025a414c6b243458b960e4a018c04d006237d2101c60522c60e82018c04d072a1e7c1018e0e80570e54048807f0056103c431804d006201ee6fa8df3072e37e2018c843055200ae4318843110201346e9802b00f636fc6de8345006216646db40318092362c2298d6d231645f41f691492252089c825863d08723b946ed90c300610d161cb8dc2846b0144113809d0ce901ee6dc802b9ba6218c4218881009a056c0158cc5198637d46f983ed072e0d146fc84e900f608d48b98d62846b0104028809b046a19d203dc04d1bea01246ca845307da1a241c385210b1a37fa015cdd310c6210c047804d0082004c894914907ce334c7018d7d0c26463c6b2802b232218e4704843922da45e46e6812505ce454c6f681e504f6074403d8de2a3230134669821509dd463e0268cd322e613ba772ce091dc90f9e42188632292412c1f351498022001c27484bf098203748a4518d809236641cb8d9e87cf210c894888122fa0f9c31e5149a29236028bec091011a012400a801119520f0c80c845307ca2172894c011000e17740708ca0a09718dc2c984ee8fab01246548ca71b320e5c6cf84e904290f9e02483851ad245b43099128870b114c3fa4031811a010400883450faa0bb4172916d023635bc6a98d6b030e00c4028838520960f9a6edd17d05ce45b46b781f71aa5374e43188431102013402580490022001c65c8cb71bb237546c78d711bae114c1cb8ddb09d2463431c8e090872036c772917905ce1f548be8dd2a31b012c65b8cb9042945b6008800701b510e63098011000e004c07082b90e3e10e47dd516188a61e6a431c84322da184c1ca8495000e00541ba843b086e458444080491ad2114c43184eea31701240ad81651b15083e047807f0ef2083c1344f8b83ba3e2a8b0c84322c201346be5189811a00447cc918785ce04728b6c395002a001c1ba8843087635da6bdc015000e10dc1ba4843a30e0e5400a8011000e210c26084bf06ea35ec0718d829f0317943024e1b86ca197e32f84229af7004400380e3009a35f41cc8d7a9087449c421484d82ea139a421d187110245b48c48e1b23120e547c08843073611241cc884d087a38128c4c011000e130425f80dca24f0e548934863809635c40268d7d002a001c2c683771b0e14ec431516d809a) (ReplayFast.packedGroup 6 0x474e2f885d51a4d43e68df91d28a1b0f6487c850ca3d319ec88151e7a27e2c128f2c5e30c0d478e51a91a1146d478630d856315ea420c8ea51df8ae6166a8eec03500e5476e87e854115b547664a591d786d6158c2eb86690caa382436586e907b207d41be457786ba15da8eac6590d5a4742861c4092185474e8e183c2a37f008400791bea387025c04291c2a3a313e42ba8556a03b0bc42b185d7203a0dac8e7501d964e2c9451a901d0a7e2c828e7c4f70c363b828e6c06307b1472e27b85630c36175c32a86e923930dac01651c786d613dc30d85d71dc1469e70491a70a7e2c928e2c2e304de0c0416d4a8d8ace15ac54651c384d244a28e0c56b1c0146fe1af8351059d46f6222854706e920860028820930b12e425e84b513090d560ba8354a377404455451b98c36175c58e8b1f0bc2158c68391b788c22bfa8dac4f723670dac8d8c02d1f3e352a825d0392095444e2ba9112841f11cc10751af8c860cb2894c3f3225133362008ccca35b0fcc1e151a186d600aa7d1cfa32342175c8d38f9716520dac8d5c567005546a618985fd088d469e5918b2122bf158c8af506fa0de10a28d2c36b227d447e4a5836b223d468e311826f215546865928f97165d467e4ed89e113ba15d48604771823a1dc27f6cfed19e546762b08664a3370434252472995de2bcc5648a9f15e22be457b8afb0992158417b8728a3130bdc8c451998bb634e28cbc61b09ee15848cacfb70a15444e30d84f70ac2444a8c9c58d09a546467cb88069a73188c69c4f7d8aea3df28c7c4cd0941463626390e6a31717ac8c4c4cd0cc52f663ac870917b13f260ba88a097c73f242724bd997c63e245ec51818996314a67cc5e119f145fe39d86e9220545f62e985d5164942c6002884a908f001442346c985ee42c2164c6c9059135662f28d58a2f3007400f81ed012e0f0a3c2c093012a1e128bac7091f9545ce00f800f01c133d62b08cf4a04b17b417b86468f13105c61a459f8d9e1caa2cec7890b3a167c2ad9111094d1e263b490251fde1e223c2c78503d934066809156a13342643be517188c211dc604516f88e611dc60d40c182d2030408e50658c3241928b6c5e10d421cea8b5c7590c15459e7d39156a2c7184c6dc4f7d899a0e0c7be4ff581da3fd28b0c4c9099630c28afc4f92049455e20a90f6a293105487b85e12291455622f8afea2a717d44b14ff1882a3fc4679514f96222c6c5978b31082a11cc87b8ff19fe2108a88fc4f7223e1422896d12d12c53de663d8c95185e319c1c184c71ef12fc681c87588c9f175c4ec8b0d164e2c84553841509f217a42ba864e979f2fac5e78bf317c62fc47f58cf31fda4042304c0cd0c11453600781b0a2933fb4303512d8b6a18f2894c3fb0b35449e1308220a23f421c2ad46578cae181288ac3830a45157627c85750ab9442e37d873b0ab544160c78444a1f7352c86cc605218f179458450c3891613aa85ecfb3084538f658e8e3d119942c66968f8ea1331d6c4e250838ba6175c57c50658cca1d644e2420f841e23c422f8906a04b186c812504b8eb2352a811c0050fdd3fae238847318553f0e2f08fa09f57132c5824fa395e62bdc7cbc5d51c113b9e238845d15b93b960bc88929ca3065412081ec9c9b119c47d4e3d88ea37ea5d7cba90aea2eba704c61b0ac213dc8124e018c32378e2f08d069bb733ac3054dd3964a15845974dbb8c3e186c5604d7b9a963e3c5574d65856235126b1c47108e62ba26afc6190c362cc26acc4671a0d355e2398475119935560ba879e9a231e848b54251844a0942687c4c1222933462f68f968ea3056c3a84ccd86ce43ea1bec56106f90bfe02282fe910f1584882488188263faa43ec4ab1f851cbe118872e8643174c19043e7897e43620cbc19707cd218e2b090bc90bf030488f47d985ee1c5a3eac4b321311f1605390c68f8712b47d1470f814a1c3a381c2e30e051ec63118121003e412404a83c302d6000a3d0c04d19a645f467047978ba63eaa103c243040d1e262d684a68f0b00841e147778c3219623a7c6190c3a21da399c48509d51a863ad86068d33121c1c8466d9a023e222dec5bd095e1ff22dec56d100e157c4098d0f0ce6344228fc30d0cdd13a60d185692135115611d81cc83a7068c2b481d32136112639286a08873007400581b087cf0a3c0e543e1831a072a1c2c5cf054d0e06053807081c700e4071437d86d642f2154c74f1ca23b9a13ec4bf088108d62f785e50bd63252107cd95020a36e20decfbf04021c820c3c503004505f62f0885e823714bc35740f1832a16f2077c32314ea0c72048c0c1037501ae49389330346252a020c4c106f900c6231846908de310a016c5670a1100ae2f184f52216181a002c031046a0014024804b1b42363c1cd83991b3e36642cc8d931b4611247268d8d03a21f0a002c2350092329c0158005195200c41ca9127231a367c6bd84010eee364c024804b1b1e0e5400a800706ee14646c681d10f8900ae002823500620e54048807f00560d8c207918c805700140248235072a024403f8d8b1b3200ac2078d9e805708d4024851f005610047268d8d005a364c0208d5500d60f9c6c482ed024e1ec2020c401005604b40fb87d902f900b631d86350c720124654820f01de3554176812d0f6100160028049046a32a40188ca7005a)) (q (ReplayFast.packedGroup 6 0x76410f81411f7d197e374836b0a11193e58b8b25161a2c04239866c884f3edc8814111822234f41f9863709de04442b683b3084e14fc32784b90d0d193e0888d3d07f6109c29f856d07e60ecc25c864e884f04442b683b3084e12e4591836b229d109e1d981110c7215bc2b6920d0c3612e4213865f23ae28ea32fc61b0972475c51992171461109e9098b248223197c84a8111084e44044a7465f8cbe151408887710cbe0ecc29f86878a962c8c58d8b29199a2b9a32fc65f0d0e109c088865f16622c4459790950bc21054256894f16461304275845b0c0a1d6437a8ea08edf13fc882465f82221dc41d9876f1a7a0f041f983510a76151c32f899b18d6304c1b284011c091dbe08883b30ede31cc6478c8d229231fa4cdc4151336321460d916f1c3627124cdc41522ae45247f5870b204e30aa32fc77118f2325c6498c2d082a45bc32f4771895a12cc635476f87661dbc5888b2f22922c6a3b7c4b918f2325c643861d082a11cc36ec5670abb0dac868414f88e20da4211411182221764213805f07661b74905876f212a469c1719109220212a469e83c10ac6025c04a83fb0042007c29f81e7023a3fa47df8ff30b860e4422d855d23d210540a7455d9366266c2ae89ae8edf0ecc69e84b907e60fec29f864f8a96193a2aec4150c36175c27c85750bd247442ae873b0ef61bec68086468dbb04442ec84270bae0ecc1728d39095234f41e08097012a0fcc1fd801f0a8a346429f86dd09821dc40ec8e0922be26ba36ec5d91a7212a417283b31a7a0f0404b809507e60fec00f83511a3214fc2a586dd23961dba63ec5d71f4d1dbe30d85d70ac61dbc64891d518f9324620a85d71d451dbe6348c111ee231c236ec76f23e9193e2b1864f0dba3244391836b220532467f7867323c11b7658b8b0d15c62c8426484010aea3e0a327cb1f164e2cb46668aea8223193c0888687a4160e1e2ed909505ca34e42608d3d0782025c04a83fb2252007c1af83511a321dc41008444829f24dc901899a822304443278427076634f41e0808507e6007c007806f23fe48441c384ad029d0e1e51d92031649053e1c382e7098213ac070845b029e352c0868fec870f186c8ec893286871ba436a411189723244327842705ca3f1c1d98d3d0782158c04b809507ba0fcc1fd801f068634641c384c109d6116c0888b251626133e20a91e882230b940889004870f158c3b881d9223d044620a85e10576352c3ac86f50e12157421284a119e602c426684cf02221a1c36e8387057237d2802cb0d128e13dc26090052365324625c864f1a7a0fcc2b19219238e324290cc5630c36175c33287590c16322e22d84f08edf158c30d85d7191619a40ec86e30ee233cc086876f05b947d68e58c74a03b1594334455d89f2105430d85d70e121ce434e8cf3203a15728dcc10d03b23efa7bac5750bd219127b8c57506ca10047b8464fa432193c1d98d3d07820fec1a8853b0a8e46e45898b1d23de2ba426483651ee946e625c91b908e645246a58b0f0eb2158c8fa5219a432193a90dc41521a148669078b1516662c7c20a84730a76151c5968aeb0cbf0d9432f9010a0730dac81c5217882a13dc2f0861b0bae455c264870b0e1a1b8c37d86ad0f0209ac67a90a7201d48560d18fa0a4272c348a48b16a3d30dac8b3d1e90df2108a327c64f0766483425c9211082a158c30d85d72426459c9018a32a4273a8c58b5211961a480c518520d876647fe8ff8a3ca36b44a469e4d0185e209ac16c464fa41a0b941d984b91a022c945898b1d082a355c3274d0185ca340458b8b0b082a46dc3274d0188e646d423985e11a022c32907c4ad096631ba906c2e507662c9c58a8b33163e12b420a84730c9f15841b584230df219ec34d86ad06fa0f6467a81a100c2076410f44278c9e109c905d1bf0781469e8e18d3c8c9f04941728d3d0782025c04a83f307f6007c1af83511a321dc42138445040244a2213c64f07662cc430c84bb0bae2c4459184150ace0dac32a87690cb21bdc7f7869b084e33cc09583d8a03b07649054a578aca295a645cf9722be322a6bdc0cd119d193e32784bb024a017c69e83c1012e02541f983fb003e04746bd82e31a323fa48df901c9af7049425d85d71a7a470c1e0801f1a7a025404b83b305ca1dc40ec91a722be151429d8b2a8c9f193c6bd520b821a48261358fbe8c9f0b8c30d84bb024a3f1c69e83c1012e02541f983fb0042007c1af8d1903ce04742b191bf21423efc0e3826b0b8614e48e3864e9af735ec2b084bb238d1dc608e8770a3c347445879157163135ee2eb83c11af646fc8f04d7b824a34f404a83c1003e158c08e84bb05ca0f041a8835f1a7a025404b861b0bae0ecc32a875b241214ec222854724160c9416e8d7b03b211dc8af8ae4a4170b9413781bd225148262eb91e1961a2c9c20a8fa9099a2c023b8c77105b9476e27b85d5097a180c8f086550dd2476a8f1d1e31475481e0ec8cf4a40b09bc85083010bf20ab407882a2a40712e430d91d6a403132c32251ff8c362c9c25c91d69a1334242ab51fd837227728fdc4f9163147e627a85e31f4146ee7c791baa22b13e42ba9114a3ef068c4e851f58e7247423cfc1790f3d47ce2ff82a6a3e3118423b8c04a1a3175c86851ef966615d459551ed82ea05c4462505ba0b628f28f5c5f509a5) (ReplayFast.packedGroup 6 0x841ba50678822419a90fc4b5095e30ea90ec5a521a1419e2ed84fb20cd45b62b1916ca1ab105486a4a898ac615ac54450bd8992294a2d3c5b10b4e42f28f8c61d0c3630f2601cc4508fa300a5e6c5cd09fe3dc25dccbb9179946ce127832c9fe32ba458e847115f12ee623e8bb89ef72d6423b8b4a990330746448c8518b632041c185751ef53d9620990d08f2700143c94f43895a3fc2796d1b305b1358e7968d63237e24040188c369e5b3d0c8f88f2c9e8730cc621846b17f53cee02d80191ee13cb660e845f18b505967b18f651da23d747968f431e763d840b28250a43703e415042cf8042003c27e82cea4333eac59852179626119c57e52138bea4682908c3fb23d5483658288cb1556478c20b8fe0a417474c58e8b0708d22332901c61d0c362c428ffc5e70bca2a828fac4c7160d478e58884c71609478624a83eaa3b7476c45e846915b9476e23f8465118147668ea8b15098e2c228eac4cb09922bf28e9d1cb118a11bc57f51cb8902119c46051c785ce052a8e1c5d31bb546fe240846708fa23ba7d3c2e7223e04647d351bba37611bc2418c04a37723c423589069f4f0b9c88f8fa7022e03e28d9c27504ee008a7f4c2dd05b601742e18fe8a363187430d8c76a34f131c7d451a38472079a7f4c3071fd20b74122851a9f4f09bc18985fd1f4e0aaa8d0c307088d466e3b48fef1f3538f61db8e3c952b158c2b58a94a31f18743b48fef076e3e228c0c46708fa30328bac4c722ea3e223cfc47f0f3d42a627c8575215243028b7c5630ad62a4a83fc4c305ce176c311907ea2db15ac5424bd389962f4a0dec3b70379455e2b68752a29f043416d47838f06191a24cc9c520ca1d5c7ca84991ee938f6255861b0ed23fbc32c86ad099221f487b810d0b5a16942ad866303b238f28a4c417231d44b62fc826f221f0b9c88751298196052a88fc26f06260b6a889c61d2435443e16d82d9022e0464078910ea20b132c80950f986a20f02871c457217f1bb4385508d8ace19a281ec56f1a71409e2649180a01f12bc25a8c6ca00b13243ec45038bfe140c2e84ff3814a166a7f6c4cd0992316a7f5c4b51fb712bc5854fd78ba6186c2b18d269f4f03c416c4fa3963212ac5874f719f7e0b6c12181e696eb174c85c8b7496df12d47b84b6b96de12ac5b54f83897e13ba7b8c4af18dd3d4620084e297bf12d42578bde9d47178c2f28c629d43174c6834e3d85e20b7270dcf9f0c09346601d83769a0345b48e84ccd8346275a52bc56114ad324625e84b513551b2617b8f8f0d921d5c26c8f950e2d259625a84bd12c926b625a84bd1359323e39d86ef0a4931fe25a84bd129131e625e894a9827403c0868fda841f15b48df41118222083c57b4bf38aea474481e90c0841f34f410791530a7e04441d9856315de2bec57a8aed099a06f232fc5d90c4609bc2fc85d0841f083c336865e8edf1dbc0f34bd995de2bec5168af115ea15945ec466d8ada34f41e083f307f634648df465f841e197c08883b31a7a0fcc3364bd9899206f2336c61b15de2be457d8af30ac617848ed894322022bc43368aec979f15bc68c465d8cba181a3b8cfd71a951ca613782e08dab158485f91028cdb119c3364387882e30da107c11115f21b54107838718f22bca1c3c11123522a7c8838af515de158430d84af23a5083e36a8111041e2bcc2b683870c9d083e27b811115f61b5484a8af921062bbc1d98d3d0782025c04a835d095e444c57a8729041e13345764729a34618cc2a084eb15b6116c1b391b08dab044457c8aef07662bc436a910715ea47943ac87091f122bb236ac11115de2bc457d84c90daa0ecc2b1853b037a2bd236ac11115e22bbc57d84c915f2178425590830c360ecc57985610cc63824394866905e2076413786e323360b82107cafb15922a7c19282f705623d420ded1d1207a3dd2088c3b30222441c32f820f0ee2176c2b6864f05ca34e469e83c1012a0fec4b191532252007c1af83510a9e170c2ef824d0a8e11141788201037a304c08686d5179d1dc608886870ee1266e2b486648ee30444883865f041e34f44b185c30b6a177c1fd854f05e21dc45468b23165e468459447719a7a02541e0801f076615bc69c91290952266c3b88c129337093436a8bf317d62f6430346d5865a1b4c36a87090eb6181c6428c651f1231da107c1110cbe083c343899b18f3176c2b6864f05ca34e469e83c1098202544b19129003e0d7c1a885c3023a06f42224c7386d2459a635c369110e26be871872a9337083c84a81111a7a0f0404b8021003e266c0f389ae982718ec260811d1f7d26ce2098c56935f158c30d89630b8646a488383b3097226bc31b863909d63efc22d810d0bae19a433286e30eb233cc8dd8b12935f258c2e180950c4626bc17384c1225926be08e8fbf0c7613ba4cdc1111a7a441c1e089630b6a170c107801f012a0ecc2b78d390952130408e82df0ee307647d1464f8ada43e2107c64f0222083c343d1531a79083e088820f0cbf0c1c846854e841f04448d48d3d0782025400f854701fe0ac42468e3d041e37ea327c111220e34f41fd896322a6153c2e185b50bbe0c1c1e0800f004234f404b84b90c36175c1d985630c9e079c8f186690dc6470c31c8fbf021a33cc9018b0c8c9f158c1d9856f05ca34e426281b10c9e13dc32f873b19ea)))) (q (q (q (ReplayFast.packedGroup 6 0x140630d84af2335061e2808186999b105c334918b0dc60bc48a784a2884f109c8e9918e884f109c58d918f084e28cc57f85e51999463e21391c6a23f17ac07687d90e0b1c1422c50d7882e1814609c7590eae1c247ca8c13094542d62b081a32169378e27b85612429109e6f184272415378e86b84ab0c3a49d42ea82e7231e28e42b486690dc612ac30e90b915562c143248de3021a447c59846578bc2195a8c7d0d724ea469c7d385610baa49ec2b084ab0baa463c584527b895638028d3d0d724ea175493d91a7154149ee2b084ab0c3a175485c5217a1fa2b7a67cc64119f21df286bd27b0c7e49d42ea84271462485c25a856921ad49ee93d91a9162949ee93a84271462485c25a91d6a4eb49d421385d5165e469c583527982f249de0768ec2a4eb109c58952518ac242d2681c4671a05129643183b70e463fbc2524f03882e3c0a920c1a3141948b635886d2937f15a42b08a928e2f12cc26490d5137e1c5a7d4c5811f51483e2e9861b0aca42e4553520d884e2c928ebc5690baa480c85c8aa2a2ff45fc9354f9f9f3e182a666c561199a42d28e3c427163946e62f98650a2eb42e45555097a40611cc2599096a1ef28ec5898c45165d432e20991e894df15a42b08a6ea16b18147cfcf9f1dd1425e2ea8d069e0717cc0768f029fb717cc7ed4f03898e3c0a7edc0ed1e053ea67f2833c9e0745d42514d239a460f5a2c3c5f324a1109e2c384270e422c5a2c3c4270b0e2c6a704c2f10b65311630d91d68b0f109c2c39213163e2c2c57f85d5082e13347d4473fa41e31122d9c5eb082e133485a8ffc8b0f109c17385870e7e09bc89682f11fb616cc2b085d51616462c57f45b38ac2186c2ea8c6f18ba2dbc20b8769076e3fbc2d9473f884e17542b08587159e2c7c5858aa515fe3f6c17b918a8b67129c8dc8e088b0f161c08684271fb6158430d85d50ed23c0c5854587a45a13dc30d85d5084e0b9c2c3873f04d6495c16e82f116162a9457f88c5082e17cc07685b28e7f176491682e70bea432c26191c7085e0a2a2c3c5d9245a17d427b85610c36175421382e7247209ac2c384a916162a9457f8af1082a425a2c3c6230bb20b9c31e858723d51bde87689dc884f109c902873f0e421bdc593902721ee2c32620c4b3095631027b8d2411ee11bde2ea8427240a1cfc2ec872105ce49d430c91d90dee130c884855f096a199438092770baa186425a86650ef649e47ba91a58a7e2c3a37bc6190baa481417384b5151a199432a87010dee469490692798baa38f293bd20d162149d62ea873f16122cc458a91d90935498e93190eca4e71b0c39552718dd21c7287bcb0116462a9c46384171fc21c0438483b721ed469657e8aef08ba4692852d0a50ab1475e1db91d6830b13240c2526f8bd617b455049058992132c4824bd389922f4a936c57514b149ae27b8558a197188c8658f70a4d31acc396525784ea0b4492b5267837214928c6c4ab231945d685f84588f3f44442ab473fa426109e39084271646109c2a58721096a2b8c5868401076e2c042329174884f12d42a58721151a109c5738b110baa187456a84010f3e232a213c721151a1cfc1b3861b0baa109a39fc7210a962b7c30d85d5151a499c2008367076e1cfa933c61b0baa2a343b48fef076e3e2456e5265876e0f5a931c72b0d860e92903c5d5076e18743b48e0923723c0a7a1c3b706d6113c7a186f9021a1ab49038fbe98e711c46395261961a2bf492fc36b1ec9469e20b91a6a4bb2c8c92dc36b22252a362b18a8ca473188c7b88fbf003a48e292cc35b045948e6010841f0339465e2ea91969e073fbc33992389d7b3c0c75e437d8c36175c7db837c9e073b640808f02a4af3fdc12281e6a483003400e9240a0c7418c38652558296053401980e0a4a7489c47c525188261942921d24317f211a44765155a2aa301423188f0a03b186c80e4d038bca340a390c5450e41493e04a840ea49b09142a7524b818a03ea895c5732255492608084e4a48f174c700449989323402922cfef0945490e232847f11f53f362388fcd1fa53f2e2388fcaa48303840a54fff86ca10042388fff089d48fe17890f2a47b105c2638fe0a47710043cf5239876e3e6c2d692378aae48d62b991eaa4670d948685231803a008420f522f83ea0f62916c31322593fa61838fe8a43f186430d8c96a4130d947e9515f896a419286bce0116291c862a38720a0ff45b4700506789f2457c32681d924112f6625c921e8e4348a483f8d630e422f6425a90d715d22be45898b2f082a0edc83350d7a0fe1c845ec92291ac6480c841922d21ae2a8c25a90b8a1af12d491492032106435c85c8a9ca1af10541b29067089e0edc36790d715553f2e20a83650802419c22783b70dea48647e5522da0fe1c845ec84b52452358c9019083245733ac7c78a9e97b3358c5708aa5163a2bc45ec8b0aa44f10541db922588e2419e1b2840108460f5c34d86f897b30d942f38bcd9f66113a390d1a920fe358c5ec9225210612e4914920304de188c33486650d9e1b8c3ac872120ce2c4a390d22905ce10549139113084a04341b180cb179a1c8422286370295419e25c8adf06ca40448689067161d48a62b1856b1471489e86a8cf3076e2cc2912c4b915c22c2c544836522252f6683f8aef15ee0edc29d8bd8a44710547cd5221801a) (ReplayFast.packedGroup 6 0x2c4c25784cd13be068c252449b862a109c2518555090e2cbc58388cd155a2ccc58985f3082e0edc25784cd099e42fc250431589361e2418a826f151a218c21388ff898222ba3c4c49b04de0c542518427090a2a3443145b397762cf407688dc8937128c54683150936194490185d5084e0b9c24285b30f1243ec3ac872511e916ce5758adf16ba2b7224dc5dd084e0b9c26086230b66126c213848510c523d627b90fc90c747fc90185d510c61bae90186eb1621218e8ff86050eb21c942ea84f71a0e12bc90b470b895e2c5218ac3150e16128a3c4cd5f16222c145ae8b308e171774213862309820b9c24dc21509d50c563c4826f05ce128c2138315090e26fc2ea849b0e15211e2f48c6089372c1c5898b33099a2c1c24d8b128f13128c2138487062a2b5c5838aad119a2c4c59984cd082e447a385d21f18ee325c5ae8c64862b0c54328c4270b0f13042764315862a170c2238315062e109c2e184a3090e1214423881b0e410c562518427090e121442382e71e76290c18a84c11a690c5652182e70946109c2428487108e0c548808407081a42ba2aec4f70aad133e26684ce8aab109c26082e70c4615542dd85c30b0e18f22aac4270ffe0b9c183855505b20cf42da825f1f52004c0f34555884e13041738623060e1552251c6510aba09bc2518b110c3a1c2c57b46518f121574137826b0946186c27b85d509720dac4318a31144a10542f3865090c731148eb485d81da3b423c4c55d04de128c57784af0ac2186c2ea922a8abb157457b84b9151a4974588455d85ce1e242ae8f43146115763c482e71e86128c2ae8b150bc2453a3c4c55d09462bbc2b085d515f612bc70046eb895e341a2aec4a30b6615743758b110c3a1c2e2568a390baa15a48ba46eb8b660b9c7a18a311546179c6f189d48abb15742d9c5fd0626443a2aecaef095e128c53791f10baa42e432a875b2022441c5ad44cf882e3f7a251c4a3099e15722c3c307067a162c28d455d96c643dc57c44cf884e0b9c260862304ee16ec267925505a6155619e85972201133e21382e70982188c3a9854b06e6133c6af855f0aaa2c145208af68aab152c1b984cf1abe09bc13585d509ee155448484b9082a1574937836b0ca115762ea8b09155e0dac8dc4555884e0b9c26086230ea6152c1b984cf0abe09bc48484af0ab9133e137826b0baa109c92b92030d0e133c5828af715560dac25c84130be6194427a853f1651133e2a582e70982188c3a9855f04de09ac27b85550972133c25c85d515fa2a8c1b585868aab13dc2ea8aed153e28b45778adb0be60edc257841706ce193479f87230dd615522aec5d515da2b2454f8afb24de46222aad22f10c5128e3c48a8d0946487c173855516c621741c3921f1e8615722aad21f0baa0b9c61b8c4f16c6155461f44a3951a109c26085b3240a2dd408690c314e61c2c256841511fe0dac59888f5089e1bcc7f784a3099a440453d8be1142523fe1738f428e1723fc5768afb099a12bc20b8c0909461c2c374886323ee28b2604c36715b529ce5778b1115fa0dac20984b922cd16ce54685d505ce357c2d98a73181212b492d4c09989a30d45aec4af0aa929ce6af8c55187a29061b58a4091ff313425788fe948312e47b245b385ce2a3448485b31e862bb22d9cb751abe04342ea82e714e62d74520912d05e212bc2d94a41899a105c2ea8ac9095e128c37187810fb240745204a73882e2dd408682e71e8629ca484cd5f151a2bbc25c890897c30ffc9314a7394e649047cd870b0dd23ba25bac42705ce13047b84b6ba48a1da2322c5eb0e0a19125aec4ad0aa907fe93481fe91eb30245a88b7511e923fe61a8b5d16d623fa5bac4cd1fb52dae26684171fb51e2653b878896c712bc25c8c3e94ef12bc25c8aee94870b9c18b811705b521c61b390ec90a30c542c1851a8f132a343c485f510a20e1c2fa91b10bf6177c2ea82e70aba3d0c62483b70a021da4086906690a317d4438478990a21e241c3861d151a290c2aec55d1895290e428878905ce3d0c57c4789948629dc20a878894ef1874546855d15ed290e54682e7240d2146546885110e346c461f885da4be315a428ca8d148621c442890cb10b9290e17385d92472045c2138f3b0e4124269308aee8e43130469884d2870f10541c346c9898611022aac4cd199915468888f9a884f109c3908b170e42109c59184b50e421b24521856304de170c135919b084e468448485d3161a29dc58085e1204e181420b861b0eb21d5c38487390d3a3e547c485550aa24292521c4b514852426233890894ef186c548856516e91b268cd84270e42469c8e3919b084e1c8417386c91486189c2558c7518a6178423386050eb21d5c39c8f952152190463882f10bfe443a521d1c72336109c39082e7148615945488a77150206142f0846721ad290e8e3919b0ba6186c213872105ce35646298e3d18bd242624089088d93471c8cd84270e42290c5b584ab17c231d43648c529487471c8cd861b084e1c841738b630aca290c5488a771502132c233841718263e3a5b1c5d30cca35643bd8c5318be2f5c8028b62a34f09bc8d351c7a352471a6acc5d31ab1471e8cd84270e42469e51a91cb096a483a8cdc721084e48327d4c2e7060e3fa428d81171f510bf605882fca31f43f4575514fa16a2752364c4670d91)) (q (ReplayFast.packedGroup 6 0x30ec36c91af1eda19347b94025878207ac4f5859b014e1d0c2078025012e025419181c91ac626cc0d2848d070d069632182b91e9a3ce446f8f411e2a154c11881a493d715cc6b189b3989a2e3438c848d1876193477f832b1e8d1de60b2873f98061cfc6af8a9523862cca397c2f5065d169e51d91b313bd0b3e0b28f3f0ada0b3a1edc6510aca41921c3cf071ed60cac7a541df97b22eb417a8f6a82cb3cfc29d856d0bb607bc17681651e76130453785c5088a0f04104820d1f1233540018cbd0b363304671831f0d2e089452e855304f632e4669818b0e5e346c0ef4251870e26cc61f416585da15b42ed8f711ac615b427e8f3f088a0824106801f05da14ec030825102ca1de44f585b117b2182c3ac86f5182630f45c6834d187602542128f99225105962ed856d1e7e14ec27e844504120834128801f00420bb41ed8baf06ba3e244f5848d0b622f643058c130eb230f437a8b8d1876169c212864d01960c841f8814b1f32024c0b482b9039205925d7c01f06c234f404a8f9924a927ae6668bd90f572bac63d8c4f191238f464b43db97b201843d5841107b51eae03083611a7a0fec5d7425180ce01842548141236a1eac0108361082212341ed8251199a34d2128c48d182630f45c68c3b0b4e1934190857307e2166c2078097012a07241918f671e8a3cc47788f691e7a3bf40aa82508c9b0d944f543db87b630f46668d5f0ba6182c5e885e10eae476432691fb16352f465c68b1f17a2307a5d7c3571ac62f641ed8c3d199a358c5ec8b8d23b23de461d836518a11eae68587650b351de65ec83db187a1de45d7810d0296032c8658bd9138a2e343ac90bf0dea2bc43d58b0a975f2ebc865d1ef165d2ebe4e28b8d0eb2190c36390bf058a2eba85fd21909922e1e2ba8b0e8ef31de46268b8706411de6626832102fa0bd42648ab887b72c7c5e8877907b53cfe2b685db1e7e188c1738b39217d2d165a28b4b08e62d4a85fcf3f0ada176c85f50c38bc2436c6a550bf8c460b9c5378f3a9e7f14ec79f4bd38bfe3f6c2e84b8585ea2cd24f5cbd305ea2e124f2c4b52475278e4f589e313c93d0679c8f1503e23d0246fc8df1b9531068df91ba970711f45c1473f98821cfa85cc2a7215f03142e850a5a00a166a851cac303ba2cba813cc9703ba2eda79fc0371e7e428c813465d85ea1972140c28102f93f6e1388fda9813012c0478c089f133e2431e50279e7e419c2b690270b35419e01b87428503419c1409099949e15d45285067a4da296a813cf3f006e4014037501d891a3ba2802c083010a16123c4c7891fe13f7e54584c9150d237e46f8dea9e7f146479f4fdb84e6008a4f5c2f705f227aa7d4c0050f813e6e12481c89f13405c0014f79a3b22b825e9cbd3177d307e25a83db15f6307c7bc85a508450f6e64b8c2f243e0f6c6274f798c0a1d8457586e51ea13cfe87c8f3e9a03158c6804f7194de0ae46624f3f9e7e130c176856d0bb60ae433a4f6f82f2139e25a840109cd3cfe01b82ed0ada176c1ba80211e7e3dbc10c8f3b03da29bc12180029edf09740e4811f0c793d967f68c811e87132c62b4c3ba2c230ea79fc4c11e77125c6b18ee9857237ea773c16d06452e364e2817d230a1d8417a86e5175e12d45c684e298df321c1db8c6e9d47103c2cd4baf975e2eaa5c6c6190bc2461417a8ea10802158c5c64c51891a320461d89c50eb21bd4211844f082631421edc5630bae10041ed4e3d8ac6489a46fc1d11ba9128e25188de9a0f130c7c6802301ae1102666cbd9163a2be45898ae9199a3ffa60fc6cf0ec22c7c7c88aea9807341c60f8c029a6b3de46444d319a622e62626cb1d162613246264d3186ca2e3a5e8cafb06ca2baa3bcc60b162a1de457d4b8785ea2aea5c2cb87099a2e1259bc2f505ee2cda5dccbb9178e2f442388bec97732ee423b8473177d341e6178c4f08e2322260fc47708e6307a666cb13099a2c1a63ac8c3099a230246dc2f311b530ee61984cd1875243e482890f099a241a638cee72485318e263890c98ab09e41a94c53807603825d6cb99174a2eb47ff8b8e817f13043a940bd817a02fc2e84c1398262c52626cc4d18a629ac5748af91ffe2c4a629caeb162a3ffc57d4c4d963a05f458f4c4b8c02174253dcc3f182a100453d4c3d959e2b1c5668ac909923ffa609cbd9163e2bac57d91d91ffd3026024808d06460a825ffc09900ce343a5f0c2b924352f2e2f18c6296eb181c4e28ea296bb0bd41904a7b86ca11c47b74a7385ee1c5a537c4c10c7929ae84c915a94c3019c10e430585ee1c62181c3030609297e176806704c2087246fca5f17a1128e2518461094611ec4704015800e0054026837b0761128e5e5846f11bd126e251849b08f2118c6054a5f97b6118c4744a4195ce24262358b0491f72bac2358b0890c711dc24188fa8f131e2423b846114c11e26535846b14bd19468b88bff08d630d22aac415095a2daa251cc37120211b4600449b91ee117c4854315862a128c2ee84270982126c31182e70c7a15541808595067915562aa84270ca212148ff89090c0a1d643ab87250dfe1e2427b8aab10c62c423c4d1ff242e1e2487e8a9c8f1343f43c44909966213dc70d918e90c7232c2678b048f1322f42678adc8937109c25183150aaa1944242848709362cbc51d8b0715d22ccc8e28367021a) (ReplayFast.packedGroup 6 0x1747df471f85ea46ca118c56d046106fe0df859a87af1004259922507ae16ac39e41f580be1d420f8c1f11e6e39bc0fa8f1283e31c7c0f881f71ccd1c7e72b81f31e1d1ade17a82c487bf307c52642699982000c35b8cb480fb01f40448268847308e40f4425f8c7a41cc0a641bf812e06fa129c081249d077e26183df00ee1304254853b0e7e077c6b1908304a60bd438f8b8d0c86097a38fd16f173234c48898ba48e1f093c0eb43ef8126411a1efc4c1084d06fe042826880ef00942b685db05d606fc2608a6f029a05441ef80771a2506fe1758329004a15b42ed81bf0986442431e870f03de098c0da9051043a06a4001903b03da42448bc83b31f8e1e1467e822319c63e646608cc920b20fbc35a906b02be196a387c56d09860f7a107c20f078501d681f807503e632f21efc5db05d618f42e291090ef20f7c22241bf85d615b42ed81bf16890f7e175814d02a229ec38f425f87be1c3a0dfc25f05d600942b68789037e098c0d48a71043906fe6b181be9207020c04b8ea290c305ac7cc41bf84be1eac859825f0f561e242548025028e3e640b4866d092e062c46681bf152a243c491890324a6244a3d5c01d19351e26175842704c6452c19e830105690dd662b83b718c9097e17580250ada176c0da8375221218f424b8cdd193a32d43c481f703ea330465e825f03d11de63d0814d02a2016c53d80bb00ee00ec001875186a2008a387ca8920c90f7e0be84c922da41921edc3db171211dc5c943db88e62e0a1a3c3c109fa0d442224253a106094c5448e011639094e8418253068d0dd66b1802506ea15b417581b5210612a46af8a951bb61eaa1bac56d004a0bac0da84a906ea2c7454490831c010dd68418c3b068f45bc57c8b131f962ba2129d185099241fa11ec38d04963e92118c00d004246f20dfd0831875062e0c58d82836b098c110418b9b4202d60808dc4804b009405a818b22961de20c5c025016a176c2b691090282471415a4139856a452a05ac02505d615b42ed8231098618f42e280b5088a00dc33680030272062c65a84c305d60cd466086b7043230fc1218a7b036a052c830843b04b216342794139804a08c405a866d004a176c2b682eb098618f400185c5088a00dc09c818ba2961c3c0374139804a176c2b682eb098618f466a805700061714222836d196a14ec1948335198234ec35b81ef00ce086461f8347219a29ec0da8cb920c22db41c7822707be196a05ac0250bb615b41758231098618f405a823d02721c3c1ba4139804a176c2b682eb098618f465884d7210a32f402a85c70652049419a9057198232e40a98d3b008a062c12981390d9a0ad4830827b061209640bf86930d1e41b436d81bf07ba21821bac035229601ba05ac0250bb615b41758231098618f40928cc5047a0cd46608cb11a760dd4656814b092a1b3466e8ca91a1a02d43a88ce086eb171c261813904a714641c9423d8bb615b417584c30c7a19b40014231804a0bac2b6823d0a76094c26083db006e0dd40108c3f0ada419c1188b7e87b715b422284ff07b630fe1318c3d843229c619e89eb848607b21edc4a903d6420c4f58c030f120f6c7f849eb892e379c6af908313d62a546ed82ce93d7420c61d8b1d21462a1c5388fdf13d530ee9148e00983f426452584c914d5304e5448e0085ff428c51d42538ada0bac19481250bb618f42e28cc5088a41d40018335198232c469d8253029632b43668155195202d417f84d702fe1a4434283e502251ade81b909285ff354435b4253a0ea000c7e89042847b009417583290ada176c01a9085047a130453785191962331465e853b05fe015409c8cad02aa0ad4859801d017206b465481ef04c6010c660833d044a34ec12c830904a508f628c802505d615b42ed823d028a2d1631e84970d6f358c66e4347812e092c2078bce85ff421401a82eb065215b42ed863d1996331465e8ca5005e2d140d681ef04c619b4660800319aa089482b83471972052c69d904304ae02b417f86b6968b0bac0a58a7b804200747cc9043012a1d961e18002847b14ec01282eb0ada08f4033914b210a19b42b6853b047a098c19e82f1056a125c14a87651806243c8ec8e1c921f31bc70a4765892e14ec336890f1fe229ec5e787651eca387253dc58d1c3a3fb453d8c6c921f125c19091851ac6379c4878ebd0aa642fc58d423d806a08f25a0c2a716820a8a012cb45004a130c79f856d0bb6307c1c98c130b96111260fc1431ee1304e01a85db168a00942618f3f0726171c109874309dd2f4626191e0975f3e348f04b458bb63cfc012856d168a125426183eb175b171c31e4b45804a130c79f8143092a110a542cfed18ae132c6364a559ef611f45a249eb9ffe299a012c0250c4615b42ed82e714de358c01286230ada176c1738a6f203926ce1588dfa8ef3188c2b685db05ce29bc21340258ef20092423ca850aea2a0a3bcc4c1092613b2326c235108d0afe11782be85fb0bd42d342bf857e0bf21c6c24b0b090b3e8138a9682cb46cc8cf4025804a00d40b2853b0ada08f63a1806f0463029485240258ef200940efcbd91879069685e8a54804b3cfc29d8165059e1de40d28bd90a0e15b479f853b02ca0b3c22284ff004a1de20d2c24d014a163c134823d1ac6025c1c6848d034a32040ef84c91e8506964e28b8d0ec6))) (q (q (ReplayFast.packedGroup 6 0x1343fd913a809b01343c742838ade3ef2026c04d0be6114414180ed0c22205c7c987570d7a111c8d082f10fca09b414347a385e2111a308c27b10962002026c451009a43fc3f0404d8c221e3c40080490fd605e46c58179009a114c6df46118f1e114440087e121fe1fac0bc8dc688a30a0c400804d00960124228845b0f461fd47c087571f2a2074265864102fa0bc42b986110fc20aac2e6853910163dd44084611900211443d187f5103a116c7c087571f2a18443d1827b20f5184602584cb0c2219023d2c011000e122407047a38fea200440b881d099644ea360c5eb0d821902228c451103918465f18f2e88a3304c89c87f4850720041418451227617d43d284690fe9114614184510506219440084690f450a0e1418bf30c2244ec41888010f4605e415c8efa8c230a0c5f988311002023c046882510ca17d42fc8325104621a417b8005107a18443078f4e8c2317d44008011000e122430880e1226a1e92412c82517e620042638872904b0a0c5f988310bf2200426585f5104a01243d2817901da3b0c3088ec49063200441c913b0bea20ec265883097e72fcc40087f50ff7131c3fd4c139002132c3fa4c03896a199220cc0af083211625f9c2830c062fcc1598dfc97e72fcc04682830c06012c008865705e22f825f9c7f517e617f440e4bf390020a0c3c7860310970acc42542db85ce0b6a425c0490fd649e43f0445188a220023cdc1dd0ab516be087864888a3119c240879a85071fd4400845117e6212c23385df0c0a1d7c3ab86a90d7a300c60985fd0fc217ec40585df05120a0c2d782f10a9e15cc2924c038bbe17ec40585fd0fc2114c60184670c0a1d5c35e875f0d52307c17883070fca0a161368284983f153c2b9852888a32fcc2fe87e10fea013402580491826114476580ed0f1d1146400884b17e6304c2fe87e10fea119c2ef86050eae1af460f85b108a20a2260fc7f50bbe212c400846717e617f43f086050eae1bfc7f0878e982717f43f085fb1016300e0dc87ba97e720043fa804d103a132c70888010fea2074265884b08ce2fcc40087f5103a132c0258dde97e72fcc40585ff0fc2180c32b82b517c52fce290817c97c7012413f8ed29097200440b87f5227617d4265881c8f4b1e94265879a907b20f4265884a9797130c7ee48239046132c4124bb9896611cc5f14bb5809601242e685bf054d2ebe6ea85211be92eae0b88ec0975309b41798284973f1584392873921362e665c481a103b208625c9c571068b0d142224b8d8a6e3e6a2aec5610ab92e262b0926a970718848ae4b7f8ac2440a17ec61905f929ee3118a7a81e70114079473580a61cd24cdc779084d09862ea899a84b7098412d809896df12bc32a40dd80763f4406e4b458bea134c12590f2956b12142764a8987063d72538c4b924112966696860694ab16046974a4d8b06153a468c311061e0262272c175096e1392423c221043e096c0f6483f80ce449a3c4c05b00b20532385c4b31f991bae17a86628cef12b4889467585ea2aca32ec1011b2519462378483107d19362f0864c82c70bac0b1416585ea2342012c53b0049044625a8d5880ef10747cc402582ca0bb403b856d0bb60ae40128cc514dd00968118165004a0bb4328865d0cee06a40888a450356130c5d7465d82ca0bb4088802509860db42b685db0a32087c110863d219a0f0408f46518222130c42341118a7601dc15c816505da15b42ed81110ce90f6e0a8814d017642ca088c0770572059417680250ada1304088865103521bac12684971bf62ee46018ff107b6178432e465185da15b43c441118982125c03b84a905720094088870b149a194452a4a4d892e300c6fd4651892e0ae48418a4d0ca2158c8324a4d9ec239e41e68f588e17059403b80250ada14647e88c530982125c15c82ed043e29343858a559fe237ea385d0cd1fa21c2c0a34a4d892e300c774470b8982125c08b82d5243637ec6f8870b1771248e1398f9892270254487cd3d0005211e0b2856d23311e2624c823189fe08c2385c2f714a91bae10e81ed0106025c1228ea28cef15b410f8221088a097427f81ec846b08d45e54499843e088412e81ec83bf07740fc41658932059422d81df09d9169e23d8477117912660b284991666460458f4499884e01dc2d38c4102cb14ec0b241a59b7244cc6bb41658bb615b40d2877902ca2a5417e8b330ba61c2c6ed416580ee06942ed856d0ef205948b78ad715860bd45898b2b165e0edc5f9416580ee06942ed856d0ef212646a587630db21d5c7ca86eb02ca174c2b58e01095e2ae2068c67701a11bae2e9856b1c0212bc56644998bc2174c3c486eb0ba629445258499149d1e262e98a5914a6296c24cc563093101d6660807519391bae17a87192452416c37547798c460b9c537473f8706319a368c4b915690f7e25c8a2c834b06945998427152a0bf42e98b6f1bb50bf630f861b17690a061b6841b0725069629d842700ee069456b8ac305ea0bf43688f9516562cbc8f790c0834b109c03b81a50e7e174c5ef91c0834b0f7c0d282808e7f352c3b186d90eae3e5439f816585ea059239fc5d30e7e2a245d58b9f09322ea21efc5d305020f7c17a8719108e13242578c128b4f2b5c58e8ac305ea169c3688f950c822c1a39fc5d30e7d1d463218f148e7f15ac8af473d80b6) (ReplayFast.packedGroup 6 0x229c0bc81731255229e4f88171125d223e45488a702ea223a5c2c2f717092da65ce8b6905e62f7222bc41708ad31360768a9c987712d4570482b801a00841bc45018ac61402212c41308c21092154c3b71f2d017e0ee805f00b2017402d80631cc638bc1db810f105504a615481288f5f12f425787ae8f5b12f425c87ac983f13045334c13897e121481a48298c3a187c41446ab80b201743554855897212bc42a479f876e158c3cf84a086ab12dc1aa4bf385ee389243cce211d1d04ae7218edd02563a7239ec26f0e79045671c8114905f12dc6aa47df8112021c3c8831c8f6b20bc43c87df1c621ed2394c05d00b60c4c3944be585f2198a3e4c01b00120dda370c7c90dc207743df42798042007c13c4ba98ade1d4a5ccc61b0ac612f43324a678c4218f252cc21f110f029482947058bb61c12412c36b16fd1f8e1b58af88eab17642ee8aed1aae2bfa388c9d7162e068c5194705841a06ba373c5dd15e11b1655989410d27043c56f469189ea3b82347c5d9160d1a162b091ce8ccf179c52c44d58be2499a252c06704410fd62ee82ed16710fb60d19168877b0c6c07c43bb8bba0ed615182a702da42e407c438b801a1d521a4c1a11f410c0e1b284b90ace412a142c1b905090bee317862b043209a2021c043008e366a0aec15d02aa362a15ec6370c72053215dc0210032004c00682e71e590a662f284c71fb10a3e2f587051ff909fe31b863b043909162618824846f00d43a142338bc21b52117c88708ee386a111c03b07d5076e17c826d058503ce20b87e281a7076c06980f283cb130c1c941db825a03ca0ddc24503d906562f881b91751060e1fa834c82ff2344223415b82b604ac0938e4a82b738dc0968ee2822b045471341299c523a6c0948ea882633a5c0948ea4822b3a9c0948e9881eb3a440948e9e81e7391c0938e3281a704ac76f40b783462c92059caa703462892058cd93020a37ba057cdd1020a3632056c1cd03920a5c0cc409b895e1292032c0bd01b5000625f8a670001009e175814c800312fc2768485000202dc04d80f300c2058c013842109ae0ca40578051097e1774277838b015a368c6548d9b034a056c02383ed02fe1a4434786850cce1b6c03280b11b1202cc6c880d31b2e08a45cc865c81a705ac16a9048816708bc0f98d97066a1972058cda301620ef405940ad890a12fc277838b085a000404d80f3004e135c19480510bba0ef4056815502fe1a4434786850cce02c415e806501ea045402386db01a637dc24e8dfc822b384424e8e0a81eb0ed470b83ed1c15034e0f782bb1f5e088c0ed80d31bd212746f240d383ca00740ce829901f502b604d885f0002009c030816301e60ca426b84211b6236b46d48daf02b6011c0bf86930d1e19e486280d310be02b407d81bb21fe47146d5893d05f6254a05bc09b01e60004013842109ae0ca405b40d5897e2f8a05bc1830d2619e406a4001897e13bc079806102c6000425f84ed1b0a12141c589711afa114c6b4885f1ad60ef40ca897280030ffc04d806102c603cc194836309ae000442f815908b6121c05b80f502fe1a3c6b48d850e220fb422984d5132a17848b2860482271a0c1d240b7872a0e2c6be4001872a0e2c6be8329013603cc26b8d6b02aa05fc34886670dce1a1409882f1193e36141de83ed1afe0d2424e83bb0226045400080b7079e1b140324131826235aa0cac49d1afd04c607984d71b0a011c194809b02aa05fc347805107da1b6c1118d79046608dc1178d711b0e35cc0ca8be481eb056c0ab8e8c81e73e0c09880f501e604a40968d6b024a00140b5805b080e1034181904882b312fc27640f5897e299a079cf8301e6166419f40f3824a04a45348f83097e17745cc84bf09da3e0c098843b17e604940948a69025a0ca419e82e310be0e541c5843b085a121c2ee8c1f01ea03cc6bc40f5856a153414782970a5a1742079c09b00a235f40798c130452026c0288d6902b236146b8845304fe420407a40f38cba3a247588eb908a60fb40794c1f90be016c1ca838b000a026c02884bf0bba0a041b885190a22163415a8fdb0ba20a5c6bc81591afa011c6098c1f0cba3a247588eb908a603ca60fc09b00a23acc32d81f71add304e1f68d8497e704a40968d6a97330cdc2cb4a698f6232b2098c4bf0262299e21d84ec826304b425f85dd194a2fcc13e848517322fcc13e848508b6299c2af812d0262328c2b7924714d243fc75085e70bca2d1a5f9c4bf085a13b2533c4bf14ce2f8e24384ec94cf15bc0318a6694d3018c5344ab580162ad2162c26d05892e667dd80631455197632e8d7481a301540298e2e815f02bc0684ab5803e0dda0c0c021003e3152068c157020204b401380d10301255e4d3889f02f2259a120c957125e06e44d341c7832a09040e348738f720734062809301fd21a62fb8865839a024c07e484b909605e40ba8896909723840b98960829315bc0a442498492073241ec4c7209d20ee25b90e69073119c67c4831897e2ad2389d0d31ff9134626881130d0a1c4a412cf8d07d5208e185833e8eff1aa43bf481d8ba612f4832480b89ee19ec3568b990a1520061748d128ff7174c25e8dda8fcb15bc88441e183c2109a3dcc19903951b8602e8059042e1ee2058c0b102aa044a308c6f50dc1013602687f488a30c3415a404d9002)) (q (ReplayFast.packedGroup 6 0xe0c1d28f930ebe1a0c0bb82b91bea0e8c1ab83c51bed05de0b78af7090e2cbc0898b05220e2ca43048ae70706179422d820282df116c0899107165218245738365160a29c41c186f9026f1a0c1d041139196357c3048ae702de1bdc0898af711b2253c25e81370cd62cba09bcd5f02de1bdc0898af711b218240bb8ae682272cc43048ae708f2044c5978303102a009459141138c122b9c23c84b906ca175c6af816f1662044c56a86f70bb21de44a78171019a10a483786f30dfa2c147f7868d026e0f448a48b108def15b437b8b23165e1824573853f16222ca4257881282270e945978113121218dc5f1894f15ee037c0668daa9213044c4a783a5165e176417186230c122b9c8448af701be2c44066836508f2113c37986ff12122c142f589c3099e481455549c38c26452a484c9c31d7d05be560816f15aa29044844dab9bb6253c1d28b2f0bb22f3451c80631aa60e042774bcd8ade3eea089c3a5165e182457384c1220213b41ff845b090e2c1457b836514e2044c37c4a41874a2cbc25484b917c62bda484c16f15aa0e945978d5f0c122b9c335c5450a7e2c8c4098b2882df05bc33548138baa13d42b38fb721f919ae594866b165e2ca46af85450c122b9c59185d509ea159c87e867b0cb2203e2578b108cd72cc43048ae70c06120c6a588150eb200943928b23045713d487e4177890620520b7c51d0c1205bc29f8b2e82df2cc417a8ae7101e204c2f084830cae1c6430283f10ec61b6488b907102ee05bc115866a902b253c59885e11abe12f46518b31074a2b546f28ac1129e2c146e388ca9023182457384bf15ee2c4423b8365089e1b3c3b090111652441c6d743a58c122b9c40883a5097e2bdc23b8daa874b0e943048a40874b0e946ed894f10222cc46af86f70ba6352c3ad8908874b204459884ed08b60e92408c8110c122b9c8838b290bc612fc57b8b1108ee0d945e64811902220542778407081a23442c6854e921312f432a92290ace3eec2ed8b22874b352c3af86830c7e180c3048ae7004a440459183ff06ce0e9237bc60915ce15b42b78b2314720d9c6f489090eb21c9437b4de98c122b9c2b68b2306ce18dc8838b2909ea43f439586c31bd213ac1ff8b0508d63e126f4c56d164618245739107165213d487e867b0ebe116c80846099bd22cc42a58b2f1c1219ec3af8d4b08b61822704c5411652151c59184f50c1212148e48af69bd3152c5978609160a17942428af708b6441c5948547164613d430287590e4a4722304c54b165e102427584bf098237a457b894f16222cc48838b290bc618226f4c54b081213ac58884c1129e12fc57b8b2f0bc2182630488ca9bcf13a44ee49099662178448486049bcb188c2b782e51b562bdc6efc5dd211136ae5988d4b0eb21bd425c8dab23cd376e4a786230f6232b4560810f1621371e0b88f931b6341043974dab86ca0dac6d58ae69b5f352c5984dad9b462c126d5c5471645368e6198b2f08de232a651d2291d4130ce2a58ae7186631c62a28b2298672c1429f8b29070613d41b390fd0e561b0c4658bfd88da0e825fdc2e91945296e2b0856914b50ef627c85750a490a8e2fe82a3077a0a9a5fcc5d50bae2ff2477c221042e0b940dd48ed89221024249486391da11ac43148ed91da11bc23d8bf891db23b423088ee91fb31c48aa8bfb11fa11b46194d9b88763f3a144c1b901da0a226cbc2a5054e091c11f4551876e15442ab4d9189ea47226a7c5d71a9d361e2f38d278ba6349a6bfc61f04da1a7226cc2f5248e352c32b876309b235fa6c2c4811a9535fe36c872e8c830bd43204d7d9fca31426bdc1af036215bc36f4d73896a3d426b5c531049135961ad853293f70dac56d49f393e635941b289fa9acb0dac4f94d5783ee07cc7844bc9929a2bd406688c88437086c223474185e60be45e443cb878a0f2c3a045a9829a00cc0a545098caa16a42844d55817604723a2c0330e8935461ad838e967f2cdc59f4d45950a322269acdb31b6e07446da41ff83fe142a1afc35f078134c658689d5146213a45874d2f8b523e82691c5e515f9346e8c382d89a27007c00780da88eb2bbc0668946806300c423a847b090230ca23ac03118b600c423a8c3699fb33f448c890108ba242a491c26f124533f667e91b711f933f62398e4c99f317042e782a4991f474427c8c8e999b0bac19d4ca384c60ce264fc4e11c1d32762578563076e348c0794c9ba26e36e264bc571088932067df82d9021a3822637c2f904da03b423790c298db118459c4c57892a110262ac06f028d2ce6209836b0972108a46cc2e70c46177459c45558c3a175c2aa48d78b9a16fc151416582ca235c17b82f911b13146175833c989f1d0c00791ac875714bc685423f83320722054c0a9047d079e0f6912103cd09561d5876a847f08fc12a4b9d833a07b21d4c3a903052e3629a81c893e312fc1c948eb818642ba46dc9630131138670383971c31136e27084db1ded034e0698e2291af059446d88ea82cb059446b4537915624cc0668a2c845b0ff45c68537004208b2373c5d904c60ae437386331257166427746e78dce35142ec85dd09210dee01e837a915317646b2475588b618cc27586e78eaa17642ee86e708ba119c57c46e78bb222a437348d387fa08b2454c461163905960b288d2914f35ec4a9488f911e) (q (ReplayFast.packedGroup 6 0x377c003810315ce004c88087a6800f00142a382e900fe001c2609053019d004e0258d6f1ae207446ba4011800e004407080db002606b420485470f9e35bc39987a681c3001403f8011000e20c4070806f02c5040e00282e90f42001c0098ba3228502c62ee8049897e299a00ac463227d00160029055016201243e08dd10f4a00546f740b18026408c00381b10a920012024d0230f260014024801301621f2c61f8102816300543c987c10096012469a80b1020a02bc0e88d8e8f972e9c2a4c5490571005602690230b32151c41880148f271e4c2a582b900091f063e087e10f95040e0248d8b020635b23f0c54b1f511f0683c80048f4b012c0e88ddc8f1f18745b743858ace425a192c5670d21023e2b38d26800b1e3c0248011000e001421080e1034900163f8800520461fac024808f064a05dc3fa4325809244dc02580490fc21fd41508f9305e234b2047c485009900160028816811b10ec6294005809601240468385176a197c6048fb11b5e1e4c00287ef011a01240258385176a197c6048fb10f4a44d2046c7eb011e02342a58db1064a208429f87c105ee42c23e0c0050096211479587c09043152c4104dc78bee0e426d8c04d0a961e4c7d88487225e44d26d7c48b00991cce25f87329b5b090c2e44dab8e9243ca6d2c4c30885368e25d80cd084936262ee80bd086a28e243ccb7f025b421c2ae412b90f204ac09681271c5935968ec8d651615077e35981de8d2f1a5c001432789a60c9a491c05100ae38ea170c92305c23e626c2c9bb134213344ca4d6985ca0b6267ecf8d072500c60188cfc9a3710342cd4297852e17425dbc6190c3e2eda0aec15d1b4a055c6c442e19a360b826b2cb1f099a2bfa688c307193f0b8c16c4c7b93c231ce0d18a3c98e321840a34c0b9882307423488f6951f01540288e6083ff15a412781a303fd26fe620890b181611fc62d4611937e2a3c2b28c8c873f117c7e98611073d31166b285388d0b17543424b91970a2e42250c56709410cbe17a832e987f041c619c1051ad12fc61258322865f0cbc82089c497d7263423b897e97cb0724866823b042d229e4538afa903b158c40e424799f2091c1c24be388ea230a5dcc8cd12a2033457c4b6b9f2a430248bcdb11a9519de33b8beb135205c448b4b31912a257c0bc89748b93170c2dd85c90b9e2e72597c41721c603ca484ca8518f516462b38590877b17a41de417b82f205ea0a7c4b3029d21a62f59200907f17e443441df8aca077a079c4af01e50bee31182fa8d1b0bac41f43158a0e0c52326c4bf0d1916e62dc890880eb414403a414984c6052211ac63f0c9906d6301823482d315bc0da40d180a2034203cc16900f12ca60538c9887af175c1eb4b238ade30fa2cec61d0b39211e1748846963715848f44b11895a3112582c4b318e50df62b3837c8a1b159c28644cf8bd6133a57bc30f24992b9e8bd8d10816b040c05a42698c4609a211ac5e1046906d617481b48937218c24d4ad58ac245fa560c2e31fd12aae25690d48a0709c42814a71835e06c40c7827e9483174c5894a398072401a4eec01f01f60a7414f835a86a300dc1a88376870b17041c244e193ba13841cd83991c09277664f8e03073a38324a7c4bf090e13aa484c5bf0b9a17146a848e781b2035c0c348cb848e073233bc67702e605e44b446779f92239a250c5d30caa3a8437485a321f90f2e33486770dc60f2c250417b8e5e41046c2411382262c6c6198b2f02f62c1423385e50c0a1d84372883d16211dc66bd822082f705ec56a81130ee22c6a42ecbf10c15203e9398f868ee305e446545298ade0fd2271c2f30ded10662f9838309ea06e429342858be20a120bdc113163605ec591854715ce100420c8b3102f62c8c2a28b2f02262c6c2a38ae708fa203c7d58770883305ec591853b165210642a2851f165e2aac4ee85e30c0e1d5c35e854f05e20c1c1428ac0883305ec591854702f62c8c29d8b29160a17bc6d1857315ce0e0c20c8b2f20221d7c354852921fe47f4555441998e205ee6d685d5101e044c58d8419165e2c140bd8b310996138c51c85691c0105ee20c8b2f220e2ca480887590e4a13d487f8aab160a17942ea817b1bce28e20bdc17b100235fc1838ac088332c140898b1b0832253c465853f165221749098b310996152c8098ae70e3a1bb40bd900c90bb14fc5948dbb101e152c4098ae6902b132c5f2441982262c6c8f18419160920462bd851e89c7138c33cc2f110011066092832902262c6c6d1841905e230cc59784e30c420c1c6dd86790abe48a41fa802f15ed19e60898b1b101e3562271c65716611166076881088330bac0898b1b10020cec2138ac108b20ab455588cb01da106222cc1131b4620042138dbb101e2cbc2f28ca2883320448798b3082f7105c58840cf8ade098c6bd81b4814306e40ea402f8826179423984b30c0a2ee43ac87570ec21bd437f86e5084a44fc22c841909c600bc0ab8101019e028433c817a90230be413686c0868713a41a18ffa8def09b47fc468d890e1102335c4b1021e2daa304c4c109e5164625c903887a312e491943a58ba641921abc4f509a90c0e2ed914082ef11bc42e416f8a9e164419e4113822605bc0bb8b2f040747ac2c684f082ef05bc40884ec82df044c8838b290c122b9c22d88cb02de2bdc2438b05165e) (ReplayFast.packedGroup 6 0x1d3410c438d91a20e32532cb830049298e2b5856314c929462578ade93c7278c4f046478bc2191a51fc60920ce058a2d5c5ab084527e630f861b14a127de176830293eb17942f18b028ee7234c26940a5814a1dca2c1c0350072054218cc3190b0619ba46bc5bf0b9a17142e585db1b2e02e407c809302da235a4f7c083193125ee199863c8b67217c2d948d789fe072446b49778ac6044a48ac95702e205d448a495f82ea139a49ac56b1269255625a84bd134d253e0b58bf08e9b1d3410e492d898e320a11dc23b0159245e28280bc91e717f418d8446902f188c40b48dd8ace300a32bc61f0cad235667c823e819f0ba40674075823e01d241cc40508160262405c4c30b96239c22047c1801601a463847a597321e3c4c142238446110235bca8d0cc911ee23d88bf08de2bb223dc46108f62302017c4cb005d1a4e30c901a8caf186c5d845b3817204a22d4c30b0131134653385d087e312f44af4305897a12bc4b942c595d2001e0038a9d060a30fc6a587590d8e0fc455982f90d260b121f8c95d112a31bc4b84305953a001c1418c2512fe179c9018567097a349a0edc2eb098201fc666914b213e05ac88080270b521d0a074c5611015001e0038741156622f46378adc800f001c1418b55169a23545a885e103b60bc45a980e883b7200451f8de313cd03a632b8b47099a2d22070c1d90291001e14182f3153a1d0455980070b66152409281db02f62b82003ca9d15660a0c1798741000e23746378bba800f04943d28c3f09ae09b42e98f8f19a20c140ed8e490eb21d6c00383f118de03a436386b701c213423d2c8f318de301a3a0c28315d516ce5df88391775076e1368f8f19a20c1448b8e490eb21d8c1f886c70db2076c35b9071044a16ca360c0ed0d811cd626491448b67027c39a42f385e62cf4179874116f50bce5c882f3170a2d52141c5b321fe1f3c2d9921305061f3c3438ae3035e24b21e2c8df139d0a0e3e787a50b6618844a786870bba0a0c2fa87c102d2052457b81ed173a003400e838b0856414c07d80a707891f063d287cf0b66253c2b7862105d2377c29f8ae3156617542b387c10d0e177414184a907c210e407d8955153a2b7456f88bd23b635620cec19d03d5253e31087a50a521f3c0d78ae30d0e1884294892d9b5628ac4e78a9d15ba2b7c45e8113034603b41db8ec68b6724b48d485b291e309bc2948d6922424334060c0c1055520ee2ea8ee08b6716cc49687cf0bea1e9431081af0516116c2438dab1ade2b8c5158567158e1754157883b03463bcc59881751a7d16ce3e7892d0b660c5c87945b38f9e17d449688510f4a14fc0e685dd207a1a1c61084bf0c4214a407e90f305e2253c2ea895511e22ef45e189ef167a2f142d981b9076e3b32478d20306aa30644fc8c05169623c40dc80ed175525564aa8972929f2f044798c17180e11a44bb492d8f9e25ec4a78ae30a7e298c563483ba40627e44fb89f5111e24b4263883a94c72acc4e788bd14c628ac0bc81a3049e0d0c0ef8c2694c7298c60c87e11835253e3d2894f0f9d1f069018c19181e2d2c6028c1b076e105c3e0497b8c421e943e7852915c603544a08ac715c2175490185671769253e8f5858d129d25564bc895512f625c444a892d076e03b40dc8ecc9aeb07748854bcb8bba2f2a164c3b7082e043c16484a69adf14a42134c218ace158c61047078e0e129a5c4c1dd17112d4e5a9846f168d35660878f029a9f1c8c3398b889a8312dc6ac4d3f91e230145a5817124ed34b60ee8cf492eb12f425a89749a0f068c57140af815e36ca1e2c8bd1a0e34b40828dc11b7a0f146e14d2d9c0e38641e28e149a0f36646cf83c51b3933f676d8ed5078a3b621e3ccfd1a0e0f1c1e28e709a0f3d541ea8e7499fb39dc7af83cd1ead1f7e18687df11a132de430844698a731442288340988b0d8c6d24c3f95d222f42378adc98470bcc0bc90010ded0a66255829898233e7c0894c0b87f2052a604c5cb0b9e31125ffc30718a12fe628d85c31a212f4e2f28d26976b48fc1aa4977982e301c4bb8c1102ea402441e4005800a36225d3c00519f928e60028a3891cf00144734187800a061a5d1c0051af902a600280a891b7001446d4b6f800a2f4a59cc0051a8105fe002817e848b0014122425b800a096a468c00511a129560028a5483eb00140fa4ae7800a341a390c0050e41299e0028fda937f00145ff49af800a34fa475c0051fc902660028098804700140114879800a3e32422c73109a920862df84d2902f010418a47f5819a22f2198c17106611fc60d091968fdf0e047f98070822315ac08847eb800a17f4223831b0e410e1625c836b070a168c2d289af00591fa62c890e48f4f11ec3d341df83be45a23e0c4f90f811f8627481a3049e077e0ef872c8f4b1e9456d47c184da17c437d873b246d1e963e78bf915c62b7c1b5856709721f043d2853f184d1f3e883854c8f970edc43c47c186d61eee1db923510f11e9e2c8916a8f4b480c34847a185d20d023c9c37122320e4a399cc0106d6308a2cfd1c90b3e2ce22a4cc0b137d059e47580f8820712fc24940eb8826353a002c0050f7503862b3878e80ff0bac1a04005800a408a026c5630fd1012e2098d7e8027074465b40119b7237f426f8df8800f03ac0b38e48800b013400287a10812004417482630ade)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x225c235889482ef0284241846f01ca180c0bb8547187d05de30d8b010ac225145de8afc825f474c05040e58142180c159812f08f6179c30191d301ca1f6446340e58c0e1d64384845b0daa0d8c6d280e519ee230420d88c3078203cc1db844b1d9d04be050847b0142120c23785e7025e181c3ab86bd05da116c2ee81770ae2474c60f8b9103f60bcc3338105050e09b455941fb8ff20dbc60983e701b2172c12281a9192d05de05084830c06474c5c88831058904be30180a1025e07ec2518603056605dc2ee8c0700820c7c0b28d4283f702843018b91094505de471846711c104be050860309460284240846f0c0604bc5ea84c305da20c4532412f82ee3094050848308de179c30182c5025e0284240846f17a905de05086030946188c050848108de17740208bd4825f2f5c30387590c36174c27b86d50d3a0d8c09740a18226028445b817701420a240fd82b70c161d8c36c8a25049e0cc449d42b78c161d642e98b99125107ee14480a10ac60adc2ed856d13362a6c305875f0d061d6435889c9144a2a6412781dd03f614ec2a38aa115522a741c183a107aa0e8a15bc60b0eb21c944e480b322d22a9a144c0a10512182c3ac85d3173224ea144c5630c06028414482b717861f6452d8c82851302841448aa70c161d642c88a9e8513180c15b80a102ee15bc30587610dca0bb46138c07154a2abc0bc905f154505de0508a9a825f10441f340a1851205dc40488b1025e179c30287590cfe1d7c35285d3173224cc12780a10a76253233fc61b137a249c2b28d8709622752097c8b11452159445d893f0bce18143b0867f0c362b2c0768109021604bc8e148b19162180c15b893d1365224e5cc88929367180c2498dfa927b15b42ed85e70c0a1d5c35e87590ba612fc69c893c9163180c4d945278c06138e24a8dfa8513180c0bb82b715da176c2b687791786151c29d85e70c0a1d5c35e875f0d521a943ac86c705122f7c271824f1f16028455f44e38a4e22c452784e314f1149e27c81b9032a149c523838314912f7e57681770bb615b43bc8603056e2f0c29d82890bce18143ac86c7137a3e2c4e54b7b88aa09242cd42898bce18143ab86bd0eb21b1c4e688bb15622dec569826d05112f0e2ed8cc500812bb60bb86030a8e26ce24a89b2948711540e68249120522a62a384949013151c0bb47d985da133e26184ce8b9306e456944cf8a8e2992132c56f010609942e4821882ef179c2e986050eb21f6460d87d902ee186c4548af3099e2a3485d84ad1619133e2f386050eae1bfc35e8b010ade0bb440488c7182e2c34267923d164e2c5c60f85bb0b6a290c39048a98fb205dc2f386050eae1af43ad85d31602305c5c88a8d181d1f660bb87d91152158430d8943238522a62f386050eb21c948b485dd115212fc576903d00d62f7c5e18c0b914a068c4554bc382e22f0a5efca2f216a274a5e1c5e70c0a1d8433f80ed02152bb62f386050eb21d5c35e85d3127b2e6449e48a98c060adc5e08db88fb305dc2f386050eae1af43ac86c70fb22bb45ef88a9062a2f0a454c6050ebe180c15b82ed0ade22a44768cc500821b9c8ef80e897bf180c24889b295db164457649b38c0626ca3ecc5e70c0a1d640bb87570d7a1b1c30182b70fb2259418a8c0b17872f0c2718a27216a272a4b2c2ed0ade309a3ecc1770bce18143ac872522d21d8c36c87570d7a1b1c3ec831518161c445e184e302f2289c7fd89ca8fb3158430d91c30bce18142618603056e0bb46038bc50fb2259425a88c48fb31d5c7ca8aff161247543ec496581da33fc294417795a2179c302875917be2b2c37a8177127e22ec6d18ac882ef179c30287590e4a31c42ee8965097e40f42f3860515961d5c35e875f0d5205dc56389cd11762ac420c8c6f0dee2b4c8778ad892cb2f7c4b285611907186c8e14bdf8bce18143ac872517be31c2454c8a91a8e0102638cad122d231564e681a314512f7e2f38603056e2f7c568856f05da18143ac86f5184e2b2c6368ac8984f33146ef4bdf95a2179c30d856117be349a612c26d1561306e5cc894a983303f41fc8cf7010231525e0d1ed178105de30182b302ee22ea60bc8c709c62af2607c78f1619302e18a8b7a980f1884294493d928a24fc44984e3127930163118d6e800f180c00347df860e1f7a1c2c473070918962d086248533119c14c492380a6248a168c2d11b592fc630d8d288a13175428447138c321c4a5f7c575191d0f5e1b283d696470ba459145518ac61542312c6251a5d1e7e257879e963712e458d4b058ac22c121bec4b906f92f1667b8c0a978722ac7c588b897833b944a44bbf8ade377a4b6c4bd12d92ef62588d86933f12f4257899e935312f44d44bbb85f22ada13ec4850b0d05de242827d02ed2ed625c8af4976312bc4ea427d81f633dc20e827c97571d2419d466b882e13343354b7189722dc24c4c4bd097226225cec3f7064d2e462ee856f0c461de46b74b858072051a5b9c5e70bc62dca3a6c2e90ade1d340a44b7b82262b2c55b8a2f1f162a822c5c31118a2162c2a74b478bc62d1a5b8c4bd130d2d962ba811296b72dc42398b5a96b315b42ed8fdc94b712d425c8b5886730ad419c4a5794b6295c5f749a9896a26a24a1c4b9097a250a5a9c8c708de2c025a5c26d1ae92d1e2f285e716c92cf61318bfe9663) (ReplayFast.packedGroup 6 0xa204ec30113d500fe06e8bbc8053044454c856d0c0600fc0888497065208c40f5809d00520c6428f90f5070201cc0e4800f112a046c27089ce813b0ca43f7802981be141c0f885371aa63abc75a8eb700520624112809d04ae1ae434a81a681bb0c04400403f8c0611f42b680dd0222111427f8a99007e0ba461e403f81ba044422284ff153207ac06f803f001601cc431403f81ba044454c90ff01be111427e84ff0fde00fc01187ad0fa6491c3da40dd8c06037423ec2eb08f903762b6922102220374174821912e2211a06ed0f501ba4884088886303d62a66171897186020cf2431c603092607c429b8d8283f712f40fd848308de25c238ac5470935133e24984f084870bac267412f896a0e92088cb930e2a090c0978603099e0b9c1768a99144a2a94550861f02211c5612180a10c0608c438a82630292218c5b8412f8486180c09782ed099e2e94050812f177b08c45914ba5848604bc0508b3d173d04be12180a1025e0bac5d24af795ee07a25d2c603099d04be5c98243084e179c9148dbb025d2e7e3018b709727090c301847d05d60282431caf717fe07b238ac53b0c06090c05082eb08fa2f6491481130c36259a23ec56d0bb6307c5b8424388fa090c2a3886288fb090c4a181130ac60d1a1d7c3a515d505be206840702dd0a668ff8d268487151c1d780a10c06090c0a48263038e0ad446f42438486275c4e7840113aa0a644e943af84860ebc914853b08fa178c63f8302868f174c30583470eb10ebe2e982432452182c3ac8c7f068f480c3324303a406349a121c547097e02841d782e90ae20c0c2e385c5068e1e4c64b800312de40bc0e382431932047c38a43af875e12fc49543af8a760eba416cafd021e25121d7c3af097e180c15a8cc522ba22c41a28929039618a42dc8b9e875f0ebc050856d0bb612fc884879121ea2e4c91482b7074a233c4f08aeb147a120c4164b93897e13bc203858d081a23442a743af86da43d40508603056a33142b685db075e0e3c5c98b9f91be2e7a5c9c7b9172618025cfc9cf137a276c49389d300c60e0c7394b93839a0924187854e88fb2b9423e8b1888231d6c3c787590c362e6420886649347113c4d14b918c7608824bad20312ea470a5bec547188116ae2d5866496ef12f48e649ef885a312a060c0c12241211e42389ef03d92dc62a380248fdf01c480287ee96d32a548e143a1932e26d41c183a096b711dc2274b4b8bc2186469389c18ace270259fc469220927062b589c0966f16540f84b2f8b1a1382447c88f1b892bb61db8ba48157163c055419f8ba2067c43c4a91812a0f0a542c383165d0ebe2e58445085a0eba53cc14705aa146a4c8cdd903a237b2055c58d015629520fcc1f9245a46ca4b6cd4f22d11afe22a8c50889715bc22541958cca1afc0ca496792ce470a286c3b70a19259e4c88d26911712f425789a090eb068c4b04551821e105c2a8484589ee2e7c42248398e922002192c36b064917ce187831110722f3a2f8c5f116ce17bc5bb45f18be217cc630482d912a071c0f847dd8aca2d2a3c3c1a501a61e1a3cdc4f70f351ece0a8896702951cfe39f8c2e8e9730dc624838318011cce4b6873282b717543a5405f91161ecc41687dd00be21d2098c15b0262354a52dd19309dd296635d90370a35293e824816b088d197632e8db6820304046cc49898902178c5b844818ba63a84302898909721d643ad848092d7159c4b54a498b462582292c4f50a4926462f185e716b5259e01b899091d3259c4748179135525ae2b58a908d23175434848e991d2259c4b54a4798560edc60a46dd89721b724d9c2d902d63efa4ccc0fb193526460a8806f01023e624c0cb69167e0be459b8b7c92df296410c496d86ce0d94623496782e605c45f649618baa4652472c91511c924f630e861f174924de66285d092132a146a28909098e319a494c56d0889055e28c854c82ab05540ab8cad024632a23ecc7d9143d24968a38d8086f3007c1bc44fb89f6235a48cc3fd09a5238e2618372851312f414448e184aa14e245bd069197122c62b684ff088905be468816e9013242c48884cd124915262a48c411011225e25f8fba8def37641cc8dd68cc3181433086f6912b377489e8dd0825b04b48b4489399b2332c1cb8cd29013202423f84651215202648c846d18b51fe668591ea8fb30edc50c47cb8ce21bca3d2c3970d091e764858c5b02e626523cac0971f491ac621785d08d57458c6e2439f86ca0e0c1cf46518ca21e7423587948ccf0c1433384af097a268c4c7911513390fc64b683f1097a258488a89668d3b12bc46142b7897a0ada33fc4bd095e24da333c4af1a45061e855818716dd12962528b928a13181c3ac875b0e4a14222c8c61f1b0d118623087e8894b06ac5d3405d80ba016410f44a389f215d426a44818ac61e92233c56f21b9112e35589af094a0262168c5c303760b4428d43458c7618e41a24411896a26621f3cdf71bfe154c6f043318ac61fea179c981130e0e0c4b742b7895e251a159c4b5132104be5ec8d2681cb186c2e9919c8143044c05080e5116d028605080e508de2a82072c0e508f60282072c12f01ca179c2e986070eb6230c914878e85131e3c44c412f8142120c3018c3f106204ba0bbc36b0f95039607281770bce174c30388930eb10a1e23588c083f7)) (q (ReplayFast.packedGroup 6 0x179455b8afd105a14021e9c02f01410e862e985090b46168477043858c3a204a1c0c61f12c10cee61f846b09062302168cd1b0b36101c3ef419b83360b4219cc62117950cde31188f0861718744e342c98bd6205214cc4b10e0d09b62c08ba283d7098c3a6416f86522452092c12517c504462f48bee8177054405d8860805f00bc87f8029005e07ac301816f0ade098c45a868d02220c441878a5511b617cc2fd854c82df05bc01481eb084e36ec5468feb053105be01781eb0ffe0bac0b7910083d700bc87f81eb04d90ace183880084db00bc87f802f005209b4159830b18fe0b244e089cb0b222722185ca8d0226186c18589d7124e35044e9430b860e044c560810d0c2a2d1c6f18a33145e340c51842b385920acc01789cb066e185418543379392179c17889d3114a11bc330430b84da0b2401789db09ea27242f382b3139626f401489c10a9e0c2c08985730c0a077485b42c9a3fe09b41648112861700a4301847b10621532164c5d30c0e378c3ac8b9912650ace30182b3005d09b601790ff04d90af620b879e84db180c014802f056628d463c894b02262a9c55e81dd04da2c041648b0c85670b8c18390ff056a0cea0d3c45b188901f667282bc805f00bc0d38029164e278419b807d163e0e1457d8263029214a46028e51056501f619b8029034e180c174856f04c601f48a58801056a0c24185844b0a9a15f4203859a866f00bc4a984bd00522c9c2b381fb9abe07ea159c8b7198107ee8638d26825f0dac42e4101856a01fa017c1a7005e044c4e287590e721c943af82e90ade098c0a480e903b215d467a88f5076e2b7c2a08b0e805f069c014812f005e0404089856f04c614a458691b5076e3352080c02912962074089402f80520ca457981fb024a040458b802f160104060fd89c50eb21bd40148af309722764131807d1002452c1b98ae30b4e0a5414988c706ca34d4080842883f700a457984b9138a1d6437a910d084a2c02097c02903f62c5c4bb812e83f7069c0148aa703f6177425f87e5157a231c6378b0083f700a44bb81fa83d7180c09c41a780520acc0d3896b13c231cc0f58b1f096a0a8e3128a491a4d07ae0d382b303d6233c151867b0ebe0cdc4188aea866f120c86c42a393c231cc0f8d169022507ae4f08afb147a0dac876872b0d9e31b458441a783e20acc0d382a30ad227143ac86190ba609f40f542a3856607c44e287590e4a0a8c41882438486273a151c1a704fb27143ac872507da044a0d3c9c50eb618642e98567034e437c51941a7938a1d6439281a704fa28ac121c8f5022507c6159802903e20a8c4e287590e4a15a40d1824309d21864130854117690ace01482b3164d0b0e1c08f82856700a451a856b074a12bc58642a3938a1d6439282a313a2209408942a3940e12e45a542578b2a2f2a121c7250486143a0d3c567034d090e43889fa83f70e9425c8af283e3159c1ef83a483d7300c4eb41a78cfe0e92088c2eb067101f62049100809312e423b836503e100a629d85470092310430180290572138c024c547034e044447985fd009201f4328872080fb01240d381110c0600a430587590d8e0c642ed856d0ef2130431089f711e60ae43f58019002e01f40e482a317c2237c13582f10f7e1b8416141a7973e01260d3804916f9069e4bb802904860126088802903d607ec2b685fd0bb6180c4798049034e0dc48d48a4f0572095c00b805901b603e43c3425786da0dc42fe896311e612fc18c809904ae103421684ea84af17f431085db14ce14442e842438ba6182c2088603135219dc8e182b91a2d07ee121854711f6151c121897703f60e92121c547005206d430287610dca0acc12b89ad0486357c693856307a62fd44dc884d190d090e0da86050ec21b9412189ad0ebe1a0c7eb8c93185a3e1c6434257856607ac2a3856d005204443018257066e11140d385c51bbd0cde4bb836305fa06d4302875f0d061fec1d0897e84af0acc0f584bf0bb640f454a81b50c0a1d7c35485471abe095c69341a78572069a159c337036a18143af86a90a8e25dc1d289751352255425e911505650cde0f583370052151c2ed84bf207a25dc1d281b50c0a1d7c35484bd036a0fc40898945129a15d488a832105ea25721f8c3f112d10cde2a381b50c0a1d7c3549229074a095e333899e848731745ee8c0d12be265a0f8c5d303e21d6430285a1243907c637a85aa83d7250c4bb920313ea349a0cec097202906261c1803f93223732014c54700523104014803f08b6056201fc603093600a6088803f033a00a201fc03f0c06009201fc53b0052098c0148111033a00a401f85270ada176c19a83370cda357c001863d0952328c2f08b68807f062425f85db0ada00fa0c4c02904c600a40c48111033a07ac0da82fd130a328a0f5c60300521664267419d8b1e147a0c4c029022242848d19221116100a629d802881e317fc07881e90d76067404b8c088053180c01482430222062487f80dd0ae20ba41108b23001a22c48298b292149069e49488d70689062608890ff0ada069c0888a9903d6180c3f7818883d707a435d8902831312540da81f10311069e0888029097e069c28f858d09dd069e2b68029097e176c01fd109007d062617e867f2452349a01fd229036a0bf415b8d26805300a4088860321fe0092014c111007e) (ReplayFast.packedGroup 6 0x47c18f902f13d60bec275901f0c5e18b42a28a6503d50b06007801f00423f1c0fa9095112508f631590ad0c9646d40014007800e185c3108623003e008427982c50a7e072c65c8503047a2d344f38b5116aa2d3c2b085750bd2338c2c78ce70376330480c8cbd03a232b416085a5025a127c5a4423d8042072c65c8ae50c46140c31081b913fa28042ba82f919c608f46644503966a27b40dc8b8a89e718bc31686230a8a3054532897d0b5629a2003c62f0c5a188c301800714ca1b1453441e383c6109a185c417099a0c2a24cc5750ac210a21e7c1a1005d0f1e1378d68878b0c4c28d43a18baa2b8a1a7cdd11b9e0e6c6e6433b88da374217ec56323a10a6e6ad8d6103a23572121c607138a090a132ca6b15d5090e2f18c28838b0ae403d41c3926a0e944bf41a78cea2b1a0c3cc5515a105be4ab816f02e62fa20b6c5f502da43ca011c84d0bfe008a0a1c03d006e126206bc4c30d92369420e87b28047141c01180d7005e00f4275854106ed035e06b86030572259401183631fd6159c1d0402381ae0bb42b78023098617745d6839281af141c546802301ae044c30d8143095e1c1a0a1c3a1034e470a06bc507151a008c301854101ae0d8c287867b0ebe0cec30540d79b4a116c60840238986141c30180d7004618bc17682e705d606bc15c81431b96180c15c850718aa302c0c3871102f236e20c3cc55109a141c0d785410c060ae454681870c2a0bf463d81c30b9e0fac22d81c517c21c2c1f788de838b14c46f88dff0c8637f20e1c5dd0b4214b435884ec830f302c42685dd05e21db464d845b085e182c4218759049a1c940c385d10a5a16820c3c507035e213414d88df0485050e011862f0bba213421a90f90876180c17582b90a0e0bb40d78a8d0286035c06c85410f920ddc4058187069e070c2c685310b1e460c1e241c38c060ae428381af0a720a7464d8c0b1ca63c641e782a28047008c21a85dd109a180c28381c30572331406c843b06c6130c2a0821506ee0d3c8c18c21074213cc61d41c381ae03642ee873d0afe15f442e4023909a130c283860300460fac2e381c3005e14a40d741c389860fac20d85c701b2177415c83b503861e245734023909a141c30185890e7a0ae40e28541004507162ee80d901ae10bc2c8801b0112022c883876480470364283842f0bba21342c486030e7a0ae466285030362035c2c8845b0986239c0118187042a0714041808104ca2a341e3853501de2f82385cbb123850f1e1b0807b0766182c3ac873902262acc3cd8a2a838b036442685890c06141c217873d0572331406b85dd030e140c473859108b6130c10a83c7053607145c6861500f60bf4610860b23861d643928c3b0226273c020870b22d10f1e2ee84c30c060ae4662821501b214e47e38bd1008201bc1e3473d81b200bc74a81af09d606c44738bcf038623822c4c5dd109a036406b842f0a0e180c2bf857d10ba16222c8c6230e7a16422c4c2b9085e177466285890a822f422c4ca6f0b1244023b2c42f09861e2406b80d90bba239c533802316de070c3b28ee723e521760178e95035e13f427580cf0eca019c2d441e9884e07a2426c10101411a566fb8dfd093a36a2322c695151620f454342d38bc2349a10dc45d099612cc20988690c8a1dec3c086f50dca49248704201840206ba0b6c16d0435031e16980c68fdf48c47da418b8fde062c0e88991089a363a0c5cdcd089a363205ac18b109a02d40838d8a909b30cc6b6435b86b61dca423c46308d228123f7c7ef089a364a416c0fb2496002c00f866083f3093c0fc45778aee46b240ec895111d0de60058378902b15dc1e1480f8106020418e90f28eeb020c3ba47fb89c2183c6a841f79cfa3c840fb8f488fdf264478847eb919609247fb47d391f2247c1c1890c8f7f342c269427384e63f9a1dac5c1076906fe0c1834d1a1606fa1cfc401073d13fe2b884ff035211123dacd13223513462fe86210bb61444268479f898e1e7a3d6c91d12222a1449046998bf21a623c3cad102f2231a268c371085a0db426845a18bfe16823a6c5d511b91cfe7ce80768e17068c51545ada1a216b441d4663899617ac84e86628e0f27540d18a30854b2d0481490c9054a024c07c46e18bf2176446a82a08d7724046218173131514160b3850501f11ae62bb83c0843b404c4db409d843a08840c7809c8d2b2a2c4598173127118e631c83408cff121c80543b58b96173c1da46778baa12e4192466786ce203c115466186ee10fa328c41308be31aa2f9c4010e1516ae0878b8e8b4f1cfc64a44db89b63c8a2d2c5d51a39168e92388ce8b4347cc05c8b408b2309bc0c3452783c60aea284c1d915a9046608c8fbe89fb28e4275c0212299024636680910295040630184eb04c604041ef44eb8a0e138e0d7802e899f15a443a447d8c061532235c2b517f510a684d8b6b0e45109639281f0836700e40d980da87bf159c1ef441198fe349a1efc3d303420adc15143d387be00a463c802907be0f4c4bb83a516021794693861f164e46a455e42bd899a0af21f8c56102250f7e1ef83d307da0c4c20884af0ace348c337899f07e2181c2b984f707923422208c3ed0ace0f4c1ef83130226186c693861513e90fb615b83ec87e3267c69186d487db159c0fdc3a503f50f7e0898dbb056e159c2e98d270b4a))) (q (q (ReplayFast.packedGroup 6 0x42cc90950a8a0ad41998029007e0ae450c811f142a43fc3fa8f76802f14ec25f84ef0a8e060c0008cd309da163484a85450bb601d45b88017085e10ec3a2808701120ccc0148b2b1016384a044ce731eb60f347a940178a8a14ec25f807516e215b42778547030600046698ddf09da166400b8089005214641f081a913e1022625f82810306334c22d85db165602242f7801b068a1eb42888371085a0694431829f010d005e2a2853b097e01d45b8856d09de151c0c1800119a6377c27685db002e02241a28511085a0a5a044cb2b036e12fc28c90c9031a1d1c4f8808901261294064916f022a26dc4dd88490221005e2a284bf09da151c29d807516e213bc000845b07fe00a40da86050a3243240c6875f0112129434183a30609000625f84ed08b613bc2cc858d212a14ec2a385450ada000400b81b7219a1a5c6ef807516e202e415a829301160d144f890c9031a1d1c20e808901261294170836d036a18143af86a9060a45444a6838313260ef44cb408b8a8a12fc276854701720ad429d801700ea2dc42b684ef212a16342cc8697219a06dc2ed842f06661d140568029042e0ae40498b2b0b4e45bc8848d551016022c5748675022102e629d84bf002e01d46af854516e213b422d80b9036a13ca0d4c5c10b9e107415240b98a8a14ec25f801700ea2dc42b684ef212a16342cc86971bbe0004276845b0a8e2cac2f786c50f5a02e40d2834510be1d1c06940b98d8a15b42ed842f010e13ec2229029067e1ac46dc40878c021ee203ac4ef0b1a296c2a785fd1195005e00084bf09da13bc2cc858d212a14ec2a285470ada005c15a8075010e2cac3d180b9085e06a4058854f040e37541f381b916f106a629d85450a260ad42ed8b710c0215e449b40b98a7615142f884bf09da151c15a845b13e217049258a5b034a1eb2043c0870a8e151429d84bf09de16642768017056a01d422d858d0ada176c050807f2212452c19f82d100e61eac3a488611baa036c06981a5129a228c29083ae810f151c2a2853b097e13bc2cc84ed002e0ad403a851308b615b400580fb035600e401a8793034a170452d88430fa608d43d685d3138a168c3ad8627051101d601488df0f45005e29d85470a8a005c0148b2b15d20e0c3644017802e002c25f84ed08b613bc84a853b0a8e15142b685db0a2606ac01c80350f2601d42e083b514b6210c24f82b8802f000425f84ef212a103420385450ada176c05c81a90032005c02c8087011201d46958ddf035a27c41da829b85361a220d6c1ad0082036a0d4c0b90a26000425f84ed08b613bc2c690950a76151c0c185450bb606a466283b506c2299c1dd85df0bfa2dc42c5864b1655162e6af84f382260adc2b18ea08353000425f84ed08b614ec27785470a8a15b42ed833313e22e9c2e0841d0352296c15c874316e2127e884812106da06d430287590e720c148a8894d0706264c4c7849f132d0db659591510d890cce25f84ef212a15142b685db057243fc5b88d330e8a1eac03a88968173000425f84ef0b3214ec2a285470ada00a400d88b1088a1e8c59c8ba70b8a17342df88df0172377c155829b86660ae2000c4bf09da13bc2cc83ff0a76151c0c1854506c614641b8802900362cac3d184f30f8a0db42c58d35056a13445b887cd0d62000414d47ad91ee20243d6890a86db0dc425f84ef0a76151c0c185450a3200a459584f30c5e166400d84ed085a0db4288858d0bb60a5c43185c31bfe219c4f788cb0a9d219e2a284d11015218e2e88a670f710a5e15a8197052d217614880fa909326dc1db89a08b4748a42d143af98ea05f2182c30514c60eba421c5470ada176c3bc8025196e051a3e6cd85108506262b283a4818309bc060408b98ee2ecc4db8a9300c6043c720401b811200640e4801b011614cc014888910ce1f340c4884883870c140e14843936e265464e89a09017044c2ba8b3283f307740fc45ef8bd217bc63347518ea23c723c8d0ff0f21040e2a2854709e2040c27744bd897a15ac32a47f5899a288a3ecc383160d1f262c6864a8f67008c1e947a3965628541c189fe8f3f02cc4e4479b98f62c9a3c4cc0b118d1db63a484468ecb455c1b946d58daa044a39ec1750f46445a385c1b91ba90f1653a80a084c3181c3ac8739022613dc2b086d5014217f430d88ab04c21c2c2b9873d0ab607741e288b88e7b044c36a86070eb222ac30d83c904c11c2e27b85610792155a323c64716ba156417888b903b20f1a1bdc03d06ee12241bd46c980522c1a362c995070625f2358c6b1070623dc0b88bc68d63242c0b88bda89e7457487c84f319a6335433ac38306e9192e5d78dfe818b1cdc07c80c5087d185e1d390208bff274c0d18a2e84f3234c13c92588b570b544f545a5881e12fc1b9458b8a9a16642c544fd9d2a13f22d0c0b9011916465e681ae8b17146446f441fa03e1eac20f416f82de239203ac00300ea415c662458982aa32c22bfc6230f0a406229cc90f0c7909b62c5826c83f30bd40fc40cf89820bac0b48583019d14d65ac854c8a5b298c675450392821fd456d449f876e0bf20c5c18b11290bee2fe80a085f30e541c7801f01f63682162c4170f3d0b0600688ac847b36fc6e1839b1b8902de05b89de83d7160c0d640b7816e28ea08fc02f0fb1001e01086230c42001c11e82c10006) (ReplayFast.packedGroup 6 0x73c0a44105919636d46ee8107020a35c43668d8e850f2fec4658dd484db10dc1b9412d8a9614fc14b8b188093044c14d8ae1054a2c742b1812d00922bc2096c26d163204b41528b1d022609b458c8023050d0a96136853f16310a6e1368541163109b614d8b1d014225dc012851d053609b458e8b750eb21ce458f8acf022613e42ba855916ba0c840ec8abb053f0bc41e3426d84da0a6e2a582978a8a2b8458b8aff09ea43f439586c306ce0e0c5fe81a884db2c742e985e304da2f64303875902260a2630d85630cc90a062b18eea84fb0c6c4d7426d804a301c4a48b1d0ba647943ac8b99022504b629d8b16804b04b458c80250a7e2c72096c025163a15140898b170e2209b48cb812d157509b651981dd0a0e13e40128b1d13ae1c4427487e112da1c8c56785730aea1af43388b1f0502147c55241c589d2422c25140259466044c2b2861b004a071458c85e308210096519856b038a2c64136827d0952009431081c51632178c5198113084e13e43038abb0eb21d8c0ee87390db215642b98b59159e028433782f12366275a13ec1c51632178c1814025963e18640e28b190bc628cc13e8025162e15a420840258a8e009213eca330c0615ac0e28b1916e209b61448b16838b14ec58b884d0a762c5c51989d70e2207144088615159e0c4c1278abb03be044a0e2c53b13ae28cc58b827d163d04b62138c7e804b28cc58f85e10c32180c2e9802512921a8425e402b963a200c08981c5061a147c4088573163200ac1b58af104da0f4c0d0812d076e2c2a136c26d0671071608984f70ace2c740e28b1e85131c448fc402b8ace00ac58e428798fe1fc41e9428596f63752140c4d522560a12130c6131bd504de1b48136846b33dc7fa421d97720f7c88640f3962603cc583410f891206a4242810f043a08d4602893d163a2c1c25581790cca2b5c380923d21fe2ab211ac10f043a12242428c05127a116c58e918d160d08762448b12821f12245898489090a06a4087821d08b62c7458384c7107a1c6c38480f2843b23a4103d0ff0271043e2448b13091212140d4810f11d22c74648845b0c3a47d4873410f8912121464881a908b6043c56091b1021a199438d82071626098420b8500821f12242428c910352116c49e86650ed21c0438d8fef0ce608d42a08b2b021e081e6328c8518ee131c10e410f891206a424282070ae6147c5898261021e2c72130c489160d043e91e864912b6043c59d42358c8a29f210ec21d1909081e27c85590aae077457641c389ee056a0d6c1811a31035e1758da501ae28fc21341a98352231c08880e1038623320d4c001118a12d42a288cd0a8e22f47c8875b0ba6044c30d85630ca904460d681a9118a000446380e1022223320d4c8cf117a06a446382070a8a2332103c8bd050e03844638001118a352c3b086e5120a35ca0d6c54b119a03842a388c6835723140d4c4b50a0e18640d688c701c214fc46641118a9614fc46488c70222233c46085eb117a08ac3918671222a044a070c60301c2232410381a90356233a103c603109a0384464811309ee158440888cf038b0f3c7e141118222071445e854b038a22f446691ab06d620c445f41c5845619ec3af81c50387070c08941c5a3ca23320e1c54b117a0d9c3dd88c2835b204c46441ab8af60f120d4c8cd01c2232408984f7138a1d64392854121fa22f2070c11309ee1584466884d01c222ec8f287590eae1ce47ca81ab119e06a42ba86468357044c27b85610bc63e840d086d504c20f4c1b58c07117d038646685e3022613dc2b0884d1f4247940d087590e720384467851f0ae615640ec90a111722e240a488aa81c323348f287590e72044c27b85610bc63e840d081a90aea03842ac41a9919a178445585690c321a74693411f9712044a088c53f1191040e284811281e703cc0894087838e40ac10c40758e920cf200dc54516e100060008112802f189c4c44001810e01d4000853b0036178c5da80170c360cc205cd1a90142022e40283070b1e153a00dc0750c36006c00085630901006e2a280b916e1005e03a8017000214ec2a3801b01720bcc081894108ee04444ac83650bce3ecc04541118a8e14ec03a8029003602e400080170a320bcc0818941014219b41f08927128e24ec1db836503723cca081c0b90a8a01d40148519002e151c2fe84d30b1a250487f837f038902e631080750a7615142a384c10a6a0bec52d401b80ea000429d854516e2006c4c389830172263200dc54516e201d4000853b0a8e006c3678761138a26d45f590108037006c1b2897f12e625e405cc3b71a01006e045801b17d6268a045c97916b6267200dc563003601244b9401b876e006c7ea82fc811315d4251877f204901d62a2853b1656005c3ec8074810f1514000871480eb15142a38ae88037158c932844f07fe322a00bc01700361664081401b8036151c29d856d0306166a00dc5470755005e00085450a8e005c24d8e0e802f151c2a28493000314ec2a285470ada176c25f84ef09da060c1ff858d0b32116c0008cd31bbe005c6fa82b500ea006c4f880870b82217c15c8a5b0a6a225c161811501122cac4be89b7134226ec7be8994811306d430281c30ebe1a0c1d1401b86c61464014801b007e286450f8a1509a21fd464e4087853627c203ac0170a7612fc27785470306)) (q (ReplayFast.packedGroup 6 0x1413c8075223a369406c82eb148a09148058217224a171c5e5841b0b8204142618bc500da074c102820b03160cf43b9807c80eb09e4805810505d6130c5e280750a7a145430b80d7179501d6805819304f201d42a1821680eb402c0c9838b00e9064e29f800504f2402c08282eb09862f14036861701ae095c0c540b381661c443c48469052d001613c84c3000a064c28c83ea8327001413c85c70a2e2f2a002c279035e001488e85c70a51001609b8e9509d606bc13c900b020a0bac2618bc50bb200f40d883770326183c1d380d7000a084c0a842798a8a402c13c81a90a961c9c41680b484f309e417c810503520a1c6b284691c390f1e26e84da86db1c443c4817300d509e60368105026e402c2ec85f521e647ac8d0876d066a35ac0c58621123214bc13c423984723b2217cc1590b0e04dc17c905d09da13c431d859906790c9606f8bc903522b942368d8285f3037c19d41c581663fd46838a2a81af3374654844d19a501d629f81ca80db04140d4806d08da152c4e7406d85f201b417481c501ae01d419d406da016035c03681c505f20c9419dc0b503510c9692580fb0b6643d421f42f9a01604140d48cf705f20a5e0768da0838b035c493406d8352035c19980df020a402c0e289c9124e03b474580fb00da03f203ad00b01f601d42d9406d8b66002c03641c58352041423189d081af06a408280d708da273c0e288ff108d071608281a901ae11a40968105098606a406b846d115e273a06bc545064a035c0d6c54b06e5035e14b900b05c6341429485d90986035c09b900b0c1e152c0e281ac864b0a5c80582e31a0a0bac2ec8ed5064a130c88e85c10b9e1ae410a8cfc864b152c4f942e381f620e417142f9a0162722171c00b18310a5e8058105035203b44e4423981da1e7c6e841d3a06e08e4628410593a614fc2a5810480eb03ec03a800b110d06ae538822081eb354c0d780f51d5a0f5475540f580d602cc0dc80f4832f145c1b64105820a06a2083c38f2042446a082cb032016041455081b90196402c08381cb003a03ec05a41079bba041c6da410595ba2c0c0d58137201604140cb8d13071e0b040e581d303722a820e9cadd0bb20b8c65c860f0179065e2ec8d83194a11fc3078b61037235c443980b4820b2c0c09b900b154206e408281d31ae235e43f581cf032e2c2464f8bba83a7402c5818aa1037206ac67b8297145e074c0008b00852f037c25f8d0d064906ae0d5853f160508d62ff8b00842f232c35f407d844201f410b411b823629745e741c585d6176483b82150c12109a0d5d00b154206e428e82eb0bb2152c2a28b0103a628bc2b782971bba32e48ed8a6f050d04de11a8545026e2c044e9900b15423ec458481ab145e071408941ab85d2098c2b781130aea211209bc54b046a04dc6e3900b035627244e782f9035106ae2a58545046a04dc6e3900b035206ac1438587229606bc1e3870b153a02cc19d43c783960b046bb41ab9b8e402c0d5823520161c2c1e342f981da0e0c23682f91dae33dc75d432585d22ea2171c6f71bb908d66e383cf1b8e0f84171900b15520c9457a83910b821934805823503510b8e6e382e30a8a2c821e7c54b15c90b8e6e383e120162aa47d88b2d079e159c2ea82e302590f3e2b385d5025a12d4175866285c7253425b866305920b8c55f43259b8e2c0c8058dc71f622cb45548325129a2aa40d48881099a2c3a192c413026e161c09684cb0faa1bcc37f8fe1035104de09b8dc7079e2f246e381370a962b941e78af51f622cb41f38587064a04b21f3c13707c3371c58143cf8a8a152c1c880cb0b82402c1e7843e826f0e4406585c1201604dc21f854b0a8a0f3e55a814f933206a209bc14f026e371c80581ab1baa06e44e841ab9196115419f414f835604dc7d88b09079e04b44f084130a9615145758b2708321f2c0a743cf83563ec42108587114d06ae09b839103560f3c1f081a908c603b4385883f1da10f862c383cd124d0f3e0d58587128a0f3606681a8835710845ec81ab0a96151456e8b0106d22c0430c85670d2106ae096845d09963d8a09bc3cf0196371c805854b0a8a2a845548a9d154e0e0c0d58a9f079a104c22f83690976108c09b86f8835715142a583910b82402c326843f03562ad44cc43cf9f62402c55743cd9b8e402c550893b1552161c09683c78a96151454e8667154d0f16805853f04c60a5c44a43bb8baa27621d7c001035d0a8e8e983bb0226158430d847b075e349c15185e50bc606843d98b02877b12e461c43bb80022d4a1d7c4af15fa11bc0d443a38b1e47aa1bfc7f900f50db62b781ae86c32f6432c41f98aca07e2169c56105a50cce4e880cd124d0cc664d81a8817b00ec68980db1a32144405e432586ca17ca190c56b16ed0b4604a82d0845f1794117430588fe3dba181c0c310b9097e5a385f0818f05ac06341eb8b6e1ec4315862f0c5a29ec0f5820d04be05ac48942fd8baa0c9217dc61b0fb90bce30e866a85c30bb422542d1812e2e72152c43902390a6e28c8c9902d10a1e0128049025a2c744eb802b154a040415a8b170a762c640dc8286805704b4024802b0a8e0a6c58c8049054a15cc28f8b65163d0a9609688c5163a0a6c57084831632178c30287590e720a6c58c8b0b0226013627c804c853714ec0968049005700ac58b429787c2) (ReplayFast.packedGroup 6 0x60414b828f02690a5e47982ae851f141c29f81a90bb2188402083950bea1fe4282861309c202f405a428d8c7e04d4883826115fa01243338b0e84f3454c2074181830209962c691ea830318fc09a850704ca020414690f3062e47ac1d182791f6214fc2fa856f072a18842ec8c070ff201ec1c58c9903020dec477428d863643ca132c50704ca09e631f8135072a141c1b9853f06fd099631f81350a7e0e542fa86210bb2301c28287f900f60e5455a80bd023a35dc0d28db91b52049c44c4261a296095e3098004848b123c11cc005051508863098dd4842f0c34879413d890e001209acb15026a04f4141820b8a962c4a0ffd1530fbe43ca09ec54715bd04d656f81350a8e04f20f2cdbb194505460008b0c827f000431085dd097e164209ed0ff02022c3209ac13515be04f42a38b0c827b2ae430f85670a0e348c3038d270eb229dc15b8725180e008c6984135a3520282041c083010a26fa099c2611bdd048e4f48a1d1422286c07686c1099616c4147411783722ab2068cb670e162852054c3070a9e02a440240cd8002374a05fc56705e501e62b1836b20c6488a02bd111050101564a880631475014e60a8c2b058a3072027c11300a6013c822873b0eb60142029c05700aa014c3ac873900f2203408984f90ac6156a03cc53b100d019606f85dd00c9014e02780518546182a027c04f0f5201e405f805300ae01443fe87ed050e1fdc0ba8417053101e602780790ffa12c43d4407990320354029805700f21a2c7f780cd0ff901e603c804f00a601443d48133026a05c43cc40cd99e6129c20b884e80f302fc3f6404f903202fc02b80cd009e01e4068886d0fae15ac2de88d910a60f5c2a5884081a301e4027812d095616f446c861d00a6015c3e887f30ad6088203cc7ed00f2013c02980550fce207c16382f50d8e1b4c196872f01a2093c3ed81790f1903463e390030f1501e602785f500f2296402980551b4d01e62fa804f14b201e406892110bea18842ec805100aa43cc5a2816b063a3974146881480f3013c2fa805300ae015403c8a591ddd01e6027807901a318842ec813f028216f431e40798bea014402b805514b2398a027c123009e014402b8d66809f013c03c8097012a48441fd832302a2045a03cc04f024617640288055027a33a4068811700f217d487980c7102901e6068805100aa253c72f805500a2034403c8e2b1cd23f1c54784530415045e09180d100a20154674804f0bb247ac08b831f018e17e435c411780a2048c02a8e6b23d639a402781171cbd04f6027908f23d604f46a4815183fe47ac027812300a6014471f8e41022e38d209ec04f0f09045e321820b1106131c43b404f809e1a1c027813d0246014402a811702a239a469e812300a201541f98e651c8a137c096415185aa051a08bc123009e3f1c028813d0c4617641af90f9078234f40f2835d07f6091432f8147022e0b5c35c85f7101a073c6b28216822f014402a8e6b1cd2190c72f404f8246014409e82ed00ae0154731892305aa39ec879804f02a2393c25484c3048a3a0c029805700a201543218e8507ee3a0426f886d047221fa027c12300a2015c49180551cc60b5473d81170c46013c7418529135e09147368e4f065620d42648836827b188c0918257027a248a12bc62302460bb41e0813d029a130c8b9413d827a41da105c83310d60bd4413412384ae048c35a805300ae0154132827907ea082c3438eee84f32f643f987fd00a6015c30e8cf30baa1b8c84642658a8a201a12bc1230d6a14a4122854504ae158c2b3888484af095c5ec805300ae0144132886d15e233cc1b5906284cb175402b805104ca214c1b583d90d361dda132c05300ae014443e870d0d361ab41ec904506d6216212bc05310f621bc42b84c90aa909163a78bd900a6015c43b885b0bae33cc7f787690ac6223211cc5630b39048e0a0812283cb079420d83c0819b13040668123824641da10bce5b1d0e148473f41ff8f0a45e47cc41238d6a29ec31181230b5607b41df800282471ad4091805519f6194c69b40cd817e1fb43e880510002201c29f880d09ea07fc3de40bf842e206406682eb048a08e42de80be848b015c02a82450c461ad465e8cd522f215fa122c4c120ed033640c800508b609140d487a9019a1f0c3fe4245842e206400284870fe508e602a86b50f6e32f209ac4bb00a6014409a422198fa33ca10bc819025a151425a805700aa46440894135879a04d2102c287096a474c2b4834683c70c2419f41d3861216a20e2c30524e208aa0d6c0d3109225f44d584011ebd064e8988dc283171b7c11041378c6e06c402e410584ca2ba207ac1a50351036601581a9178205cc49f40d78526460a059c527084d01f627a84ce80eb1e24886853703460cca039d07d068101b66768cef0c79001629f8545000a06b400282f9201601cc03a806d087242cc19d406da016041417c807300ea152c00288fd00da0f140598239035101d607e854b04a501ce17c800500da041409b900b0bb2152c47e8cdd00ea0fe467b830301f60b8c41c87fb003a002c19280730a06072c07a4075820a0be4002854b11fa402c0d48075035e13ac08d84e1189a368203ac1a9020a0be400288fd00da402c1e281c51ba1001629f800504f201d488e8da501b20bac52282452016085c89282f903c6)))) (q (q (q (ReplayFast.packedGroup 6 0x20e14489b080bf006402c802b12961cf4568405b80b2017c08d805a80bf23cc02f407987e2199202fc05b05da119c18c801500be0b8404288da80bf016c176846723520c6400a904d00be258c4d7405f8ade0bb453088da80b7174c00b8bd900a21d6421380530d6e27e41028656802f005c02c80510eb2016c18c88f3002a258c00084c10c420bb4170804108ce1b9c04c858300ce35ea02dc5d300b6215439488291d25016e47980150e42005e1e983af00b201443ac85d3002e1ebc394882900b5005e2b78059063200544b180510eb223cc2e989af0132346c206857b07a6432400b80c1128636ec02d40178af601443ac85d3062636ec278845b002e016e4bb8664802b020c2fa85fd00b217ec595805f00520094128805b2106177c2e18aad160e2c945898113095a194457484090fc6440400a807905d22f3c1318573108a277a03cc3b7095a28ec02a82fb00f22b0c0868702802b044c1db8b25160e12b455680290ade0052041c5f50bfa01642fd8b2b00be00a4012825100b6420c2ef8b63155a2c1c5928b130fc6044c32883b715d2020c00aca3b05f62b0c0d4801508c61be418a869b06422542041c409165615bc15881050509017e000802480b717d402d8af8804b009402dc5fd00b30064050402989ea13e46464025804a2f642fa8af90bea2c1c14385fb165600a4592804b89ea167a014c547073e2ba2012c5f50061006600c80db0032000400c8025009600a429d90ff1b7631fc91489668053017c00c4025a1fe00640148513003200a401285170671009600c802900961eac01285db0c421fbc20f90e880974684012c019000202e42ef82a30c0a1d6400c80ab17b217f42fd8dbb004a259a00cc01906222004271401989c6012c87f813f00b606ec22382d1061e006404c8067004e18dc02c868c80b743fc04182a30bbe040430287570dfe0a1c5538b0d160248f40d44059861e0b448268a5f11a1012e09f80190096021452a8bce804f0bac05d802680330bac02d80190012016409b814c8097096c09f86030095020e09f9101027e43fc27181570ffe02a40418169088e0b440bf4169827e1ffc27181570152343c03484c10c4216d4109802e82af1304188892b18a104fe09f9107037618fc0ab8395026a43fc0808b730546181414387590e12252c0b48abc827f441c31f8157072a04d415190ff02022dcc1e9813f0202180c10e86050eb21bd48bb8af283770acc27141698b5e2c020abd10708f9012e1758c52804b2d1c2e98113004a159427c8a25144e28bc0258a2c8237000406d85470a8a046c15c81fe823700042a38545092902f605e89cc822f19bc13e859a820b045c4ef40db800215c42ed88b505d2098c0ab80db0a8a14ec2a3801b02d2166c0dd81e503a614e4262829b092a1ed408d8573092a2cbc7bc810483cb14ec0ab857104c605a485241bb8ae2098c0b4859b01b603740ab801b05d202140c5cb3103760034829818a82d3036c2a380dd02ae006c13182e9000215c40b484ff0eea079404281ed166107962a380db04c60ba40008571081e2004053809c82d3055c00d8519165205a20cfc2270505055e87f80db8a8a04e2012c113146e159430180250226186c15191c2804b00040128bd9096e253401f8b7081af301c01f40d18562034205ec5c91535014e87f803f0a8e00042a28f3a807f151c05e85450156017c2b680010a7606fc01f91930b3615cc0298495165d014e7f58052807f017c2b6853b037e151405e80ab00020dc40ab80291656036c0cf8743007e166c80782490ae6014c06b8446833f14ec2b681bf02ae00a40008ae9165628ec0248b07070611940fb403f80522ba45838383007e277a06dc5450002125205ec0ab21d5014e56e920314c62f4c0298b2a8157017c32785fb0bfa17d42b68547037e0ac40508df716560dd452383831be9014e56e8c2b09f2014a02fc0ab06de0dc42b683390c42176c29d85450a22055c01480bd0b82173c8d0829715ee017c0cf90ff039902f62a280ab035202f431d843721fe0ad45d58c9a817b02ac000854506de315c055836f0a8a15b419c80010c42176c21d80bd0bfa152415a8dfa8157036c2c6829701b616042b6876f05321e4416a831111d60c342a280ab035b0ad486740ab85aa0c3429d80db0b0200042b682970ede0a642a2825f041e188416385db0a8e0ce45278b8312f602ac63f834523ba07940d640ab85aa15b406d82970ede0a643c88311067218a405542d5888e0b1e2b6833900020a5c3b780db053214ec2ef85f50a8e342c63f81e515d200044548b2e853334442e191a081b715b414b876f01b60c1c5fc41e58546079206dc0010ada20844948545058e134c2e083390f56036c14c42c79042147c2a2856d00020a5c88c82d506220b1c19342d5800215b488c85450a360b1e2e08299915210fa14bc30f14990a3e2e98d5f0ca9013e02786da8507013c32d4267809e40ca121c2670a0e0a0c1218aeb0bc21b541e9802303ad090e283828304861d5c7ca8aeb02262b947ba8add099a2b7a133c1a1084a1d64028421384261d0a0ffc5491bf503460688b2a83af0d9c4fd418183fe0604283853f159a28c43838d3113aa1cb412786a703ad07fe0ff825704ce14fc87f87eb0302141c0d788df13a90a36309807a8303099431f828d04c2) (ReplayFast.packedGroup 6 0xa1c3338afc80db00ac566405b8a960062015c02b01360062015c0130032060458a8329011e2754015854b00b62ae417a806d146201040898cc90a7e405c5c38ce280db01f4351871e80b7004c00c81810222017c047881708da2bf2015c9d50032060458a808f022600ac5188707084e07e455c402b80da2ae402d8aa3005600640c08b150c321d343bd864115f901b6009801903022c54047903d180a2bbc8d284a90c320bf202dc9d50032060458a80490112044a024d1a50031008e23f805e8033023c5898019162a016c06b8b0d003204d458980230bc6181c3ac87250455008e0478019162a2c4c02d8023011e006458a8b1300b6035c5864019962600640508b130c7e023c02887590eae1d6c39c8f95022601242b280e100da2ae414782e704de42a453b802380462c3a036cb130092038408980510eb21c945bf873903120f24696404982262c4c07281010092030455d84b500d901260808113162601443ab8f9500322c345668001065e456402484dd0ac61362080c113162601443ac8725003206a40808acd11ea20940bd805f15de20c402441019572039607281131626046c080862700d90406009826f162601443ab8f950eb21ce404782ed022642a42b787790c7e04047d181fa8203004c047856f0ef22c4c31f810118d212d40fd410182262c4c30c808f00462f6416940e58026044c58980510eae3e543ac87390e4a023c0728a4b05ce09bc4cd855f0ada42a454088251506008c53640e58032294c58980510eae3e548ac8185162629fc00081091501038631f80e51619006608080e109ea2c4c00c8b150bc200bc2b3834881c32c4c080808f161e008c57787a701c1042602887590e4a1c1c0f84101961a2c4c00c80e596e2023a04cc3671062017a047c1a9011e0544072408f8202026409a8d230c320adc04741018132082c02f40e7802640f204cc0991626120c0738b0d07a60adc0d086250941039e00080e481332bf42368099159a251c0b886aa81cb03942a28b0d0302044407280e70a96017a073c0e5128e039c143817508fe1aaa073c099159903965898a4118fe044c90180510eb219948b6856102362c32060c0011741026606080991626014400c8b150c321d6c5208947097a28c2060c0db161a0264589801907d902660608099050e0ab410b91d91bf9030604c8005090e0ab410b811101be11d46bb409981322c4c1ef8b0d14822a8c000828701b628c400c8b150c32251c25e875b0f2e06a204cc00508b602642438947154606a45778afd024a43c407686fd0d02042204ccafd01322c5405dc181013715145864099800a116c0968947154606a40b98b3f01da1c7433e810a80fb068c387406d8ac60e92027c36b0135005e1ce805e8027004c2ec85dd002e23b466d40178bb2177401884090935004e0368017072a004c3aa85d90bba32fc66b8cdf194e336c04c83e3075a333c023849110be330c26b8cab20ba100c0b08cc70de208a402740178eaa17642ee807c80271d5400981a101761a3c2ed8b010bba005c2f092510fd230d200bc5670bba005c61c83bd025d02ee03686310b36176c00984eb0176039c66f40bb87fa1d9a009c75500da18c42cd85730bb618d42ec85dd017603040098531219a08b410c80e5016e005c3cd817d01cf114c66740e59a4a114c69040c181ce17642ee80c101ca0404505804b1655040603686310b3615cc07380c101ca177400b81b50c0a1d7c35481011412283427a817d08a6148a080c5dd002e039c06081b508c203962ed89d8818301b4318859b0ae6176c2bd85410a62017c4ec85d90bba03045058a1f0ca22f6425d9101126103062da85bb0bba213415582f10e3228341178a20817701b4318859b0bb617642ee80bb0af61504298805f0026283c50a8a031426285c1b48232817717643aa85db0bba02ec5078a151406005c0da87e8817701b431886350026433410c8cb30bb608d204cc06d014632fa009c099002632ca04cc06d197d01f62498cda80db01b403e8cb300da17642ed809900fa1764661802f057101f631986350bba1c141ed406d8176177406f85db0b6a16ec2ec806d198609ec15c8329066a0aac42f8ca1195e331c6558127057e32ec03e8cb30dce01aa05dc5dd01be176405d8bb9194102ee0db85dd01be0934028875f0d4a07540d48333194101b62ec82b500d9026637380b680db18cc2ed86350bb2177431880df00d901f62ed820080db0874036405780ae2aaa03cc5d7099202ea02fc05f0a7e2b9402f8545022601e42b180990aea01f42f48a51074219e43494079822601e44e78731018202642518a9c80f3017c2a28ae30baa29449018078818302642f4807d14a2017c2a28ae3074213d407281130ac22fc4060869303b20a7a072cb65013103060d3869281771054389407d80be1514528920315c6273c03e8a2a817332d45e540ab8c4e430421487830efa074437785248153184c78b409980be15143a040838ea23c7a02fcae900be000461d8ae90106174c901852d00a1020e041811b15c5020e57480510eb2141c2e99203184230ec332405f84862b8a02cc2211e69005e089801700b201443ac8bd901c9016602f80590236014a02fc0510eb2016c00b8bd90ba6020c02d8017002a0264143847300bd026600c8017002a2bc456482a30e79)) (q (ReplayFast.packedGroup 6 0x1ba411f8b7e808b060400088310f9d0096013856f05ca027c01281130236011418b8313180e013c10c821f12de029400582b101ee03d2027c0e70952188c60380510ac217540d0804f0b9e170c13b808f06c60d9c02f810f026e10fa027c2e501610116012804501e50096089811b0c36035c01382e50ade027c0128219049a01140514025813e011417880270342013c18b8313004a044c08d80d70c3603341728623004e036c07f817303620ac401c80f4809f01a4063804e80d3009c17880450342044c08d821301ae033404f82df017e01a45c240db84ee0462066c05121060df404e40bf823609d40d8404f8226046c02884f701ae01140d0809f05ca3efc086822f04be0064117804f0405028e8418bd9014502c61528fbe813b027457840a385e23eb40f6409f8032046c02880450226076410582a8813b2b241aa813e811f13dc2b0861b02b5021e15881051ba901162b782e500321874076823b000201443118bbf0226033427b823f107500be2b78770804f200406d8027000e0dcc11a802f00ce15bc02f8263008a166c04381490a9a10e429780e3043a2492043c2630ade166c2b980db02060142022c02f116a101c20681d3027100be0038027092e358c017821d0087037c6c1402f85d215bc00380271ac6125c66e808f01b6238c11a8e06800f027c00380dd21fe006406d802f00a1001e174856f008612fc5df80b10202044c013846b000e00641748263065215bc0f78795010e0f0c6608cb919aa089c02283b91a76162414140438032009c174826301b615bc23580430b36092c2a6857b0a5e15f404e8101011e224400383c307c9027602f82b5230610dc03d404384c6009c2358207008606b408040438f2a40b42074027804e044a017c5d5033205540f580bf03fd009e8a58027179e101420582b5116a074c40040278a820ba413180db065215bc0f7857303a2200412587a103521144802858507ba0ff415a8295013a0c04021818b013e009c04781450282064c32e80a3005e08940ae8282805f01444b6802f15a9074645a840508160e3440041b589ee076414040f38226046c8be80510ac206d4089861b041219a4371822f01e506d604f8113023601442b0917d04ca301413381b503a207dc0fd8acb096a0b22133c26703fd099608d917d022601442b0809f03fe09940f6826783320a1c0f585eb096a132c37542658236044c028856109ee07fc176826f045e097e00c811301e6066438686e30bd60edc35687811ffa429c2ad405180a22c92014c05100510416028810481a3014406840cd80a2033202ac05100a903ce02880f2821f0144087425b80a2202a12cc051165502de02880b684a3014417f424980a21d2a121c0510d7508fe02887e284770144445423580a21cca119c05104a108be0288908845b014449e422b80a21e72114c051176d08860288610843b01445dc421780a2428a10ac051059d084e028921e841f01448d8420d80a23fb2105c051201d08260288c90840b014440d420380a230da100c051173507fe0288b0683f701445c041f780a22fb20f8c051127107b60288ad683d7014456141e580a22ab20eac05115f107460288b42838f01445af41bb80a22a2a0dbc051152d06d60288bf6834f0144633419f80a232220ccc051166505a60288a7c82bf014451d415580a225420a9c05113bd05360288a0a827f01444c540d780a2374a044c62304de0222067c1c70396232c15d405192ee0064028875b0ba61e3a04fc0270a5102462e3816880b30e542fa838308ca1efc02c40479e0a3dfa013c0270c560bac1318219207607bc1948cc11972011411390690b120cf469d82591a9a099a013ccc50652009c6648003008e18b4175820d03d60532023c3b320b2011c0f78cc1045240c469e83dd02be0a0a013c62d0c56188c0f782eb0652009c19a9057012216241048cc116da054c69d8ce1236a0a0c1f48cd480cf036c033407389160012033c067019e095c06b406789820bac06780d700ce1ffc0f78329056a098c62880730122074c1ee813f196205546608cb916da027c0cf40d7898201fc662821101ad00be0d0802f0fc62c920c4c45f00bd061620a84b307950606101848b090e05fc10191eb04ca122c02f8613075601ea0bfc54506e505f627083b100bd05ee31b8b908027004c48b417580263f8a0b9c0130fdd05c6009835a82d3004c1da4167802615da0b0c01304e5055e009850482a3004c11f413f80262f3209bc01309f903c600980f0826b004c6a8412f802614aa096c01302cd049e00988168083004c020412580262772085c013047502b600980ac8213004c439410180261f92076c0130ef103960098a6e81c3004c16540d780263eea060c013033102ee00985968143004c10a409b80260d4a047c0130c79022600985d080b73bdc76e849d1de9012639b80f9083a0e4a015c9e31be100660158acd009202ec00c4049811e01240d4805b00320014044848f162a2a8c0968afd08b2301455c40898352006404784c105d601240028bc5090e02245ab8c3101da184c6ca408980b6017c1b2805b0032023c26082eb009200145e2848715462bf40768ca90eca3662036c07b00bd012600c85450092016c02f8b0d06ce08ac39586cf00da29dc5778fd315f901b602d805f161a012400c806d0cfe) (ReplayFast.packedGroup 6 0x58c0338237189e0bac13480a080c7032c25f813d0002009c028806302c60bac0ac814b08b6049c277906713e2171c03b80bb02d63142031c001027a009c0d780b700a202640af822101a2143c395872d0d961acc09e800100a2026401382210586044c0668063064207f42a98e5881a315cc09e8013033207fc0008051022613dc15e8018819b04f40aa40c7841a067c26381a6817f132c03484e4816700040288099047d029e009819880bf0e5c02f409d8736017a046c47900bd022e1cc805e80f711b402f40798706017a034c46500bd01662f5830a80af09840134053801a050a027c01303b500fe0098015802a07ac01f801912ee0664013811b22fa07b417a918b03fd00fe25780188053009c2b5815e804b07bc0a980b703f10056089861b023601448be856109ee005411d86590d5a00940ec828100310096009802722fa186c02885610476195427b81ed0332009417282d904d609bc0f285ed05ee1bec00c801303320b943118735082a0a1c5df81d4802b009c0f68013033215bc01282e50c46039414380f303aa006400a82dd05b204341378a7303c9005601280190026009c0f682e50c4615bc07280f303aa02cc14381130236014427b819903b2078400a81e50bda0bdc03c871704d604340f34015804a006400982e50c4615bc07280f303aa0a1c089811b00a213dc0cc9123021a015a009c029002600542a28a8c805300542a58029180e15141b99107008a00fc3fc848f02f900fe0148c07002a188483b82ed0a9617d42a280450b1a166413c80a71fee05ec13f802f087242cc53c87c0802700542a585f50052011401f8013180a091201fc045050e013c00a854b0a8a00fc014910700a6301c579805f0352071457a4053807e014c30f80150a96017c2a2806907760162034c0150a8a01a401f854b00be0ca451a81a90f0e11fc7fd86d70dca139a034c5d5007e014c30f80150a96017c02cc9e50351014e01f804f002a1514883805300b206a455e8179144e2afc1a189ca80a700542a5805f0a8a00a4883862120ee301c8d484a9172a2e5c1c28018809f00542a5805f011a11c400c84150c3a0f4200ac0150026013c0298221045a0054009804f00a6441c12c804500a213d405b8feb12c1013e0148c0703aa0054116811b00a2441c33b8258802b00a402282e7180a0054027856f02360094028820f0a36044c06b85730b1e03a48418360809f00a40228426807f00fc0f68029008a009c2138068807f00a401f804f167a01a687f8012809f00fc0148019180e152c02f80451592013c20a8287160a044a027c54515a100fe0229107005215142a5803f0632016487f806900f6061c0d781e914ae2b4484d87230e5a19cc3598ab11452044c0ee8b8903be3c2c0fe824d052601846ab87f90a42013a03dc03f21fe1514568803f00b243fc2a28a570cde15cc034818721361c8c3398ab1023e28a2034d10715a501667d38028807f00a40228427002500a602c809d00be01a4009807b0052441c02282590a9a0ac401f801510a2073406887bf091a358c5444059817e027402f808b00d2441c02285450fd60a1c5538b210372016458040bf813a017c0228c7f06ce027e3428112813b01a4014807b220e01142a3854b044206bc12c820900a202dc15884f51a3e2582045c09d0116017c2a58152813b054c2a289d881170114143808b0cce274a045d10713b5021e1b3805e80f701a4045801280d343fc034862114ea05d401491a905dd01a60148053095201ec2a5811300d2014203dc5fd09a600a42fe807b220e014c2a687bf00be01142c6848f086e0a3203dc5fd220e1efc0148053008a29d42c6805f035e08f41b6834e8053441c01485c30bfa17d4009802504b2009c6b481cf010d00a60148013234200a4009807b0a96464c02f91070ff2039c08d809f04da0a2a03dc029002600942234029808a046c05f80510226441c12c807b06c6464c014407b8412158430d869080530114089811b017e01442b0917d220e186c87f854d005205f422d810f0466111c58d82f1013900a68d480bf220e096408d805102260114310856f0a9a08248cb8155040a068400c80290ee605c41d6800f06b20e240cd811712de15cc31d807b0aa205dc1f58202817f044c0d491070a961efc02290ff00be186c08d828708fe036405880c707062b2c58080bf1289031e30d8ad31642253405fc5d50ac212dc3d2882e81633be43098f00811b0114143407b95760b141004069816e465a009c04500d201ec40791070bea152c3fc805f0a8a18840588fb102da06a40d28013011a09e414640b1855e01ee88380690bea152c3fc8dab09a61634002861300be15144e1807b014b06bc6cd80a3834a1e246e5409f851a05f2034d107008a01a42b685471486027c034811b0a8e017c01f801514b2441c12c804501460d9408282511e4e146478440a3802a09640a681c703721efc124848d1ac63cd204fd10704b201a408d803f034208c40e58547002a2964022810504a2358c2468f2880d3441c12c805122fa159c04f80b7004e01a40a981e503d607b430f8194813f01442b3910704b213d4022828703d612d41c0408f856a12542a48f1a80d301143108bd90a520822027cf0d1caa07cc7884045808a005426981810032044c0228573076e0004028855d0e76))) (q (q (ReplayFast.packedGroup 6 0xc42a280a4800f000400c853f000a184c0188489000e01b41a5834d071e025400f811d0d29001e00080050c26452c01b8001004e0014309914b027a001c00c80130a8a166441190cf009206943c4800d1e39009e00080050c2614fc1d480130b320cfc4658026806f1d7400040078026000400284890a7e00c4689838f0582184c03680070396009e00080050c26375429f8031027a116c2a285990b1a452c0d7833f11be0bc40d48dcb004e37fc1b685210161001e00080050c26122429f80311a260e3c03682c1027a15142cc914b035e078c0e488df1bfa006406c89d913a6372c0038c7a8063000426182eb000a00c403987528063000400286130b2a18e2013cb03143611a4091400d801a318c48d400d899a0032011cd951bea192c2268b02803720ac036401582fe0002006c4c9120d0026000854b00021514000800d00120e442e0843f0bf233dc1984009801a002426184bf00321ed400d843f00463f1c12a8533010a025403880c9018a02d400a401b8002130c00687b5001212fc0d98433058214fc1c7802702fa094c2cc8737003606a404c80ae804700340114015835e1e240958014804710fc25f8031018a0cea006c43d001a008c181833a806b14fc0004023800210f4218862d001a183c04d86610012130c002838b156a12fc00c853f004e0cec42f905d01f20fbc01181a8804f12fc3168637015a042c68a8902802b005444d400d80022ad41c885f9029d00260048001007210cc006803b0c7618dc02e80390986009c0d4400d800200e42e083910866001426184bf03423a541578037001a00d401e817d004e00c43ba80c9018a004c29f81c90d120bc401f81310252022c08a403f913a227c4518499114100f60008433007500de0008039086600dc01dc53f020d00de000863b098600e42e083911d2a21e4066818d000a0abc25f817d007a00c43ba858d01de1a22004c4310012130c0d4843d006e02d201cc3eb087e4474004803900521d1431d86370b3206aa01cc001006610fc88e80390bee05f4689838e807300cc1f5862d02fa00e40978134807310fc1f58009223a18b42e680648067152c00040098002152c0008223001e002421f80330a7e0e3a004c0010a7e002200ac05b078e011c792849d1dd9002611180092042130c01c8015035100e621e833a806700ec01c803302fa16640bd4015804e0054014804d001603e400c8253007d013601e8fc5088100f601b817d04a6031201bc0010c5a0ddc55a80fb0bf201d4148839080531514000402780021514000853f004d008e00090f3006e00f48a8802300f600a444a892e804f0054013800d0b96171c2e08065016a04b4018838b0885008e000800515960a1c0118129070e13244cb403f8002001401f82871096036a01fc07b00520a1a018c43104a605f2013c0010b8208e41c8802701ce0cdc21982950169009e00085c1002a0064009823910f2187420e85cb0b8e04842578027016a04b4040825302fa32648a8894500f600a44d28025134d00a62638e1c804f00040028435007200cc0be8be50eea094c19187370d11006e00080051039005606a8000800f01e42668e10800300fc00381ed0032009c00a80130036151c00080c7005215ac0b481f1037617ac05f80690e3a1bb429d805704b100a6009856b036d009e01380a70026005400080c704b206f408940278a76005606b8031005200544188059004e004c02885d504cd005600a80a700a2175430c823b0cca1c6c0538155050e07fc59f81a8805300fc1108019095e18740288087015100962b38066802b009c009802903320054012815e805307ac01f80590476088402880b302be03440a94027800e07b2012c0250225001e00c802702be001c0008051005208ec08984f7016e02cc02a850c8053000401884bf009a0bac06e8831035e02dc65a804f01e2085c6e44007809a15040718031000e027c031808f035e02dc0898051005201dc02691690e5a1acc12881fd00c202e465a80f0817300c424a8549166e02e204fc0e300a2021c04f408f81c600c400380b7035e023a071c53b009901de018800702bd019e0438690809b00640338013009a000406385470a923872033c04d000222a202bc07908ad01360268031000e0882026c04d0062001c05b801304b2014427a850b0e4619c40a9825b06ae0792026c031000e088405b8051022600c4003801304b213d428587230ce60064140804d00ae01da018c01300ce038c0318229210625dc0cc81d5050e00c400c84c90309038e06f8067043a2f644bb849100623aa4678824301d608aa033c1d50026019a068c1a30026034206ec62322ba0162052c1af014a217c069806b1b95036e3558dc3013a36fa06ccb03099a24b202fcdf300be37d2068c1130426070a04fc23b013e0142027c059056a013a066c01d04ea06440c789b3023902a605b8fb88133008c38840778aea085203ac09b0f69019e00a815f000201440898b110031018e0098b7100b3029c00c81ff02260edc257805109ee17541738059229209ac38686ad050207646404057a14206d408940038006018c03380570006018c000821d000a01d40d7910d043a0dcc0eb80a880e7184c662406780e60872001c4c101960bac0a5806702c613bc3a18c4f001601dc05d9043000501de26084ef0196) (ReplayFast.packedGroup 5 0xb3439f400790be03e454886948003000c00b848f009e3314000800b003a0084138838f168201b421681508003331400180010a0e013c0498097069a055c00b8507000e01b2005ccc51bf2000c02781c900160a9c02e826f00ce00341a6805e8017000c0e4800b012233140008507009e058442f80f9012a00641a6806d03ea1a52005c00b001e0e3c036800d10be03e400c8695012a1a7a006c0170002141c003cd9b01e9000601481a90002317c0038dfc80030004017803f099637f2000c01708b637f40038c5902f20002003c02b0031000e0198007001a0fe401a8029002633dc3a480fd01f62194040800b018610e42c6859911be2784041800322420b6c0378056801b001c01a800d000e005c6628df907f200d4014805f0b4201440848dd5004600141a880d304da13bc0088240804737e402f814700320d4434a401f86f201b2006c38f069a007c04a80fe800f00d46fe8031050e011c013800d00e2001c0308dd4801b003402c802300262cb4584870b1846033c56240238026247c38588cb019e008a02cc013155d011e265802f1606274c55081b905ee011c6ea404d93e637ca01bc06d0d5e166a006c035002e00dc018804d01ea0b04689843b03960e3c036800d0f9201ca01bc033006200da023c8cb1be100de24780168063011400b8031006e037c0d28110806f440401b859301d900de00b803100a60114880803700b601640d28dfd1b2a45cc229876b1be900de02280471be1008e02c8df0802f00cc0118017006a060c0148407081a00dc2d284ec802f00d46fc8033002d00de0358dfa804737ec0148035006e005c0278df90b1a164c0c1806b1486094c55a80ff0045005e00b80750c2e37d200bcdfb002e37ca03ac09d1bf501ae6fa808b1be5015e3cd805700d62fcc3cf402b898e0a1a001c003005501ce001816e80e3000c05e40018d560002034c1330001019e001819c80cb000c0df40638d320002030c7eb00010176370800080b7000c4c040598006059202bc003030d015600183ee80a7122c00040518c1a0002027c5f90001013624480008093000c564404780060c7a01fc00317cd00f60018ad28077000c56840398c26000201bc391000100c62438000805f000c565402780262782006d1630001001e0018ad8800b1a5400c40038002152c00080050c260004003800d01be001424780031aed00360008007000a123c17584c1001a01fc66280bb2201003612b8000800f00040028613000e00c400690f5000200340028007086e0ba4662875304220d02006c00d00020014003843705d215142b78263005e0404029400d8002001c00284890876)) (q (ReplayFast.packedGroup 4 0x5c000805300c63314003800b002235dc03680df22e6164c20380e102760f0c002400b8002005c02980290006018c1b9800c800f000400b8053006a33141a6838f0b72001c092800a801b005c0008003001a014c0148063009900360018001002e014c01a8cc5009e003442f8011001e0a7409a806d02ce0012007c00f0022000c000801700a600d4662802900c6237c0cb84eb035e0e3c01b80410b1a192c5e440118002000c00b805300c60052007c00d0002000c00b8053006a00a403185990b2a003c02a8065003e03e2007c00300021664006801700a600d4662802900c6013c020825d1792003c14e81c9026a006a007c0010b3237e42c7801700a600d4662800f00be0d342dc800a801f00d430b864a801b032c0068007000600040318035002e014c66280411792229c00a806d0b1a37fc2ba8fc0800f000c000801700a600d4662804f069a001c09a400d805206bc051400b8006013c0058089012a019c0064001806a0002006c12d0541002e0488002800f09bc001809700ce0172000c0330032001c00180010b1a005c1d48cc5009e1dd40a88dfd0c960362003c00b0006005c247841b083a006404881c9000e091a005c0030002005c662848f009e00740108271168203040e0842b00320284003805d001646b434a400b8006) (q (ReplayFast.packedGroup 3 0x2d9410d81a880130014003802915e606a42318b00800f001400980350066001c57d8b2d06d606a404680090df219ec6c84009800a004c0068afa800f001401a8003000e002c5168af5001213a2005c007006606a401a800306d602340058a3709ea00b439586cf001b113c00c400ba1da0026224807c800f00140198035000e2ed400281a915ea0dac04686190ace16b2003c0330c3200945b285e90006001c17a80aa800f001425480e70da1000e0148003006a00f2001c033000a06a4024808d000600ba002c0330002002427682870002476c00c84d70352371470e8179005600ba001c04b0075000601c80130006) (ReplayFast.packedGroup 2 0x28013005200cc00089d113b2278430c89d30312104c36e40018002001c014803516410006000800500060034127800b050e00240038029146a3374020910d008500360058287008a00240038029164e2d94034858f1c3d002e002800700522bcc0098b271602)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29427 : (runProg 6 (evenMask 217) (s29427,get4 s29427 0) p29427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h38 h64 h68 h76 h80 h84 h90 h102 h107 h109 h111 h116 h117 h120 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s29427 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4286 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1103,(R Z5137 u84 84),Z1103,Z1103⟩,⟨(R u38 Z2041 38),Z5670,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z3069 u107 107),(R (R Z6849 u4 4) u68 68),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z320 71),Z4666,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1361,(R Z5286 u109 109),Z1361,Z1361⟩,⟨Z2261,Z5845,Z2261,Z2261⟩,⟨Z3439,Z7022,Z3439,Z3439⟩⟩,⟨⟨Z547,(R Z4866 u76 76),Z547,Z547⟩,⟨Z1580,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1580,Z1580⟩,⟨(R u121 Z2547 121),Z6212,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3718,(R Z7470 u80 80),Z3718,Z3718⟩⟩,⟨⟨Z783,(R Z5012 u107 107),Z783,Z783⟩,⟨Z1767,Z5519,Z1767,Z1767⟩,⟨(R u120 Z2859 120),(R (R Z6743 u4 4) u68 68),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3885,(R Z7837 u111 111),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4322,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1128,(R (R Z5189 u84 84) u117 117),Z1128,Z1128⟩,⟨Z2136,(R Z5694 u117 117),Z2136,Z2136⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6887,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4747 u76 76) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1388,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1388,Z1388⟩,⟨Z2316,(R (R Z5958 u4 4) u68 68),Z2316,Z2316⟩,⟨Z3509,(R (R Z7072 u28 28) u80 80),Z3509,Z3509⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4899 u76 76) u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1602,(R (R Z5403 u26 26) u90 90),Z1602,Z1602⟩,⟨Z2632,Z6374,Z2632,Z2632⟩,⟨Z3763,Z7548,Z3763,Z3763⟩⟩,⟨⟨Z864,(R Z5034 u109 109),Z864,Z864⟩,⟨(R (R Z1842 u4 4) u52 52),(R Z5560 u109 109),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R u57 Z2938 57),(R (R Z6760 u4 4) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4483 u109 109),Z88,Z88⟩,⟨(R u71 Z1167 71),Z5212,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2185,(R Z5767 u109 109),Z2185,Z2185⟩,⟨Z3230,Z6931,Z3230,Z3230⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1464,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1464,Z1464⟩,⟨(R u126 Z2390 126),(R (R Z5988 u4 4) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3575,(R Z7189 u80 80),Z3575,Z3575⟩⟩,⟨⟨Z687,(R (R Z4940 u26 26) u90 90),Z687,Z687⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5435 u109 109),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6532,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3823,(R Z7688 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z954,(R Z5067 u84 84),Z954,Z954⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z5592,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2956 121),(R (R (R Z6787 u4 4) u68 68) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z4595 u107 107),Z247,Z247⟩,⟨Z1222,(R Z5249 u107 107),Z1222,Z1222⟩,⟨Z2245,(R Z5809 u107 107),Z2245,Z2245⟩,⟨Z3339,Z6975,Z3339,Z3339⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4829 u76 76) u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1499,(R (R Z5356 u26 26) u90 90),Z1499,Z1499⟩,⟨Z2472,(R (R (R Z6020 u4 4) u68 68) u111 111),Z2472,Z2472⟩,⟨Z3653,(R Z7298 u80 80),Z3653,Z3653⟩⟩,⟨⟨(R u7 Z720 7),(R Z4982 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R Z5474 u107 107),Z1706,Z1706⟩,⟨(R u62 Z2777 62),(R (R Z6720 u4 4) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3863,(R Z7755 u28 28),Z3863,Z3863⟩⟩,⟨⟨Z1051,(R (R (R Z5087 u26 26) u84 84) u90 90),Z1051,Z1051⟩,⟨(R u7 Z1984 7),(R Z5626 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3019 57),(R (R (R Z6819 u4 4) u28 28) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4254 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4292 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,(R Z5152 u84 84),Z1108,Z1108⟩,⟨(R u120 Z2073 120),(R (R Z5676 u107 107) u117 117),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R (R Z6860 u4 4) u68 68) u111 111),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4704,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1365 u28 28),(R Z5294 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2282,Z5852,Z2282,Z2282⟩,⟨Z3447,Z7042,Z3447,Z3447⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R Z4870 u76 76) u107 107),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1584,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1584,Z1584⟩,⟨(R Z2581 u52 52),Z6232,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3735,Z7489,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z817 1),(R Z5017 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1792,Z5525,Z1792,Z1792⟩,⟨(R u120 Z2907 120),(R (R Z6748 u4 4) u68 68),(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4392 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),(R (R Z5195 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2162,Z5701,Z2162,Z2162⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6897,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4761 u76 76) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1392,(R (R Z5322 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2348,(R (R Z5964 u4 4) u68 68),Z2348,Z2348⟩,⟨Z3519,(R Z7078 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z654,(R Z4906 u84 84),Z654,Z654⟩,⟨Z1606,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1606,Z1606⟩,⟨(R Z2638 u52 52),Z6408,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3780,Z7574,Z3780,Z3780⟩⟩,⟨⟨Z897,(R Z5038 u117 117),Z897,Z897⟩,⟨Z1849,Z5567,Z1849,Z1849⟩,⟨(R u57 Z2942 57),(R (R (R Z6769 u4 4) u28 28) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4059 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4508,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5226 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,Z5781,Z2194,Z2194⟩,⟨(R Z3234 u64 64),(R Z6937 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R (R Z5342 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2404,(R (R Z5996 u4 4) u68 68),Z2404,Z2404⟩,⟨Z3595,Z7211,Z3595,Z3595⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4945 u26 26) u90 90),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u1 Z1672 1),(R Z5446 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2706 116),Z6632,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3833,Z7714,Z3833,Z3833⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1929 38),Z5597,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u121 Z2960 121),(R (R Z6794 u4 4) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨Z290,(R Z4618 u107 107),Z290,Z290⟩,⟨(R Z1229 u84 84),Z5257,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2249,(R Z5817 u109 109),Z2249,Z2249⟩,⟨Z3378,(R Z6979 u111 111),Z3378,Z3378⟩⟩,⟨⟨Z496,(R Z4836 u76 76),Z496,Z496⟩,⟨(R u126 Z1541 126),(R (R Z5361 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2491,Z6056,Z2491,Z2491⟩,⟨Z3668,Z7308,Z3668,Z3668⟩⟩,⟨⟨(R u71 Z742 71),(R Z4987 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,(R Z5480 u107 107),Z1726,Z1726⟩,⟨(R u62 Z2790 62),(R (R Z6731 u4 4) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3873,Z7783,Z3873,Z3873⟩⟩,⟨⟨(R Z1073 u117 117),(R Z5097 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1992 7),Z5633,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3029 57),(R (R (R Z6826 u4 4) u68 68) u111 111),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4260 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1118,(R (R Z5160 u84 84) u107 107),Z1118,Z1118⟩,⟨Z2083,(R Z5681 u109 109),Z2083,Z2083⟩,⟨Z3107,(R (R (R Z6866 u4 4) u68 68) u111 111),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z329 71),(R Z4734 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1370,Z5302,Z1370,Z1370⟩,⟨(R (R Z2291 u76 76) u107 107),Z5862,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3470,Z7055,Z3470,Z3470⟩⟩,⟨⟨Z620,(R (R Z4881 u76 76) u109 109),Z620,Z620⟩,⟨Z1589,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),Z1589,Z1589⟩,⟨(R u116 Z2589 116),(R Z6284 u111 111),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3750,Z7515,Z3750,Z3750⟩⟩,⟨⟨(R u65 Z845 65),(R Z5022 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1816 u107 107),Z5531,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 Z2914 120),(R (R Z6752 u4 4) u68 68),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4434 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2167,(R (R Z5753 u107 107) u109 109),Z2167,Z2167⟩,⟨(R u126 Z3204 126),Z6921,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4779 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5327 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2358 62),(R (R (R Z5972 u4 4) u68 68) u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3528,Z7096,Z3528,Z3528⟩⟩,⟨⟨Z667,(R Z4919 u84 84),Z667,Z667⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5414 u26 26) u90 90) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2646 116),Z6468,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3786,Z7601,Z3786,Z3786⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5043 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1866 u68 68),(R Z5573 u117 117),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u57 Z2947 57),(R (R (R Z6776 u4 4) u68 68) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4094⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4558 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1194,(R Z5231 u117 117),Z1194,Z1194⟩,⟨Z2204,(R (R Z5789 u107 107) u109 109),Z2204,Z2204⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z6942 u80 80),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z462,(R Z4799 u76 76),Z462,Z462⟩,⟨Z1484,(R (R Z5346 u26 26) u90 90),Z1484,Z1484⟩,⟨Z2423,(R (R Z6003 u4 4) u68 68),Z2423,Z2423⟩,⟨Z3614,(R Z7253 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4950 u26 26) u90 90),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1692 65),(R Z5450 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2731,Z6672,Z2731,Z2731⟩,⟨Z3840,(R (R Z7738 u28 28) u111 111),Z3840,Z3840⟩⟩,⟨⟨Z971,(R (R (R Z5078 u26 26) u84 84) u90 90),Z971,Z971⟩,⟨(R u38 Z1934 38),Z5615,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u121 Z2964 121),(R (R Z6802 u4 4) u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4191 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R Z4634 u109 109) u117 117),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u121 Z1276 121),Z5275,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,(R Z5823 u109 109),Z2253,Z2253⟩,⟨Z3386,(R Z6993 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z515,(R Z4842 u76 76),Z515,Z515⟩,⟨Z1553,(R (R Z5375 u26 26) u90 90),Z1553,Z1553⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),Z6155,(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,⟨Z3689,Z7366,Z3689,Z3689⟩⟩,⟨⟨Z770,(R Z4993 u107 107),Z770,Z770⟩,⟨Z1758,Z5489,Z1758,Z1758⟩,⟨(R u126 Z2816 126),(R (R Z6735 u4 4) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3877,Z7811,Z3877,Z3877⟩⟩,⟨⟨Z1077,(R Z5120 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z5643 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4274 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4307 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1124,(R (R Z5170 u84 84) u109 109),Z1124,Z1124⟩,⟨(R u57 Z2099 57),Z5688,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6874 u4 4) u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4743 u76 76) u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1377,(R (R Z5313 u26 26) u90 90),Z1377,Z1377⟩,⟨Z2297,(R (R Z5874 u4 4) u68 68),Z2297,Z2297⟩,⟨Z3500,Z7061,Z3500,Z3500⟩⟩,⟨⟨Z631,(R Z4887 u76 76),Z631,Z631⟩,⟨Z1597,(R (R Z5398 u26 26) u90 90),Z1597,Z1597⟩,⟨(R u116 Z2602 116),(R (R Z6340 u80 80) u111 111),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3757,(R Z7525 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z853 65),(R Z5029 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1820,Z5549,Z1820,Z1820⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R Z6756 u4 4) u68 68),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4011 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4462,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2175,(R Z5760 u107 107),Z2175,Z2175⟩,⟨(R u126 Z3208 126),Z6925,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5332 u26 26) u90 90) u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R (R Z5980 u4 4) u68 68),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3547,(R Z7125 u111 111),Z3547,Z3547⟩⟩,⟨⟨Z683,Z4935,Z683,Z683⟩,⟨(R Z1654 u128 128),(R Z5423 u109 109),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2665,Z6500,Z2665,Z2665⟩,⟨Z3803,(R Z7643 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z926,(R Z5053 u117 117),Z926,Z926⟩,⟨Z1885,Z5588,Z1885,Z1885⟩,⟨(R u121 Z2951 121),(R (R (R (R Z6783 u4 4) u28 28) u68 68) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4575 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1207 u56 56),Z5242,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2212,(R Z5796 u107 107),Z2212,Z2212⟩,⟨Z3322,Z6958,Z3322,Z3322⟩⟩,⟨⟨Z484,(R Z4813 u76 76),Z484,Z484⟩,⟨Z1495,(R (R Z5351 u26 26) u90 90),Z1495,Z1495⟩,⟨Z2458,(R (R Z6012 u4 4) u68 68),Z2458,Z2458⟩,⟨Z3619,Z7279,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z713 7),Z4961,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z5466,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2741,(R (R (R Z6716 u4 4) u68 68) u80 80),Z2741,Z2741⟩,⟨Z3859,(R Z7744 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z1023,(R (R (R Z5082 u26 26) u84 84) u90 90),Z1023,Z1023⟩,⟨(R u38 Z1949 38),(R (R Z5621 u107 107) u117 117),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6811 u4 4) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4226⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4648 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1282 u90 90),(R Z5280 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2257,(R (R Z5834 u109 109) u117 117),Z2257,Z2257⟩,⟨Z3415,(R Z6997 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4848 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1566,(R (R Z5380 u26 26) u90 90),Z1566,Z1566⟩,⟨(R u57 Z2518 57),Z6184,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3712,(R (R Z7446 u28 28) u80 80),Z3712,Z3712⟩⟩,⟨⟨Z777,Z4997,Z777,Z777⟩,⟨Z1762,(R Z5504 u117 117),Z1762,Z1762⟩,⟨(R Z2849 u56 56),(R (R Z6739 u4 4) u68 68),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3881,(R Z7827 u111 111),Z3881,Z3881⟩⟩,⟨⟨(R Z1098 u30 30),(R Z5131 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2016 71),(R Z5663 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4280 u26 26) u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4288 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,(R (R Z5148 u84 84) u107 107),Z1105,Z1105⟩,⟨(R Z2055 u56 56),Z5671,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3071,(R (R Z6856 u4 4) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z321 71),Z4671,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1362 u28 28),(R Z5287 u109 109),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2262,Z5846,Z2262,Z2262⟩,⟨Z3441,(R Z7024 u111 111),Z3441,Z3441⟩⟩,⟨⟨Z550,(R Z4867 u76 76),Z550,Z550⟩,⟨Z1581,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1581,Z1581⟩,⟨(R u121 Z2548 121),Z6216,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3719,(R Z7475 u80 80),Z3719,Z3719⟩⟩,⟨⟨Z784,(R Z5013 u109 109),Z784,Z784⟩,⟨Z1773,Z5522,Z1773,Z1773⟩,⟨(R u120 Z2860 120),(R (R Z6744 u4 4) u68 68),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3886,(R Z7847 u111 111),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4334 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R Z5192 u84 84),Z1129,Z1129⟩,⟨Z2157,Z5696,Z2157,Z2157⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4750 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,(R (R (R Z5319 u26 26) u90 90) u109 109),Z1389,Z1389⟩,⟨Z2318,(R (R Z5959 u4 4) u68 68),Z2318,Z2318⟩,⟨Z3510,(R Z7073 u80 80),Z3510,Z3510⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4900 u76 76) u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1603,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1603,Z1603⟩,⟨(R Z2634 u52 52),Z6380,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3775,(R Z7558 u111 111),Z3775,Z3775⟩⟩,⟨⟨Z877,(R Z5035 u109 109),Z877,Z877⟩,⟨(R (R Z1843 u4 4) u52 52),(R (R Z5562 u109 109) u117 117),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u57 Z2939 57),(R (R (R Z6761 u4 4) u68 68) u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4486,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),Z5216,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2186,Z5772,Z2186,Z2186⟩,⟨Z3231,(R Z6932 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),(R (R Z5338 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2393 126),(R (R (R Z5990 u4 4) u28 28) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3579,(R (R Z7192 u28 28) u80 80),Z3579,Z3579⟩⟩,⟨⟨Z695,(R (R Z4942 u26 26) u90 90),Z695,Z695⟩,⟨Z1659,Z5441,Z1659,Z1659⟩,⟨(R u116 Z2700 116),(R Z6536 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3824,(R Z7693 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z958,(R Z5068 u84 84),Z958,Z958⟩,⟨(R (R Z1923 u109 109) u117 117),Z5593,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2957 121),(R (R (R Z6788 u4 4) u68 68) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z4602 u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u120 Z1223 120),Z5251,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2246,(R Z5810 u107 107),Z2246,Z2246⟩,⟨Z3341,Z6976,Z3341,Z3341⟩⟩,⟨⟨(R Z491 u90 90),(R Z4831 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1530 126),(R (R Z5357 u26 26) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2475 u64 64),(R (R Z6028 u4 4) u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3656,(R Z7299 u80 80),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z722 7),(R Z4983 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R Z5475 u107 107),Z1712,Z1712⟩,⟨(R u62 (R u38 Z2780 38) 62),(R (R (R Z6721 u4 4) u28 28) u68 68),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3864,(R (R Z7763 u28 28) u111 111),Z3864,Z3864⟩⟩,⟨⟨Z1054,(R Z5088 u84 84),Z1054,Z1054⟩,⟨(R u7 Z1986 7),(R (R Z5628 u109 109) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),(R (R Z6822 u4 4) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4256 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4294 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1112,(R Z5155 u84 84),Z1112,Z1112⟩,⟨(R u120 Z2075 120),(R Z5678 u107 107),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6863 u4 4) u68 68),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4716 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1366 u28 28),Z5296,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2285,Z5856,Z2285,Z2285⟩,⟨Z3451,Z7049,Z3451,Z3451⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R (R Z4874 u76 76) u107 107),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨Z1585,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1585,Z1585⟩,⟨(R Z2582 u52 52),(R Z6236 u80 80),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3737,(R Z7502 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z823 1),Z5019,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),Z5527,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2908 120),(R (R (R Z6749 u4 4) u68 68) u80 80),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4408 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),(R (R Z5196 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2163,(R Z5703 u117 117),Z2163,Z2163⟩,⟨(R u126 Z3197 126),Z6905,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R (R Z4768 u26 26) u76 76) u90 90),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1393,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1393,Z1393⟩,⟨(R u62 Z2351 62),(R (R Z5966 u4 4) u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3521,Z7087,Z3521,Z3521⟩⟩,⟨⟨Z657,(R Z4908 u84 84),Z657,Z657⟩,⟨Z1614,(R (R Z5410 u26 26) u90 90),Z1614,Z1614⟩,⟨(R u116 Z2642 116),Z6424,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3782,(R Z7588 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z909,Z5040,Z909,Z909⟩,⟨(R u116 Z1850 116),(R Z5568 u117 117),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2943 57),(R (R Z6770 u4 4) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4060 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4510,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5227 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,(R Z5784 u117 117),Z2196,Z2196⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z6938 u80 80),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z440,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),Z440,Z440⟩,⟨Z1475,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1475,Z1475⟩,⟨Z2407,(R (R Z6000 u4 4) u68 68),Z2407,Z2407⟩,⟨Z3610,Z7220,Z3610,Z3610⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4946 u26 26) u90 90),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u1 Z1677 1),Z5447,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6636,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3835,(R Z7727 u111 111),Z3835,Z3835⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5074 u26 26) u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1930 38),(R Z5608 u107 107),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u121 Z2961 121),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z294,(R Z4619 u107 107),Z294,Z294⟩,⟨Z1235,(R Z5268 u107 107),Z1235,Z1235⟩,⟨Z2250,(R (R Z5819 u109 109) u117 117),Z2250,Z2250⟩,⟨Z3382,Z6981,Z3382,Z3382⟩⟩,⟨⟨Z499,(R Z4837 u76 76),Z499,Z499⟩,⟨(R u126 Z1542 126),(R (R Z5362 u26 26) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6060,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3671,Z7309,Z3671,Z3671⟩⟩,⟨⟨(R u71 Z745 71),Z4989,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u38 Z1729 38),(R Z5482 u109 109),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R (R Z6732 u4 4) u68 68),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3874,(R Z7791 u111 111),Z3874,Z3874⟩⟩,⟨⟨(R Z1074 u117 117),(R Z5102 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1993 7),(R Z5634 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3030 57),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4262 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1119,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1119,Z1119⟩,⟨(R u57 Z2086 57),(R (R Z5683 u109 109) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3117 116),(R (R Z6868 u4 4) u68 68),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1372,(R Z5308 u117 117),Z1372,Z1372⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5865 u117 117),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3471,(R Z7058 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z621,(R (R Z4882 u76 76) u109 109),Z621,Z621⟩,⟨Z1592,(R (R (R Z5395 u26 26) u90 90) u109 109),Z1592,Z1592⟩,⟨(R u116 Z2590 116),(R Z6304 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3752,Z7518,Z3752,Z3752⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5025 u107 107) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1817 u107 107),Z5544,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R (R Z6753 u4 4) u68 68),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4435 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),(R (R Z5201 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2169,(R Z5754 u107 107),Z2169,Z2169⟩,⟨(R u126 Z3205 126),(R Z6922 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4782 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5328 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 Z2360 62),(R (R Z5974 u4 4) u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3534,Z7106,Z3534,Z3534⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4921 u26 26) u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1633,(R (R Z5417 u26 26) u90 90),Z1633,Z1633⟩,⟨(R u116 Z2647 116),Z6472,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3787,Z7606,Z3787,Z3787⟩⟩,⟨⟨(R Z915 u90 90),Z5046,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,(R Z5582 u117 117),Z1871,Z1871⟩,⟨(R u57 Z2948 57),(R (R (R Z6779 u4 4) u68 68) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4116⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4559 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1203,(R Z5239 u109 109),Z1203,Z1203⟩,⟨Z2207,(R (R Z5790 u107 107) u109 109),Z2207,Z2207⟩,⟨Z3318,(R Z6949 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z465 u26 26),(R Z4800 u76 76),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1485,(R (R Z5347 u26 26) u90 90),Z1485,Z1485⟩,⟨Z2425,(R (R Z6004 u4 4) u68 68),Z2425,Z2425⟩,⟨Z3615,(R (R Z7254 u28 28) u111 111),Z3615,Z3615⟩⟩,⟨⟨Z705,(R (R Z4951 u26 26) u90 90),Z705,Z705⟩,⟨(R u65 Z1694 65),Z5452,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,(R (R Z6713 u4 4) u68 68),Z2735,Z2735⟩,⟨Z3841,(R Z7741 u28 28),Z3841,Z3841⟩⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u38 Z1936 38),(R (R Z5617 u107 107) u109 109),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6807 u4 4) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R Z4642 u109 109),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u121 Z1277 121),Z5276,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,(R (R Z5824 u109 109) u117 117),Z2254,Z2254⟩,⟨Z3388,(R Z6994 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z518,(R Z4843 u76 76),Z518,Z518⟩,⟨Z1554,(R (R Z5376 u26 26) u90 90),Z1554,Z1554⟩,⟨(R (R Z2506 u80 80) u128 128),Z6172,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3707,(R (R Z7401 u28 28) u80 80),Z3707,Z3707⟩⟩,⟨⟨Z771,(R Z4994 u109 109),Z771,Z771⟩,⟨(R Z1759 u102 102),Z5494,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2825,(R (R Z6736 u4 4) u68 68),Z2825,Z2825⟩,⟨Z3878,Z7814,Z3878,Z3878⟩⟩,⟨⟨Z1079,(R Z5128 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R Z5648 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3034 57),(R (R (R Z6840 u4 4) u28 28) u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4275 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4308 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1125,(R Z5173 u84 84),Z1125,Z1125⟩,⟨(R u121 Z2117 121),(R Z5689 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R (R Z6875 u4 4) u68 68) u111 111),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4744 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1378,(R (R Z5314 u26 26) u90 90),Z1378,Z1378⟩,⟨Z2306,Z5886,Z2306,Z2306⟩,⟨Z3501,Z7064,Z3501,Z3501⟩⟩,⟨⟨Z646,(R Z4888 u76 76),Z646,Z646⟩,⟨Z1598,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1598,Z1598⟩,⟨Z2611,Z6356,Z2611,Z2611⟩,⟨Z3759,(R Z7527 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z854 65),(R Z5030 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1823,(R Z5557 u107 107),Z1823,Z1823⟩,⟨(R (R u120 Z2928 120) u128 128),(R (R Z6757 u4 4) u68 68),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4466,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1161 71),(R (R Z5206 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,(R Z5761 u109 109),Z2177,Z2177⟩,⟨(R u126 Z3209 126),Z6926,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R (R Z5333 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u62 Z2367 62),(R (R Z5982 u4 4) u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3550,Z7154,Z3550,Z3550⟩⟩,⟨⟨Z684,(R (R Z4937 u26 26) u90 90),Z684,Z684⟩,⟨(R (R Z1655 u80 80) u128 128),Z5429,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6508,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3805,(R Z7648 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z938,Z5056,Z938,Z938⟩,⟨Z1897,(R Z5589 u107 107),Z1897,Z1897⟩,⟨(R u121 Z2953 121),(R (R (R Z6784 u4 4) u68 68) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4587,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1210,(R Z5243 u117 117),Z1210,Z1210⟩,⟨Z2242,(R Z5800 u107 107),Z2242,Z2242⟩,⟨Z3326,(R Z6968 u111 111),Z3326,Z3326⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4825 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1496,(R (R Z5353 u26 26) u90 90),Z1496,Z1496⟩,⟨Z2459,(R (R Z6014 u4 4) u68 68),Z2459,Z2459⟩,⟨Z3620,Z7283,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z714 7),Z4964,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),Z5468,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2744,(R (R Z6717 u4 4) u68 68),Z2744,Z2744⟩,⟨Z3860,(R Z7748 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z1025,(R (R (R Z5083 u26 26) u84 84) u90 90),Z1025,Z1025⟩,⟨(R u38 Z1950 38),(R Z5623 u107 107),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6813 u4 4) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4227⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4651,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,(R (R Z5281 u107 107) u117 117),Z1341,Z1341⟩,⟨Z2258,(R Z5837 u109 109),Z2258,Z2258⟩,⟨Z3425,Z7003,Z3425,Z3425⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4859 u76 76) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1568,(R (R Z5381 u26 26) u90 90),Z1568,Z1568⟩,⟨(R u121 Z2535 121),Z6188,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3713,(R (R (R Z7450 u28 28) u80 80) u111 111),Z3713,Z3713⟩⟩,⟨⟨Z779,(R Z4998 u117 117),Z779,Z779⟩,⟨(R Z1763 u102 102),Z5509,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 Z2856 120),(R (R Z6740 u4 4) u68 68),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3882,Z7829,Z3882,Z3882⟩⟩,⟨⟨(R Z1100 u30 30),(R Z5132 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2019 71),Z5665,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3055 121),(R (R (R Z6844 u4 4) u28 28) u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R (R Z4282 u26 26) u90 90) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4290 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1106,(R Z5150 u84 84),Z1106,Z1106⟩,⟨(R u120 Z2062 120),(R Z5673 u107 107),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6858 u4 4) u68 68),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4679 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),(R (R Z5288 u109 109) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2279,(R Z5848 u117 117),Z2279,Z2279⟩,⟨Z3443,Z7026,Z3443,Z3443⟩⟩,⟨⟨Z553,(R (R (R Z4868 u76 76) u107 107) u109 109),Z553,Z553⟩,⟨Z1582,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z1582,Z1582⟩,⟨(R Z2556 u117 117),Z6220,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3722,(R (R Z7476 u80 80) u111 111),Z3722,Z3722⟩⟩,⟨⟨Z811,Z5014,Z811,Z811⟩,⟨Z1779,(R Z5523 u107 107),Z1779,Z1779⟩,⟨(R Z2877 u117 117),(R (R (R Z6745 u4 4) u68 68) u111 111),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨Z35,Z4366,Z35,Z35⟩,⟨(R u7 Z1132 7),(R (R Z5193 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2159,Z5697,Z2159,Z2159⟩,⟨(R u62 Z3181 62),Z6892,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,(R (R Z5320 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2319,(R (R Z5960 u4 4) u68 68),Z2319,Z2319⟩,⟨Z3512,(R Z7074 u80 80),Z3512,Z3512⟩⟩,⟨⟨Z652,(R Z4903 u76 76),Z652,Z652⟩,⟨Z1604,(R (R Z5406 u26 26) u90 90),Z1604,Z1604⟩,⟨(R Z2635 u52 52),(R Z6390 u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3776,(R Z7561 u111 111),Z3776,Z3776⟩⟩,⟨⟨Z887,Z5036,Z887,Z887⟩,⟨(R (R Z1844 u4 4) u52 52),(R Z5564 u109 109),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u57 Z2940 57),(R (R (R Z6764 u4 4) u68 68) u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4494,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),Z5222,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2187,Z5773,Z2187,Z2187⟩,⟨(R Z3232 u64 64),(R Z6934 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),(R (R Z5339 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2396 u102 102) u109 109),(R (R (R Z5992 u4 4) u28 28) u68 68),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3589,(R Z7198 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z696,(R (R (R Z4943 u26 26) u90 90) u107 107),Z696,Z696⟩,⟨(R u1 Z1663 1),Z5444,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6554 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3825,Z7701,Z3825,Z3825⟩⟩,⟨⟨Z961,(R (R Z5069 u84 84) u117 117),Z961,Z961⟩,⟨(R u38 Z1925 38),(R Z5594 u117 117),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z2958 121),(R (R (R Z6789 u4 4) u68 68) u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨Z268,(R Z4614 u107 107),Z268,Z268⟩,⟨(R u120 Z1224 120),(R Z5254 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2247,(R (R Z5812 u107 107) u117 117),Z2247,Z2247⟩,⟨Z3372,Z6977,Z3372,Z3372⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4833 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u126 Z1535 126),(R (R Z5358 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2477 u64 64),Z6036,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3658,(R Z7300 u80 80),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z723 7),Z4984,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u38 Z1723 38),(R Z5476 u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u62 Z2781 62),(R (R Z6724 u4 4) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3866,(R Z7765 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z1070,(R Z5089 u84 84),Z1070,Z1070⟩,⟨(R u7 Z1987 7),(R Z5631 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),(R (R Z6823 u4 4) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4258 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4295 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R Z5156 u84 84),Z1114,Z1114⟩,⟨(R u120 Z2076 120),(R Z5679 u107 107),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u116 Z3105 116),(R (R Z6864 u4 4) u68 68),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4719 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1368,(R Z5299 u117 117),Z1368,Z1368⟩,⟨(R Z2289 u107 107),(R Z5858 u117 117),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3458,(R Z7050 u111 111),Z3458,Z3458⟩⟩,⟨⟨Z599,(R (R Z4875 u76 76) u107 107),Z599,Z599⟩,⟨Z1586,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1586,Z1586⟩,⟨Z2585,Z6248,Z2585,Z2585⟩,⟨Z3738,Z7505,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z840 65),Z5020,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R Z5528 u117 117),Z1814,Z1814⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R Z6750 u4 4) u68 68),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4416,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1141 7),(R (R Z5198 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,(R Z5704 u117 117),Z2164,Z2164⟩,⟨(R u126 Z3198 126),Z6918,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z387,(R Z4770 u76 76),Z387,Z387⟩,⟨Z1427,(R (R Z5325 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u62 Z2354 62),(R (R Z5968 u4 4) u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3524,Z7090,Z3524,Z3524⟩⟩,⟨⟨Z663,(R Z4909 u84 84),Z663,Z663⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5411 u26 26) u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2643 116),Z6452,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3783,(R Z7593 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5041,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 Z1852 116),Z5570,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 Z2945 57),(R (R Z6772 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4084⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4554 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1182,Z5228,Z1182,Z1182⟩,⟨Z2198,(R Z5785 u117 117),Z2198,Z2198⟩,⟨(R Z3259 u128 128),(R Z6939 u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z453,(R (R (R Z4797 u26 26) u76 76) u90 90),Z453,Z453⟩,⟨Z1476,(R (R (R Z5344 u26 26) u90 90) u109 109),Z1476,Z1476⟩,⟨Z2413,(R (R Z6001 u4 4) u68 68),Z2413,Z2413⟩,⟨Z3611,Z7221,Z3611,Z3611⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4947 u26 26) u90 90),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u1 Z1678 1),Z5448,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6652,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3837,(R Z7735 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z1931 38),Z5610,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2962 121),(R (R Z6799 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z4623 u109 109),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u57 Z1248 57),(R Z5269 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2251,(R Z5821 u109 109),Z2251,Z2251⟩,⟨Z3384,Z6986,Z3384,Z3384⟩⟩,⟨⟨Z503,(R Z4839 u76 76),Z503,Z503⟩,⟨(R u126 Z1546 126),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),(R Z6130 u28 28),(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3675,Z7316,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z748 71),Z4990,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,(R Z5487 u109 109),Z1746,Z1746⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R (R Z6733 u4 4) u68 68) u80 80),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3875,Z7793,Z3875,Z3875⟩⟩,⟨⟨(R Z1075 u117 117),(R Z5103 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1995 7),Z5636,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3031 57),(R (R Z6832 u4 4) u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4263 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1121,(R (R Z5163 u84 84) u107 107),Z1121,Z1121⟩,⟨(R u57 Z2089 57),(R Z5685 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3120 u128 128),(R (R Z6870 u4 4) u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4739 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1373,(R Z5309 u117 117),Z1373,Z1373⟩,⟨(R (R Z2293 u76 76) u107 107),Z5868,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3491,Z7059,Z3491,Z3491⟩⟩,⟨⟨Z623,(R Z4884 u76 76),Z623,Z623⟩,⟨Z1594,(R (R (R Z5396 u26 26) u90 90) u109 109),Z1594,Z1594⟩,⟨(R u116 Z2598 116),(R Z6308 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3754,(R Z7522 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z849 65),(R Z5027 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z5545,Z1818,Z1818⟩,⟨(R u120 (R u116 Z2917 116) 120),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4439 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),(R (R Z5202 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,(R (R Z5757 u107 107) u117 117),Z2171,Z2171⟩,⟨(R u126 Z3206 126),Z6923,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4783 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5330 u26 26) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R (R Z5976 u4 4) u68 68),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3545,Z7114,Z3545,Z3545⟩⟩,⟨⟨(R Z677 u30 30),Z4925,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1637,Z5419,Z1637,Z1637⟩,⟨(R u116 Z2649 116),Z6476,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3789,Z7614,Z3789,Z3789⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5050,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u38 Z1873 38),(R Z5583 u117 117),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u121 Z2949 121),(R (R (R Z6780 u4 4) u68 68) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4120⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4560 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1205 u56 56),Z5240,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2209,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2209,Z2209⟩,⟨Z3319,Z6952,Z3319,Z3319⟩⟩,⟨⟨(R Z466 u26 26),(R Z4801 u76 76),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1487,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1487,Z1487⟩,⟨Z2426,(R (R Z6008 u4 4) u68 68),Z2426,Z2426⟩,⟨Z3616,Z7268,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z707 7),Z4954,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z5453,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2738,(R (R Z6714 u4 4) u68 68),Z2738,Z2738⟩,⟨Z3854,(R Z7742 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨(R u38 Z1937 38),(R Z5618 u107 107),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R (R Z6808 u4 4) u28 28) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4644 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1279 121),(R (R Z5277 u107 107) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,(R Z5827 u109 109),Z2255,Z2255⟩,⟨Z3390,(R Z6995 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z519,(R (R Z4845 u76 76) u117 117),Z519,Z519⟩,⟨Z1557,(R (R Z5377 u26 26) u90 90),Z1557,Z1557⟩,⟨(R u57 Z2509 57),(R Z6176 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3708,(R Z7405 u80 80),Z3708,Z3708⟩⟩,⟨⟨Z774,Z4995,Z774,Z774⟩,⟨(R Z1760 u102 102),Z5498,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2836,(R (R Z6737 u4 4) u68 68),Z2836,Z2836⟩,⟨Z3879,(R Z7816 u111 111),Z3879,Z3879⟩⟩,⟨⟨Z1082,(R (R Z5129 u84 84) u107 107),Z1082,Z1082⟩,⟨(R u71 Z2010 71),(R Z5649 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3045 121),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R (R Z4278 u26 26) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4310 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1126,(R Z5186 u84 84),Z1126,Z1126⟩,⟨(R u121 Z2119 121),Z5691,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R (R Z6878 u4 4) u68 68) u111 111),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4745 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1381,(R (R Z5315 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2310,(R (R Z5956 u4 4) u68 68),Z2310,Z2310⟩,⟨Z3505,(R Z7068 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z647 u109 109),(R Z4896 u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1600,(R (R Z5401 u26 26) u90 90),Z1600,Z1600⟩,⟨Z2613,Z6360,Z2613,Z2613⟩,⟨Z3760,(R (R Z7528 u28 28) u111 111),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z856 65),(R Z5031 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,(R Z5558 u107 107),Z1829,Z1829⟩,⟨(R u57 Z2935 57),(R (R Z6758 u4 4) u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4478 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1163 71),(R (R Z5207 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2180,(R (R Z5764 u109 109) u117 117),Z2180,Z2180⟩,⟨(R (R u126 Z3210 126) u128 128),Z6928,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1458,(R (R Z5334 u26 26) u90 90),Z1458,Z1458⟩,⟨(R u62 (R u38 Z2368 38) 62),(R (R Z5984 u4 4) u68 68),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3572,Z7159,Z3572,Z3572⟩⟩,⟨⟨Z685,(R (R Z4938 u26 26) u90 90),Z685,Z685⟩,⟨(R (R Z1656 u80 80) u128 128),Z5431,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2694 116),Z6512,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3806,Z7656,Z3806,Z3806⟩⟩,⟨⟨Z940,(R (R (R Z5057 u26 26) u84 84) u90 90),Z940,Z940⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5590 u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z2954 121),(R (R (R Z6785 u4 4) u68 68) u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4590 u107 107) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1212 120),Z5246,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2243,(R Z5801 u107 107),Z2243,Z2243⟩,⟨Z3333,(R Z6972 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z488 u76 76),(R Z4826 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1497,(R (R (R Z5354 u26 26) u90 90) u107 107),Z1497,Z1497⟩,⟨Z2461,(R (R Z6016 u4 4) u68 68),Z2461,Z2461⟩,⟨Z3645,(R Z7293 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z716 7),Z4967,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z5469 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2745,(R (R Z6718 u4 4) u68 68),Z2745,Z2745⟩,⟨Z3861,(R Z7750 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z1032,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z1032,Z1032⟩,⟨Z1977,(R Z5624 u107 107),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6814 u4 4) u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4248⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4654,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1355,(R Z5283 u107 107),Z1355,Z1355⟩,⟨Z2259,Z5838,Z2259,Z2259⟩,⟨Z3434,Z7018,Z3434,Z3434⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4861 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1574,(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),Z1574,Z1574⟩,⟨(R u121 Z2541 121),Z6192,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3715,(R Z7457 u80 80),Z3715,Z3715⟩⟩,⟨⟨Z780,Z5000,Z780,Z780⟩,⟨(R Z1764 u102 102),(R Z5512 u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 Z2857 120),(R (R Z6741 u4 4) u68 68),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3883,(R Z7831 u111 111),Z3883,Z3883⟩⟩,⟨⟨(R Z1101 u30 30),(R (R Z5134 u84 84) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2022 71),Z5666,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3057 121),(R (R (R (R Z6845 u4 4) u28 28) u68 68) u111 111),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R (R Z4283 u26 26) u90 90) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4291 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1107,(R Z5151 u84 84),Z1107,Z1107⟩,⟨(R u120 Z2064 120),(R Z5674 u107 107),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6859 u4 4) u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4702,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),(R Z5290 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2280,(R Z5849 u117 117),Z2280,Z2280⟩,⟨Z3445,(R Z7035 u111 111),Z3445,Z3445⟩⟩,⟨⟨Z559,(R (R Z4869 u76 76) u107 107),Z559,Z559⟩,⟨Z1583,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1583,Z1583⟩,⟨Z2560,(R Z6224 u111 111),Z2560,Z2560⟩,⟨Z3733,(R (R Z7483 u80 80) u111 111),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z814 1),Z5016,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R Z5524 u109 109),Z1791,Z1791⟩,⟨(R u120 (R u116 Z2905 116) 120),(R (R Z6747 u4 4) u68 68),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4387 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R (R Z5194 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2161,(R Z5698 u117 117),Z2161,Z2161⟩,⟨(R u62 Z3191 62),Z6894,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4755 u76 76) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1391,(R (R Z5321 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2320,(R (R Z5962 u4 4) u68 68),Z2320,Z2320⟩,⟨Z3515,(R Z7075 u80 80),Z3515,Z3515⟩⟩,⟨⟨Z653,(R (R (R Z4905 u26 26) u84 84) u90 90),Z653,Z653⟩,⟨Z1605,(R (R Z5407 u26 26) u90 90),Z1605,Z1605⟩,⟨(R Z2637 u52 52),Z6404,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3778,Z7570,Z3778,Z3778⟩⟩,⟨⟨(R Z889 u26 26),Z5037,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u116 Z1847 116),(R Z5565 u109 109),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2941 57),(R (R Z6767 u4 4) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4058 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4506,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),Z5223,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2188,Z5777,Z2188,Z2188⟩,⟨(R Z3233 u64 64),(R (R Z6936 u28 28) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),(R (R Z5340 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2402,(R (R Z5994 u4 4) u68 68),Z2402,Z2402⟩,⟨Z3591,Z7209,Z3591,Z3591⟩⟩,⟨⟨(R Z699 u80 80),(R (R (R Z4944 u26 26) u90 90) u109 109),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u1 Z1666 1),(R Z5445 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6556 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3830,Z7708,Z3830,Z3830⟩⟩,⟨⟨(R Z964 u84 84),(R Z5072 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1928 38),Z5596,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z2959 121),(R (R (R (R Z6790 u4 4) u68 68) u80 80) u111 111),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨Z287,(R Z4616 u107 107),Z287,Z287⟩,⟨(R u120 Z1228 120),Z5256,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2248,(R Z5816 u107 107),Z2248,Z2248⟩,⟨Z3373,Z6978,Z3373,Z3373⟩⟩,⟨⟨Z493,(R (R Z4834 u76 76) u117 117),Z493,Z493⟩,⟨(R u126 Z1536 126),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2480 u64 64),Z6048,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3663,(R Z7303 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z725 7),Z4986,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u38 Z1724 38),(R Z5479 u107 107),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R (R Z6725 u4 4) u68 68),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3868,Z7778,Z3868,Z3868⟩⟩,⟨⟨(R Z1072 u117 117),(R Z5090 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),Z5632,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),(R (R Z6825 u4 4) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4259 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4297 u26 26) u90 90) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1116,(R (R Z5159 u84 84) u107 107),Z1116,Z1116⟩,⟨(R Z2078 u102 102),(R Z5680 u109 109),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u116 Z3106 116),(R (R Z6865 u4 4) u68 68),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4733 u76 76) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1369,Z5301,Z1369,Z1369⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z5859 u117 117),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3469,Z7054,Z3469,Z3469⟩⟩,⟨⟨Z609,(R (R Z4876 u76 76) u109 109),Z609,Z609⟩,⟨Z1588,(R (R (R Z5392 u26 26) u90 90) u109 109),Z1588,Z1588⟩,⟨(R Z2586 u52 52),Z6252,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3739,Z7508,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5021 u107 107) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1815 u107 107),Z5530,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z6751 u4 4) u68 68),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4420,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,Z5707,Z2166,Z2166⟩,⟨(R u126 Z3199 126),Z6920,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4776 u76 76) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5326 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R (R (R Z5970 u4 4) u68 68) u80 80),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3525,Z7091,Z3525,Z3525⟩⟩,⟨⟨Z665,(R Z4914 u84 84),Z665,Z665⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5413 u26 26) u90 90) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2645 116),Z6460,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3784,(R (R Z7594 u28 28) u111 111),Z3784,Z3784⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5042,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 Z1858 116),Z5571,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z2946 57),(R (R Z6773 u4 4) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨Z194,(R Z4555 u107 107),Z194,Z194⟩,⟨Z1193,Z5230,Z1193,Z1193⟩,⟨Z2202,Z5788,Z2202,Z2202⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z6940 u80 80),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R Z4798 u26 26) u76 76) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1481,(R (R Z5345 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2417,(R (R Z6002 u4 4) u68 68),Z2417,Z2417⟩,⟨Z3613,(R Z7251 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z703,(R (R (R Z4948 u26 26) u90 90) u117 117),Z703,Z703⟩,⟨(R u65 Z1689 65),Z5449,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2729,Z6656,Z2729,Z2729⟩,⟨Z3839,(R Z7737 u28 28),Z3839,Z3839⟩⟩,⟨⟨Z969,(R (R (R Z5076 u26 26) u84 84) u90 90),Z969,Z969⟩,⟨(R u38 Z1933 38),(R Z5613 u117 117),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u121 Z2963 121),(R (R Z6801 u4 4) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4190 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z4627 u109 109),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u121 Z1274 121),(R Z5273 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2252,(R Z5822 u109 109),Z2252,Z2252⟩,⟨Z3385,Z6988,Z3385,Z3385⟩⟩,⟨⟨Z514,(R (R Z4840 u76 76) u107 107),Z514,Z514⟩,⟨(R Z1547 u90 90),(R (R (R Z5374 u26 26) u90 90) u109 109),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),(R Z6132 u28 28),(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,⟨Z3677,Z7337,Z3677,Z3677⟩⟩,⟨⟨Z764,Z4992,Z764,Z764⟩,⟨Z1752,Z5488,Z1752,Z1752⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6734 u4 4) u68 68),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3876,Z7808,Z3876,Z3876⟩⟩,⟨⟨Z1076,(R Z5115 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R Z5639 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),(R (R Z6835 u4 4) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4266 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4306 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1123,(R (R Z5164 u84 84) u107 107),Z1123,Z1123⟩,⟨(R u57 Z2095 57),Z5687,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3124,(R (R (R Z6871 u4 4) u68 68) u111 111),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4742 u76 76) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1376,Z5312,Z1376,Z1376⟩,⟨(R Z2294 u76 76),(R Z5871 u117 117),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3498,Z7060,Z3498,Z3498⟩⟩,⟨⟨Z628,(R (R Z4885 u76 76) u117 117),Z628,Z628⟩,⟨Z1595,(R (R Z5397 u26 26) u90 90),Z1595,Z1595⟩,⟨(R u116 Z2599 116),(R (R Z6311 u28 28) u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3756,(R Z7523 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z851 65),(R Z5028 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,Z5546,Z1819,Z1819⟩,⟨(R u120 Z2920 120),(R (R Z6755 u4 4) u68 68),(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4443,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),(R (R Z5203 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2173,(R Z5759 u107 107),Z2173,Z2173⟩,⟨(R u126 Z3207 126),Z6924,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5331 u26 26) u90 90) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2364 62),(R (R Z5978 u4 4) u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3546,Z7124,Z3546,Z3546⟩⟩,⟨⟨(R Z678 u30 30),(R Z4929 u109 109),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1643,(R Z5422 u107 107),Z1643,Z1643⟩,⟨Z2658,(R Z6484 u111 111),Z2658,Z2658⟩,⟨Z3801,Z7639,Z3801,Z3801⟩⟩,⟨⟨Z917,(R Z5052 u117 117),Z917,Z917⟩,⟨(R u38 Z1879 38),Z5586,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z2950 121),(R (R (R Z6782 u4 4) u68 68) u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4567,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1206 u56 56),Z5241,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2210,(R (R Z5794 u107 107) u109 109),Z2210,Z2210⟩,⟨Z3320,Z6955,Z3320,Z3320⟩⟩,⟨⟨Z473,(R Z4812 u76 76),Z473,Z473⟩,⟨Z1490,(R (R Z5350 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2454,(R (R Z6010 u4 4) u68 68),Z2454,Z2454⟩,⟨Z3618,Z7274,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z710 7),Z4959,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R Z5465 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2740,(R (R Z6715 u4 4) u68 68),Z2740,Z2740⟩,⟨Z3858,(R Z7743 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z5081 u26 26) u84 84) u90 90),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R u38 Z1945 38),(R Z5619 u107 107),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6810 u4 4) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4223 u109 109)⟩⟩,⟨⟨⟨(R u7 Z311 7),(R Z4647 u109 109),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u121 Z1280 121),(R Z5279 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,(R (R Z5833 u109 109) u117 117),Z2256,Z2256⟩,⟨Z3413,(R Z6996 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z540 u76 76),(R Z4847 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1560,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1560,Z1560⟩,⟨(R u57 Z2512 57),Z6180,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3710,(R (R Z7408 u80 80) u111 111),Z3710,Z3710⟩⟩,⟨⟨Z775,Z4996,Z775,Z775⟩,⟨(R Z1761 u102 102),Z5501,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2848 u56 56),(R (R (R Z6738 u4 4) u28 28) u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3880,(R Z7820 u111 111),Z3880,Z3880⟩⟩,⟨⟨Z1088,(R (R Z5130 u84 84) u109 109),Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z5652,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4279 u26 26) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4311 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1127,(R (R Z5188 u84 84) u117 117),Z1127,Z1127⟩,⟨(R (R Z2131 u107 107) u109 109),Z5692,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6880 u4 4) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4746 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1387,(R (R Z5317 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2313,(R (R Z5957 u4 4) u68 68),Z2313,Z2313⟩,⟨Z3506,(R Z7069 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R Z649 u109 109),(R Z4897 u76 76),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1601,(R (R Z5402 u26 26) u90 90),Z1601,Z1601⟩,⟨Z2626,(R Z6363 u28 28),Z2626,Z2626⟩,⟨Z3762,(R Z7530 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z859,(R (R Z5032 u109 109) u117 117),Z859,Z859⟩,⟨(R Z1839 u52 52),(R Z5559 u109 109),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2936 57),(R (R Z6759 u4 4) u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4480 u107 107),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u71 Z1165 71),Z5210,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2183,(R Z5766 u109 109),Z2183,Z2183⟩,⟨Z3211,(R Z6929 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,(R (R Z5335 u26 26) u90 90),Z1461,Z1461⟩,⟨(R u126 Z2386 126),(R (R Z5986 u4 4) u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3574,(R Z7167 u111 111),Z3574,Z3574⟩⟩,⟨⟨Z686,(R (R Z4939 u26 26) u90 90),Z686,Z686⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5434 u107 107),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6524 u111 111),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3821,Z7661,Z3821,Z3821⟩⟩,⟨⟨Z943,(R (R Z5065 u84 84) u109 109),Z943,Z943⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z5591,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2955 121),(R (R (R Z6786 u4 4) u68 68) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1217 120),Z5248,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2244,(R Z5806 u107 107),Z2244,Z2244⟩,⟨Z3337,Z6973,Z3337,Z3337⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4828 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1498,(R (R (R Z5355 u26 26) u90 90) u109 109),Z1498,Z1498⟩,⟨Z2463,(R (R (R Z6018 u4 4) u68 68) u111 111),Z2463,Z2463⟩,⟨Z3651,(R (R Z7297 u28 28) u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z719 7),Z4979,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z5471,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2772,(R (R Z6719 u4 4) u68 68),Z2772,Z2772⟩,⟨Z3862,(R Z7754 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z1046,(R (R (R Z5086 u26 26) u84 84) u90 90),Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R Z5625 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,(R (R (R Z6815 u4 4) u68 68) u111 111),Z3018,Z3018⟩,Z4252⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4659 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R Z5285 u109 109),Z1358,Z1358⟩,⟨Z2260,(R Z5839 u117 117),Z2260,Z2260⟩,⟨Z3437,(R Z7019 u111 111),Z3437,Z3437⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4864 u76 76) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1578,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1578,Z1578⟩,⟨(R u121 Z2542 121),(R Z6196 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3716,(R Z7464 u80 80),Z3716,Z3716⟩⟩,⟨⟨Z782,Z5001,Z782,Z782⟩,⟨Z1765,(R Z5513 u109 109),Z1765,Z1765⟩,⟨(R u120 Z2858 120),(R (R Z6742 u4 4) u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3884,Z7833,Z3884,Z3884⟩⟩,⟨⟨(R Z1102 u30 30),(R Z5136 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2030,(R Z5668 u117 117),Z2030,Z2030⟩,⟨(R u121 Z3059 121),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4284 u26 26) u90 90) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29427 ok29427)
