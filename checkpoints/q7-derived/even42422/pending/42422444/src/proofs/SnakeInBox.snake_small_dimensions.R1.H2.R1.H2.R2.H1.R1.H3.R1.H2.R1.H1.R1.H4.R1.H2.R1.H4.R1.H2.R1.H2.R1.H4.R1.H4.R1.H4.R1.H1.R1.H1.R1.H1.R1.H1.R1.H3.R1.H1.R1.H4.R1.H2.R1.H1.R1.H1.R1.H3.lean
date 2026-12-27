import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s35819 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506539) (lf 972891881875308612) (lf 90117)) (node (lf 6778363941) (lf 981890277923356712) (lf 6778363941) (lf 6778363941)) (node (lf 12175328513094792527882) (lf 9150620998433449492552) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13503584176538181550126) (lf 7674737324360576057356) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 702640716170477700) (lf 123151745089547) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 97318390243469) (lf 7379562415175108132908) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530389) (lf 1008926169741606998) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130791) (lf 7453376399873705295892) (lf 16712130791) (lf 16712130791))) (node (node (lf 237589) (lf 126452897726550) (lf 237589) (lf 237589)) (node (lf 16644571321) (lf 1008911876090232886) (lf 16644571321) (lf 16644571321)) (node (lf 105785658223678075989245982) (lf 1103478675795738646) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244303) (lf 118759605092378) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 8043681221830785957916) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 12885606464) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 134705074077790) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 999900283486847014) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 10846928735012546469922) (lf 15301640232) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 6375989323) (lf 15704342614) (lf 6375989323) (lf 6375989323)) (node (lf 1958125) (lf 6125012668180596998164) (lf 1958125) (lf 1958125))) (node (node (lf 1433739) (lf 1116987274916986924) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 9371846803936382615596) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930389) (lf 8412724223781565628506) (lf 136904298930389) (lf 136904298930389)) (node (lf 1007709) (lf 7231844335302459260950) (lf 1007709) (lf 1007709))) (node (node (lf 3691241495) (lf 1144050653854679160) (lf 3691241495) (lf 3691241495)) (node (lf 103366039781530) (lf 15301640246) (lf 103366039781530) (lf 103366039781530)) (node (lf 53332689952801) (lf 1103490771094913056) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326235) (lf 118759605141536) (lf 3326235) (lf 3326235))) (node (node (lf 12819095707) (lf 8412670146501176623132) (lf 12819095707) (lf 12819095707)) (node (lf 55530236715075) (lf 1116998268757917760) (lf 55530236715075) (lf 55530236715075)) (node (lf 16711999717) (lf 134704671621200) (lf 16711999717) (lf 16711999717)) (node (lf 3195211) (lf 7674737340853250474026) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 126450683002920) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 136354743648356) (lf 1712209) (lf 1712209)) (node (lf 1007699) (lf 6125057704176870785044) (lf 1007699) (lf 1007699))) (node (node (lf 663569) (lf 105562176667712) (lf 663569) (lf 663569)) (node (lf 1450033) (lf 9150539918246993887276) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961242) (lf 8634112177562782056544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204310257855) (lf 6494019608349008805910) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10404368998033136959498) (lf 7084324429206577840156) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11732417495893667069982) (lf 126450683002934) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6913040483) (lf 855775196920397862) (lf 6913040483) (lf 6913040483)) (node (lf 3408169) (lf 828755800930730020) (lf 3408169) (lf 3408169))) (node (node (lf 123705863954589) (lf 9371954881531346681884) (lf 123705863954589) (lf 123705863954589)) (node (lf 47833655337027) (lf 123158724870216) (lf 47833655337027) (lf 47833655337027)) (node (lf 109412288176133265261609002) (lf 7453151215494289850380) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3408215) (lf 1071975470382039088) (lf 3408215) (lf 3408215)))) (node (node (node (lf 598057) (lf 85770967367708) (lf 598057) (lf 598057)) (node (lf 59926672416805) (lf 1117019159478976552) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839151123) (lf 8634058127770183745620) (lf 5839151123) (lf 5839151123)) (node (lf 1108019663920054450) (lf 7305703368091958116372) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3422740499) (lf 14227767307) (lf 3422740499) (lf 3422740499)) (node (lf 864788446912544912) (lf 8486511174787770613804) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241820701) (lf 1103472078054785036) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 8191237156723686408214) (lf 3514795) (lf 3514795))) (node (node (lf 10478164982626875818004) (lf 1053928081825644572) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1441187619047604256) (lf 1117018059967332406) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8634112179769926238370) (lf 134704671309866) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326257) (lf 8191237164420267802660) (lf 3326257) (lf 3326257))) (node (node (lf 11208532131) (lf 1026915279751708712) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 1053952271081717832) (lf 4899528773) (lf 4899528773)) (node (lf 7315742821) (lf 972862191302819852) (lf 7315742821) (lf 7315742821)) (node (lf 3514795) (lf 936859785516154954) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 7674755370644922777670) (lf 286731)) (node (lf 125905692565637) (lf 1144019866924613672) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314768067) (lf 14227783764) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943823) (lf 5903633724897170210836) (lf 16040943823) (lf 16040943823))) (node (node (lf 253969) (lf 126452897726504) (lf 253969) (lf 253969)) (node (lf 6936768500368374268044) (lf 8412580083304722071596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1098997070630109332) (lf 1117012562409111638) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 25233924214) (lf 8781541973183208931348) (lf 25233924214) (lf 25233924214))) (node (node (lf 1946329093) (lf 1117012563415990362) (lf 1946329093) (lf 1946329093)) (node (lf 16644571321) (lf 13422362678) (lf 16644571321) (lf 16644571321)) (node (lf 140202833862863) (lf 855766400827375638) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211543) (lf 828752502127362080) (lf 3211543) (lf 3211543))) (node (node (lf 6375612447) (lf 9150485866255372320796) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 126456722931776) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219142) (lf 118760007491646) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3547567) (lf 972885282792177702) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 10847144912193109418018) (lf 17046683688) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7449862223) (lf 125358956118106) (lf 7449862223) (lf 7449862223)) (node (lf 1958065) (lf 7305604288900155785236) (lf 1958065) (lf 1958065))) (node (node (lf 1695879) (lf 116557292929078) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 123156845821996) (lf 7449600047) (lf 7449600047)) (node (lf 123159866671304) (lf 8486529214475047567450) (lf 123159866671304) (lf 123159866671304)) (node (lf 2007229) (lf 8191075027137100775446) (lf 2007229) (lf 2007229))) (node (node (lf 86871553228934) (lf 900805692213231644) (lf 86871553228934) (lf 86871553228934)) (node (lf 1548445) (lf 17046683702) (lf 1548445) (lf 1548445)) (node (lf 1585320401457250336) (lf 1103478676735262756) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522845) (lf 7674728328156437577760) (lf 3522845) (lf 3522845))) (node (node (lf 14966841503) (lf 981870486714236956) (lf 14966841503) (lf 14966841503)) (node (lf 11953940559313576148996) (lf 8486511185782886891584) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16711999689) (lf 130856380227694) (lf 16711999689) (lf 16711999689)) (node (lf 3211601) (lf 909828291610361904) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 129204361732267) (lf 1008926169741606952) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396644407632502259728) (lf 139653412798566) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 679987) (lf 7231862348601457147924) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 1144019867529101376) (lf 10805715085) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 1026915279752052780) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610245066907) (lf 9371999954911015813216) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204243140798) (lf 855785094336987158) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 120407060603027) (lf 774704903586414620) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575599) (lf 1008926169741606966) (lf 12953575599) (lf 12953575599)) (node (lf 7181492323) (lf 891803993939427366) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 972874287541518372) (lf 3244331) (lf 3244331))) (node (node (lf 123708011454621) (lf 9371972895929856196636) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027664488512367419458) (lf 136352864600136) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 131407546245291) (lf 8781316788803793485836) (lf 131407546245291) (lf 131407546245291)) (node (lf 3359067) (lf 118760007991358) (lf 3359067) (lf 3359067)))) (node (node (node (lf 352267) (lf 9060139048) (lf 352267) (lf 352267)) (node (lf 11068532859376786292772) (lf 864785690750533676) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916691) (lf 8634085149367948017748) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 891813891221798932) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 15301640203) (lf 14161191059) (lf 14161191059)) (node (lf 417811) (lf 8486529189186280128556) (lf 417811) (lf 417811)) (node (lf 69825498701915) (lf 1103489670241091596) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 972891878788300822) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397525) (lf 7822284264148849655836) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389105) (lf 1117021358502264886) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930162274341) (lf 1103492971191943216) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473717) (lf 972891879727824932) (lf 3473717) (lf 3473717))) (node (node (lf 11476983971) (lf 1144008871808172072) (lf 11476983971) (lf 11476983971)) (node (lf 119310502125765) (lf 8412697192288196706376) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726117) (lf 7305631306099873546252) (lf 15906726117) (lf 15906726117)) (node (lf 3424613) (lf 122060287705182) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 9518817198302440800260) (lf 3359091) (lf 8781587036667273412678) (lf 9518817198302440800260)) (node (lf 125355399856260) (lf 981894675969933352) (lf 125355399856260) (lf 125355399856260)) (node (lf 1053962173196812426) (lf 126458065109076) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 6493929535256949604372) (lf 16040911023) (lf 16040911023))) (node (node (lf 647215) (lf 136348770959400) (lf 647215) (lf 647215)) (node (lf 8707709974640019669132) (lf 109962706092076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232641470535) (lf 1117015860944044118) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130745) (lf 5903651740395191353366) (lf 16712130745) (lf 16712130745))) (node (node (lf 117108525670533) (lf 1144037459715145824) (lf 117108525670533) (lf 117108525670533)) (node (lf 12684976283) (lf 1026930672914726966) (lf 12684976283) (lf 12684976283)) (node (lf 1144037465621479630) (lf 118757323137046) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3408153) (lf 7305658338692754096160) (lf 3408153) (lf 3408153))) (node (node (lf 4228112407) (lf 119857237147676) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 8043735284817523802176) (lf 15235326147) (lf 15235326147)) (node (lf 15504007335) (lf 134704671522884) (lf 15504007335) (lf 15504007335)) (node (lf 3162439) (lf 999917875672891430) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 1026937269984591912) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040730831) (lf 139652607492186) (lf 16040730831) (lf 16040730831)) (node (lf 15906513073) (lf 6125039689778361270292) (lf 15906513073) (lf 15906513073))) (node (node (lf 7600842271574581133446) (lf 126452897726518) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 136350985551916) (lf 16040468655) (lf 16040468655)) (node (lf 1117015867454554312) (lf 9150621008329054142554) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 69826975227999) (lf 7010501420816051503126) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 2214780949) (lf 981870486713860124) (lf 2214780949) (lf 2214780949)) (node (lf 1564735) (lf 1026937269984591926) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 1103490771363348516) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227941) (lf 972886381901168672) (lf 3227941) (lf 3227941))) (node (node (lf 6509830175) (lf 8265123215508996046876) (lf 6509830175) (lf 6509830175)) (node (lf 125908377182341) (lf 9150611986836148224064) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040009) (lf 6051198665889813790732) (lf 2040009) (lf 2040009)) (node (lf 3277139) (lf 7305793455477668479024) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221666949) (lf 116557292929035) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 1026943867054456872) (lf 15772016811) (lf 15772016811)) (node (lf 14027399313) (lf 981901273039814740) (lf 14027399313) (lf 14027399313)) (node (lf 2007251) (lf 6494001592850987663380) (lf 2007251) (lf 2007251))) (node (node (lf 14027071633) (lf 981894679258415176) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681310224) (lf 1144008871808516140) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122060489179290) (lf 9150639028225121796196) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195139) (lf 118759605059606) (lf 3195139) (lf 3195139))) (node (node (lf 8043492070650799079562) (lf 9150359765465805717532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200686117023) (lf 1117012562409111606) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181459491) (lf 134704671277094) (lf 7181459491) (lf 7181459491)) (node (lf 3391789) (lf 909828290805055524) (lf 3391789) (lf 3391789))) (node (node (lf 1008911880453079196) (lf 94561624227880) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127007486189767) (lf 8412670170690432434248) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407411765419) (lf 6493929530858903093260) (lf 131407411765419) (lf 131407411765419)) (node (lf 3490139) (lf 118760410644548) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1400971) (lf 1105960) (lf 1400971) (lf 1400971)) (node (lf 103915728511147) (lf 94563771793452) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132995625029) (lf 9150611997831264501844) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 999900282278887444) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 16644104312) (lf 12013756563) (lf 12013756563)) (node (lf 20669939732) (lf 9150620983040286703660) (lf 20669939732) (lf 20669939732)) (node (lf 53332690001951) (lf 675621316220600340) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178765) (lf 7231844337501482516506) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638229) (lf 8412580074508629049372) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557171361) (lf 7822320312737077985344) (lf 106115557171361) (lf 106115557171361)) (node (lf 13134568224772871192612) (lf 134702926594110) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408183) (lf 7305703377987562766374) (lf 3408183) (lf 3408183))) (node (node (lf 15235113123) (lf 5771804712) (lf 15235113123) (lf 15235113123)) (node (lf 14564270279) (lf 9371927884122838220872) (lf 14564270279) (lf 14564270279)) (node (lf 15906676909) (lf 828753600296828940) (lf 15906676909) (lf 15906676909)) (node (lf 3359079) (lf 972885284402790462) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335429) (lf 3539315) (lf 999917878491463760) (lf 1335429)) (node (lf 56627600613411) (lf 14227767336) (lf 56627600613411) (lf 56627600613411)) (node (lf 5436465223) (lf 14630469718) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485263) (lf 7674521155976508391444) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1302673) (lf 11543085067) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 8265042159511796252716) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856248672278) (lf 1117018059967332438) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1040507) (lf 6125039690877872898070) (lf 1040507) (lf 1040507))) (node (node (lf 116558232961156) (lf 1117019160754192486) (lf 116558232961156) (lf 116558232961156)) (node (lf 12013887643) (lf 14227767350) (lf 12013887643) (lf 12013887643)) (node (lf 1144037465621381278) (lf 134704671178778) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3195163) (lf 882806692772347936) (lf 3195163) (lf 3195163))) (node (node (lf 10805829783) (lf 128653330300956) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 981890277923536960) (lf 14161633475) (lf 14161633475)) (node (lf 15503777959) (lf 134704671539270) (lf 15503777959) (lf 15503777959)) (node (lf 3293511) (lf 118759605223466) (lf 3293511) (lf 3293511)))) (node (node (node (lf 303109) (lf 3506557) (lf 303109) (lf 303109)) (node (lf 2751782949) (lf 1144030862041055272) (lf 2751782949) (lf 2751782949)) (node (lf 14966972615) (lf 136354475212896) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 7305631310497920057364) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 139646432886795) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 8265096202707324796972) (lf 12819226791) (lf 12819226791)) (node (lf 51133398212635) (lf 8486529217773582450784) (lf 51133398212635) (lf 51133398212635)) (node (lf 14093884496544902398014) (lf 828753600967917590) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 153933775552532) (lf 1053928081825529884) (lf 153933775552532) (lf 153933775552532)) (node (lf 69823350956079) (lf 1144030862041055286) (lf 69823350956079) (lf 69823350956079)) (node (lf 123709957996704) (lf 118758262661156) (lf 123709957996704) (lf 123709957996704)) (node (lf 3227943) (lf 1071975469308297248) (lf 3227943) (lf 3227943))) (node (node (lf 6509830161) (lf 8412724189696705167388) (lf 6509830161) (lf 6509830161)) (node (lf 8412670170696942895236) (lf 9371999937318829768768) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076801067) (lf 828743704692031500) (lf 61030076801067) (lf 61030076801067)) (node (lf 3473749) (lf 972886382974910512) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1630343) (lf 900805696441352220) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 1035953265466703912) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 1117009263874195540) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 972868788909555732) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 1053952271081603083) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 8634058105779951190060) (lf 106114751766673) (lf 106114751766673)) (node (lf 6241869909) (lf 9371999958209550696550) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 8191210135125922136086) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 954848888547098652) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 1053965465221333046) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 1103478677137915946) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 1071957877390688292) (lf 3211569) (lf 3211569))) (node (node (lf 1335331) (lf 954857684640038952) (lf 1335331) (lf 1335331)) (node (lf 1035941177416278150) (lf 981894675970048072) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1071986469458493610) (lf 7010456379322219577356) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3375457) (lf 936857586492899398) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9887580933094851559428) (lf 9060401192) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 95119232770189) (lf 1035922479140749356) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531270608053633044) (lf 9371981933915436531796) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798679) (lf 7305793440084505690132) (lf 7986798679) (lf 7986798679))) (node (node (lf 172051) (lf 981901276059746388) (lf 172051) (lf 172051)) (node (lf 11437512784544503578662) (lf 9372062976718496792620) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451359) (lf 134702523645972) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293453) (lf 828753601236353050) (lf 3293453) (lf 3293453))) (node (node (lf 846764701413228692) (lf 9371810766343270563868) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 869299194305118368) (lf 8412616123096857378880) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906676933) (lf 108864000188486) (lf 15906676933) (lf 15906676933)) (node (lf 3277119) (lf 891813892429758502) (lf 3277119) (lf 3277119))) (node (node (lf 6778298403) (lf 126450682740776) (lf 6778298403) (lf 6778298403)) (node (lf 14564335817) (lf 8634103157169387765832) (lf 14564335817) (lf 14564335817)) (node (lf 69826438324303) (lf 909828289194442764) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359083) (lf 7453376426261984362564) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 8191291225207982391364) (lf 286725)) (node (lf 6778298373) (lf 1008911876090232872) (lf 6778298373) (lf 6778298373)) (node (lf 12175328519692063694858) (lf 9371981927318366765128) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 110621361574202983892762670) (lf 972886380558991372) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 774698310208405636) (lf 125353386082344) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577741) (lf 105564659515436) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 1026940568519524438) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783975) (lf 7674737328758622568468) (lf 17114783975) (lf 17114783975))) (node (node (lf 5704491029) (lf 136348502523990) (lf 5704491029) (lf 5704491029)) (node (lf 16644571321) (lf 1026926274868150326) (lf 16644571321) (lf 16644571321)) (node (lf 123710025195727) (lf 134702523662358) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260687) (lf 999917874867585050) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 8265042150715703230492) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 119859653066816) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 122058139721822) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 1071957877524906022) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 10847144907794660253730) (lf 15435874344) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 7449731147) (lf 16643981398) (lf 7449731147) (lf 7449731147)) (node (lf 16040960209) (lf 828747003763834900) (lf 16040960209) (lf 16040960209))) (node (node (lf 1695883) (lf 105562176487478) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 116559775957036) (lf 7449468971) (lf 7449468971)) (node (lf 136903762026697) (lf 8634085152666482901082) (lf 136903762026697) (lf 136903762026697)) (node (lf 893021) (lf 7305631311597431685142) (lf 893021) (lf 893021))) (node (node (lf 5838725143) (lf 774704900767809564) (lf 5838725143) (lf 5838725143)) (node (lf 104465551409306) (lf 15435874358) (lf 104465551409306) (lf 104465551409306)) (node (lf 1585320401457348688) (lf 118757994225696) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391773) (lf 999900283084193824) (lf 3391773) (lf 3391773))) (node (node (lf 14966579355) (lf 8634031075386093895708) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 8412697187890150195264) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023753) (lf 1103503968455868496) (lf 15504023753) (lf 15504023753)) (node (lf 3244363) (lf 8781541985277836836906) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 10994466657705893576714) (lf 128649974693928) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396644407632502259728) (lf 139653278580836) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007667) (lf 6272631656766815633428) (lf 1007667) (lf 1007667))) (node (node (lf 3288604689) (lf 1026926277217255488) (lf 3288604689) (lf 3288604689)) (node (lf 26941189365801) (lf 9371900847131911159852) (lf 26941189365801) (lf 26941189365801)) (node (lf 104576584825608357357895706) (lf 9150621011627589025888) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140203773386943) (lf 972870988067061782) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 87421711769747) (lf 7379472334386467536924) (lf 87421711769747) (lf 87421711769747)) (node (lf 11732696719620923899934) (lf 128649974693942) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 7181475939) (lf 1103489671985922086) (lf 7181475939) (lf 7181475939)) (node (lf 3457321) (lf 828759099465662500) (lf 3457321) (lf 3457321))) (node (node (lf 123708011454623) (lf 8486529180390187106332) (lf 123708011454623) (lf 123708011454623)) (node (lf 47834058006599) (lf 125357748158536) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288176133265261412394) (lf 7674512144379207122956) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424599) (lf 882809992917844030) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1188989886728896516) (lf 1116978478555529244) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 59926672416781) (lf 1144040757645852712) (lf 59926672416781) (lf 59926672416781)) (node (lf 102157552558725185994768402) (lf 9150566961834990714964) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2040053) (lf 972874286467776532) (lf 2040053) (lf 2040053))) (node (node (lf 10134659219) (lf 1106006) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 8634085127377715462188) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 1103475376589717516) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 7674737329858134196246) (lf 3547567) (lf 3547567))) (node (node (lf 10478164982626875817996) (lf 1116978477548355612) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 175926222913568) (lf 1144039658134208566) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876069) (lf 118758665314346) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 7674737337554715590692) (lf 3375413) (lf 3375413))) (node (node (lf 11476967587) (lf 1035922479140667432) (lf 11476967587) (lf 11476967587)) (node (lf 5436416071) (lf 1117002666804428872) (lf 5436416071) (lf 5436416071)) (node (lf 7315742765) (lf 828750301761896460) (lf 7315742765) (lf 7315742765)) (node (lf 3539297) (lf 118760813297738) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 8781560015069509140550) (lf 548875)) (node (lf 94569074278532) (lf 13422362664) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982089117834) (lf 119860995244116) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943791) (lf 6051207677487115059220) (lf 16040943791) (lf 16040943791))) (node (node (lf 385035) (lf 126453166161960) (lf 385035) (lf 385035)) (node (lf 8707709976289488486564) (lf 8486367059599694495788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9002984002601856041108) (lf 1144034160575987798) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 25233924214) (lf 972891878654083092) (lf 25233924214) (lf 25233924214))) (node (node (lf 5704491029) (lf 1144034161180262490) (lf 5704491029) (lf 5704491029)) (node (lf 12819341483) (lf 109956934729782) (lf 12819341483) (lf 12819341483)) (node (lf 140202833862815) (lf 1103489670912180246) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227927) (lf 972867690203217952) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 9371846795140289593372) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 128655746220096) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219110) (lf 1103490773510832196) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178821) (lf 7674737338654227218470) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 116554004594728) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027448523) (lf 126458467762266) (lf 14027448523) (lf 14027448523)) (node (lf 16040730801) (lf 7674539170375017906196) (lf 16040730801) (lf 16040730801))) (node (node (lf 1433759) (lf 9060401206) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 125355869110316) (lf 11879702699) (lf 11879702699)) (node (lf 136354476007636) (lf 8634103167064992415834) (lf 136354476007636) (lf 136354476007636)) (node (lf 1941693) (lf 6272631657866327261206) (lf 1941693) (lf 1941693))) (node (node (lf 86871553228934) (lf 10469310492) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559213) (lf 116554004594742) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401323032608) (lf 134702523777060) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3178785) (lf 972885282389524512) (lf 3178785) (lf 3178785))) (node (node (lf 1318945) (lf 1026906483659030556) (lf 1318945) (lf 1318945)) (node (lf 117111478853827) (lf 9150593972437638709312) (lf 117111478853827) (lf 117111478853827)) (node (lf 2040037) (lf 5534689831825006821388) (lf 2040037) (lf 2040037)) (node (lf 3244369) (lf 936849889374634032) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 9060024331) (lf 11074117765) (lf 11074117765)) (node (lf 11611234467) (lf 1026940568519524392) (lf 11611234467) (lf 11611234467)) (node (lf 14027448521) (lf 136355146301546) (lf 14027448521) (lf 14027448521)) (node (lf 13651140118577370775602) (lf 7305649324896429572116) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 11879456909) (lf 954873081225707592) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681343016) (lf 1035922479141011500) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122610245001371) (lf 9372063005305799114848) (lf 122610245001371) (lf 122610245001371)) (node (lf 140203706269886) (lf 882806692101259286) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14698127515) (lf 8412490002516081475612) (lf 14698127515) (lf 14698127515)) (node (lf 12953575583) (lf 1026940568519524406) (lf 12953575583) (lf 12953575583)) (node (lf 6913024067) (lf 1103492970520854566) (lf 6913024067) (lf 6913024067)) (node (lf 3309867) (lf 855785095276511268) (lf 3309867) (lf 3309867))) (node (node (lf 123708011454609) (lf 9150620974244193681436) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736546106405347394) (lf 139651399532616) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 130307900137643) (lf 5903633720499123699724) (lf 130307900137643) (lf 130307900137643)) (node (lf 3391835) (lf 891820490707484740) (lf 3391835) (lf 3391835)))) (node (node (node (lf 614411) (lf 3624206347) (lf 614411) (lf 614411)) (node (lf 11068532857727317475340) (lf 900814488306368556) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569923) (lf 9150593983432754987092) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 909828289731313684) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111059) (lf 15301959780) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 8634103141776224976940) (lf 1466531) (lf 1466531)) (node (lf 53332690034719) (lf 1103492968776024076) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227913) (lf 999917874599149590) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397517) (lf 864776896133988380) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389089) (lf 1144042956669141046) (lf 106115691389089) (lf 106115691389089)) (node (lf 1603340847750594628) (lf 1103496269726875696) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3506485) (lf 999917875538673700) (lf 3506485) (lf 3506485))) (node (node (lf 12013854883) (lf 105557411676200) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 8486484168583169130568) (lf 13490512069) (lf 13490512069)) (node (lf 15906726061) (lf 7674566187574735667212) (lf 15906726061) (lf 15906726061)) (node (lf 3457381) (lf 130856380727406) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1106053) (lf 3391859) (lf 999917877820375110) (lf 1106053)) (node (lf 1026915284114751620) (lf 1008916274136809512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058124478159274122) (lf 128657088397396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17114718415) (lf 828744804740546580) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961593105864873607178) (lf 139647037456424) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 8707709976289488437388) (lf 7822320301741961707564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 47834326425623) (lf 1144037459110920278) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775325369) (lf 972862191973908502) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85771907383428) (lf 1117018059967332363) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819259563) (lf 1035937872303685686) (lf 12819259563) (lf 12819259563)) (node (lf 1008928926708908190) (lf 1103503964563554326) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490073) (lf 972868789714862112) (lf 3490073) (lf 3490073))) (node (node (lf 6375596055) (lf 123155772080156) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 8265096213702441074752) (lf 13624729795) (lf 13624729795)) (node (lf 16040911047) (lf 118760410144836) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 828759099868315690) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 126455515504774) (lf 1035944469373550632) (lf 126455515504774) (lf 126455515504774)) (node (lf 13893198023) (lf 125359358771296) (lf 13893198023) (lf 13893198023)) (node (lf 1712305) (lf 828750302298767380) (lf 1712305) (lf 1712305))) (node (node (lf 1187857) (lf 136348502523958) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 139649520484396) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 9150639022727563657306) (lf 1794139) (lf 1794139)) (node (lf 69826438225983) (lf 7674584207470803320854) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 188437) (lf 1008892084880736284) (lf 188437) (lf 188437)) (node (lf 35738356211759) (lf 1035944469373550646) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709622460577) (lf 1103492970386636836) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309861) (lf 8191246169420499304480) (lf 3309861) (lf 3309861))) (node (node (lf 4362346525) (lf 8412697168098940895260) (lf 4362346525) (lf 4362346525)) (node (lf 1026937276696404162) (lf 8634112159970596012096) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136354878750920) (lf 6124985642184786214924) (lf 136354878750920) (lf 136354878750920)) (node (lf 3375445) (lf 7674728336952530599984) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221798021) (lf 9060401163) (lf 13221798021) (lf 13221798021)) (node (lf 15771984035) (lf 1035951066443415592) (lf 15771984035) (lf 15771984035)) (node (lf 15101206673) (lf 1008922871206690900) (lf 15101206673) (lf 15101206673)) (node (lf 2007219) (lf 828753600833699860) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 1008916276754251848) (lf 14027202705) (lf 14027202705)) (node (lf 106114751783085) (lf 8265123224305089069100) (lf 106114751783085) (lf 106114751783085)) (node (lf 120410617757850) (lf 9371999957110039068772) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227907) (lf 999900282413105174) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 9371720694350722990108) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 1144034160575987766) (lf 17114325167) (lf 17114325167)) (node (lf 15504023779) (lf 118758396878886) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 936849888569327652) (lf 3457325) (lf 3457325))) (node (node (lf 8265006124671624773776) (lf 864785690750451752) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 927851487757353094) (lf 8486457146985404858440) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 129207851638955) (lf 7674521151578461880332) (lf 129207851638955) (lf 129207851638955)) (node (lf 3277151) (lf 999906881764573252) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1663115) (lf 327691) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 981879282806997036) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132995510293) (lf 9371972926716181774420) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800679) (lf 1071957876316946452) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 16643981323) (lf 14161240211) (lf 14161240211)) (node (lf 169328146415636) (lf 9371981911925203976236) (lf 169328146415636) (lf 169328146415636)) (node (lf 69825498701855) (lf 693635714730115092) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195149) (lf 7305631313796454940698) (lf 3195149) (lf 3195149))) (node (node (lf 103914654638221) (lf 8486367050803601473564) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557105825) (lf 900825484362317888) (lf 106115557105825) (lf 106115557105825)) (node (lf 1603340847750348836) (lf 104465953677374) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3424567) (lf 972874287675736102) (lf 3424567) (lf 3424567))) (node (node (lf 8338730055520019054755) (lf 119852807667752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311039013061) (lf 8412724213885960978504) (lf 119311039013061) (lf 119311039013061)) (node (lf 1957999) (lf 828755799320117260) (lf 1957999) (lf 1957999)) (node (lf 3408231) (lf 7674737351848366751806) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 704552) (lf 30239724216359) (lf 30239724216359)) (node (lf 6376005711) (lf 15033172054) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485231) (lf 972859992816402452) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1433745) (lf 1008900880973791243) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 8412616112101741101100) (lf 4228259887) (lf 4228259887)) (node (lf 12618104419007622332438) (lf 1144039658134208598) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007723) (lf 6493974572352735019030) (lf 1007723) (lf 1007723))) (node (node (lf 954848892909928580) (lf 1144040758250029158) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466222563498) (lf 704566) (lf 104466222563498) (lf 104466222563498)) (node (lf 1144036915530023070) (lf 118757591572506) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3244315) (lf 891813892027105312) (lf 3244315) (lf 3244315))) (node (node (lf 12819112095) (lf 136349911810076) (lf 12819112095) (lf 12819112095)) (node (lf 15235375299) (lf 1008911876090413120) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 118760544362566) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342663) (lf 999900283755282474) (lf 3342663) (lf 3342663)))) (node (node (node (lf 565253) (lf 3539325) (lf 565253) (lf 565253)) (node (lf 3288670247) (lf 119852807929896) (lf 3288670247) (lf 3288670247)) (node (lf 16040714439) (lf 139653010145376) (lf 16040714439) (lf 16040714439)) (node (lf 974931) (lf 7674566191972782178324) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 900825487650652224) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 8412670155297269645356) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 8634103170363527299168) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544365527102) (lf 7305658333195195957270) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269787) (lf 1116978477548240924) (lf 1269787) (lf 1269787)) (node (lf 69823350956063) (lf 119852807929910) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976446263456) (lf 1103503965503078436) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260711) (lf 828753601907441700) (lf 3260711) (lf 3260711))) (node (node (lf 6510092321) (lf 8486511165991677591580) (lf 6510092321) (lf 6510092321)) (node (lf 1026937276495052932) (lf 116561655005256) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076604459) (lf 7010429357724455305228) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490133) (lf 8781541988576371720240) (lf 3490133) (lf 3490133)))) (node (node (node (lf 335877) (lf 10470088732) (lf 335877) (lf 335877)) (node (lf 26941055131661) (lf 1053967664244621352) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 8265123246295321624660) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 6494019607249497178132) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 1117002667811340360) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 9150566939844758159404) (lf 12953460909) (lf 12953460909)) (node (lf 6241869853) (lf 9372063010803357253738) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 7305793441184017317910) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 981870486713974812) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 1117015860944044086) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772475619) (lf 134702523826218) (lf 15772475619) (lf 15772475619)) (node (lf 3244337) (lf 7305766427282834440228) (lf 3244337) (lf 3244337))) (node (node (lf 2617548835) (lf 94563771711528) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 1008916274136924232) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1062978719843958954) (lf 7231817308207136849932) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3408225) (lf 118760544862278) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9887652990688889487364) (lf 119855827861544) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130303739125925) (lf 1053936877918666796) (lf 130303739125925) (lf 130303739125925)) (node (lf 12544200348022960848916) (lf 9150639019429028773972) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986798647) (lf 7674728321559367811092) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946329107) (lf 1117009264881107028) (lf 1946329107) (lf 1946329107)) (node (lf 11437512784544503578646) (lf 900825483422728246) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364418639) (lf 101165002874900) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326221) (lf 882806692369694746) (lf 3326221) (lf 3326221))) (node (node (lf 846764701413228684) (lf 109961632350236) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 869299194305052832) (lf 8633977051981774651456) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15906676901) (lf 134703731900490) (lf 15906676901) (lf 15906676901)) (node (lf 3309887) (lf 909828290939273254) (lf 3309887) (lf 3309887))) (node (node (lf 3020234789) (lf 128649974431784) (lf 3020234789) (lf 3020234789)) (node (lf 972891882211819716) (lf 9150611991234194735176) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 69826438324271) (lf 118759604977676) (lf 69826438324271) (lf 69826438324271)) (node (lf 3391851) (lf 972886384317087812) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 548869) (lf 3211631) (lf 999917877686157380) (lf 548869)) (node (lf 88255274378863047984037892) (lf 1026926274868150312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 9150639012831959007304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943847) (lf 972891878117212172) (lf 16040943847) (lf 16040943847))) (node (node (lf 774704907479523466) (lf 125351036780555) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 103915460010125) (lf 864785692227010604) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307415701) (lf 1035947767908483158) (lf 119311307415701) (lf 119311307415701)) (node (lf 139654621749478) (lf 972886381095862292) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 172037) (lf 139647037456470) (lf 172037) (lf 172037)) (node (lf 2031801) (lf 1035933474257109046) (lf 2031801) (lf 2031801)) (node (lf 140202833862875) (lf 101165137092630) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293455) (lf 6125057710773940551712) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 8412616103305648078876) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 123158187999296) (lf 5033730115) (lf 5033730115)) (node (lf 56631493189671) (lf 134706147819630) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473729) (lf 7305793449980110340134) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 10847144912192706764834) (lf 15704342568) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 6375989319) (lf 17046683734) (lf 6375989319) (lf 6375989319)) (node (lf 16040960177) (lf 7010456383720266088468) (lf 16040960177) (lf 16040960177))) (node (node (lf 1302663) (lf 109960223064118) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 11543429164) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930377) (lf 9150593986731289870426) (lf 136904298930377) (lf 136904298930377)) (node (lf 208915397443676) (lf 7674566193072293806102) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 5838921751) (lf 85765531172892) (lf 5838921751) (lf 5838921751)) (node (lf 1581245) (lf 15704342582) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348640) (lf 1103473179177041956) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3440925) (lf 1071957877122252832) (lf 3440925) (lf 3440925))) (node (node (lf 12819095703) (lf 9150539909450900865052) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021381) (lf 8486484164185122619456) (lf 55531042021381) (lf 55531042021381)) (node (lf 2040039) (lf 134705074339934) (lf 2040039) (lf 2040039)) (node (lf 3342667) (lf 855785096081817648) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 136347495612456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513254010252492816) (lf 128658296356966) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 811091) (lf 6493992585651732906004) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 1035933476472012864) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605737) (lf 981879282807259180) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584816600607743361050) (lf 9371981940512506298464) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204243271902) (lf 7674638250666331865110) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10671595675) (lf 94568469331996) (lf 10671595675) (lf 10671595675)) (node (lf 11732696719620923834398) (lf 136347495612470) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6778806339) (lf 882796794684669990) (lf 6778806339) (lf 6778806339)) (node (lf 3162411) (lf 7231916400593078714404) (lf 3162411) (lf 3162411))) (node (node (lf 106113677893777) (lf 8634103132980131954716) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687899719) (lf 126457259802696) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288167125515646877738) (lf 972858892767887372) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3473751) (lf 891817192172601406) (lf 3473751) (lf 3473751)))) (node (node (node (lf 106507) (lf 94567060045864) (lf 106507) (lf 106507)) (node (lf 59926403915789) (lf 1117021358502264872) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698586323) (lf 9371927890719907987540) (lf 14698586323) (lf 14698586323)) (node (lf 2007269) (lf 855785094202769428) (lf 2007269) (lf 2007269))) (node (node (lf 10403094675) (lf 14630469643) (lf 10403094675) (lf 10403094675)) (node (lf 450611) (lf 9150593961442522431532) (lf 450611) (lf 450611)) (node (lf 53332690034775) (lf 1103478675124649996) (lf 53332690034775) (lf 53332690034775)) (node (lf 3383707) (lf 972886381230080022) (lf 3383707) (lf 3383707))) (node (node (lf 10478164980977407000588) (lf 7379562406379015110684) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691421881) (lf 1053968763756265526) (lf 106115691421881) (lf 106115691421881)) (node (lf 59930162520101) (lf 134702523875376) (lf 59930162520101) (lf 59930162520101)) (node (lf 3391797) (lf 972886382169604132) (lf 3391797) (lf 3391797))) (node (node (lf 12013838499) (lf 1053936877918584872) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 1144024264971305032) (lf 5436416069) (lf 5436416069)) (node (lf 7315693613) (lf 7010483400919983849484) (lf 7315693613) (lf 7315693613)) (node (lf 3375461) (lf 118761215950928) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 972891882009526342) (lf 286739)) (node (lf 125355869642914) (lf 954873077803057192) (lf 125355869642914) (lf 125355869642914)) (node (lf 1053955576127045770) (lf 123159530176596) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17114718439) (lf 6124994653782087483412) (lf 17114718439) (lf 17114718439))) (node (node (lf 385055) (lf 128652189450280) (lf 385055) (lf 385055)) (node (lf 8707655931444491223180) (lf 8633941012189639344172) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1098995421161226388) (lf 1026943867054456918) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 25233924214) (lf 8191291198819703324692) (lf 25233924214) (lf 25233924214))) (node (node (lf 5704425477) (lf 1026943867054456843) (lf 5704425477) (lf 5704425477)) (node (lf 12819341467) (lf 981894675969933366) (lf 12819341467) (lf 12819341467)) (node (lf 140202699612367) (lf 1103496267982045206) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277079) (lf 6494001599448057430048) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 116558702215196) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 136352327729216) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238163494748198) (lf 1103492972534120516) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3227973) (lf 972886382303821862) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 95668720124038) (lf 981901273039798312) (lf 95668720124038) (lf 95668720124038)) (node (lf 14027448519) (lf 128657491050586) (lf 14027448519) (lf 14027448519)) (node (lf 1941713) (lf 972862191839690772) (lf 1941713) (lf 1941713))) (node (node (lf 1695903) (lf 119855827861558) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 126455380754476) (lf 11879702695) (lf 11879702695)) (node (lf 136354006204616) (lf 9150612001129799385178) (lf 136354006204616) (lf 136354006204616)) (node (lf 16376496316) (lf 6493992586751244533782) (lf 16376496316) (lf 16376496316))) (node (node (lf 10134634630) (lf 954848888546983964) (lf 10134634630) (lf 10134634630)) (node (lf 12953559197) (lf 981901273039798326) (lf 12953559197) (lf 12953559197)) (node (lf 123710025179345) (lf 101166076616740) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211553) (lf 8191237162221244547104) (lf 3211553) (lf 3211553))) (node (node (lf 2214846493) (lf 1053928081825906716) (lf 2214846493) (lf 2214846493)) (node (lf 125908377182403) (lf 9371954901322555981888) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876169) (lf 5682263784414951669772) (lf 1876169) (lf 1876169)) (node (lf 3293521) (lf 118759605272624) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221601413) (lf 109960223064075) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 1035947767908483112) (lf 15772000427) (lf 15772000427)) (node (lf 15101206735) (lf 139653681234026) (lf 15101206735) (lf 15101206735)) (node (lf 2023669) (lf 7674584206371291693076) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 109960223178824) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 1053936877918928940) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122060489244874) (lf 9150621013826612281444) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162371) (lf 891813891356016662) (lf 3162371) (lf 3162371))) (node (node (lf 14698143899) (lf 8486276978811053899804) (lf 14698143899) (lf 14698143899)) (node (lf 17114341567) (lf 1035947767908483126) (lf 17114341567) (lf 17114341567)) (node (lf 6913024035) (lf 1103496269055787046) (lf 6913024035) (lf 6913024035)) (node (lf 3326251) (lf 882806693040783396) (lf 3326251) (lf 3326251))) (node (node (lf 864779649745649808) (lf 9150638988642703196188) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12027736550504854519879) (lf 8043735289215570313288) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 131407411962059) (lf 6051207673089068548108) (lf 131407411962059) (lf 131407411962059)) (node (lf 3440987) (lf 909834889216999492) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1155211) (lf 105562176487464) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786243596) (lf 11543167020) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569875) (lf 8486529211176512684116) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 936849887495585812) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 15435874315) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 9150611975841031946284) (lf 1466515) (lf 1466515)) (node (lf 53332690001999) (lf 1103496267310956556) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293449) (lf 828750302701420570) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 8043645193033766928412) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 1144050653250650166) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603340847750594596) (lf 134704671359024) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3522869) (lf 828755801064947750) (lf 3522869) (lf 3522869))) (node (node (lf 15235080355) (lf 442408) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013063) (lf 8634058121173113978952) (lf 119311039013063) (lf 119311039013063)) (node (lf 1941733) (lf 972865489837752332) (lf 1941733) (lf 1941733)) (node (lf 3506533) (lf 7305793463174249873470) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1071975471858434118) (lf 1138821)) (node (lf 125355869642884) (lf 1053952271081603112) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 136353669906516) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 7231799298206673846292) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187979) (lf 900814492534374444) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 900814489246040108) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 1035953265466703958) (lf 52232641372183) (lf 52232641372183)) (node (lf 16711884985) (lf 8191048005539336503318) (lf 16711884985) (lf 16711884985))) (node (node (lf 954848892909928580) (lf 1144039658134208523) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819259547) (lf 1053952271081603126) (lf 12819259547) (lf 12819259547)) (node (lf 1144037465621479582) (lf 1071939182941552662) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3522841) (lf 972874287273082912) (lf 3522841) (lf 3522841))) (node (node (lf 6375858207) (lf 125354795368476) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 8412670166292385923136) (lf 14161600707) (lf 14161600707)) (node (lf 16040911015) (lf 1103512763743715396) (lf 16040911015) (lf 16040911015)) (node (lf 3227975) (lf 7305703380186586021930) (lf 3227975) (lf 3227975)))) (node (node (node (lf 106501) (lf 3441021) (lf 106501) (lf 106501)) (node (lf 1035923583015338118) (lf 1053958868151468072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 126458870415456) (lf 14966972619) (lf 14966972619)) (node (lf 130857723101360) (lf 7010483405318030360596) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 139277) (lf 136348770959414) (lf 139277) (lf 139277)) (node (lf 12819226795) (lf 954857684774584364) (lf 12819226795) (lf 12819226795)) (node (lf 52233044189267) (lf 9371999951612480929882) (lf 52233044189267) (lf 52233044189267)) (node (lf 14093884496544902529118) (lf 972867689532129302) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 270359) (lf 1026906483658653724) (lf 270359) (lf 270359)) (node (lf 35738356211743) (lf 1053958868151468086) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709958062288) (lf 1103496268921569316) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162407) (lf 972891879459389472) (lf 3162407) (lf 3162407))) (node (node (lf 6509830173) (lf 8634058096983858167836) (lf 6509830173) (lf 6509830173)) (node (lf 954873085387358340) (lf 9371981922920320254016) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925227) (lf 6272559594774731063308) (lf 1925227) (lf 1925227)) (node (lf 3391829) (lf 972885283463266352) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1237127) (lf 85770966990876) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 1117015860944044072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1008921229322158224) (lf 1026937269984608340) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023651) (lf 7305658332095684329492) (lf 2023651) (lf 2023651))) (node (node (lf 936845490254913676) (lf 1026930675263766600) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11879702701) (lf 8412697176895033917484) (lf 11879702701) (lf 11879702701)) (node (lf 999919527894007962) (lf 9372063007504822370404) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260675) (lf 1071957876451164182) (lf 3260675) (lf 3260675))) (node (node (lf 18143888236565) (lf 864776894657511452) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325151) (lf 1026943867054456886) (lf 17114325151) (lf 17114325151)) (node (lf 15772459235) (lf 1103503965637296166) (lf 15772459235) (lf 15772459235)) (node (lf 3522861) (lf 118759605174308) (lf 3522861) (lf 3522861))) (node (node (lf 1008911880453079184) (lf 900814488306286632) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8486430125394151096454) (lf 8634031099575349706824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071986469458690250) (lf 972859992279531532) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3318163) (lf 1071964475802632260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155085) (lf 116557292929064) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 1008900880973873196) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531274456545771588) (lf 8634112170965712289876) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 8523800663) (lf 7305766418486741418004) (lf 8523800663) (lf 8523800663))) (node (node (lf 7748434236364146507923) (lf 17046757502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 20669825044) (lf 9150638997438796218412) (lf 20669825044) (lf 20669825044)) (node (lf 69825364451415) (lf 1103472078591655956) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244301) (lf 7674566195271317061658) (lf 3244301) (lf 3244301))) (node (node (lf 103914386137229) (lf 8633941003393546321948) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288670369) (lf 8043681241621995257920) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789637) (lf 134703329247300) (lf 15369789637) (lf 15369789637)) (node (lf 3522871) (lf 855785095410728998) (lf 3522871) (lf 3522871))) (node (node (lf 1351717) (lf 123151745204264) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 8634085142770878251080) (lf 14027399365) (lf 14027399365)) (node (lf 69826438324327) (lf 828759097855049740) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424615) (lf 972886383914434622) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 56628540153895) (lf 14630469672) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747535) (lf 15301640278) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452463) (lf 8191029990041315360788) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695889) (lf 1026915282100977708) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 8486403088396713525292) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248573974) (lf 1117021358502264918) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007707) (lf 828750302432985110) (lf 1007707) (lf 1007707))) (node (node (lf 116558702747780) (lf 1117021358502264843) (lf 116558702747780) (lf 116558702747780)) (node (lf 104466222563482) (lf 14630469686) (lf 104466222563482) (lf 104466222563482)) (node (lf 1843297) (lf 747685507328426016) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 909828290536620064) (lf 3277083) (lf 3277083))) (node (node (lf 14966595743) (lf 139648446742556) (lf 14966595743) (lf 14966595743)) (node (lf 8338874188302428700867) (lf 1026926274868330560) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 1103503967784779846) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457353) (lf 1071957877793341482) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 3288670245) (lf 123151745466408) (lf 3288670245) (lf 3288670245)) (node (lf 16040845519) (lf 126459138850916) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 972865490374623252) (lf 974899) (lf 974899))) (node (node (lf 270353) (lf 12885426187) (lf 270353) (lf 270353)) (node (lf 16040583343) (lf 8486457131592242069548) (lf 16040583343) (lf 16040583343)) (node (lf 50033349713947) (lf 9150612004428334268512) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310388959) (lf 7674593214670058078230) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10404098780955983101962) (lf 1144000075715117084) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823216672815) (lf 123151745466422) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709555343520) (lf 1103478676869480486) (lf 123709555343520) (lf 123709555343520)) (node (lf 3309863) (lf 7305658340891777351716) (lf 3309863) (lf 3309863))) (node (node (lf 87046201075363972919820304) (lf 8634085118581622439964) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026937276696404100) (lf 13422477384) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 58830516477995) (lf 7231790286609372577804) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539285) (lf 972891880533131312) (lf 3539285) (lf 3539285)))) (node (node (node (lf 598021) (lf 10469212171) (lf 598021) (lf 598021)) (node (lf 24741897609229) (lf 1117018059967332392) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 8412697198885266473044) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 828755799856988180) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 1144024265575612488) (lf 5570207763) (lf 5570207763)) (node (lf 11879686289) (lf 9371927868729675431980) (lf 11879686289) (lf 11879686289)) (node (lf 6510321749) (lf 16443441275) (lf 6510321749) (lf 6510321749)) (node (lf 3416479) (lf 7674728322658879438870) (lf 3416479) (lf 3416479))) (node (node (lf 51129505521677) (lf 1008892084880850972) (lf 51129505521677) (lf 51129505521677)) (node (lf 175926223028272) (lf 1035953265466703926) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 101166479269930) (lf 15772442819) (lf 15772442819)) (node (lf 3260721) (lf 8191210142822503530532) (lf 3260721) (lf 3260721))) (node (node (lf 2885984291) (lf 981879282806915112) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 1026930672914841672) (lf 1646665) (lf 1646665)) (node (lf 1071985919098699946) (lf 7305604284502109274124) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3440993) (lf 999907981276201030) (lf 3440993) (lf 3440993)))) (node (node (node (lf 95118293082253) (lf 119852807553035) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460059277) (lf 1116987273641377836) (lf 103915460059277) (lf 103915460059277)) (node (lf 1531274456545656852) (lf 9371999948313946046548) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 7986667575) (lf 972885281584218132) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704425491) (lf 1144030862645379156) (lf 5704425491) (lf 5704425491)) (node (lf 11437512780695877238806) (lf 12885426230) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 105784551419033653416149022) (lf 118757188919316) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162383) (lf 891813891624452122) (lf 3162383) (lf 3162383))) (node (node (lf 846763051944411276) (lf 7822320292945868685340) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 869299194036617376) (lf 9150485886046581620800) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369543845) (lf 134704134553680) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 936849888703545382) (lf 3350935) (lf 3350935))) (node (node (lf 55528357437477) (lf 136347495350312) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 9371972920119112007752) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 1071957875780075532) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3441003) (lf 8191246189211708604484) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 155659) (lf 3244399) (lf 1071975471724216388) (lf 155659)) (node (lf 125905692565667) (lf 1116998268757737512) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314800843) (lf 9372062992111659581512) (lf 129207314800843) (lf 129207314800843)) (node (lf 17114718443) (lf 5682272796012252938260) (lf 17114718443) (lf 17114718443))) (node (node (lf 774704907278172292) (lf 125353654517800) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739076749) (lf 8043645201829859950636) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098997070630109380) (lf 1053962166686400598) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2039929) (lf 8191246162823429537812) (lf 2039929) (lf 2039929))) (node (node (lf 696341) (lf 1035947770123173978) (lf 696341) (lf 696341)) (node (lf 16644571321) (lf 1144019866924613686) (lf 16644571321) (lf 16644571321)) (node (lf 123710025195679) (lf 1103486372377247766) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326223) (lf 6493992592248802672672) (lf 3326223) (lf 3326223))) (node (node (lf 4228128799) (lf 8633977032190565351452) (lf 4228128799) (lf 4228128799)) (node (lf 5570601027) (lf 125357211287616) (lf 5570601027) (lf 5570601027)) (node (lf 61029808136231) (lf 134704671473726) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 7674728331454972461094) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 10847144912193109426215) (lf 16643981352) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 7449731143) (lf 123159932829786) (lf 7449731143) (lf 7449731143)) (node (lf 1958097) (lf 7231817312605183361044) (lf 1958097) (lf 1958097))) (node (node (lf 1433735) (lf 1105974) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 119858310889516) (lf 7449468967) (lf 7449468967)) (node (lf 1117015867454554312) (lf 9371954915616207143002) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2007277) (lf 972865490508840982) (lf 2007277) (lf 2007277))) (node (node (lf 10256777044239291965458) (lf 864776894657396764) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1548461) (lf 16643981366) (lf 1548461) (lf 1548461)) (node (lf 12986944728738600452128) (lf 1103475378200330276) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3490077) (lf 7305793446681575456800) (lf 3490077) (lf 3490077))) (node (node (lf 14966579351) (lf 9371900838335818137628) (lf 14966579351) (lf 14966579351)) (node (lf 11953868501719538221060) (lf 9150566950839874437184) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892553) (lf 134706148081774) (lf 1892553) (lf 1892553)) (node (lf 3178833) (lf 891813893100847152) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 139646433148968) (lf 11745468587) (lf 11745468587)) (node (lf 1513262256791076880) (lf 136354877866086) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 811059) (lf 828752501322055700) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 1116998269764829248) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605713) (lf 1008900880974135340) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610245066955) (lf 9150639026026098540640) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204243271870) (lf 972874286601994262) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10537361555) (lf 7822194192156302082076) (lf 10537361555) (lf 10537361555)) (node (lf 11732696719070564040734) (lf 139646433148982) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6778806307) (lf 1103490771497566246) (lf 6778806307) (lf 6778806307)) (node (lf 3195179) (lf 7305703376888051138596) (lf 3195179) (lf 3195179))) (node (node (lf 123705863938193) (lf 9150611967044938924060) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687883331) (lf 128656283091016) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288176132714901618730) (lf 8191020978444014092300) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3490135) (lf 909831590682116158) (lf 3490135) (lf 3490135)))) (node (node (node (lf 221195) (lf 94560953106443) (lf 221195) (lf 221195)) (node (lf 11068262641749675245580) (lf 1144050653250650152) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916739) (lf 8412724220483030745172) (lf 14295916739) (lf 14295916739)) (node (lf 2007253) (lf 882806691967041556) (lf 2007253) (lf 2007253))) (node (node (lf 12013707411) (lf 15033491552) (lf 12013707411) (lf 12013707411)) (node (lf 417827) (lf 9371954890327439704108) (lf 417827) (lf 417827)) (node (lf 53332690034767) (lf 134702523580428) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178761) (lf 8191246163922941165590) (lf 3178761) (lf 3178761))) (node (node (lf 10478164982626875768844) (lf 105563585773596) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691421873) (lf 1144040757645852726) (lf 106115691421873) (lf 106115691421873)) (node (lf 55531981545509) (lf 1103490772168654896) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424565) (lf 8191246171619522560036) (lf 3424565) (lf 3424565))) (node (node (lf 15235063971) (lf 1116987273641295912) (lf 15235063971) (lf 15235063971)) (node (lf 1477224663142154308) (lf 8265123239698251857992) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1941739) (lf 7231844329804901122060) (lf 1941739) (lf 1941739)) (node (lf 3391845) (lf 999913478834339920) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548899) (lf 3482023) (lf 8191291226307494019142) (lf 548899)) (node (lf 1026915284114751620) (lf 109956934729768) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053962173398212746) (lf 125358553464916) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040911055) (lf 6272568606372032331796) (lf 16040911055) (lf 16040911055))) (node (node (lf 647199) (lf 136348502523944) (lf 647199) (lf 647199)) (node (lf 8707709976289488486540) (lf 9150449846254446313516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098997070629994644) (lf 1053965465221333078) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3080313) (lf 999917874464931860) (lf 3080313) (lf 3080313))) (node (node (lf 117108525670547) (lf 1053965465221333003) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685041819) (lf 1008916274136809526) (lf 12685041819) (lf 12685041819)) (node (lf 140202699612319) (lf 134704671146006) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293463) (lf 828753601639006240) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 10469687324) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 139650862661696) (lf 14161584323) (lf 14161584323)) (node (lf 15504007367) (lf 1103496271069052996) (lf 15504007367) (lf 15504007367)) (node (lf 3342661) (lf 972891879862042662) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 1008922871206674472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989007) (lf 136354072559706) (lf 14966989007) (lf 14966989007)) (node (lf 1941681) (lf 8191048004439824875540) (lf 1941681) (lf 1941681))) (node (node (lf 1695919) (lf 125353386082358) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 128654404042796) (lf 12819243183) (lf 12819243183)) (node (lf 136354476007624) (lf 9371972930014716657754) (lf 136354476007624) (lf 136354476007624)) (node (lf 2089087) (lf 828752501456273430) (lf 2089087) (lf 2089087))) (node (node (lf 10604437638) (lf 85767678656540) (lf 10604437638) (lf 10604437638)) (node (lf 12684992669) (lf 1008922871206674486) (lf 12684992669) (lf 12684992669)) (node (lf 123710025179297) (lf 1103489671851704356) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277089) (lf 7674737335355692335136) (lf 3277089) (lf 3277089))) (node (node (lf 35736342749213) (lf 1116978477548617756) (lf 35736342749213) (lf 35736342749213)) (node (lf 117111478853765) (lf 8634103152771341254720) (lf 117111478853765) (lf 117111478853765)) (node (lf 16711983305) (lf 5903624713299868942348) (lf 16711983305) (lf 16711983305)) (node (lf 3342673) (lf 1071957878195994672) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074183301) (lf 1105931) (lf 11074183301) (lf 11074183301)) (node (lf 11745452195) (lf 1053962166686400552) (lf 11745452195) (lf 11745452195)) (node (lf 15101206729) (lf 139654620758136) (lf 15101206729) (lf 15101206729)) (node (lf 2007267) (lf 972867689397911572) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 981894675969933323) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 1116987273641639980) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122060489244826) (lf 9371981942711529554020) (lf 122060489244826) (lf 122060489244826)) (node (lf 3187075) (lf 936849887629803542) (lf 3187075) (lf 3187075))) (node (node (lf 14698111123) (lf 8633850931400998748188) (lf 14698111123) (lf 14698111123)) (node (lf 140200686117039) (lf 1053962166686400566) (lf 140200686117039) (lf 140200686117039)) (node (lf 7181459523) (lf 936839990213214246) (lf 7181459523) (lf 7181459523)) (node (lf 3375405) (lf 891813892295540772) (lf 3375405) (lf 3375405))) (node (node (lf 1008894837821505680) (lf 9371999917527620468764) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027736550504854511682) (lf 8265096218100487585864) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131407411962027) (lf 6272568601973985820684) (lf 131407411962027) (lf 131407411962027)) (node (lf 3473755) (lf 936856486981271620) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1269899) (lf 109960223064104) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 954857684640120876) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 8634103163766457532500) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 118759605043220) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 15704342539) (lf 14161207443) (lf 14161207443)) (node (lf 20669939748) (lf 9371972904725949218860) (lf 20669939748) (lf 20669939748)) (node (lf 69825498701911) (lf 134704671064076) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326217) (lf 7010483408616565243930) (lf 3326217) (lf 3326217))) (node (node (lf 88521223348365) (lf 8265006121918684200988) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557171377) (lf 109964048269376) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603336999258325028) (lf 1103503966308384816) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359031) (lf 828759099599880230) (lf 3359031) (lf 3359031))) (node (node (lf 12013887651) (lf 116553870131240) (lf 12013887651) (lf 12013887651)) (node (lf 14027399367) (lf 9150566955237920948296) (lf 14027399367) (lf 14027399367)) (node (lf 1941677) (lf 828752500785184780) (lf 1941677) (lf 1941677)) (node (lf 3539301) (lf 7674728344649111994430) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 8781650087062056714310) (lf 1204357)) (node (lf 30239321546787) (lf 1117002666804314152) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436465227) (lf 139652204838996) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485287) (lf 7305586274501646270484) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1187975) (lf 900814488306286603) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 8043681230626878980140) (lf 3288719403) (lf 3288719403)) (node (lf 12618104422856248672326) (lf 1053967664244621398) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1121531563521802424) (lf 6051252714582900473878) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 116558702747794) (lf 1117019160485757030) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819194011) (lf 1117002666804314166) (lf 12819194011) (lf 12819194011)) (node (lf 9371954918371161129118) (lf 134702523695130) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162395) (lf 855785095008075808) (lf 3162395) (lf 3162395))) (node (node (lf 10805829787) (lf 126454307012636) (lf 10805829787) (lf 10805829787)) (node (lf 15235342531) (lf 8634031095177303195712) (lf 15235342531) (lf 15235342531)) (node (lf 16577781959) (lf 1103496271203270726) (lf 16577781959) (lf 16577781959)) (node (lf 3260743) (lf 891813892698193962) (lf 3260743) (lf 3260743)))) (node (node (node (lf 172037) (lf 3473789) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 1117009263874179112) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714443) (lf 128657893703776) (lf 16040714443) (lf 16040714443)) (node (lf 1007735) (lf 7231844334202947633172) (lf 1007735) (lf 1007735))) (node (node (lf 2214731789) (lf 139647037456438) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 8043735273822407524396) (lf 16040452267) (lf 16040452267)) (node (lf 51133398278219) (lf 9372063002007264231514) (lf 51133398278219) (lf 51133398278219)) (node (lf 14093884496544902529086) (lf 8191093041535610290198) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 270357) (lf 1035913683047612444) (lf 270357) (lf 270357)) (node (lf 69823350956087) (lf 1117009263874179126) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709958062240) (lf 134704671260708) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211559) (lf 999917875270238240) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293661) (lf 9150566931048665137180) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026930679425286276) (lf 9150639008433912496192) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030076801099) (lf 6493920523659648335884) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424597) (lf 7674737344151785357360) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1368199) (lf 85770967105564) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 1144037459110920232) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1053958868151484500) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 7674593213570546450452) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 1035937874518523976) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 8486484153190006341676) (lf 12953460911) (lf 12953460911)) (node (lf 6510321755) (lf 9150639029324633423974) (lf 6510321755) (lf 6510321755)) (node (lf 3293443) (lf 972881983183503382) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236557) (lf 10469425180) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019871287591070) (lf 1035951066443415606) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15369789635) (lf 1071947979034574886) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 999900283352629284) (lf 3178801) (lf 3178801))) (node (node (lf 1008911880453062800) (lf 11543085096) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1035937878814244998) (lf 9150539933640156676168) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071986469458690218) (lf 828747003226963980) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3342687) (lf 909835988728627270) (lf 3342687) (lf 3342687)))) (node (node (node (lf 80999653353768227677749252) (lf 116553870016523) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 1026915279751790636) (lf 103915460059301) (lf 103915460059301)) (node (lf 1531274456545771540) (lf 9150621005030519259220) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 8523800631) (lf 972881983049285652) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 116557292945492) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 9371999926323713490988) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451407) (lf 738671711003901972) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260685) (lf 972865490777276442) (lf 3260685) (lf 3260685))) (node (node (lf 720662262378037388) (lf 9150449837458353291292) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 869299194305118384) (lf 8265042170506912530496) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789605) (lf 134703463465030) (lf 15369789605) (lf 15369789605)) (node (lf 3244351) (lf 882806693175001126) (lf 3244351) (lf 3244351))) (node (node (lf 3020202019) (lf 125351036895272) (lf 3020202019) (lf 3020202019)) (node (lf 14564270277) (lf 9371954905720602493000) (lf 14564270277) (lf 14564270277)) (node (lf 61030076833839) (lf 891813890684928012) (lf 61030076833839) (lf 61030076833839)) (node (lf 3457383) (lf 8781541996272953114686) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 15033172008) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302214727) (lf 15435874390) (lf 5302214727) (lf 5302214727)) (node (lf 9372022478413690945710) (lf 8781325800401094754324) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1302667) (lf 1053936877918584843) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 8633977040986658373676) (lf 3154468903) (lf 3154468903)) (node (lf 123709622493385) (lf 1144050653250650198) (lf 123709622493385) (lf 123709622493385)) (node (lf 1007725) (lf 7010483406417541988374) (lf 1007725) (lf 1007725))) (node (node (lf 5838659603) (lf 1117021359777448042) (lf 5838659603) (lf 5838659603)) (node (lf 104466222497946) (lf 15033172022) (lf 104466222497946) (lf 104466222497946)) (node (lf 53332690051105) (lf 134702523744288) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293467) (lf 936849888300892192) (lf 3293467) (lf 3293467))) (node (node (lf 10671579287) (lf 8043735265026314502172) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 1035933474257289280) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 134704671572042) (lf 1892581) (lf 1892581)) (node (lf 3162443) (lf 7305793452179133595690) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 1333091880732508196) (lf 125351037157416) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8781650092566125297862) (lf 128658162139236) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007715) (lf 8191075026037589147668) (lf 1007715) (lf 1007715))) (node (node (lf 401425) (lf 12886040640) (lf 401425) (lf 401425)) (node (lf 8781505959783715651750) (lf 8634031084182186917932) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 104576584825608357357961290) (lf 9371972933313251541088) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204310388927) (lf 972868789043773462) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 85232590831888008332066826) (lf 774704901438930972) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216672799) (lf 125351037157430) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859683) (lf 134702523793446) (lf 1859683) (lf 1859683)) (node (lf 3326247) (lf 972868789983297572) (lf 3326247) (lf 3326247))) (node (node (lf 106113677910173) (lf 9150593952646429409308) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 119860189937736) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261609034) (lf 7305577262904345001996) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359063) (lf 999917876343980080) (lf 3359063) (lf 3359063)))) (node (node (node (lf 598033) (lf 954848891969896476) (lf 598033) (lf 598033)) (node (lf 26941055082509) (lf 1144039658134208552) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 8486484175180238897236) (lf 5839151171) (lf 5839151171)) (node (lf 1728691) (lf 828759098391920660) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 14228185172) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 8412724198492798189612) (lf 12953460881) (lf 12953460881)) (node (lf 6510321693) (lf 1103463281961631756) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 972885281718435862) (lf 3449251) (lf 3449251))) (node (node (lf 10477894764999764770828) (lf 1026906483658768412) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 175926223028256) (lf 1053967664244621366) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 1103489672254357546) (lf 15772442787) (lf 15772442787)) (node (lf 3309873) (lf 972885282657959972) (lf 3309873) (lf 3309873))) (node (node (lf 2886000675) (lf 1008900880973791272) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 1035937872303800392) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 7674539165976971395084) (lf 1941613) (lf 1941613)) (node (lf 3490145) (lf 1071965575314260038) (lf 3490145) (lf 3490145)))) (node (node (node (lf 6346382602072256233604) (lf 123154362794024) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511141) (lf 1144008871808253996) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311307530437) (lf 9372062998708729348180) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114800375) (lf 8191237155624174780436) (lf 17114800375) (lf 17114800375))) (node (node (lf 1946329093) (lf 119855827861590) (lf 1946329093) (lf 1946329093)) (node (lf 1573049) (lf 105558888153142) (lf 1573049) (lf 1573049)) (node (lf 105785658228184424664121374) (lf 747680009770287126) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211535) (lf 936849887898239002) (lf 3211535) (lf 3211535))) (node (node (lf 846764701413179532) (lf 900805693153017884) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 869298094524989600) (lf 116561118134336) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 130307497435301) (lf 16443441336) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375425) (lf 118759605190694) (lf 3375425) (lf 3375425))) (node (node (lf 6778331173) (lf 12885426216) (lf 6778331173) (lf 6778331173)) (node (lf 12175256455500754599946) (lf 8634112164368642523208) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503584176538449985582) (lf 7305793435686459179020) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3457387) (lf 8781541999571487998020) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p35819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46661ac81d4a32f01a487b51958f221b9a3c9c7190f25464e0a981cc881f01cc207516b80ae0fbc8b55169871245a28c8ccb5194613bc643473d8e7a024a86dc29f21b5463e3d38448a31b1e4c3d0c82d0f41462e03882ab01611bf604986fd10561b9c031800320b5462616e80b0a30f033c0e7441380e6104a8c2c057055a02c28c1c3e5088545f60c6806722f94606217851aa2ff10f428d517d81be45ee17b90f6a2f316dc81851778cfa40c2207c42b081d45d601a807a8e0b024c38287d510161802168c23b05a145ce20b838922e30f8c1e542d185a2436a85ac093216a1bf2380c701012545be0398437081d1c06380916d8dd6018a8b5c59907b11c1e3838092a2d316ec20251678132027c04051658a4240ea8b1c6eb0f55458637e8092a0b7085411142d1a0b60b42409c8331026192a8afc04f0225457616d837a8eb71bac3ad515b86b60b4239ec73d044d1de64048778a1cf004404990e70da145663ea874aa2af038c8aa412d80aa04b28aac055034e04aa8a6c18d00ce45328a7c05501c6453a3c6c81b0f19454e0f1828e8253038c094515180aa453e0cc812a8f371df43cd514d868204f43bd87d50e3d1b6e36d8092a297078c10546ff8dfe024a874c09321d204f281dc093089240ec37e51498d0e0c128a3c6870611451637586f4a287135c22e84e5098145062728cbe848701a41214743a24a08fc3a18824a27f0b141b1513d8b3e084289dc695061144e63d7877d0df50f4e02c842d07160f4a89bc74b0faa1be289ac8210f0544ce0808107134508b6156822ca2631a2c897c6a5103e20cc418512d8ed21d0e4078742a2570154071812ca253116c26c86e0a24f41bc29251258cd61a2a3e5c8330f95448e836823705dd42ee85d85249043208c41051218e0a024a88fc44f0a7944763e387e1108d1ed641987b4a23704c4178511983920dea35cc67509de1ae236ec6dd0d49435606490d4907b20fc41e90c0a22f116c818412980aa0694094474590561d1288ac1df0b0e08a2889c81b0e7144460d2812e8dd7206c375412f80aa04ba887c35905a143de04990f7024d4436068853303a9442e039840ea2130bbc87dd0bf0d15020e03680828de71bcc87d82cca1eb20b437950d7a1ae0b32818c64b0d4a40c440846e58dca1ae2870c56d0c9643843f250f3905a1d1a39ed0f50e711cd60e4837e8db71bf441586f08db31e6c04986db0e0d1b3e39a873d0d9e1b64373879921e5441e3808092a1e743cc03151058706024c1e587010f2b206c3ca51038e7a1f543cc510183be088a87fc389092a0f3a87ec07705921bcc87dc82d0eb143e6039842b01611c2e40d870aa1ef1c2c87ac81b0e011d7e36c875ea1e700141e550d580da05bc86a50f1857243be02b822c8e3b202438e50ed80da0202871d0e30e6943ae41587348e3320b438c479190561e42874c71921cf20b437f50e581320b8239dc0e302511c3638688090e75438e41586e6a1c320fc40850df8db21cf286ec8410ff720cc3fd42158e7a024c36c8704841b083400c8214a1b7077c11050d98592435e049875710561bf286ac04900fd434e2428118a1a3015c15c81e1045d433e8148688a19b01641c583d6a197006c017820a8dcb20f4372882f905e1a92815c66b20551dd630686c68dc71b8c3ba50c983d607b433050c7843a3afa370c4770f761a343708826a18b137c0da8524a18719b434450c18cd6428285fc81f0ecb20cc3b250bd903e1a3285dc7dd0dbf1b7c4108688a173208436f878306b942de160835ca16b1b3c3d38444a16719e41e28496a163079c01850af83c642b6025820ea15719dc35c50a983760d7a3bfc77f0edf20fc3b750a78bce1ab2852c7b510661f6a851c1b706bd428634c86b88ecf1d9c1af86df0f05427e41e883f0ec5427617890498d4a41243b3509b824a0bea84cc2e5212f087417c4815902a192a3dbc8230f6d425633f86c6a127142483f5091824a04e2389c6e10e25423e1b586950a791f2641f87c8a11b033c170508b839214f2844c6df0ee60bea843c7b30f7f20fc3df5085863a0c7c1758254a107208c3b3508186f641fe16f82d701611586015802d0ac141f60f882b704a941ee33e9079824a126283bc32d0d5941d61598254a0e71a24838c52320df208441187dca0db19dc19b82f8a0d7116423a5069802e00b41da506780a20ef2832c31d064201c40f182b504a9418e1a6831ca0c3039c0895039872640e282fc07308660e4c209505d822600ac108505b8e6a20ac3ab5059864e0c8282bc099013a144a82ac32b0d59414e04e80ad039d414602c83d28f2f1e5c404870ca09f163c2cb8660a09b028c0548030a0971a943f49049904620d20f3c1e503ce1982823c05908660f4a822c67f0a21410e34a84b0a08310f4058503f833a144a0ebc097014a074a0e8c1d70132074281ec6630cfe1a5a81dc82b0f4d40e6039843308151456039838d2071144628a80ad0a2140e6215840aa06f1a941ae883110661e0236ec8350dbe1d9c41886dd103e407281ac32f0d5940ce35287c9206320fc417502f8d1615b4816c81f0fcf20cc3f3502b8d161adc814c81d204f20fc41e50258cde1a32811c0f302a14086338868ca03f119c2348030a03b1a3431e82ee846b07a41598234a037135c34e84e508ba12fa1f3c3c507cd) (ReplayFast.packedGroup 6 0x4a563469293a26a0d7a948c1c7038202c2947c10b02c94a36198835ea51709342eb52898d4a18dc3465287849a0c6a942c34d24fd4a0e16d8634a5030cc493fc6070d8d49f60f18254a4f701ac0349268a4f320843fe527783560dea93ac6c1063949ce033806524e306dc0b1526fa28649b636f87cca4d710bc22980b0a4d3150c2e2526788b61312932c7990f2a437c88380090445498e03584230fc1498603680c90161497e00b820aa4bb0e2c1f49050a4b701348765259809e08428cac3cb232a018a8d1c19d01a2468a3cbc49510561e5c09352578cca084292ac55b0ba9494e14d835b22421dec1a052518172010441d524f9f723ed61f08fb489931324811524d8afa0edc1dd83f70911492e05d804100f549263738062a48f013404152458c4a1ab28c9c55f2325490e2598512a48310bc28c523f8d5e146a91ec0cf24790e5e1cb83950cc143a603482a121d1438e8718222a47b01248ea523b86e61ab291cc42d07a948de30986c4a46b41241795225806a4892919c055034a02c2918c53103a948be407922d8056044a915c36f0d5948a631786aca44f16ac184522582ae01e23bfc77f06b9488e02480828c33186436252078bce481a910c5e7243f181c2ec51b180aa46c290ec0ab0399486e31886aca43302bc22a50438a66410a90bc18d027948560cd81cca4270d2c05851a5855e06a48d2504183524102908c3830791483e30480b0a41b014c1da520b825600b4828472d80f243d4396438f871e0ee2820c2bd2081482621c83d8a40f15542ed52058bce176a901c38b240310e482851ffa066406a8fec45923ad47ee1f79050a3f30edc0178210a3ef0bbc3b2878106b947d61f59050a3e7164c1ed42878c5a1ab2142c287050a1ab28f8c38b20a147be10991ed805e0eda8f5c7e10e0e1b9c3cd8063000a0f228f4c6630d59479e24a8126a3cb054c08951e38faa17fa8f0c38b07b5477e010820a859302fc14b806904b600d416451dd809643b28edc1e70425476621d838b07a9475e36b8762a3ab05bc876428d8f0e1a92144c28d0d560a228e9c38b07d60ee20b9c17300fd474636182bd06ad473e0648082a39b00ac10947c787ba11523d8c7c70f6146a602591a7819a43b28d0c0cd010546761c583b8a30717ac147517da1ea01ea8bac6a50f0e0d7a8b8c1730d590e3e1c8838f0cc145a60c787e08103012c04051618ede1d8a8adc299046e40ae05c803f04be40aa881c0d108a943fe1f883d8a1fb0f748e050ab809205bc040505da2060f2a815c06521f920fe03291a8907701948d046e58d321b9241cc0c723390b4614c82d0906f03048c148358536456a419c06b22d120b6152917c9057108487f4823809e417240dc059234d206620c9170902b01948ba480f809e082a406c6992055202e34c90aa8b8f1a6c2e345c38d36170a2e2c69b0b89170634d85c08b7f1a6c2df44c38d3a130a25fc69d097d04f6033813c80f7019403d424580d2091209fc067027d0506033814080ef019403b440180d610021ffc06b07fd100e035840280f3019403c440580d6101235ac6990d69131634e84c489831a7426046b78d321ada35dc6990d75202641188148feb208c3fa47c390461f0a3b9c8230ee51fa641187e8900720cc40c475190661d42391c8330e451b4e40d86d28e63206c39847e190564582366c82b0d991e7e41588028f1320ac3cf47878f121e1a3b6c7890ed91d563c487548e531e2439447158f121c523efc7e10fbd1f463f087d08f8f1f843e347bb8fc21eea393c7e10e4d1ffe40787fe8fef203c3fb479d901e1e723f5c80f0fd51b5e41f86d68ff320fc3fc47f1907e1fc23bec77d10191f5e3be87d68f5f1df43d7478f8efa1e3a3eac7d510151cce3ea873288c7202423147d390121f4a397c8090e5d1b4641686d08d4b20ec352483190721a9240cc8310d49205e41b86a4902320d4352464b9032192a3d8c8170c951b5e408864a88c71ec423140118dae004236ac6d500211b4e36980108da31b4400846cd8d9a00428e5c18d05420d028b5c42d22d508b602b822ca2871a748a146b98d321ae283ec07120f941d60389074a0c3013c830440b80e6102a043c06d010d1036039840c882301cc208423180ae08c2117c057045d08ce02b823284ab01c412a44898cce12221eac05907a901fe036807e810b01b4042412b80aa04aa2c0c6650b01123e333848e8917199c24544878cce121a246c66709191a5e3318696a04701bc811415180de05421ebc05907ad0f6602c83d8a08f0e4c823423580ae08d239dc0550e75464e2ae80308ea7203c3a9474b86560a2a3a3c199025d0b2612287470e9620b43ea87590df20b2403b83592325020603680c90101111e3d38446a39314cc0e851c7833a14bc0e751c58a5e07421edc05907b5470e0ce851aa3831a5425751bf8a5e067428c51bd8c0e1b2a3bdc7d50ef51ce639c881b0eed1e963be87a4a3771bc438bc82b0e2d46e603280b904be00fc03b51b7805a0eea8dac06f034646928d9c1ff205d466e0f082bb00ae466a8d8c199016146be01783baa35b026404e851aa35719dc81844bd856e187a25cc4bd097240c28d4c25f01724362381c42f0c69024e3818092a34f034c21680b0a34b034c8d1c42f0161468636d807aa33f095c166519d87c611128cdc595045d)) (q (ReplayFast.packedGroup 6 0x154a1685130c663b1c11d887910fe21a4843887508ca121c1fa93e8a85b4fa400980210b5e08449fa8633285308ec11c8f48a0333eac02b805520323bac7c8942927e950ae1e28888a85308ec3198fbea84f3eaca1154258b622332480c9011156087443c542181520294a105423815202947f494218d2e507e33f8518a83b507409a81371c25507671981331d39506e114870d024d506600f80130231505e0998ecea82b04d47915413814a025c0ea832d039d38fe09981351c7d504676981331ce1421e26e9086a81f01647ee540d866e202c1ae88498f0e2122a05c14b02f150263b282f0a80f234c0dd88baa80b04d409b8e189f571a547d5540386624252a00c26f05c14ffe1a693fd864a0dea44ec1fb03fe22727d5c5b10152025c2d584551f554fee43793f9a7e24fca9fbc05900aa4fbe76681351e353eae05280971f5607549f74fab80ae3df402a8ecf002600849fa823b04723eac7a982db041d4fd643c812510d14fce02b8f6f047a3cea9f8c23b04723d0a9f7c0551d9e04d478f53ed878a0e8c7e550b384763e9a3e2c013004208423cec79d0f891ec633c87b121654fae2d58210a7d302a404b8454a10f11649f3908720f54f9e08392eca7cb0a6482d46cf8d9e088a9f1c65b0cbe07ca9f0c32706394f7e0ed93dd854e088a9edc48702314f6622193d7a2da1eaa9eac01b004600a4017901f09154f4e21d83d4a7a302b404e81d4a79f027404d86c30c3d4f361c6840aa79712ec0a05137852e44da9e4c18b01be049a9e3c19322414f161cd8660a7870a7c11453c181de04aa9ded3bd0e7d4efe122874d277b1df42fe5367a6ce17f29ddc3b1009e16029dcd2930d1d4ede21b85cd073610329dad2910a714ece40b87ff0b7d4ec6080810713414ebe88f83b690bf0404083885e910708040fd8882a75b015c117802701614eae40f87e70ad54ea63109094a74f0c9435653a58c1a1a0c36252d987464b6423c86450c9215c49b782f0a5b31ee43de87eb0eda4b629d1c3a32743150c2b5535b8c7618f49ad51198d5644629cfc19b260d4b9e26e92e6a4471aac0bd922302f14e762aa82490bad4e6e26b84e9097d46de00b91b6a7330cdc1af5397809a021a9cacf6d1ef616ec7c153939022420c17750e3a1c6018a293c4e30a4d4e463df8498a71f19ec2a490308eeb1a0c3ba4df384be37ca9c6c0f708ed4e2e0928ed2a6174c2c29253898b6212a29c3d03322854e1633791309bcb179c6f253838f7611d29c0c06d004a0054037937f823205f29bec5130d954dee7198e2302ae36e29bcd0fb05e14dde036801500e2009c9bac21105214dce338902ea6e315b49b7c7eb0ed1487e195806d00e20b6c90f536d85ca0404178536b85ca0bc29b0c32d00da01bc9b0536981ee05f29b3c7d5224105960b286a4a6cb150c2b6536380e601bc28284d0a6c307240bd535f88b611da9a6c07300de4d329aec67d21354d6e23b935985e24d5e3b687bca6ab01b4037817aa69b1194269521f8bde0a3a844c015004e08426f2c07300e2487a6eccde51bb138d633893549bcb4d3471a81591bc93bbe84488429bb33764777535585f64d4e34686e310514d4627484c09bbf056c0aa8ddea69f116c953d2a710214b3696684749c4b181c31a4dd99c4a056c6ec534d82aa055c6dd4ded82b237b29a5c2ad26854d263b2880304ca0bd20f7c1ef03e219829a3c66103e20c829a2c069052e44829a1c1e1045d4d068d0832f21d9463620f8389079e4634202533f83b61b3299ec0cf06ea0b8299dc4230712161c1e753398b0e0f3299bc06b08421f8299ac6730d6d4cce0679331833602c2997c0cf265b0674058532b9fa20f947f253299cda0f94733532788760f62992c5e70ba920f641e881ca647150c8175321a05a1a2a98fc5430ae14c7698380b100de0c8298dd12f20414c6620585dca62f0bfc34b531581a203246e15313806a01e289bc25b226d4c461f28edea4a3096c928530f809e046289bc077226e090a986c18b01be04f2379c03f0de5458e8b18444a6171f7c41853098b7617fa983c071056a02c2982c0d901be36b2981c5ef01054c06029857d04214bfe0ee825d04854bf614b81dd04b20912379c25f0de601ea97dc19f01d604aa96dc43325b54be6198824106354bde31c86b4a5eb1aac0bc852f099d40a681490a0a5e70dfc8d2853ca5e308747ba52ef8a8215b2976c45908ed4b9e22c92e6a1c3150487052eb8a4a4ba63ef8846a5cf1ae423b87b71085045e08e8017022d4b9619886b8a5c70ad41ab52e18a06103296fc465090d4b7625092c6a5b70e4c1ea41658e52059296cc2f30c8e15c296bc5ed0d594b5633192d3865e0ef62f786ac87670ecc00d83bca5a30b94967c76d05dd4b363dd8830a59706ac29b512385ca0cdc891835ca593135c29252c788ca1222962c5e124f54b0e232848ca583052c0be52bf83ea0bba95ec82f0ff2170a95dc4ef0a494ae6172833705f54ade40b87ff0b891d3e3fc874ea56b192417852b3849a4162958c5550ba94abe32986aca55b07241bc52ab86620c72954c14b099d130e27484c2a54f1edc23b52a5a54a0bc2939c4df24e54a9631e868ca547119426652a18cae13328c4c2d523114a7e19386aca53b4a6c365526789b2499a94dc6150c2602c4948929988a614e294bc6150161) (q (ReplayFast.packedGroup 6 0x3bce7ed83e31fc93a1e1ee805924523ed43198e3f1caf0f8c1f090009c7f365c1f28d8a80ff0f7471f8e571d0e51941f183e100fe18cc779900080ff519471f8e571d0e51fc03f93eb0a7901fe71f8e8728ca51fc1f0805527d601fc79581351dbd22260ef905a80ff38fc743946528fe015c02a802111123b1c75f947104763ad479c807f1baa097c4324f39803e004c1978112911338fc74393eb111204d478a48899c7e3a1c9f58fab1d0e519411d83dd0046004c1db86270b3e22242c381351e7151fe1ee83e129020a1ca3f54819f6a3642a3fc3e107c60f7401180131b424004a3ed3f70d59519671f8e571d0e519402c83dd201a0f947798ffaa2030a7c880547984fe203aa32ce8700aa01647728e5728ca14c4a185473858208ec7b8546580b2404aa22c53727d60a1a41ec83d22493bce29e8ef327d7007c009817102254f9612f90d6a6bf07dc82d50fb812e004ca39407f812e004c03f4237846e4f92869d0fb26d53ed601180130cce19941dc44478fc2111a7c4cf35003e004c356869528893cd600f80130cce0462799c12511653b9e26c935e9d0f395c02c80551d0e0f941f08ee7201e3b8c29781351e5d3b9e02c80550a5a14cc77381351e653a1e71f8e871cad3cb6356832902253ca679383e31e513b8624294189d0f007c00990d300b2015474383e31ffa3b6c297944c9d0f3a1c8018edd0a5e04d47944e878a5a14cc77081351e59395e9f58e871e6a38fc1f1947907c20f8c02b90011f1218cc72b8fb49d0f4fac74383dd0152025c02c8ffb07ca5192743cf351d0e38faa3dc0a5012e01640e781d502a605bc1ac915b1c0551e602b802128e251a443f54778c7a0bc2a2fc81f28671d949b54e8787ba008c00983b5090a393402c802128e2517c7b24e4d80b2015c7c64e3f9e6a0f7402c80570046004c71f8e551c9a3a0ca198e87076e15f4a2f8e4a9d0f38fc02c8e851d0e015470b852f28eb04d471c4e4d80b238fc7438e4d0a5a3a12a39d341050d393679a8e3f00b2015c72a86331cae398271fcf3507ba38fc9f48e4c9caf08ec43f4e4d87c20f8c73d8e5728ae393272bc0571cae517e11c887e9c7f0f8c02a8e3f28e63a2c297945ea8e7015429685311d1b386c09a8e3c9c7f01547478e8d1c3a14cc71f546f8d121b5c40e4f358a3a3cd2a36c21d111d51ae2a185e10ad9519e43181b7118d515631786ad06de0c22a28c01f002651141434f35a7d651541ee94510d1e209c3ef85290152025c22a8f34a8c71e8439b4f8f8a8215aa79ac055026a3ba2702c0571f1e0a6411c80551dd2029404b81351e6a073c0ea815302de0d648158e04a8a3518c1f0945128aa1b6402b802128da245ca33946f28d651c62be9258a8df40043139006a8db015c010859f24b251ae4479469a8d208e411e8f8f0c663dcaa34cf3f1ed208ec3198f48a8cf0f74054809700ae161c22a8f8ea8c7515436c805900ae40347c686331f7208ec447805900aa518c772546588aa4032a30c76505e95146a2a83dd0152025c02c945108aa3a0aa28d45507ba0f849f48e7b28a251843e28e4ca8c71a3c41387df026a14a2a30c0571cae08e402a86d9111e1a3c41387df280a14a2a2fd4051c755176052809703a9514602b8e570afa5144726545b9d9604d478c54599fb205d61f08fce80ff05d403f54578afa1f12779c023002637a696b83b69bbb377477981591bd137760ad81551bb951561f283e307ba1b6402c84af1ff6016402b8f8d0046004ca29c3b70afa3d94a28c23910e1513e324863d092d513609a8f26a5af199496b4ea380b2015475181331c71512e33586b4a8930dac0ea48758152008c43a544787120ffaa22c113065a0c0aa21c81f28831d94177543f840217942b954078046004c9fbc579076d4fae1ee86d9095d3c8e052809711a707549fd48758bce103236cc0a5012e21d49f588d30db207541f1869527ed21363f387c08db316c405288d3012e07549f5869510ea016402b8055109a501c4528f1b1e1e3a74791841905ee030409081251e2e474479282a70db24ce2a1ec7b50fb650ee26e8524a873003c0019194a8170ca4a05543786560b6c1bf543587ca3b6aa19c05907c60f9473c53fb80aa5072469d3eb0d2a21d4a1988d307c60f9402c80551d9a3f2c09984851cd1234e9f5943309461a5433180130042229446681250b56234c19686ad0c5e08449fd48d391a6029404b8055039e21640da8e9ca8674e249f5542387c60f947e554218422507e2f886aca7d716aca1093eb00ae004c01094230422507c7d58f3f06ea50be11e8f72a83f08e411d941f06ea3d22a10d421285d4faea10942f014a025c0ea801300423eac11c93eb283d508643a9435284250dc02c805700aa0f8ca198ee51f1a0dac7fa806110d30bdc4345437814a025c0ea9432a86b01641f19012a867016402a83e31dca50c609a8f30a85f16c443751f785ca47da461c1ff11853dc602c80571e7b3cf411e8f70a85b475c1775427a6de0bba42ac855036e3cc23adc75b059921d643a82ff284d507e02a8f0b9d6a04d47854fab80ae0154789cebf026a3c4a43ad4271f56015c02a8013004221d475f85ab04223cfc09a8f1306ea3dcc11e93f4a03302a4052941e90eb509c7d5887500aa3ba49fa823b1f7a0dd409a8f3490eb40647d580a9014a) (ReplayFast.packedGroup 6 0x1b3ea1c86ce9d8b077c9e14ebd809e046a6f6c4d909c226426f0cde11bda3bda759c32104de4192754cbd102162612752c3a314153a860ed82a504413a7e1378e9b8afa078c1074e9988ca133a74bc66b1e4d3a561c283fe9d230d5c19283209d17164c9e94e8383d241d26ffcf3d047637fa28bc4350996145a73ece7d03f607fc4a54e7d9246080449a4e7b8bde0b8273cc0cf039a4b4c1704e75849a0a2a72ac6550c9e196c86482ad045d0d0e34c83429c2b19b42a093ab0d15372e17290309a17161c9ee407f8152025c02a83dd1c2a3a0c68583e31dd2115402a8d0b1d06385403f8e7507c63ba46e58eeb0a62374e09b8ea69b97138c29b83dd00aa0f8c77483e11dbe501c68784e31d16015c75f86331d8e08ec73e8dd5014a025c35694571d6a097c0e6832f10c9342e7418e151b96374c1ee80a9012e008c00983e11a161154a3e8edc9ba7372c7418e1500fe504c02a80f707c63cac72a4dcb9d06385403f83dd1ba60f846e582871a1701547da8d0a9b9714b429980551b9639e40c1818703123a541868ed89cf30154754818f032a3a441868e9e9b970f8401b852d0a6601541ee8057026e3a8474c8ea91cfa18cc2128dcb1d36019405a82990dfe43d4a2b8e97020239e2398c6f50e6208126e9c3dd1c2a3a0c76e80551cea01fc07b83e31ba63956a028ea49ba71a5402a8fb528ae3acca2a8ec5280e015402b8ebd0472029404b86ad06e2073472a81531cf6374a76ec05507c20f8c76e4f2d89b2116c23a4f27a19e1ad211bc1db046d3c4685c868e9dc714b49214ee18996054276dc20b0b013a8e3338663094d1f1e30083690f8d37860ad81551bc13a0e099807e9d0308ec4474e7580fe04cc73a80551da139d603f80f727f638541ee805507c64004a0b4e1580fe015402c8e151c9b04cc7664e4b86521ab270ace751c9639341ee802300260edc2be8e1510e139f67da90fa9cf70a648158359060539e612f80769ceb392c03f8e750266016402a94351dc539d63168f2b0a620f7402c8e7920023a2c73a4e7987ba199c8218d989ceb016402a8e7502663b9273ac53328b939361ba863322760f7402c802300263934a298e619ff60f948064e55814a025c8b881cc9c9701fc72580f71d45392e09b807e9c2b51cc02c8f711bff08e47a34d218026477a43cc15b10f121fe03481df0da121e605b807890ab21d435647c78d5e0d5a164c65b091909ee2f1913080ff21541ee805900ae015443f8dff07ca01fc7bc8ebb1f16470429981351e2101fe43f885500fe09ec16485330f8e21e402a8059026a3b3243cc05900aa3e2409a8e168f8f016400f80131c72348479642c9815209ec04b87c684f701fc6ff83e510fe21e402c8e831c7e015402c8ee3026a3cbc9f586ac80ff37fc1f2887f00b200841648e1500fe077c0ed862d1f4209ec7b14e1580b218b474142c99bfe0f9443c80590c5a516203fc8551bfe0f9443f807f07ba016434a862f0c5a3edc70a823b059138562718539095d380612f807a8593029c052809700b2004c010862d0bce17bc310887504aa020c80490111f420b247004dff90fe21e442a807f00b23f2c73c8d8b1c2a43f47258f2727d61ab402c80571f0a18bc7d8823b1bfd09ee13d880e9bff016402b8f85014e029404b8013004218bc2f385ef0c4221d47d8825501063ffc7fc8f9f1bfe077c164c5bb0591392e27181ab0a7138561ee93e910f221fc02c80551db62154299944c9bd32094347487f87ba215443c83e107c637a470a86951e6a015443f94511db921fe030887f00fd38561f183e110f221541ee80a9012e016402a94591d96115409a85331e3137a602a8e7b1c2a4fa429981351c6d21e61ee802300260edc6f4859f00c250ac43c4de99cfa0f7442a807f00b2008c00994311dc23a0c725851d0a4238e4a098de89c970164730869500aa385c0c9841b0182015c72a83dd0046004ca228e81220e444c1db857d1c9608e40ed8135044238e417b830306d639d2a22c05900aa385ca3a84b300b2398434a80551c2e064c20d80c107ba5114883870722261f5c27e84ad08fe016402a8e1700ae39540118013249a01840928e4b03b60882a22c09700b2004c03280671b7e38a4744c16b21d9398602b80591caa0a641538e610c523a22740c0a900b201ac9e68e809dc33b8442a543190aa3cac77080590a660154a3a8e16a4530ca40a84e7d87ba008c0098e7d07693ef63b682f49cfb39f41ee8855090a3ef471990018a664fa27dec055026a384a743ce6907c639b273ec8551cfa3b847364e7d87c6215402c8ee11cd1381674283e11cf9215603f885524523a1c70280591c9a138c02a8021201a3ee477283e51ff651c47b2853528f650c2702c4e300420f841f190011f7a51c47b485351c0948a603f84e307ba0154795946507c2520491494451c3548a603f9465092a0f7442a8f2b07c251a4a3c92291cc551e61ee83e12902138ca225469a902138c02b94451cb1519603f8f2b09c601647428d99288948a611d88789e570f749f44e8b8d5a0dc429b485590aa18cc743c0591d0a0f8c745485580fe138c0108e8724523cac29a947927d6015c02a885507c63ba4a34887f892a21e242ac36f014e025c02c8e4d1eca08e4170886d10fe0cbc42a522989c60f74054809727d614dc22a4f2b80b2)))) (q (q (ReplayFast.packedGroup 6 0x4f644cd41658d360c9ca7f80730b724a7c804866502760534085935b2a161a940b2872900ea058414793750356448a9add35b295d448e29c842b231116e62dc8c390216543461d45b9864e51a4a7f913d0b7254244e689cf12ea24e4335868d103e207441487650ede1e1c8918960aa1351a4193913d2a122edc5dc810b2a195426a848c4a8b730c9ca7f9469227a545ca8f897912ee19ac346881d12aa0c0417285b912d53e6e04d80af05aa1034147801b21d916e6813866b0d36116427786d7289616e47cd513d85b651fc145828f081a012c01790ed01360334941913d0c3d547e4cd899d12ae06eca665517a9fe545c5c6951d821654345c7551b8cd6546634d9130aa2f542408581b7189e2c9ca52c33729490d863948787036e0c9c82c831b02760cc4938836100ea0b0414755158bc230caa88cb8d2a161a6c19381b70d4a042c3c387292862059c09d8075063e0a3c1989514aa1717846205509864e542416095112a1554561608360aa2717844ca551183ea0a2aa87c5f52765543633594aeaa13042c9ad9508aa17042c9ad94e8a9ff53cca7f5509836e1b7aa3fc42b28fd541e236814f099d54161a69482aa07196448755018856103223dc76b0eda1eec352864108f52ece70a8bb2a9ff09041fe94ff181e4fac60954ff864e47a4a7f543d821630cc60e8c43036e13bca1e9062a9ff0904a3483fd29fe53e69f589990216312c95ad35b0d1a207c3b292b529f153fe120946907fa53f6a7e810b132953f6620935b0d1a207c60e845929f153ee1c98433081953e63da8477021626643fd9269132951a60a594689ff33fe436454f785ca117481854f5965a0cdc63254f38cca4a7a9bac01300424dd2a78c1ff29d953bea219124a9db1a6c2a185e12097412c2b6544385ca510a9d9c69b0a8617849d954eb839a14e2a74d4930d19539e32385c4a9cb01cc80f848709120e340878030a9c7199c94f50178bea405aa70c67509ea1b92a53c9cd176e06dca5351df80e600c408991dea9bf02b41ab54dd89de320aa6bc01b071a535aa6dc32b23d153663fe87e92741535e24694d581ca044aa69c07f11b9534603f88daa99f01fc45d54cd866e4a4aa65c02d2993006c08c54c781ee0bc2a62c4591011530e17282f2a97f041ca5f54c1820e0bc2a5bc023296d44a60839128a97f4d6c89452698bc249a2a5ec3091a5552ee0ff8a4ea97319dc19b86b6a96f02a420954b5a31218d2a59c69b0a9219b4a37549da066499aa2cc6830b3949b6936949090770ce441d48018ce617d42e388010ffe0cc4a2c480188b61a6c2a486730b8e1ff440088090fa20b8ca4e9266a963067c0758150a95f1a3440f94178eca1ed4a0b54ad8c9211daa55d35708ed44d619891350d1952a6a21868ea94f0cc45b494a58ece4daaa51ccdb19661a64a4c54a18cd63b72a4fc8031022207c84192a4a93b04ec9f0549b836e059aa4cd0332921405e27a83c5202d525e3b182eea92b087417e4b9f974a406c5cf5493a8c2207aa48c45b2735523e22d939b0cd649b2a06c4f52819523633f9236a917520491b548986aa520aa43c0c721691b7e36f8362a90b006c10854838d92520632686aca8ff10dc31a546588b25192a3ec2d9052551ee172938e851b0a341b0506fa0de1a3aa3cc3c50b11171e2a485f50b8d4ba635c92e9287551d61d1906aa8e7129429a5471878a3a1289ad135214551a62678651253d519633786e08dbf1b7c3c1545fa8be4082a2ec7bd0eda4daaa2cc8450d6d4a4e9499020a8af1a9495b876d0c8e0bc2a2ac2e510121ff2a29c19701615146408908326d54ade34d92b6a89b19ac81754459cda38cc2908e7090b301fc42c543988fa50d69ab82f4919701fc4655431836e05823a1c21d0e8550ae33f86c883a7065c0e953eb8d3617849f55417a56a11da9f5c543256d05960858164a7d31a649eec66b22614f66897868ea57b1a6c95e53cb860235fa9e1c0c127b14936029924ca1d306348745137817244da3cbc1930f2d20e620e883885a302fc1684e758bd639d2700c03f1c014eae26e93e6a747063c9e5539d8bc24e8a981c0cd26054ce62139338a68302ec03c5333855e4cca261c4d709854c7e1508242906b030c41a4833883e20ca88ac2a322293b860f582309d3f014c74f4e95882e3a5228bc1a30a2d21e60d18ee0807b00f443c52b18bd64e728e8c5e1263d470619b880aa0fb06a48e8506389ba4bb272ac0cd2681205605a8814921f0c94831490d8bd24ac244dc5911ca913260d184c88b9f173c83e474fa3820194034889b121a1d3c48752ef8bde179c93d92ef013a0214041901100361042977c5ef0bce49ec885840d2022006c043527ba00243f40415279a216103423291df871a12328e0c89b040224328b8d10b081a0e6495450fd8032006c87dc255015e1032867c6c50d96195c18b84cea0eb161c367504382961342808c6ab201b052c804c4cf0cbe0c82800c09b013a0954017840c9fff10f415b80b09ff710e492e4ff98cb20c6a7dac20104d53e8624f85349f3f072429c4f8982963a627b8c1e121dd3d8e2f688e90bde177c03280691132179c10088ef0e9f09ac3a7927a9e8f1fa42b64f3da4da406a79ac1fd0bca4bba795c2ad04653c9e0158017042105ce06481729def07841184edda4f21a3276cc3751cf1) (ReplayFast.packedGroup 6 0x303aa99c5430fd615b2187c54315462c641878c14aa5f4ad49d28c0f0a862a8c6088b190402548e33d902eaa0b19ec89854559db6548a67bc16503e2515467b899907fa5154891d3a522464ad44ca8543128a255c4cd830f84020b9433f830f05dd448e4ca9505224619b44cb5505a56a1a6c40890832a5e2512a2ac329291645c267bc1f118ee0594a2a810b09c230fca1e8153164a2abc9b5820121f61db420686a5005e00b400d8213023633daa2ac16503e20ff4758900ca89b1fac9d0430f861e1da2806d2b50d36042c27086a50eda40349d985f30d8a19fc9b58b26a01b042c7ad4f5da6d629da7add36b16413ac608584e126b531de1929504861f1ffc36285f30b7d07c60b2953318ee05940f8830f182e2a8c60994fb181e08048068c150cc647a49d38b7f21f61034017801b0732084c2678c09061a2c6497d83371d623d7424a8f5aa01b303c10085430d465132187d533201a13844ce89990d421a8c1fe89950a8654e44cd866323d24e9c87d840d07320e6c267898f061e116433a86610d02255ca2a9530aa7313844ca866b224713844a282010a861a8c8174c77a246304c891816507fa1a6ca9c859f0b56305c55185e31006205c40f87ff1e8e449463b5539a2460594a9c553d888217cc31a553b8096021aa9cd5392a6a0ff495a869b102e1ffc7a3953b2a5231c42d28c6caa772b042d28abcaa734af4a9a5537981e54b458c5535958631cca94c20129d9448e0f8900d224626640b295292a673b6c2068665274e43eaa98c99d1e8e265aa94c1f1201a448ca949530a3570b948d555318d36544c40b87ff07fa266c4ce8f470b4a265aa94d00d2a5154be4ca89572a5b0804a95c2e505dd54a634d9521aa264f62806c3292019448ea9095290b56448aa94c1652a4254a29e2c399278954a60859235955e50f491a8c3eaa4f080434c8fbd9f7a1a92a90c1652a4216ac2cf83fd0b72549a578caf91e8e2bc2a93c69b1562313c62385e32a4b205c3ff8f46aa430594a905473889e51caa90c5b92a22042ca905523a1f61032a90c69b256a205c3ff86a50eda0ff4a8b8f4728ae547e62085a51879545e34d92b5294f1a943b694a6aa231a6c95a88170ffe0ff45598ab11e8e169455654a79886515e10082f4a57b1a6c9ee92b58bc24af276dc02f00363b6a87dc0af013a52827a3c5490bea16fa0f8c16507fa090487d81f1256a515c7a3537fa1f643f493d937e9e8f1a8c6098aa3181e150c93482011e8e1ff2a2bc165256a529c270951128ae52bc4cc54a78cc64e9ca535511933652be194814b099e1944356545787fa09040b2927b21fa43ec0f892b509c2515c93487fd24f643f487d937f1042420c270894504024072a2bd37f13294ad695a816521f607c4609824107fa4fac60752d1a5a21a9295ad2b52a22515c0b290fb03e252bc4cc551182964e9ca86c651099d52be12083fd274e1944267814b295d515e95a816521f607c42dc9457064a47a462554f995ee53e45b554ff955e48d66268b2504021a641729234a8af09041fe9456a9f30804a6154578d36042c9f592bd28ad50f661f85e5155d4af62f18aaaa56b059487d81f11d060904a7d83fd294e4ad4a7c8c4b2a164fac95b92bd138e14fc2a485f3029650f4666537f8652052c9bf54f9a56a0594a5390fb03e249ec12083fd2a1a53fca7c89c4aa1b0ca40a5817d01ee4d6aa7fc3fd048252be9f58994a87b167432b84cea56b0594a5392b5171a059495a94a721f607c4a1e8c4aa94f4004a53840d073247a418884cea94f02bca50c2e128fd50f60a9900104820ff4a4191e90622133ca1e8399081a02b4a44c42b29d5520e9f58c40a87b0ff49f5943ca56b0ff40b2824121f607c40a9810b256943ee015802d21f507c687e81f1005e3b6e1cd838d1db507c6206904d03e2078ca34c5810b5a0ed27cdc07f114905960b2832728d23e6ca419489253e0d4c32884cf062e52bc89ed13d131a137c606513d89ba13844c94f9ba8d20c9c0b291e907fa3e6c89e94a7182630545bf898d064e1a8c26f8c0d182e4a7c32986650636303c198854329424492a53c32723d21a8c26e84e1132626644ce899b12ce4a7c33586530cca0c6c4ca83310a861a34a50c81f10521fec3c385bf06ba17cc160863505160a3c22991dc9f3751a40b283fd04820c9c8f48f9b1826305460b929f0cca303ca5092689f370c9c8f484e1133226744cd929f0cd619944ca8edd24d1059619391e902ca0c9ca3494ff1f36529c7fc950506620d54a578c1516fe54344c652bf85ca4afaa86cc0d163206dc9495509836e45d2a53c1651826059460a929f0cca1a6c60b8c0f0bc24f729bad36f05e50596193946929fe3e6c0b28ff92a0a0cc41aa94af26ea529c08589cd12ea258481082e5103e20a43b2878705de0d740fa82c10515529e9ad94a7198d4dd619394ff28d23e6c0b28ff906aa52bca8293a50d364dd4a84897712e625542a4866d05ca1a3440f881308b225aaa84c32729fe51a47cd81651ff20d54a579375066253cc34d95130d4a200c3c3876d103e266c1ae82c1051607d480e54af80e6522c206802301624624229828f24c214e29bac16529fe0c9ca8294f30d36042c2dc950b2a2251445ad4165a8d205944cc912382164d6c62545b982164d6a0b2d46902ca1a6c94f86652a26)) (q (ReplayFast.packedGroup 6 0x5484617950b0d3620c44239482aa4319ac9f485e1225230a2a88c165296752cca82c4d9186152ce62784eb25f31a6c9ec484784821f44933813b150913ae2f08c4284f7059413d84eb29f920062f188308b8f152422d869b0f961fec40992672a0a171a275c27b09d6200461c816507fa167c617949109d21f444238c47203b17d433986b490034be40b283fd0b3e309c22d8327186a20042fa901d29654be6193816507fa523c208839b071a167c2c081f5224a207c3fd8c2b295217d42e3901d901a0b8c97c44eb84f613ac62746b188b64b32275cc3b09d60ff42cf8c492186207c3e5901b184913ae0b28c3084f71a6c0b283fd203a5484275827b0f9e17842a18c2f09b2116c5699491097e4ecc4178b5b0d620b9436b4ad38bc21a6c81947cf995a1364a88427b864a0ff4335827b15a6136422d87cf2a52150c34d8a7528df0b94a374ad38cd655ac56982012a862d22ab5c4dd2a522a9a13dc69b04f6136422d948f15be178c41787c9097e329e27a8c8c84f719ac34d8ca115aa137413d47cf88b6150c335869b292213a43e687cf0fa220243ff884705c649a497c90c089d7329c62744e78bc2116c34d93b327d6204441782a310421edc3e490c308ee12fc93380fd09ce13ac300813d0e322012653cca70d364ad4ab49529156555a698d8b62a89b54a456e47b9a89a1ee423a5521a03a48d40b283fd22161044057802f04aa5484ab4845b2ac64ad434d882f0f92524425f9267027655ac2a193b30d6240c417183210652264aab5d3e92a2155a6ab192b527d230baa90d10b015e02b4ab192b50d3601cc1fe8c31105e1f2462792672a4204ec194926d86ae421280ec16524da4072ab3c33105c60c6a936c3fd2ac649b461c950b0d365264617526daac649b4a8a93e8a4db19ac9368c292acb17849f4556389b21374613501d82ca4072653c4d909ba329a80ec3fd221610546278c3b203a310aa9fc10726b5407612b85e109ba1a6c9f588112766420c41082a32186180440290f30486077480e55218d3637b4a90523582ca54fc91a94fd9db6104291ad53f29fa48d2a7cc02f04a9412665a8cd315ee53e434e9048a46b042c2709234aac31794100881121061edca5682f2aabb43ec885553f82ca442c2158437250653f4a06cc4d28fe0b045928b8b185a5034610550584825412a53c13b063d4d3e085869b09c24d3c2f194a6a69f1a6c5778add0bc24d3aa91c69b15da32b42f1934eaa231a6c65e8aed195a178ca4c54fd82161a6c270815302ca442c20880af015a00bc016815129fa3b6c12a92b51022420c41087b721f60c9419082e305e611dc31d845b0d12544410081fb149553f60b28411071a0e6c016910b086e10ac05680af09c2054c1fe832725064dfc12093eb29fa51fc137858129061694a918c29100230f2a7ec3fd02a6442c21584372506104401680ad015e0c9c9bf8241071a0e6ca3f826f0b021a1c27093eb02a653f2a91d3eb1885541609d82e306414dfe0a88a849f7b3b6c87d8412950b0d5c18f4165950a304c0b285ef26fe2a144c68165150a17b46078fbd0402150c2ef8b1905ca0404a2bd37105e145c69d8936aa19f08049914fbd8bde2a8a542c1650d4e3ef47ae9011150a26647588c4a950b05947de90110d4e3d74542945713364e9497788750bbe01cca8285430402548a808d01122e210dc8675523932e548c4ab55058bda1aaca9f8994a8af17bc558869b10ea01cc9d285ef0bbe25145568a6d28ae541426e8aa8aa7f052c0be945701ee54faa2bd1fd20224a6c86753b790ea17bc35580730d963fe421b8615200202c27aec67f28565234362840d276e0e6426783150cc12a16270869b02ca3ef42f685ef0d56177c1fe810b106220443939083150a3d6ea2b8f5a950b042c27093a51eba4fac9d982410be640247fc86c502760d3433f816103662a127dec1650bde4dfc7de89990bda17bc2ef84e1187e042ca7f555ba6b211f2a8fce7d05dd3ef6aad81650bde4dfc7de83fd2a3e55742d2899aaabb17b44ca8201133a19ac2f689950a86177c817551f8bda26542ef89972a621ff43f48f3512553ef6aad81650bda177caae8fbd2a3d557e22c86d69f7b080408584e10d363ef2a8fc4e10d360ff440b87ff1e8e16e4a8f555d8bda17bc08584e12a2d556e0b285ef26fe177c4a2810b09c21a6c40890832ab34dac53655578bde2ab455989450bea13849d9555389de1ad29bfd37f20213d163178f44a3fb05341aa84cf0cae1b22545cb3714de2cc459985e30a860804aa94a8582161a6c5478a8b14d22a149b586710a920b948fe55558a82554e336902eaaa30b9433d86d6a9cf1d943fd94e705e151e62a485f528f142de19890b68b87178c335868d103e20a43fd878706c60b0431a85f30b7e170c32382592951553e0ff89d8aa9b13bc37254ab88b252ac9b552e989de4ba2aa5c0cf243a0b82aa4cb5b2a5a2b92aa3c2012887510c81055458402550e1729108aa831a3440f87e70eca474423982f4aa7f4d6c26e945f16a941262f29048aa730bd496c876b17ca1eec9f35277a6b24f9a67bc13b064531de83f927698eb06ac1b1430f8cc64e9a0f8c67f0d8905960b281f118ee515467b93a5061e2afc63a8b35287a31bc100854126e254aaa99c2e52a5f54cc3b482ee861f4ad41fe952f061e) (q (ReplayFast.packedGroup 6 0x442c21b92370d9619a419889c9182a10ac7b085ef0a722a2c0d5929293931a6c4e48f610bbe302c19c91309ec351fc724c2c10d6d272634d8c632a1631c46358b3718b2150c26b94f68d6f42e4345428d82ca1adc2f6828c8d6f03845bf80e1182a39240b289c901c2103c82f83fd221610440578437005e0e6c60b866b1dba304429c81ab0d1a207c41487fb0f0e49a41b1835f04820b04198947f0d561ada76ec66b0bc23b747a34e7f858251fa724c0e1181d2ede2f09321274127260b280e11392303a547c45d18b12726605833929da07fc50c433989ae303213dcf4721ba4072070c0e102ca2724070833902ca442c91b86590c9a19a45698411005e02bc12a83fd04f61aac190813b18961a2c40f87cb24ce30b23f6cad321f50ce6070891d02ca1fb419c86650bda4a7c54747ed82ca27223dcc3a30f71171e1d1939d27061fb219cc1650b8e103c070910b082202bc0178bb704aa0ce26f6c45b09cf11646444339886e1b2c19892370cd219641fe8ded0d5614e419081ab02760ce426c8b1d17064a4c6174339a56a1a6c27383389bdb48dc3348e49256a1a6c6f6912322624032724c32929152ede0708165221648dc3268ad38bde4a7a547c5ed1f79274e94f945493935234885491d82ca0d348b786ca908f08040ff89d28dbb0c941a686cb1ff210dc30a94f90825171e070816507fa442c20880af246e523401786590cd209ec2ef86ab0bde0954190813b2ac65464ab1869b293a30ba273c69b2a52200c40f868915610ce641888030fa2207c933868d195909ee0b280e1221610dc365947f246e0d34326809d015e4a7c17040e182ca03842ef85ef0bda1044017802d00360e34109827b067251cc08c84e70b8e30fc27b86dd04022b64566810709ea39fa2e3d5051566310c10081072a71139e0b280e104f60ce434d8411003600b4885842b0b4a51cc2f780af005e09542f68213071a02b497786ab0bbe0ff427385c7108e3e7c6f6882f0ff23d1ca948c3c908f04649bf817d02762474423820109b22efc1d186dc923b24744a8c4d91851247634d8831105e1f443fc92671e8e32a22e3c3fd02ca03842ef86ab0bde4bbc2f6910b015e104401783390b4a139c12a94b289cf1a6ca8284e7123a2aca19cc0e102ca17bc208801b0bda00b497786ab0bbe0ff42e394bf0d32254419c8ded2266558455743398d320ce408c84d902fa04eca4e49519956334426c93e88dbb041c72445c782ca03842ef86ab0bde4bbc2f6827b221610ac29c85c703561b7426c8ded185e3e7c5c194cd16391b760b280e10bbe1aac2f792ef04f6442c2158535015e10440178255003600b405683fd0dba211c7cf84ad2a52169caab48478d364dfc08c817d0276211c48ec1072ac1211e34d949d154d1b760b280e10bbe1aac2f792ef0bda09ec885842b0b8e1a6c0578411005e095400d802d015a0ff441887d10dba3e7c9d893e92a451b769bf811902fa04ec9338c288b8f0ff4a82869b09ce1a6c55982010dba313a273ccaf09b2116c41887bb0fa211dc93380f7021604ec0be89c884f703840b285df07fa09ec62686992ac630dca4c8c2c84f705940708411221609ec2d285ef015e00bc12a85ed0d56177c1fe84e7108e558c4a885c70d36558ca4c8c3489cf177c34d85a52ac630c422d8b2928f6312213dc16501c2558c2f685ef0bbe0ff413d8c4d29fa523c61b427b87fa059407085df0bde17b413d956309ce24746178ad3292230e248ed5632a351f3e1ab86b78636196427cd0ef0b39139e3e7956327d109ee1fe934f0d36558c13d8c311876139c627427baad23352070c16509f2103c13d923501c255747cf899881c32a3c07044f981c216ac0b2827b01c2417c8858411085600bc00d838d042216c46268c2d187e13dc27c84f509d2323a27ccf6120063ff40ff83e3142913de1d18bc681c3059414680e0897f041c23b433995b232ac65982010cd6041ca7440e182ca48d413d86b7297e52ec22d84d902ca103c1fe9511139a247429c8f9f03562edc08384770f661ef43e487870e2a1db425f836306be04e417884f509f213dc19c833701c202fc87b55118cd644a2a5dd4bf195632cc33581070d1a207c3b294bb05e952fe65a8cdb09b252faa7ec699257a2b646558cb30bca4f72a51d2bd196a2bdc66d869d0bca080436e548fa91e528a35bc16504f61ada95ec4d909ba328a35bc3fd185a30dc626948f189509ee13d923502ca0ff495e94fd0d6e103caae83251f3e442c20892b5015e00bc2d282551cfa54442a1856d0fca1fe4a985511939226cc2e389c28d6f0ff48858411256a558c05790fb005e169419282550d6e54a455994b3954e171c55646b7864a211c62145c788b61a6c2a485f50ce63d1c2e387fd10822024ab386b6a57b09ec547c663253d2546a878c2a908f30a46198c3d09d219cc2e38841203909ee0b2827b051b53cca7e427b82ca09ec2079235108e0a322e1c9512a52271a146c3fd22161044057947f005e0954a59828d09b237b429c8aa7185e06ac0e485c317050a3616094b3257a0a347cf899a851b4ad434d899b065214e435681ab0ca60c6c198828d176254a4547484782ca211ca8855218fd21e0a991c54303fe15b2423c3fd221602bc056842b086e211c35184d9185e2874614866b03fe4c8a423d283064e) (ReplayFast.packedGroup 6 0x1a34a74948f103e20a43b2878705e20d74172825914ea135c539474f87fa1d3c4b7896d1e7a25aa3a7c69b1ec2177c2f68ff7226113ae2e18411071a0e64885842b015a02bc070866700e613ac29c9323091a05a419486ad0bde49b2275c5c308220e341cd8399221610dc05680af1eb6417c07083fd09d617842a1899d06521d3c5d68a090cd63b7485e802f0ff649a412087cf0f962e7a504ca090ce22c1a504d1b314111d3e24680f70bc21a6c99a874f0bde4aac977c66b0ce22ca23a7c74f09ae30c4553866b20db0804a74474f8a8617842b1874f187619ac76e94e920da080453a499d8bc2158c34d8ff7266913ae2e18f5b01c213ac4ce4cc5970a135c5c144eb88220e341cc848d01ee0e6c34d83fd198a4cd497c92ef0bbe1a34a74881f03ea1d943e5858105e213ac614864927354be62ef8c3b2a2a19ac97c8580998b0e341cc848d01ee0ff466285ef25564bbe335866d0ce2310c2cf8b66a557123407b8329291e53a412081f529120a42662c3fd198a135c0b28c28998b1a8c6628c32933b259c208838d073200b488580ad015e1a6c07083fd0ffa0c9c9bf824125de267495b863922612676a89899d0b3e265c95590c2a5df317c335948e975b150c2f08bad0cd64bbaa4cc20113b9322e3378c8aa923135c498548f8d46123407b868d29ce207aa44c329091a03dc0b6868d0642207c1719408a8ef04eca2bc331063d4e0e0568150a66b2044841848d01ee51dc8984f5b8b863d6a991c0ad26693d6e208802d02a60e6400d802f296e477c07047fd882200bc88580af04aa00b4056809d26fe1aaca5047498cba0c6a2e1c74901c2170c7c4899a8b8703842e187490ff920ee4088571a1061fa417993230ae11ff633393a70bda17bc2ef8c411562150c1008101164e0b94a2b47f58cea150c2fa8f47078a1ff43fa85888e93170c3a480e11eb620ea9b9d1b313a13d6e34d8667274e177c9ee483b88ca133c0a68667274e4edc2f685ef0bbe310c2a1952914fe19c48d989e88e93038423284cf029a199c9d393b70bda3d8c2f785df1f120ff441d8f5b1f42267433593730e9242f29b9c95f05ca1a3440f87652a3d43761c6909180a20eda7adc83b01c21194267814d0cce4e9c9db85ed0bbe3e248918c5f0cd6437241dc0e108ca133c0a68667274e4edc2f685ef0bbe3e2441d93730cd63d6c5558a6d224a2edc40f839f0eca123407b936a9eb711947ad838d081a10ac29c81ab0d1a207c4138713212208049c150919642307408090909eb7123407b868d103e1d947ad537398862acc594854304024dca7d0c44f1f4120ee26f883b18754ede1a693b69077448c26f8aa9040219ac9c190bc8b87038441d85c2a8ab17b4a2a4cc58b3e522440f868d0cd63312a44c59f0eca1fec17a94891e8e2b840fd8a52a9132b9c0fd8a56a5f31a340fa9492a55717d440e90272972255a662c66d19894a0e3358c498cda312241dc5ed28aa17b4a7145c381c21194267814d2a0e3e2441d85c3269e4a7a2e1c0e11f124aac41d85c310762e3407084651f12541c267814d269e20ec61c8465099e04ec941483ba556038423284cf029a541c7c4883b25f11d262a184650fce1d943fd938324d216fc0fc820104060a8c4a182430e924e841cf83a1091a1b4c07b82e905e14e0e2329382a8f707ec528483b88ca4d3c41d8ff7a246150c7fb53838fce1d948e8932305e93fde351898f0cde3fda41dd12309be2aa41008c1b0202524c8124109836e19ac346881f104e20a439187df0f0e50c493885250a56428c084841b09e602ec41d52f9a5564ad497c534fa66a103401780230036477a99ac09d29114c8e1cf80f709194bbe8d98a02a55717bca7180e0a53f266c26f8c38a507542c34d88310e4e0404a18506d866e0b9481094cd1c6a207c40e8829030a1d943fd876f0f0e54ac2df906d06ba17e411bc0c3046d48d619b9021299a207428f90271015448e61984df132943762a18ff7a36624aa62fcc3b09be267248ec46500a6013c246428da18204ec95541658bda3b6a070c0e118260a3407081650b56317c8858411086e1694057802f0856272412a83250b562474a46869b07fa305c7fb8c110a9219cc7a3827b1f7a1ff4198831b05c6202425a8c0a9fef1a6ca9a952518da54a455e4fbd8bea3d1c86e933498bf059488580af051a52340568357086e417c2d280e107fa4a4c7de9473182e448c5c88c5f29ea31445e685f5078a3fda891cc111776405c6044fbd9f7a0ce619c8c0a9f7b24747de869b2506204491a90830fd254ac12c9122a527198c5695283923a1a6c7de8b7f102240dc84183372a5631cc0ff8a38a46b4fac95b854918d924762f08c0e851b05941469133123945be841952a9517178c54551338bda442c208842b086e4a0c76d4b2d965a135c597512395762764806c5e126452476146891d01c2059482f910b082202bc2158437005e0e6c4e48255182a2c6433882e5085610dc057832507fa403427c865906360cc485e876505e21a2c40e876f02660bea85cc45d156940364e4868b103e1d94a9b8abb15863b7455e4fbd96722ccc5968b2f151713a413d49c98bde4a0a146c28d01c22dfa146c28d01c205944e485ed2216104421b923707360e3436586690b020cc40fa947f058247dc7b08b3693930a340708165274a))))) (q (q (q (ReplayFast.packedGroup 6 0x16c41008c8f19822fd427a83c51ecd25d6a1e910b186e13ac4ba948d19662bd46688b690d3a210a4bad10b08220e6461b84eb287a02bc1c680ad00e60ff487d86ab06ae123484280f70276412461684c30d3240ca3f6c27b021210440b280e1287a10441c68399091a03dc61b84eb266a1a7431b8ad920da32aa275c4d718590426070866708ca042427584a125ba14d4243844f0fda4372275c0e10cce2b4c23284cf029a3e2413d84eb274e4edc4cc8aaf0cce4e9c2f68c3f04023134625866b0feb0404a7444eb81c2042423284cf029a541c7c4934e821303847c4827b0cce04247ae8ad309d60c948f485df0bda266461b84df187e0404a7f44eb81c2199c0848ad31eba3e2413d897508ca133c09d943d186e13ac4cc472795ee179466944eb89be13ac34c88310e4e040426f87b1836a0582275c4df17722bdc669820102021fd4275410981c209ec0848c3718963e244cc8465099e053433393a7276e137c33393a70bbe1ec23fac7250e52420c352864305e51ec69f48c4c821303847c4827b0cce04244ba8ad3189630dc4cc943d274a1194267813b0fea03dc93c848d086e48dc1cf86cb0cd244d43d849758bda274a084c27b0212312a3fac4df0fea13ac5c547f58e4a1ca484186a50c860bc2084c0e104f611947c484cf027630dc08487f512e9042623284cf027604245c547f59332042626f810918991fb62f6842b081a3b6c19382868f632ebc54685e5176513ae26f943084c7179442141098cd606dc9f4868d103e20a4391878724e20d8c131810884f70384275827b094214d4215840f081a11941c6848684f7263c07084eb221610441cc838d090e128c21b85ab0cce1fb42f785df20be1694a4683fd04f6123407b87b10fea543ca948aac8feb1fd465847b1933a2bc213dc7b118be2eb413d8c3c98bf2fcc6468cb9202e32823d8c69b195e326c6678bfd16c632fc272845d0a920b943d847f589ae30645df87f5185520ee100883a975b13a4a6e4a8589ae30a24c7c4eb01c2199c7ae80e11f1213ac23284cf29ae199c20687ed0b4a177c0708465099e13ac7c494d7081a16ac2d886670fda17bc35583fd1f122a142a184651f121a6c62f8cb1131e2eb4a878996975b1a6c5d6882f27d64ecc17182e5204e09042fa831b25ca2d024c7c4df12f6263c3fa89969963306c61a87f51781317e62f8ab3040220442b882e516512eb626f81010d3642725b6c20115652bc6a8b8ab2950b1a6c89188170ffe310c7a38c3c8fdb4e9c3f64a09866e1ae23e7c20103fe277a2e1c10103665292275c0e10cce01cc2e194b709d6147e20785392216104405780ad005e00b400d8399071a28248ef848d065205a435685ef12da42141ab8659246d13ae2e184112216147c91b84370d960d3432c93a509d626dc1cc802f01c2199c1fe87cf06521ab42ef85ef0bda25b409d869b102220bc84187c9150a150caa48a8b098a406c3248f3d159d2a2e56d952d16a12a166568cc519791f3e208910b136e0e341cd802d086e10ac05683fd02a21f3c2f790590c6a090413785812a162a2a3e7c38d07320ff40b28fbd2a16123407b869b102254a4841936b14f9147e2e184eb136e10441c68399003600bc8858437085652dc07083fd0a3e1f3c4e494e5091a1ff4a858a85048242f4545d3eb256e15246664a85864e17bc05680af04220a440b68a84936f30bc26b8c388ffb16b425747cf8b86442c21b842b0a3e27241938411005a02b405784eb07fa26dc9bf82412906170c88584370856147c4e480ad082200b4057832726fe17bc1c6839b1759147e2e184eb01c21ff42088399071a123401794b7003653940b2950b221602bc12a839b086e02b482f807307fa147c62087cf15160cc485e8cb10a861a6c4088817105e30e43ff87c916da2bc479ec2010ae11f3e194802f0f9e3fda28fc399071a123401794b7003653940b2869b00e60ff479e85430a3e2a2c1988f5b217b169c2574a8b865242140b4830506f11ff62e184eb082200b488580ad02a226dc0b2950b005e0e6c21b905f07fa1ff41928b9f15163fde34d88170ffe54a45784fbd8d36271c5768cbd176233345b085e3036e15244018811256e1e04841836304b254aa5d3c4e923812db632482e527362db2421c20125a1147e28f84d717562b946658b5b066e080417286770ae254ac4218763214212d436b451f96a22b6c6528ba7196e0b9433b8201066e15c43c188432732147c8504f5b9962135c6658fbd198532c66588fbd196d2a2e6568cd5197a2bb45458ccc9e7b32b426b8cbc93cf08040ff89e69dbb13d42748c90936f26dc65284db137d26de26b84df136d331680d8c98975b16041378634973f25b432c859d09f23a0c15c831e92db0c8418e82b504a913ae2e194b701c213ac8858411085610dc017802d00360e644e48a090dba25b2504cf9f23bd25b6208910b085610dc1c683992266123407b89c9256a25b434d949e92db25b44ce866b29d21a34100881f0eca55624cecc3b09ae30c24b6cc430cd6434c3a7cb5509ae2d2a275c5c301c23d6c8858411015e10ac0178399071a13ac91b86590e9e14e4991848d02d20ca4190948b0bde09523a7d237086e1b2c198866907fa1d3c194948b0bbe17bc4b6496f824a0804757496d8d3625b4662913092db123407b869b266a) (ReplayFast.packedGroup 6 0xc72a26c8bf2ace2e0ca268c19154e13bc1009571163951364ce944d196955e61d192cca95b135c61284e52a2151de8a194770d711aee27488030d76210497b4fbd902242743db94ac8d7713a426b8803105e21043e487f90d764d442e083311f7955de0998ec6aaeb19d433b8b3eaae708046304b2d89ba2cb2ab8d1c1213f427ca95509b8cee426aab7c32902f247fc055819b210955ae2a185c0aa6707fca995567917e53dea7b93b6a68f4d1c4b640e181c213429dbc14b06524aa426985c5276d55366398c550cea5532a7bc46529ed558e26e84d718b954de34e869b15b1547e100952ea9931a7434d8caaa9670bac18995368e231d9438853b3843a162a400d1430fa22002946d095087a50aa93dc329276625b24c7c98f0931434e21a8512917f0ca486988be987f13dc96648eb84024e4a45fcf67117e23ac61f4ee783f6296a475c8bf1dce3d9c9468a85181e2c84475814b08ca3e241728c1d09a61434287867d24f203dc93d956305e14a3634d9539296522fe7738f672a724a3426b88bf155e55ac100955d0c8a4dc245fcf670cc60ca494686ad09ae3b9ca9c88bf2ace052ca8f850d0a1e53249a6846509a649e420680f7005e49ec4b6833105c655b617887650f0242a2ab3c54309ae43ec553955785ca08049b882ee917f198c19486ad17062dfc45f8afd0296547c23282e51702143c269867d2aae49ecab1c763066204943b782faa51b3b9c7b39539251a559cab186412ad7304c6168b252aba3e243b18c2109c61efc83d55678d3a558e40890832abb2abca968b24a51b3d9ca9c955d0d364a32ab0d52d15454a36401878103764c2c271928d2855557634d95391022420caabca832a5a2bf2773c5b11dcd52ce5908aab2aae2042773c46f1ece5324a598c291dce2c82a59d539296655745f68ad9020e080496c555d89ba1a6c58e9451820e5142a59d5390d3a137441887bb296555660928ac8aaaf28848418bb8aa9319fc98b54c98652052ca7b95312552134c4b6850d0a1e0bb420694c923fd45de172845d22ed54e695a943caa6f4254a9ac2b704a954c600c802b2a0554960bc817b2a47012408c4ee785ca3b9aa8fc14b20221342400c69b1001546e337926eaa3302b422a551781de04b2a01c5f32805545621a910aaa2306ec985550f803200ac08c5507881a006ca81c119239d53de0a5832929ed53fe271833128554d66026817c9dcf041c9ac8ee6a9fb2a9c58e952b03f62872a7cc47718be4c2a971c32125c60c729d9c01900564eca869d0bd0296434a93bc10724ed53de32f846d12da00649d954f5813a1462a76c80310821ad285ec34d2179539e34c869b19b5538e21a840ca96f2e2ca5b8afc98eb1a349bc882901ee1e1c63a8178a9bb052c194851f226a03dc3c391cf02f200640d5896d06be197c19884d321fa0c7aa6bc09b244552ce0838ee68f1732ec98d94b28d9b1b343c583a8a98f138c36454bf8cb21b1aa5dc1bb06c50ce6ab18338a96f1a6c98d54b3a7d22d4aa53c13d294b1c7436a51cf82f2473c0be43b5803200bc1da4ca38d3a1a6c651549f8c26144a31dd1310c764b3265dc69b197544ce89a876d22660bbaa4ecc2d0bc62a9a9a8c45b26a1524e172867105f1523e26e84d919494ece08c93b2a917329422d8c6a8b8b027c2e2401d80de00749cd5489a5ca0c6a127c02103e6093c058548380de009c4b654579da204d47905431a5f604ac0559084a1a719fc1a69017212a10f4289809f21a550362578486a76f10d428c53b3865247fc18e819b02f14e6e18e831f00e24b929b4c06f00e20c7a9a7c2e5164d4cd604a809f03aa4d52991c32925ca00c497cc14712d94b9617582ed00614ade037806d02f92bfe34686710cde2bfa93dc329210a0c7c04d927b03aa05ea85ec31f063a01c432c90bca557540c80b5289869a0de2938c69d105e1f248a18b80a3ff05e40be80c903a9477e34e869b196544d64149288a267190c31e9130a1f7135c58e50dd85560952869c1a30b8942f61a69085063e41b615b86c6a0bf19bc3388b3ca09302bc28945cf8636173c3305017869a1b22807c38d0819156633282eb0ab219823e1c69d10221f0c272845d20f62ca2801c69b27093fde62585e315613ef612094a69ecf0ca496b4f61838a0dea662c4570c9233127aec5ed23d13d6e09d831c9e7b07ec17745c5815606a484244c389ae1a6c41787c9102e1ffc27484c3273604ec322863b0b8a1b9412094569db703dc9bc4cc989de3a5a662d4c7091933060fa910883cf079c1054cbb8d321a7465a4cb1a4f605f22b3d2cd0ace372a630c811102e420c3a982f304d601d49b44c5f81ee06ac0bc4bb983f654aa358c69d0d612ece26e84d718c12bc627790c4951b1d943e049d3841a3ada4c7c7c30f9925d6335867116d5147ea4f84eb8c6e190c9bc427ba24a40bc40f86472881042603980e10cce0424a5b851f0212442c21b842b04f613ac2f789c912ea312ca46940c92eb04248858437085613ac4e485ef04f630dc4ba92370d9619a41988f61171525d613d8109185a09ec6268109221610dc215827b13922e2c274883d066e2c923f6d00307c2403a36ed4930d1d13ae0848411003600bc82f827b01c20ff40b28213287a1fb44ba86dd131e13ac616869d23fe30824c7cca3198e2b8c65d8cc90b4a)) (q (ReplayFast.packedGroup 6 0x2bb46388cd109ba178c25c865f05c619741758b610cee200c42086b5195a116c26191790d751ad65b0867719a20ca40a592a909a6138c80e86b5199a17cca7d8b9e897331d419e8f67021a539c66a8cbd18e2334457685e309ba0ca44018841192e32b426186bb0b6e12e464c4c978652052c18e83310d72326263ac33d18720cf423992ea97630434489c65f276d11ce2f285e115e90436239810d058f3d9c619410d821a11cc7b38329058e42f409d814b299254e44894baf8c2632aa489c9131696546c59f4913aac64c6a163c10d08e63d9c60784dd058e2bac34d8ac92a724e12163c10d1ece11cc60784dd058e2ebca64891316be1374a9c931a9227532426e8912975f0ca40a58baf192e2d7c337902105ca207c63a87652a560984a6e4baf8d36244e2f18551a6364e1459f42c789ba2ebc34d85e3270a2e72086c473067a3d9c1948cbd15da31c466884dd0d36178c08690bd0276052c656903322863262086cf67067a32f45768cd109ba0434656845b058e1a6c2f18b6105ca4e3c3ba8ccc858f2ec42f1869b1945043634d84dd0bc6200c3c088310fbe1eec4088bb112260ca40a58c9916c21164831880901ee043407e854f0aa205e436981ab06be14941b18333066a13b4163910699470cc481b82c514b9324689c8442991f13749ec4c87818e1112640c5e518d708048994c5baa5a2c9a629c7eb1bd12cbea6c956a9573031c14e90d688e72ae41948473217a052c6438ca3165e417c6298c8f167a32042f0854305ca136488b4c5388e6321c19490bd02962ae45978ca308b2314c5ac8b490bc213649c24c5399464be42a18ae3257a2e6e2f2931a965f328c19e8f67198e3244a45948f16b654e42a189d295730ca423990bd0296321c651833d18d231ac55c8c5318b62cbc2a1905f08ba2e6a643c473065242f40a591d709ba4b3c93792f7159a2d0c64385e50d3a4c6a97bc69b0bc2150c97b845b25f254a453852f98ce251ba97bd31b167549be26e8329217a052c09d866f24de4bdc2f285e115b14bde8018ad9169e080417282ef0eda44d2967d1d709ba11cc19490bd029604ec19e8f6723be54e49678acf10862d12967c4dd08b23ade8ef8dcb0a864e1c6594dcb902220c440487d122862d42572c4d7272511ce967833d1d6e11cc97b869b0bc2372c57252f795c6551c5ac4dcb8d42417c2a1954104022b1c53a845928dd2b96408938521062b1ca968b3c88e70cf46638ae5192208045ad84590a86178434d82e50cfa11cc6e54eb798d231ac55c8c531d6e150c100866f205d4b3e7b39539259e475c26e92f725f244cc1009537266b4c6c9c28a70a5f31374a6e52f7867a4bae625833d23ae137434d85431022420c9758201159e513453e52eb867a54ac59352cf9ece54e48eb92cf09ba52da967c33d1719475e19e91d7182949ee3638145293d475e58c82e50ce21a344148aa304024b3a75bc5e50bc22afa669c24104d120065b48a7d168a20045a8498f8cfa04944c74cab8c2a41fc7b080b0931f263c2604c6187462f0260dc2e50a8611645c545f9a17a4eda19ec33d1ece17e46194a8d85e22a3424c45f9867a17e461b44fd81261f4c27e4b9b84021f0e172942c88e7150c34d84590dae1f943b191d108e60bca2fcc33d15520cf42fc87c297270ca401592f88f87150c34d8b1f04020b94a958763184e1f0c60d4b8b8cfa475ca954b538dae1f949b249d39012204245fc67d05ca475a3e1c45d0cfa1b5a2fcc14b065217e485e92ea8bf3052c2f0833d0cc60ca42fc8465269a4edcab7867f01ee4d1c17182f10ed21fac3e793648bf353dc2a1869b067a052c194927b266a0b8c17694b32ade549418f80f703560cc417887630eca1e041af8b9316022e6c33e955e867f0b94a60433d917e3d9c3e192f719762d4c5d6833d1956325c5af84d708ba50f44e9433d86523d9c5c587c325ee22fc5a98bad0a2232ec33192b5274e2e3c19e84d70e9e320c56a8125041a292c0fd8eb6867b55d45d6880310221b946308f630ee221048418c8315aa2d2c80e86b505ca0cf419f81250bf24c2c17782fd037207ec9af4c618652130c40188410d6a16dc25c8c1c96a732ec64d8caf19a62bbc5b1845d09ca135c2f189d390061f0483d47c39ece2e2c3e192f7117e14445a984d718320ca45c78b5309ae13bc87d8aa7024a08044e9457185ca202422b857096a71a6433193a70bbe20448418b5318c251dc566952d168551de2748699105e1f2440188410f820ca422e9143203651dc09d84b90482191cab9907b14f552660ff949898c32d3ca968ad896a71a6419485e10a8620445a984c309722a94a568b1a96a7178434c8811210653f24cec20105ca31823e1cb8b117e198c97b8cbb274e177c4ce881116a6198c9d385df0f862b44a568b4696a72b745a994ad840245ba404c2e50cfa2022632c4dd09ae3192a26c2e50cfa531297bc8bf25d70ca40a593b70cbe1194938d53112d940c697590a0971f4bec096802b05da25b22e0d2f70b812e2eab38f6717162a1445f8b8718862eb4a9c8c1d0cea1b9419b8b2097173d9c45f9567289a54e45c584d7171e13a465d95392a2112e626b882f0f92200c42086750d72450cabd84b8971f32eca564b8b99760ca45c784e909ae2e2c5c085430cea11743729271206255ee198813b05c6) (q (ReplayFast.packedGroup 6 0xe8c5df4571a5361b122a8c45b21710e9622d8a8e867b173c36342c786a641b418d410d81c214148219011295d03f627a87d081c303841638f67067a038407e8cd115d62d7c773944281fb03f42a8865f021a03847b385f9150903f67b3810d0aa24ad432c82e30cbe03f407085f9158e1a6c3a783a50ae219ac5d6868d08ba1a6c40f881d0f961fec4099027203616f42db85c08aa315440708f670f16325c542478b81c23d9c3c587ff89ba303a3a7c69b15aa178c98d8b4a874b1a6c57785e32ad1043607e80e11ece04343a78913256a0e922a8c10d01fa03847b383290f16325c44f85508f17043407e869b01c23d9c194878b1ece0384086832902960c7419887ff0bc62aec5778ac925ce317c97447ff8652052c18e8331021a4edc22b83211ece038434d88312a9a1eec23b80f702f232c40d5899d20851d3e08680fd01c23d9c3ff8c9710761d3c26b8ba3246a32ba41dc7ff192e043407e869b01c23d9c194883b113f178c53b8aef15922b54277845d051a408241dc803270a21046418c9b173a2e9c59f47ff821a03f40708f670ffe13746398b95246a2cc23ffcf6701c203f4086869b065232b43c5c78b0bc62aec53b8aef15922b5422c902109de0a323c5d31b27d22d8a1d2ca85074915c698d8b3e821b3d9c95a8f6701c20434542855181fa3d9c07083a58d361542086c10d01fa03847b384650296325c95484d305c6143493c80f705e21db44149021164103f67b380e1067a3102070c33d01c20b8c07e83a5198e2b8c5ac820105de130e3b68829204112e6194834d217a1b1c0a28bae874b277c07e8aa92a8e2c7a07ec0fd098603841d284b90ae2135c393cb4f2a8e2b622b8c0e1098603f41d284b905c63d9ca1e8547a26a1db417782012a6e2eca25cc2e30cbe052c95484d3086a49e407b93790cde19c45a143a589860cf462540fd8972130c086897502a61e2c3ff8cbb0ae22b6457b889f157e29ec22d84e925f21a342a28547103e20743da87cb204e3cb423b935121820e9407e87268ae332ec2f2884316d615c45a747ff976203823c5c4dd166a551455f4727831a529a372c66b23662762261c9df0bc2038432c82e30cbe1ffc2fc8ac70e4e130c37285430bc21a6c35d866b236629b497c845d13b51aee568845d0d751b963728adc8987150c2f0869b1076135c261472781c219643ff865f0bf22b1c4ef85430bc21a6c171878b0e4e19ac8d989d113b632cc4ec47278e4e2b0a3c5c5e10d3608045728b910f151ffe47587ff13be150c2f0869b01c20b8c32f8adb09ae20ec59648eb8ffe277c08688eb18ca135c53f48eb8ffe277c2f080e105c626dc59685e10d3623aa3ffc9df0a86178407082eb0cba0b8c32f832902962ec49db92a909a614341fe927901ee0bc43b4876d0ffe20a42df90c30be653ec5cf902116452b1e194834d217a49ec80b45f98652052c2fc49df93be0cf455849df81c20b8c10085e12a5d03860708c3718a603842f08543197a2b1c33791b313bd32f61008c530a861784070905f205d314e070833d18711f4622e883129c21f441988f5b09812e6e10095409717014c8f74ac5a23a12622b8c4d7158903865c580e10ae23d9c5cd4bb3a63629ea5cdc4d70d3a3204566943d27092e2e07085710bc2135c59685e118d52cb634e9334851b207c40e87cb204e0a3426047c398a615b23c5c5e10402550c596878a8dcb19ac372866b0d5e150c8d989dd0987551c87d878a81c315c43e180e1192e199c63a8b9109861b965c58ad88987150c8d990cf13b903863e18571098603843724ac58bca4fa2372c6990dca2ecc56c8b9b169d2ade55b8a73158a32ce22c92f88dcb178433585432366559426e8a2c81c315c4261832902960c7408693b70ca20cc422b80e10dca31d433586990a864be49b940e1866204349db865108ae19ac34c80e109ba304c63a854325f246cc4f746e5959a13bc41e40e18bca052c33586e509c60382655d391103929fe53f8ad9156e178426e93e88f8715c4655866b0d3232cc64b87c315b22a1c53985e1246a26da659ccab0d5e1a642b88cad14fe2b6455b8ac50bc213749c24a7f9902137453f4cad8652052c97185c501c132ae2618571192e527456dc9b70d422a9c5c887c384022b6c65585430f86115c324848d073e509c8e84cab97222e2eaa28b4e8f871f0c58e4adb972203dca7449b797223204a9b9130933b138c985480184020b945c545718ae20cf4400813b1339200626b869d096611cc4db880104022b3c22e8dca936f11cc32285431d6e3272400c4d70d3a12cc239881122de20024cec33d0ae2135c34e847306520c84120899d0a8626dc1008a7d22ee2b3a4cec47315ea26745b449b789ae1a7419e84731022420c4db952b14f926de194934f2ae515c625c833d08e6325c8ef8adb196632241008b510a8615c44db8810994706ec64cc1251d39325e0a58329063a199c2328f89276e1b049a34c758bbe4e9a5c8c66f0ce22cea53fc4d7165a48d45c8472795ba116c35dd2f914fd1ad62f08726898712e4086833d098632ec35a94a30bc2323a35acc65158654a463e44c3897204347b38c1709ba130c57b872718d5130e0868c1709ba0ca40a5832104821a6c2f0881127d61edc1fe84d32086115c27194f88973043419e8f670652539c63a8cd5197a) (ReplayFast.packedGroup 6 0xe7632e865f022212141ce92e480db093c32c80e101fa127c25094d106520c5403692b7101205e2036c24f06aa0bac07086590b9e095432f864b01fa199c2508303093e53441948b8f0d5a044424282130b7e01b4284907d22161b92036c153274a15c4362822f00da228431282010fa1093e07e80e109420c0c24f94d106522e3ca41878b087e0c6c94e824f0a5e05fc857833d93ce12e2127c10d0cce038419494830f164a74284910b093e1dd4904852d06363a0c18e8b8f09421ab428e815302221204242816902da0cf432a839d2646078c12780b30c5e17044f3806b1d5e3cec7a18f4b1ea6064414c8417088d17067a88df91f523f1c7bd8f1d06b6456a21fc78b021a0ca4a4180fd01c2127c25094d1171e0d4c35a85c1087e05e429c83170a1241f488584a1060608342df86e593ce3d047ac85bb1ea110fe1a9849f101214bc94886570d061afc084843f219a12322e0c32901c2127c25094d10f160d4c35a86670d5a12042e085390a121b0498e934702da1b923e8cf3b1e8637bc7a08f4d03be010489b46e58c5e035235ac44d08a64c722e0c3530f160ca4a4180e1101205a4886852f25221a0c35f896d021210fc01783d68b7f2bd45b4896f1939151e2a185be89733abc09a8f08896b13d425a445b81c20724194845b0ca619642e086ac88b703849b081c906520d3422d831b06f6193416b84b90042095222dc0e126c20724194878b069a0c6c1bd82d7243609547cf8021212503f635a845b05c603f4417943d0e4e151c26c8c128d6b20c42f0869b08b603f441786b504022a9c26c93348d6b44cca2186b189b22c722fcc1251da1116e07e845b0dca304c2fc86b10d6a136461646b5aa724fa2358c6b5113e1ac2372c45b01fa178437285f90fa220ec26c93e9156520ee2f08add0cd64fa4a4c95408fa303f4372884301fa116c37285f90bc21a6c3e8866b17364f723e8c5e1040244cc64595408dcb150c2f0845b01fa1f443728ac28fa303f42a185e10fa1116e07e810d106220ec393869d09b2116c6408a7b28864be42b2931a907704342f0883b09b22cb4421c4d9190120ee2a1869b156e32041008b912a8120c655180fd0402510c58c47d184021f0a3e6c2010f8352a432387c28d6331ac57b45518d321a6c63e44bf866e0d7225ac45d20f103f6070832901fa194c32c82ed097e1ab425a81c90b82305435881c90aa2313a358c1c90652052ca9245c1869a0dec31286c6896b11cc32f85c129ce20bc42686b11896150c617845b096a2be48d58a7c896b150c5938c4f096a2e32358cac110862cda2e0c0e10c96477c3588c4b0a861704558845b0a862c9c4008c228f73026c04147b7a3764c322e0cc8908b21702358d1df18b22b0463d8b3718c611743e844bf81c20ca48f485b10766177c17686530f821ac40e49525041a04ec18a814b12ea0dec65d921b10623e7c26c845b09c613043e687b7097d1ac63e085b105c620bc3dc86b1185a13dc79687bd0eda5302358c32923d21f043dc882f0b62177c35888ea8f7320bc60587b918ae31f45cb8abf166a13d410095708f730ca48f485df05c61ee23e0c0e1065247a441d80e1065247a417687c12a4a0c549d447c18cb24c5c19482ed0f82196429788092856004c18a9502905f0bb432f80e10652052c95484d30a06541a404c1c10a5e15c23e0c01502324ada3dcd52f0402553a358c6b109b2080434d82e327251ac622d84d90a861a6c358881107462a544048a6a8c97141495444b5840219dc968952d2ae20b943b684b50c9517161628f488aa330bc6118b2709ea1f0207ec5512a72171419480fd0bf230bca738c4f11be308a07ed4e70652316463f85f9109a03f463145f98652052c93845c5aa7203843dc81c90b8a04ec0a58cbb041a244c1d989751062116c26c81c9122620bc2fc9579177917e622d84d909ea17e24c7c44d0a7920be22d84d9105d20c66098c0908ba263c33a8aa310622c624c7cac3167219f441849759976302c2db8975149e07fc7a686951ebd25d660c8c310cea116455388311639244e252911e8f7354e419485c5029632ec3dc8c2d1826313446f8c208f7317140a5953911d61ee460484d90d620e8c2d88bbc8f7317140a58cbb06521ee446f845d0a862c644008aa28f7311742e2814b182e54142d887b9179523ae19491e9181608342d883b30b6e2a9c5c18a1d29320b147a2482f8d6220bc1d187c91796130427194728b8b0ca49384145865205142e247c189b2116433e8125131e126409d87c102f21ed49c648df89b203f245fc6750cee2d1244fccb509b231f2418c54304020b945a94551821a1544418884d985e136460a48318f1604341949483106120ee0e4834d06f6189484a483181c219fc351883109b2304c5518b1911be302433e857108ba138c50c812503fa1264426936490631a846058c2d163a3064553854308b220023e8c54310011e2e1948355028a0c723a7c3a3179117e626087cd0f6e3cb41d1898f1611173e1a986150d8d17065a888bf1515159e28486ca8aa317042a88ab10b82154434e95390d4a1db462d45518d3a54e42d885cf0aa2159c61f8abe8acf154434e85430bf22a94536867d0ace306a2fcca6f13a62ad22e7d5390d3a1a943b6820105ea54b40838b188b8304345539529185916f6948853c8b6f)))) (q (q (ReplayFast.packedGroup 6 0x25c02a801f0026218c08981cf036a04047044cc3924213bc4814cbd915613bc45b4cb5a24e430a659c30527f511f6270847c996300e499f9248995b0c9c94342c9859216023a4cca5049a1d22652c5eb251532762cd8808972f179c5cb45478bc2151a64bc5e12ad5322e2f093a099130c9c73a4c818172380263fc18724a50b662c3905d1a150b4e16c82d3016131f60289069022918762568d7e858f1a0c30e86c681e31b1c15b82c7063e03c40a84c7b82024de2632c613252d318e284923698bf0ddc62dc2b1265d31661a8834f0161315e282853898a70c949444c49836e137c2924c3f9cde04cc768407d80fa51f261bc06f00e6134a610c4210976511a00ec329013e02841ab801c82ff0cb40e4817e9837138c29b4c13977613745e04c098bda53ca5d9c031028e4e6a5d8c60b15b618d25d7c60b0bad2e9e27192cb06bd2e7e3328e4a97370eb4233848c972f18142eb4b9389d22aa25c7c6b31e952d7e037807106412d6660a84dd18712d4e563863495c72b8c7f84b519f2637cc7a04b4f9f863f4c3598fd4951f01cc5474b4383520c72596c1ab02ed2bde2f6863495eb0ca49604ae789ba2dfa572c09501420b82571d0050d66401a2dec1490b792b760b2840c958f02bc5634adb85560ac42eb4ad9813254622e2c1fb0b892b5605590e4959b18a44864ac7813a0b82560c04126812ade04d80af0fa12ad6015925e951f0e3401845578822155c1c6858094ff29fc7464a8b82ca102a542c2db052529fe0998dd294fb0c14a1b4a7b8c4e14f2122c5bb0489293e1cc840a93bf3b7464484ef19491d9e3b382ee93a73eb411d8f7e936f18d44cec2bd0c3d050e21c83d481eb050c0bc819901e925d633b92b892df102448649139f660f847db44e788da05242738911a9c6134a273c4cd099e10340a4904c874b0e942738c6291d701fc437878b8f164fc479d48df83f608fa45fc0ef0cc122863359125066240a244fc04d2341210e04d809d0c3d20ee5738add09ca2b423c5c23d0f1520c62178454905f01fc4374809857608ba35dc6bb23fd1f4622a86348f73244448584e51209043e80f8031021e12223c5d3f11edd1c9e02881188dcb039c07486608d7706740bc4625a13e52e22e0c6850cc116fe52a821d198516f623684ce88e71a2c8928c4888b717aca79443f8bd640d21d5c33710190e761a49212849f0cbc03e82d9051d0516009802300b20eec1fd40fd88d61032036c0fd0cce01b463a8145073a116c1d5866b0d1a20743df843f0e4e093c13d8a7a849f19acaa3824e887f19ac2df868c875732ec6268b290a86551c35d8adc873b116c070866706521ab40e4846502963e24239848302f2138c17182eb10ea0444a72839d066220f4559951f1899093e25a8acc828b01b407080fd0cce0ca43568c7508b607240a2853d08a6488c0a585bc828b116c07084a10756197c171824f185e313c0a28ab0849f0ca407081c90942116c33386ad26c2052c21f8111049e0cc4558820105de1d8c3b7951f16d2336c84d8c9c875711cc6178c4f15624d3c0a2c8bf04020bbc3b187bf184612d4593406d81fa01b4312865f028a122424381112a720eac1db838d090617021d5c0fd00da1894070865f028a121c244868706060bac08882ed02a60f741d5904d081a3f8c227911f1fca05a40b7914f082e3c046fd8ed1261a02ec39087af08890516312865f00da03f433383290d5a54e40a285c08d6b2dcc0928afa8b7f40b42df414581c20ca40a5934d1f12192c0a2852f29ae49b2312c06d01fa11cca9c85c18d1e207c3f387652aba16fe34d854326ca08045538aa514da117497c427b840209ea19ec07f112901b607e833d00da197c32c82eb0912044498b82130606279c7aa44838296134a036c06d01fa0cf42e089e701c211cc2de8b93038204ac24183030912123c7aa846700a610441db82131f42078c28d843d0b7d1706036833d01fa17042448657262d17060708473090616f607085370a7a0514226851a88e703841948465029625b4017847289070ca40e0816925c511ce7c492e109a510fe0a592f4873b03840a5934d1f1214bc127433d81c203f4250847313ce312c9a7952e849f0ca40bd87b92109043604d809906ad01b607e866701c20ca4356806d021a0cf432f865905d612242e786c704aa188c127831e867b199c19486ad021a4ea4a418b93063a50c419e8657091205a41819456867b0ca418d948301c2173c36486c704aa142431180210b79043633380e106521ab41aa9549021a197c32c82ed0626192c19e812b0a1241f488585be821b0d541a980e10cce0ca43569483073a0434244843f02d214dc29e911f280e49aa21fc35506a60384194896d268e008436086b50a6904361ce80e106aa2e4c095810d0652199caa486ad0cae119c241833d082241f421f83170b7f0c0c7688feb1fc63e642dd8b69024a327221fc32912da00648e7439d81c20d545c9812b021a0ca4a4183530cce1ab4243848f0cae119c208833d262e0c0c7688fe31fa201ac1c2839d02d214f488f94d124d50e76194815320ca25b47808f5503b24c3406f804729490cf629a86230d89093e0b4853c80db038407e8329093e12845c794d10606093c32f865905d6192c2e7825500da1dd4364831f24121424297806f22160e740bf90ad0679) (ReplayFast.packedGroup 6 0x1ddc11c916c90a7016402a8ea7092a3cc20ebc5b1299d02a60eb88e32292239c812881d204e02a4052851910aa214c47a485591ce02a4052851911ea01fc02c805709de3f747c08cdb1162169c452485380ae13bc42a86b88b93156c65241d783ae239c2e489030db2214c6638857803e004c251811890a7172448186d903ae239c42b810710a623da42bc5c91206015c03f88cd10ae394c2d4890090af17240eb8695120517262e481d711ce015442b812500fe216c36c84ef11b6128c47e81070d2a384a42dc857024a02a4052851911ce015466183051da5215e45988e7197a1b622e4c1d711ce007c00981190b92330c429c4a3198d172605480a50a321b6418285c88f7319d477786b88b9301549c588b283af075c05480a50a32239c02a885310b621944299125103e1ed447381d70152029428c809700aa215c3dc92c711ee137453f8107039e11dc0a984570b91215e02a885690cb214c0eb80a9014a1464432890300fe5092432c8e700aa216e27788579dd604cc747485383ae2414473805514fe06ac4298921204a207c41387b50fbe4eac47e92c70f724b24485485380fe237448288e70db232f42d4889283af007c00981d7283201fc46e811310a616c44904853920a02a4052851911ce015481288271f121f7c3dc890b1dd6135c09a85248d27052c249c65f0639075e00f8013023202a4052851903ae1ee436c8493120622ac349885290ab23ec7c0485381ee4304a1988408d27215c455449383ae1ee405480a50a32124c05480a50a321b6404b805700aa3fa47c88eeb026a3cdc0ea83751d023efa249c01f0026479400f80130226015477581350cea239c02b8f9100aa3bac02c9013092632ac05280971e6e07540b483591e06062c06f8693027e1c7c41e877b054a0d02349c67509ae42ea0ebc0a9014a1464232801f00264aa40894037806e214c42a81d70db2216c34948618cb2195c0a592a9065249d242dc8b311ce029404b805510b51a4e42981d70db2240a0ebc03710a6215447380a7014a075c481867f06ae32f4482833700fe236c34986911f911a4e01b80a5012e007c00984a30d260464469485b83aa0c0c65141d790b6214c4738cc3006e1a0c48b8657060222cc47384e51212138c02c88612552519c0eb8f1a90c3015c02a849528da3ae242dc03710a6215447384ef0cfe22dc052809700aa07540dd81251d3a1a4c753485591ce231c36c867f119213bc4604853806e214c343866911460c0c1728edb1e45214e33488e70d1a20a43c38687006e029404b805700aa06ec85481d506c60c0c7878e9d047621a22e4d2a910c1168e0a5849186520c7216cc42703b60b6208fd4151da500de2d180370922172408f890512161174812881d0f7e41ec45b411f8b9202a405284910a3200dc47385a30d0e19a408f885311fe216c26b84af0d1a20f474b882705521f7c2928523036206e420e87070f360f743428583079a0c14a07411f8d0e0d643349025107a3a5c40e82a90f7e215425a811e90ab015442a88ac823f409441387df218a20743df845d2a36126408f914c90b722ac42b883c8b9312442e488f490af015c02a8f9105ee3baa42ac30527151ce62e8840c8b9302a405284910a32195c26680370b46193432c802311420c9418d840d0b964e9a248c0370b46239c05480a50922144c35e85c90cd21a3441387df0e72148c22088a72886272403f8855112a21942d6889c90ab07ec44185ad105d1ce626f885a8b93193419686ad0cae21d424144918c9a029400f92ab064a0d347fc86cb199a05449d385c906872b4c070403791ce168c01b8491068514ae085936a8923138c33484910a561ce4092885710f631ea39cc8ab10c216161728c7a8a571964052801f02a2243a248c4e3065a124429588ab09ca22b2295c12511c51246326865710aa13321a1c8e30686239a01bc8e7006e238c1a1c4ef11e900de2d186690d0600dc45582e512024d4c17e40378d06138c47384e5006e3334483421f8ef20d1201bc8e709ca13c42d186af09c60d6433484910d1a2074413876f0f7e1f7c24d83c506860b9417e8e350b0a087410f92f90d424de41a280370eee1bac0318137018214aa1a1c6690d1a20743df849b078a207c3b28359115a229443d87390cd201542c3858506861b5c35f8d148e73015c02a8cff0dae15042d688ae868701542c286d71a120bbc1a182390e723a8243dc64d0cae190c19292a910ae137c9c285df0d59124647384e509c61244666805900aa015c75d88ad043a21ea666c64d0cae333224bc459092d336e2c38e96995720f417b891b9956409247dc05505ee3b4a2d1c5a3123622cc48188fb00aa007c00981190956049466ac1071c35246e32b88e7003e004c36c867f2032246c34987b902324feca0984cd10ea47a23dcc8e70f7213bc27488fe998f01fc46d491b8cfe32f43408057003e004c44988f7120204640838e589127015c02a88928b47239c02b805500fe168c36c867f0d02406465e88db09463354449c4ef198e246c863889299ab193432b890509d223fc666c4cd10ea4e9a663c05900ae13bc24a891b112608747c648db919a13bc46e45a380ae015448183050b463ccc75c45a3860a223c03f88db00aa004c0108cc7047222cc757821d0422168c48b4cc79e66240a431c8e7014a)) (q (ReplayFast.packedGroup 6 0x40d2655c34d06ed328e125905898eb00648f64c5b83fe1f025cbc43d18b52d0e21e843524a92c2e0d18b42958b00d4380498b85ce0bc24b9c02f004e008400c8329291109ee33585e504f5248633386ac923707c48d29094922f13a4a2549098cea2b1485049078cd62eda481d32127392406028848691f3013c8308113029e0c7205bc55b172d02a647c80a9016d23fe07280e9099d23ee302925491f3056c05b48e3884e41d2449c0b500c5212621683d88e6321249cc472f8a6a034429b457f8afe05640aa8de68aff376c0ad8ef0837b06f46df43d39b8a38b40ab8e3c85a7389c0ab8e36837b38e40ab8e28830738840ab8e30816f378c0aa8dd681530564776408d83fe07ec53b403f807e097c3988c8080470d6428e8667016e008c169848507a620fc0c1832d0d5a15fc054889306d2234c8dc825f0dee1be4397875f037a0234167489385a612141e981830356199c196853d107e240c1bd457f835601442f7857e8e5708ec75f457f8afe224c01793ae83070b4c24283d300460d6428e86670e56095c82a85f10306208c0544183816e00fc03b86f10dee1d1439781bd011a061c0c1818511fe4bfc76183171dad20fe09a8ed08e571cac0d582d3090a14f433388e28e571cac1e981ab05a6121429e802311a620fc054825f07ea250a41fc83f05a51cae0d582d3090a0f4c29e80230cce1cac471c32524351cae46983dd06b214749d3872b0152018405b91b920561bdc046872f0379234e09a8ec6907f0144917472b80a215fc8fc43d383560b4c24291570a6d0b4e09b82d2869319bc34490bf1e790b4e0d580b700460d6428e83490a7214f424f84a11ff61cac01a83d30306061447d92fb05a63862395c1ab0a72138c03a817f06b225fc39589888e5b10d49e6472b8cde02dc03281ab0a3a04d441f81bd0e561cb4337883d1d2e4494154881d0fc21efc213849c907f19bc0d58187107a1cb64c58c571302117448d434986921cb40c18189107e4bec717472d816e008c01a83590a3a0f4e39681bc869304d42968e1b0a5a069c24484690255008e0d5815302ae056c1a48901004623e41a4890702ae056c333847f0a5a0f4c88888e287a7056c97d83d3107f06240c28e1c87a74bec1ee83d302a6056c41f81351c3a109470b483fa5f602dc09a81a107ba0d6448b84cd071a23f4484924d1c22382c11e883f11a60a7470785d11c3d245e0a893a7002e00b49fb490b896605421a4c90702ae23e41ee80230356199c242853703524e9c1a49407121601bc935490b825223fa484c3672435241e01181ab120e18cc1be49078356199c011890327f924161db802d0225240e1b7921a91f323e4242805102a653540ab81530226038c47fc1351d2523e633393a711fe122424f89030bbe056c0ae815711f244c4338866f161523fe0d5815b02ae054c23f88ff0a6d240e0ad815702a606ac5e484a1120314dc24488ff899238b247ec42b201d18f61fe84cc804706ac29e849f0942008c5e481ab0a7a14e47fd848502ae056c47d92fb026a5014169c3e31c2d008e33393a705a606ac29e8485093e14e40ad815d02ae054c03a88f90c7a315c28588fd02a2007c01148fd91ea238a31ec5df073e23f431c863d0cde0bc43b487eb0af215ac64d48fd8bbe44c246ec01711b923e6679813525f633c2011c5090a16315c3558151069a008c01582ed063623f403790dd11f123f601680170bd20eda47dce2907c638aa169c15d0cce31d49f44023834601bc2f888fb076e008c01682d291f7068c0378013002e0b4e0a8850305a623e606a839d06f523d60d3812e91c704d470348dd805a0eda46dc41d04be2ae2469c069052e096486c48c9a6ea50fa463cf7905ee3f123c7c78f0df523064dd81bb12e522ee0f482b321dd22de11980ab025d22ce219839307b522c6005800f20b511862f48460915f10a4301474b8bde1d2a456c505099d229e15d82329143041ca04475b817e1d6c0314895882e1112449c0530425220e26f930a8737196c26784d30736538a43dc435081521d680f848690d351fc30485d490cb1fdc42248638be6272242dc32b22b9215e0298a8e901717bc9d346778cee3bbc4054855a19208c2429c59923c11d8606382cd088a1ebc3b0484f80e20acc0584777883e0e241e446d98326479a230c5550bad06c630385d6806f00dc47140a9826a3ad201bc0a9006e229c0d884610db240f427186c90d8a1ddc36c88e710a6148409280550c4e3ba23bbc0a5012e5122230c461024a229a294cf7f05ee3f22230c1b100aa0c1476841b1914e02a40d88125006e1b6427186c90662239c272867d00fe0b9417d87710ee61d943da87832756118480b90a91175118642b84a311f24dac01b86d909c6029404b885f202e0754a054345a6ae418a179c331298d06e605f8062836302a435788a7095606c409281b905e6015c02a8305111e08e475c42f3824a218c333832d0d5a01540098021060a3abc2bd82108373229c17280a90956049433e807f006e239c8128e35103e207441383310eca1dbc3df87df0d920bf4271907b08c2117c662848505e614a40609443109e06e2179c1ab196506e611c8cb08363049403f88e7014a025c02b805503aa0c0c9fd8e9d1d7203dc24282e5037606c40dc8ecb118e00ec8128e35103e0a943b2834505e6) (q (ReplayFast.packedGroup 6 0xe1620b838508013e3614c8f509ebf10647adc6271b853d463148db69ddb160c7a88dc3056636d41568db70576372414a93450faa180405780ab0d5e1acc6e38eed0a313d461598db500d20ab46db82bb1b920a5405780ab018e107438386ff0efa1c642fe86010b761abc3598dc11b8e146c25984cb1b5a4c140a0400d83220bdc003910721ee444c0068228800f001c004941a9e8b0ae47148db29e8308a438693c89e6f0a2412c823d13a90b3614b8259059922fe07688be9e67033c796c1351b5d3c7609a8e2c9e2f12547164f0388364592778c1a90d861744269851a9ddf0f8c6e18eed8a5a3712773c18705361f8276ec4310d8614b428c4edba62a1064769c417083a36fc6e08dc90b2622ca765c6291b9138be0c9818f1c5d3b0e6db823d018e0a7411a82cd04b236d2278c4f108913aee98a83e3047a00e470f4ead86d236e2750c19b1cf13a063d584449c430e0c6de4e1f8182018a3cfc0c708911d6615b84370ba210340178ad304a91d367148db303c2031c3cf87a7100e1e5421383e3089213c42c1823089e30f8c213881922e60f3470f8dc109e2145c6e3433b8b760a5c03492fd04b21d34879877d0eb21bfc710833b059d38f615193be911301a44444e35862e36b2717cdd11b5538a606382a704760c4e1f188e283b30a6482d912121ae07640ef87d504ae36d42fe830b062e16d4189896c8e5b06540c68dc7099636b2000c0010012438a28bc4190a2e201c3ca83cb07061cb46de451783020a7406384190bfa18042da86af1c520f2c3ca87ab08921474a718517005a36b40c58e2d825636aa714c38129c51cb639684cb1b5a062c6e68daa9c3f002c14e80c7083242d26e8d2fb1b5937360c0812e9b1b161c1c18427079d35ae1f58e8a8e0702c46328703246d02a6054937a993b40845b1461d864e387a2cdc59b04ba09646e8459b9b9a096c75643db8202041c4a342dd81824f5c44a4245887632742cd802f07b505f633182db061209140be866705b60b7430e8e8122a204cc6814d5f895635fa68bcd6b1b4118760b78d5e85bb09140be866705b6548c68f81371d0109ce33186670955091668b80c104e617bc35482450072198c33382dd05b6095c1848d8d1c5201dc37a86eb00c608e469f8e3d0b4e1872714c6630612199c0a98e29022e3a040ad81331a3e06646814d178cc60b6c1848d169b2b10a43f046fb9b2e0a061f08e3484e7198c1ee866705b60c2430e42458cca198c2f782811d423654220827307ba0f9431482450b6509ce14082db1b1a36547508665211209cc0be82dd05aa0b6c12b80c10cc6199c40a86fb06124c3c74087af0266111468184152361365616d817d04e63a84331866706124c3c7408d7d026635fc74e8d029b1b198c1848ce69af7198c1848d7a9a870e146a14d5f8092046a3a2c74508890eee02686650cce0eea6a1c8950b761d163d487a1080109161ee864f04ae09bc71785d71b1e357c6ca83e30546362c716859929f61bc46a18d8d0e8a077c1224eb780a2046a1ddc38d07753a8616d8d5a85030b6c1408d5b8cc652f2139c2db04e605f416d8663297a199c09b930f1d0109ce33183091a3d05f633182db061205f400b82dd04e602f405a8d1f23aa339a139c01f004a356c8c4817d01ca19947938d2b0072194c354866705ba0b6c12b8ea1022e05ec13990589d4300b400b84150cca199c08b923d03aa054c673851d089a01dc6be86fb0f5e11241ee83e5077235d26adc6651e4e34ac01c817d01c6340c00f80250056199c16a8257015a04d408b8d1f02a64ccc0b78d7119ce43bc05a80771a7e1bd411c82f722263a8268bc6331af905f616d866306123a046bf86331afa030406b801f004a193435482dd05aa04cc09b8d031a3e03ac8d881991a2e10549e881cd0a5e054c2b8817d04e6356c1ab90e91ae13a760cc910c9d1b198c9e54e818cc60c2467c4d819aee12546c04e75a272111271ec23526960a4271ac3b31b1d38c666384ad1b2133a61d98ce8998f01346634e2f8cca199c1d94e2d902a33a2714c667022e07341848d1f026e33e2710c2a32611387e82c81a10635387670e81bb036a249a70eca03036624ca6f0c84714090f4e6f083d29c33127c88f4e178202147a5afd21f16be038432e8e009c23127c24447318e624702707c25d04b639125afc32516bd382e26f95089c133c5c09a8ec89bbb04cc7324dd9866e37620decddd0379381e38e81409c0301cc03892049bf301c4037882b864a0c7a3c9c82b0f264e8a6f9c5ef23d137a619692d69bcf1784a994de380e201cc9034ddb849a0c9c64482911baf032c87640fb85d203ec178489b846a226c2eb4dd389be200a68ac6651a29372e3318667095935ae1f18d988c8f1f9ca2086470add2b7e06080bf1ad508960ed823904491f3e3e7947b15bd3456140820c9a13191c1774cff80a646bc1084cf393920382678d12f21851f362f287cc99b7072429b4cd7979e042c4c14cc38052330a5d7c64f0d4e2eba666c6a70c9e175c3318d5f1a8636346c58d950b76161c66b4cc78cca199c8ce49a5820e269233bc3370ced330e3328667002a0eea61bc651014630dc2894cbd8cf64eca46fd12d11bd32ce0ce81972555317e1a6928d285642541928c5e8fe30b9433d821d1e7a162c3f8876298bf317c6294cb18cce) (ReplayFast.packedGroup 6 0x3704209861b0a351e4e1128db31de236ac0c580f31b7e022c2c384270f261f1c6db80bf1c6a0bdc8448dba8f8f1e4c05780f31b7e08946d98ef11b56062c06b81a505560abc6da8dbb03be0bdc7a091151c6a371c6e2873701821c646e18ee302811e4e0798dbf044a36cc2c38ef11b56035c00f8025034a1f1c05980c10162370c217842b1b8e1e4c6e047c781e636fc21382251b66161c7788dab0316019c04591210e0e437c3cd8e350f8e36dc11d8d0b001e04941e747c79de236ac1128db31c6a36e417b8dbb01e636fc213818b0116019c89087d50b0e06943e34e3581e636fc2138ef11b56062c04580670e0e1e6c89090df044a36cc2c3881b8e7a08a4007806107951e5e0798dbf1de236ac06b801f004a069405980c10162370c217842b1b8e1e5c6e04225844a1c1601582308dfb10bc2968512844b160c2ca8591044904f60798dbf1de236ac033818b01ae022c87b8dc5092a371c890877b0dfe1c6463f8341027a36bc1ac815323890f460798dbf1de236ac033818b01ae022c87b8dc5092a371c890877b0dfe1c6490b91cb02a631fc1ac91c51b5d08960798dbf1b92109c7788dab0316019c04580d7005a00ac0d290651b6e02fc87788bb0dfe44840578db50e321f540a084b32632104c6e085bb2746180c91f8dc681e708947788dab02423bc46d58225210a36cc6dc82f71b7641e41e88583011600b400b801f004a069466f90890dfa36dc40d83691b860d5c06086af0d064b942c785930cc237240798dad00ce1c1237ed07907a2160c045802d017e08ec71a843b20a20f7400086fc9c6b022c05f907907a2160c11d88891b6a3bc46d5822505ee36ec6e481d900ce38d2844c2af056a36dc6da80bf04762222842c59907a141e61e890791b8641ee20e85931b9141e6016841523f541d66dd93071b6940ce7788dab003e00940d291a501a636ec8c282f71b650f460169032844b3bc46d5808b005a41d420a8439086610b46e38dc11b86064c03580c10e0e1ebc11283d707ba2252112d0750872371c7788dab082a064c2168dc30182022c2198dc100d6371489090df0b060f446dc85990d2a36cc2568ec5044e08942348db5047636c42468e9f1b6d41d6016902920a141b68368062837308ec0dc906d80060882386c70d1d8941961568eb2a0bf1c7c3bd91590e36444c0ef82f7263e088416291caa0bb37042c188b2a0ab08ec6db504d886a3702821c01f004a069405980c1016210c46e14ef1834a04ba045c08b052a3ace01590ee9d074e8c6e04091a7c23a0c191408b852a007c012802b034a36cc14c829f1b6e36d4045809123120952048cdb3053e36d41528dbb062e022c1538dc9034a02446e384038d863bc4236851a812336cc14f8db5054e37242e88dc10b6a0a946dd83171b5a024406b84bb27461c843d28402811736cc1538dc9086e370421d8dbf071210f46e3801f053e36d414c8db7054a36ec048808b01ae00b400b802525ca0c5c1858dad09764e8c38d87210f4a10142da8eb31b62076c01c86d2a06f1b1432a85d4a06b00bc819d02907ad40b60c48f02a0530fc46e250198b7636d27a0c2a7092a161c7a05007883a109c2118dc31b7e3704039881a9f1b107415491069ea336ec6e8c1911b5606346e84ed38b0e0f2a0dcc23b03710f361e68195031236ec6d78ead055e069466f8e78879b109c15180691da60f342c38f2b1b650f3603482a3084e0304383879b07c606941e64ed381821c1c3cd83e3034a160c1e6c3cd025e36aa416c3df22091df6034825921ad0e5686f8ec4834b0e548038dc3034a36fc05683e520510e568038dc3072a06947694395a03236bc1ca80671b5a067c71043958efa36cc1ca8dc91f1a0e546e490071b860304416877d1b66060437e823b1ea140a66de838b23e940668038dc3018220b43be8db30302065c0cd8dad1b76019c15286fd04760e547cfcecb1b6d20b62c181a51b7e401c6e181811f3e20b496d8dc100d642d27cfc77d1b660a947cf482d9b8a06941f88dbe834b401c6e1877d1b6606044168dab034a067c0d381991b7636b46e38daf054a019c06283e31e0540461ef9210905b3cb48038dc308321df46d98197033a066c6d68dc71b76030424a882c9f3f3e7c6dd5007872a40163138dc89f3f066c0d28daf1c4304d46d548af87da21223bec77d01563e7a3e9c599045d1df66d58135015643bc6d7819b032e07ac0f4832289ff18cc6db43959b8a0e543be8dae872b02ac09a8dab072a3e7c6d94395815a404409a8dab1b721a541ca8dbf017a06040d28dbb0552067c6d6806701261f4c89087d5220e1e540d38dc70d66401445785b509fe0f741fb8e21079513fe6e38dad030202b425784ad0a3a3a6427f84bb221637021cac3f124ba41442568395091940162c1858721fe36fa3bed0110332065c0ce819b1b5636b46e38dbb200a36cc80382a90d66019c0c080ad0e0e20b43be84950c0236fc2c190fea0233714807c427083a108c6df8dc31b820fb48235005826a36bc8029007817e03047f18db6879b12541e65005833636ec154819d1b8e1acc21481971b5a019c0c080ab0e0e1df4300858304653f8e3198dc29fab22ec0348db49f8f03043804fc3a62a3cb27dfd1bf1dba03527dbc2971f673ccc6db4fa1917636d27cfd0ef005604b27ccc0cf2361)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6e20e9c0f31b7e0f8c0068dc9000e371c007843d027a36b4016877702931b646e04089801a37243828db3000e371c00f80250a0236bc5cb9054801b3bc46d58f2d0292016c0038dc7003e04f46d680891b6e46d46e1800f1de236ac3828db3079e022c0798dbf0b0e00346dd8025265e0db41f18435158e4ce411c8dc10f3236c43ea826f203217f20a4c05b000e371c00f813d1b5a02246db91b51b8603cc6df87051b660f3c0458312811303cc6df87051b66161c0038dc700b60f3c0078ef11b56022c00f8025047608940c28daf234638a46e1405b801e1c146d980f31b7e3bc46d5808b00b602240a48dc90b0e00346dd82af056a36dc6da823b1e8a44046e1873f0f364cec6c68dc10a2a36f2044c0af001e1c146d980071b8e03cc6df8ef11b56035c04480c1017e370c6db903305620aac0938dc91b6a1c3c2c383948293003c3828db31de236ac04580d7057a0adc6dd8db503220bdc8cb405b801e1c146d980071b8e04f46d68ef11b56022c06b84cb1b8201ac02d81491b920af46dd819122f5052602d813d1b5a001c6e384cb1b8212cc00787051b6603cc6df8ef11b56022c2c3800d231a36ec2dd82b51b69016e057800f000e371c7788dab01ae022406080bf1b8636dc81982b10556049c6e48db50e121e843c9400f8e0a36cc0038dc701e636fc0d28dc5001e030405f83cf1b8636dc057852d20660ac415585131b9236d42c38ec528c61e4a007c0f31b7e3bc46d58dc50e0a36cc0038dc7027a36b400f8025001e06140c88daf1b7614bc38c8dc900b6468c6e18e291b6e4cbc1b693d080b714bc04d80af237e40fc1a7814903a5003e7788dab024a016c6dd8dc5000e371c00f8025034a003c6e48edd0e32410431480d480b703cc6df8ef11b561c146d9808b05ee003c6e483d1220e1bfc3759113042a0f141e3906d0e0a36cc06b821900b61b4210ac08b220e444c3ca87051b6603cc40d8dbe801f08543828db3000e371c09e8dad01e636fc045801f0b0e089c883873d0f2a444c11d82291b6e003c8da83cb07c6370a113c0f31b7e1c146d985870be6001c6e3813d1b5a00b400f8025034a01a403588ed1b6a370421a84cb082602c48d685d328b108563828db3000e371c09e8dad01e636fc01681a5015e0854034806b1b6a370415b84cb0826372428d85d30b0e51644764215842a36dc3828db30116441c88982271b920adc6da823b21b5089e0798dbf0116161c11d8226842b1c146d980f31b7e022c15882ab1b9236d42c38069042a3b12382ceb30e0a0ab46db80bf1de236ac15c8dbb03223bb23c9c13d1b5a03cc6df84b3099620cc6e04719887a1b0c8df470d886a1b66265840a879f007c01281a501660304058842f1b85001e01580071b6643c46dd80071b6641946db80bf1de236ac0c9802b04623bb487740079de236ac00382f70e1a36ea003c3cf1b6e03cc6df87191b92161c36c8ef11b56064c24a808b01ae1e5c00390f68e1b0f3c6db80f31b7e1c646e485870db2138c0d28db906d20d5c0f883068db303cc6df8ef11b56035c15582af1b6a36ec17b870d0db11c661e78db71de236ac0c980f31b7e125409e8dad0116035c0d282b120860f4487b850105ee36bc6dd836d019e051c0e643d1827a36b401683d08a033bc471044038b0e08ec11243cf817e3bc46d5819301e636fc24a813d1b5a022c016823b044a161c6e483cf07a301a40358db51b8210dc2e8814f08250f3e7788dab0116064c6dc80f31b7e125406b90f7026a371417b8daf1b760dac89d4225a4ca22c41e7413d81e636fc7788dab0116019c0c582251b661f1c6db8403017e160c09e8dc7092a1094383879b079e003c11d905a827b1e4c6e480f31b7e3d7c3c98dc9027a36ec36180250f8e36dc1e8801f034a02fc28080b11de236ac0c580670116035c37f8719028212cc8d6413d8f8e36dc1128db31de236ac17b813c8f8f1e4c6e48ef11b56007c01281a50562410c2808f33016114063c98dc91de236ac0c5806701e636fc0458415086e10f421887071b82371c6e1879b0a01100e3c98dc91de236ac0c5806701e636fc0458db7017e38d4383879b080610dc21e84311b82371c6e18501871212541f183c8880736dc05f8ef11b56062c04580671c6a1c1c3eb82251b661f1c6dc82f71b760f443c98dc9027600b400b801f004a06942018dc71086342c0798dbf1de236ac24a818b005a1abc28084b30976102c6e0484381e636fc7788dab034a04ec3c98dc91b6e0f443e382251b660bdc6dd8db90806371c24a8025003e02c405f818b0116019c71a87070fae1bfc38c80d7005a210c3578501096612ec6e085d10825210e42185d11d05100e012801f016200b400b93cf20fa0d949728403064138d67788dab044a36cc3e382f71b7636dc1e887931b9204ec0798dbf005a005c00f8025034a1054212841f0162371c6e086c3279e1744685d2e51d211f1e6db83d101e636fc7788dab003e00940d287c71b6e04f46dd80bf0f2637247788dab0316019c0798dbf0116035c00f8025034a43dc24a8dc71b8a10f482086c31f7d04f61e880bf027a03cc6df8ef11b56007c01281a50f8f105420c8fc301610f4605f87931b9208946d98ef11b56062c0798dbf0116035c01681a5015e0af415b8dbb1b6a0bdc82f83d10282109420f84b31b8e) (ReplayFast.packedGroup 6 0x1fc44484951b8a36d46e3852d085e14649838774827b36ac0ee80f31b660a6411d80bf027a37242c38427080623b4092873c827b3d6c001c3bf03ba03cc6d98299047602fc0d28e2903a60f8c20c8dc9027a36d403882b7016201546d581491096441c38091eb2226000c09282208293064410a8dba827b03cc6d981dd1c5237241df81d3000e04f46dd82bd029208546d5923300de36b40c781e8842b337c0c58dad03bf188418686ac829303cc6d981df00d210641f181dd053208ec05f8007034a441c8f5911304420494716413d81e636cc0ef80690832077414c823b017e001c0d28dd1220e444c114822081e7077405f813d052a0aec15982b91b9236d46dd80690292370c20e82151b7e0f8c1158db103c21d3407985830c0217f435985bb1b8e37049808517105a36f2079c1dd027a0aec0a482c101e636e46e2869515ee16ca10ac0f30292370c09e82b31b6a0aec6e480af03ba02fc42985991b7a4b6c10f8dc081e704f415d8dc903ba05246e182b31b6a0a5405f83dd045636c40798215205236fa10ac2150b063bda10ac215043103ce0ee90291b7e0b746de81dd017e04f41598db507ba08ac6d881491b860e0c77b8007034a160c40c812b0f2a03cc6d5414982920fe46e242cd87de36fa115c039047a018c376875f059905260a4916b1b7d052609e82b31b6a01a415c8dbb0576372414a81dd017e109c0a4822b1b8223f41c685150b6a11841db872d00a644846d8915925f908ae09e82b31b6a0aec6e48149084e0ae46dd81dd017e08ac19d8db085bb08f46d8822b83c24c020a4cdbd07c2052409e82b31b6a07741608ef71e6e36c20a4c13d0576372421382b31b6a01a415c8dbb052a077405f85830b2208ac16e8dc1062636f401d838307c205248ca4313816e23f216ecdc91b6a01a416083fd0b760e242ee8149142a0f846de93011b620a2412c89e48293160c21380bf000e069411e8db1260236f41f083cb0f2a04ac88381911b5504f602b81dd034a04f46e190f91b820b7409e8dc300ae06941fe81491b8e10bc42780b11b6a189c6e485bb0c4e18b42ec888c829304f46e181dd000e06943138dc51b92052414e80bf24c61d5c00381a5044a0a74887910c8293064c716413d83ba04f46df81490b0616546e4829d042a086416ec23d1ee236c210cc0bf044e00cc002803b007220646de8db10f3215f40f0875f233e083a10ac41907c602fc37386ef0f221ebc2784149827a36fc0ee82c1034a4d0c6d88039047a089c376875f1d8608bc0a493ac83bb36dc0ee82151b660ab409ec5990279085627f8dc31b6e077402c81a50626085420e84171b9237041588073016108566db8ecb1b6e085410c8db5053e13fc6e180c1072a01a488391131d8a0c4c0ee8059000e069416e8dc100e602c415782291b750b766db8215043236d414f84ff1b86030416e8395862608646da81df1b7236dc0ee8059042a06940478f51055e0da4058862905c201cc6e482571b8216ec71e4313843236d414f84ff1b8603046db81dd042a105421c84330876371c6e08dc91c5e0b762dd806926cd086610c8db9047236c427f8dc3018236dc0ee8059034a462c16e8e9f087210cc21d837506d236f46e38dc11b9236bc6dd83e500d60a9c0c38f02843313fc6e180c11b6e077402c8215034a0c4c8c58219082a10e4219843b1b62371c6e08dc903b601ac9ef82a721be0f1c82d431389fe370c0608db703ba016410a81a51b6a01a414f91012226437c1ca83130162105421c91211b8e0f1e6e693c71b550c4e6da807311160c4c6e043959b6a01a406082b1055e37246dd8f511f190c4e2c785930bba37242dd888c843313fc6e18db703ba01640d2918b1d3e10cc6de8dc1007608620eec6331b7e08546e180c107c610640ee8dc122e61e54740422985ee38b20eec1dd034a01cc8c28db31b8636fc3148dc9054e08a411c8db106260b6c690907e862718a46e48dc3054e08a411c8db10c5e337c16e8db5079a371c356827f041a432c23094e285bb0aaca00422981820c4a0eecdbf19be0774563862f045107763178257042a105466f86290c6637246e186ad04e209fc6da8db103ba0f3471e8dc70b764132114d22b1b71089e1f18e1e84330f9416e42159fc6086466f8215055639ec17082710d59089678e8dae842b03043148dc9042a36cc2c38dbf0b0640a496d8dc11b6a087c8668dbc843f108c1f28d42843308546d985830c5218cc16b8dc91b860a9c2c38dbf205203040d2900706b2086496d84391b82371c0358ead1b761acc0ca821f0125081611c81db0072387c10287330dd9086602c80b100520f5210ac5831e5507a68aa8dc683a736fc6d982990182105400381a51c52372421b843d1b82371c035838907c638bc88387951e2e0f220a4cdc9087a371c060841503c207a46d88db5052e38bc3be413da06a1f4a079c0c105720acc15d8dbb1b6a37240c880691f19022e11d8299017e160c000907b0fc1016e2aa8580801f0e2c6b5400d83124cda003c02d01e636fc09e8dad000e1054212841f0292371a003cef11b56007c01281a5000e371c02d800d1b9210f40588fc3001e02262808dae801f022402d800d1b920f440038dc7079e003c3828db301e636fc7788dab0116007c0128b9707c636dc8f581d30f321e6c86f86ef0242)) (q (ReplayFast.packedGroup 6 0x6ac60d4cab86be1e043c1876510424a924d2c101134931362f08c4c991f23742464c8792ca06ec4c14c7f93be32da044c0d101111c463398710986f19d4aa94bf1865a3d825ecc19d24612ece20e8c8690d3179c43444e78056139a03ec32d00f901b62b1806c976313849474b5f88324042597c279215d2bde9b08b5e8e970b6c3a54893813e30da0d8c035112500a62f381b0802b00a400a48fd8bde23f247dc5e711f503c61a980f095730ca45d94a858d3a323a50ac41d15711bce2f69468817302e437944e7802e139a25ac675096900762f28fb4802b005400e49698bce2ec247ec32b150922c62f08b2e911b0c9485e488b8a1e47f2444cbd917e213bc5f34857864a4e6a429c0c924b5213e0648e8883bb132c0ee484b809e42c2421c113022e014496f4833809a0e341db482d81724f9240dc1a1260d0d9e1b386ac902f0adc2e8927c9013395c73047d7a8463f623eac2b904651b362f78cb08a9b15042a686cc8fa70fc474547c7a24e40923d2c50d246d163e2f782db0b1e2a12398c1b70e611e6679a9521227d1e5e0dd943a8f274f0439d84888f230cb497981d28efb4b7c47e92a28e9b1994a0f40898862022239fc4e10206519239ec465123a476a399c50503e106e619581b88e5b1f9c3da856d0d464bb223ec10b08f91c867ce8dfd04b63eba38ccf25026a3b52388c5490bea162a387c3290296473a384c32923d11c16255844f0959166e242906680eb01d42cd8dce8dff033c0ea46f7824a0bf2376c125071507ce12981f28db30144242906902311b3e20e94868d4b3c3c09a8eb88c7f0ae411744f1869a13c480b405b8bd2016a305c1ff0b2518061928caa8b27205c35287eb0eda164a2e9c5e504021f9c3b285939a1215b22c8c1071575163e10682110bde454a28bc101020e25a2280c595114d13fe336910889e30de41bb8b970d8d104e2098a2080eb01d42cd8eab04be3b02219c07504b62d421cbc39720a1108e04d921c88273a9450c408581920212201c42b08150fa615282391f8d0f460bd804902f10f3e25e899d06350f362f594da878f0cac09e43bf81ca05421cac049234d0e2e08081390e224daa19dc39707ad0c4e21b93cc85ef277c665422983fe08a417a42dd85ba08f411c8f0c85bb3c1c11d8f04852317ac126832705210b461a6928c859b18142e442b38c16483a115c63f205d08a69b7856e844b48a418d4221805a006c089421f820e04044cf421980e610d499642158d560dda0f4cecf026639b20eec1a321a5076640485d683a70cb495641b985b60dda0d2c0c321ad061e0418176830b0b94450881f204904f62f78920824306a428c40f38bd609342ed40d386522482045c41b032a1f82044c2bd2661002608b941c800f41dc1704005865a0dea001c41b017612ec09f87210e3a1e9437b83ff000a01e2000c0071b663bc46d5800300023edc7d0400780060a641538f9e800700040018edb0111000e7788dab026a36bc0018db906d644ec6e240039de236ac0008fb3000608f411d813d1b6207846d94003800202cc7788dab1b760644004910722261f84373809d024236f40038db305ee1cf40dc80d30b0601741138002800f3bc46d58dbb0322000405980090fc21b9c0908dbd0136001c0d28f1d1b5e3dc40458db0801336ec7788dab0002026c04b800700d201ac0048db51b8203cc6d881e310ae36f409e81210dce43ac0c28f711b65061617b8220827b000404d823b21de36ca090c001000e06940a49315044903ce7788dab1b7608f47ea8db305ee21aa045c001013a022a069c0010166370c98a80d31b5e31fc6db408b9d76214c6df4003a3c236fa000c0031b7e000404584391c5e371a045c001000636fc02c80f31b6607740d28ef11b5606440c981851b76371c6d793071b6a04846e282d10a5e4662000c13d1b86022c0018dbf03ba03cc6d98299047602fc0c38dbd00760f94380800100d641720c3c08b000636fc0ee80f31b660a6411d80bf0716061c883806b1b82074c2c1800107ba411a0e9c0031b7e01ac6e0843323c1061e0018dbf030e41440c3808b000636fc0ee80f31b6608ec05f843b086637246e0806b07ae160c0e981d91b75061e0ee80f31b6608ec09e8dc30dd605246de80031b7e0fa46e2414980760f9470f413d8c4e05240018dbf03d204f46e08dc9000636fc21681a500b2052410a8187260e36d42dd80f31b66022c0ee829904764ef48804215827a370403580031b7e10b4045805903ba03cc6d98299047602fc0d282151112074c83a4215800636fc0a481e98b0621220e9c08b03ba03cc6d98299047602fc00381a504521cf20c3cdbb085a06940ca81871b8e36bc90485310eea14620a4c003059904f60018dbf07de411a045cdc5000636fc02c81a5201e37240458dc7083610846e18dc107da43e430892da8117403c6e480031b7e3fec6de808b1b860fb4047c593264d022e01d808f000636fc0ee80f31b6608ec20b83e51c3e3704373808b1165000e00381a50006023c09e4003800e069471681d31ba236ec0ee80f31b6608ec14c80031b86052405f86cf034a064c0c28dc71b5e36e477794488243001c0d281211c59074e00381a5027b04ac09e41498b0e401209ec0031b86401409e858303ba03cc6d98dab0006370c14c823b017e069447184270806) (q (ReplayFast.packedGroup 6 0x22fc0954007806e002c009801f000e0084089832d23d202940e4862d0a79008600386630016008402c8055014a29fc1b886ad091e501c2d880068043004c005801f0232029401b802100aa29fc37081c910be386c02b93f4814b016434a800680b30164052803680b300dc00384a10f8a016239ac3e11f0d0e9e1c183a685b30e0c16c46e18016015461f837514fd12c631b86410dc10cf67ed8f7f0b0e3faa003c00710e101fe1968734800f001ca68833d11ce001c03f88cb0016007c009830502323ac49fd81c910b10cf6003807f00aa007c009851d09620c1408c8c3e80ff01fc00388a52042207c3b287b717720cf23dbc07f000e22942f786711962161442c472b86561d321f4cf6b04723e42053c62f2455008600980210e56082a04bd0a701c1001e01b800b000e0b6c395830527f1001e053809700260084182820b27f216b43db862f113a34ac003405780ae0fa411c823d1ca11ede009801f02260084105800b0b5a18bc44e87b710be33d49158e468f6f002c333923b1c311cae005832b0026008492b942087d3015c720823b1c89083e72882391c89040e0818e0c814b002c0098055187e007c052945683af0f847974105824a0b945464059919601fc466800b012e016402a801f0026046401b93fb187e041c0e491c707d102960e481128017002c89d810501490516abb8e62814b075c3db800b014e029411d823910a2356c76c814483af1edc05380a500ae35447d58f3f1cf250ba082c021020a004c108800b0b5e0c220a2c037020a18cc2d68e190289041601b80a7014a075c082817d0c6639e429e410583ae1edc005801f0042083c099872b10a2398c8af9259020a0c22395c1d70f6e015c11d8d511cb217bc79c86ac841f015c02a872b1d8d075e3db81d7014e025c02a82e1067a0b144698f15105e083a428c7b700ae3d2411c8f72841f1edc0eb833d058a025c05382e100fe004c010820f11aa07f47a4482f814a025c0e6832900163d74184413f896604fa3dbc7b7111e16c4417483f85ca49da3dbd1470015041619785f123d102f605e80bf0dbd002e46180a500aa007c009810508de046461f941d1e46443400543e99c2639a424a8e7080170154009801f08de046461f941d0a5e015c083800b1ca5041646183dd03ae029402c805700aa007c009886d0f6e04644288c3f283a06ac88681e911ee409440f88290eca1e1c1af88a926d6510c0928335020a3b3475c841907d11ede43688c303ae029404b805511d6515c61f81cd02de05a40a98055187e03dc41f88ab1da237ec78086df29d21edc8dc48eb893e00da436c86d11e114a62948ed09187230c43694d127f603dc03f88cd0cde4de417288a4918721b4a68807f03ae06ac452902110521e1ca21836303ea0b0446148d7895a30fa451c4850e4d21be4518f4e90db075c05380a50b6221b41ab88eb0b4a21bc19b94d290df01fc02b88d725e221ba475c5b11f35231634086969187015c475486d806e40f433180a5012e1284436862128324fec72581cc90db40f4250867f00aa007c00986c50a5e0464a0e47c5894a00da2a6c33725e1075ea6781d70b4e23120ebc1d700b2015c2a687c510da3d3c79d88a38b0e3d62436d4cf0b5a230c43647c5802600846e094ce8a9b228ca6781d710da08742d686290f8a4fca2a5c54b0a99075e0eb83089bdf01449ac4deb8bd64abc9594dd186321982278c325069a4da427848ab8cde19c44554dcf9e861a547a44dcd91ea4444a154dc98d4650e20acd16105f905560aa815902ae38ea0aac00102aa37aa6e3c5bb1f51371603794529b8709646f74a4f949e3eec1518f94949f0a5c14e8fa2898f131c21a8a4e801b14840064dc18b5a0842236c417088644e403d446b88da11ac0184dbf8d8e146a6dec419083a105c8054dbb883a1122074c0e91d7932fe29e819d0a6902263648537011214d2610cebd1d6e160239cc0f3086e3292200c04b04210a7e2298634852b0c9c1269182844b08941914149886e1ce2012c0711ffd002e738800b1b760092075c06722d10096736841b07ba39a40608e6f004a397c11d83f71cce458c0a440258182106c1ee84450f561ea43d387950f420a7c24a8e1322a200940758e2300ce063c3f08295054e3e647398437184239aa14fc3dd24220fdc733400b9ce239b420d83dd1c66511406284430f521e8487a800b052a0a7c14c82a71cba397c7398cbf1cd210046de8e468803078c1378255102e16d47358389080136f601c8239278532fe1538e73054a399414f8e5d087632fc18b8e22997f0a7c72e8071054a399414c8e5f052a38cca0e923301964894000400b9cda5114738841b07ba38cc06284430f4e1eac3ca8189001a1f84735800b197e39cc7698e691b770fc47374cbf80d2397467c8758801b105c062800d231d329e6538cbe97cb13a42728be49b730d346dbc325063536d608492a2952b2a5453586ed1285177660a84e1133510262ae84090bb936ce70780009b6301a414b91069b5f09342304dad988217945584dab8a0a4e926c6c09d015a07326b5c3970b39350e30386c49a431d9417940b9853602e2685c6c90fbe138c62442f38fb61e040dd90a905e61492684c4370815337e11d8412934f041c08089a6823700b400d811a9997014c2be91d2996f06340c58ed69837) (ReplayFast.packedGroup 6 0x1a8434f8bf313062c3c6308cd708f614aa05ec1ef00421414271869b017a301401b8bd50a4e042c07b8213032d07be34d80bd180a00dc5ea80210d42190458a9021103e1ed423a847704a62fe42f681ee84a71a6c27b41efa95e07ba109c9870356502a0f7c10b130d02f60f78555006e1a8434d86370d3202f4303859f0052243425390471b52366c21382351aa60a9c2c3860318022f7c5e988070d121e5440f8ed30f6a0e0c83540bd83de155405e41ef806e07bc253821301ee0ecc6c984eb17ae1d3c5fd421383de00dc17584a719fa33748538ad304261dd418580b68427181c6d48de50042143c28680370d361a649048d9b084e084c00c803304a648846b1802909960a8c32e83b30646346c2ff8d930c7e036c402838310fe354a129c007084e1a741288311061602c468d8d890166019c0c680db0552381c0494213806e0ca475486071b523374129865d0caa157c1c7927f0426364c31f8d391aa607fc16c4253800e181c6d48427006e0ca47548de50052094c128831106160ecc10980b11a3636246c98d390166019c0c680db055201141c181f921cd0bae01082a18c0e1b2c36286570c9a133c18690a683df008405e81958a0a196c32a84cd0b9a0be205ec0210a0a181c2f386cb00520be41859480806f008405e888b08ca07bc2468037009a2bd402c92dd03a2005c09592c701ff1a54a0e40bd804207bc96384af0042016423281ef115a4bec1818cfb0266341201bc02103de1a6c0ca8037017a301433f839a817b00dc34d805916f6236401081ef0d42190c32086370d3e44d434687150dc620741cd87bf0d06218458a8be117fe261c092935d066a06cc09c849905fa126c19980ff084a087405e8700806f1a6c01081ef00b20a842ac867f006e04044c3832902961aec7c442a1804207bc96384a10ab10656003802108ca07bc24692c7269a199c02c869d05d60e442f4855517364b9433090cd0cfe12bc28e8505115a1ab4951888b25f60c441868407060611846ae8d791ae634146c1861b00d20a840ca84b1084a02c405984fc87230084333846503de123496383b7071a0e4495184d30a0a12bc33f8dd124410c665408a950366250a175c0070d06156c30b866105d60bb49728a8f08120c6426946e1a146312419884e3237917262aa80288ab31a6c5fc8c050cce1a8434f8ad318d62a7a1cdc00708ca12349a6866717360ec42ac92e5006219840a7839a83df00840f780890cfe03dc02c8b6f0d42190c178876505e62f0201bc0590d421a6c3218b7b006e2fd228fc14f1085022633f84a1011107be07b802108ca0164350869f0b92411c0f78505115a4bec1818d791b06341424a851f17c507be00385c900424d342328667095e121c028838d25ca1b84194814b1f1207bca7246e1895e01640e88d23190e44ac68881b30d69172601084652546120c2698505029e12bc42145b7800e464a293c6a10d361a7c28f8c0483df001c9cd83210d8207ba044c0070a0a4d8c04482f88963360c9518495208e35e21aec6170b910be628286c485c311dc8528c4880431a7434d8bed0bce0be41708be700b22dd435086e10f061f741ae82c10c6a1104010833106b6149c8de40218dc21e0c34e869b17da179c17c82e117ce01645ba835f036e26040698021212a129c6c44021800e1a7434d8bed0bce034c5e682f90dc21e0c1ae82c10c6a11041708be700b22dd4350863706a60d542db8bef096241cc07b84e30d8a40dc32a90f90bae033401045b78d3a2c341a9869b17da179c0698bcd0b5616945f48a1104662fac1d985b7043a3512370c69d05f2190c31b88210ee61a2c5f790950b4a0cc45088beb212e2c321aec69d0d362fb42f382f905c22f9c02c8b7506ba0d8c19881b724fe46f44c086590caa124430cc1dd0ba90be634e869b0c0e2fb2170c69d0d362fb430382f90caa196434e869b17da0b8405580af06a6094498c802d04490b8600382e10d3a234430c86cb0a1602c405982f90d060f6434d8bed0caa2fac586864d0a3a01645ba88cf0bce392c014926b053e260411a932f142208746ab8d491a3a35046a78427035e0aa42234619800e0b8434e869b17da0be402c8b750cfe2fbc468863706620d5405884530bce392431a42e18d3a1a6c5f682f90caa329402c809d05c221a217cc69d0d362fb435e82f90a12186235ec3530c361b1a17cc0070d3a1af45f7805916ea1a6c5f688d10c8618dc30385e724fe1694508833106aa2fac58680b1043a0a7c17c82c10efd1af6003869d00b22dd434d8bed11a218dc30385e724fe0cc41aa80b11c920a7a1b6c55d10f5016634d869d069a01641b6850517da49fc003805906da141434e869b17da1424285834d1bf20c9432c8db904a202c40e5908086db1a741b6869b17da016437086590caa1af448781dd26491b8634e836d0d364a145f6436d80b20d346fc83250a1a143c1b6800720fe181c2f3837b220618d21b6c00700b2143c28684e3069a37e419286a10d3618dc5fa836d180a31dc85d436d800e0d346fc8c5f0d362f8458a812f024a1a5468841978d421a6c5fa87c717c102965dd810b12f501661a680570d361a748de8bec80af405c3268657069a1b2c1928ff90eb2133202ac5050a6d00de69082f080430cc418b8b2d06bd007e0cb81690399004e1b68ea08017)))) (q (q (ReplayFast.packedGroup 6 0x178c5e341a587560cdc0d2883c8bf717ec31d4641a116227c0bf45fb8c8211d20d2c5fb0349246e0fd9442834b40844148787075610a4a6684bf03120692480c67105ca041c9bc48ff815641223a6c32f0e9918f67a384e30c7923de056843d29d523c691d853883b308d40ec43d3a5f60f4a475c09b21d9239e0d988c091b3538c08448d5a3ba0a3a469ce6f026e3c82468c4ef1891233e64a8cb920c631b2466cca71941232e26e8a1e91870264a7a458f8656163a455c66708ca1982454c44b08a202c2452c5190346134a445c1351d9d220e94c80b088030a2c200828e90e305f456a439b87362f0a436c90109112086846853c89d319ac26b84e920e510b621683968907135c241481189c213644d9428d89ea117426c828d20490f4e07183d28f7306dc27787c68f231a6c52d4749864e1d2239ec87112f50e461c88bba8c430b9466046198656429a293c8f51da113f644484e909ea2f6a23dc0251795102609287b886cb0724002435d83924d843c88cda84c3102492a402586ba09840128325069a4254310892085a319fc16882e1069a49fc80b8527207e068c42d888c85c3199c250903d01120d941b88a7b2129022681e91e9050e423c9d4402584c219fc1ae80250cce2b4c39e8089012e222c0978821063213f42f282ff03a221b40108a1308f624a2012c81104c219fc1ae820d262e12846e68097004a208418c82e109fa074417f861910db07f47848c87036e21b2012c5e700492086588898517e61bb45ee481186ba1ad63338ad289fb2bec27e89648c3300845098a11141e387449484e5110511ee0db847a89fb2dcc3768b7684c7181c2f3927f237a196432a8619063909865e4826106ba0c9427e834d0eea22a445586b5012e217c01088111042430c13188a48d6b09841ae88a91156025c19284fd0d6922ae1a68df9064a199c3568057214e22344558805223222fe8118151077e323a455c34d064a142c65986cb248a0dea454c35d078e0982452c02119e22c4a131c02104c62a723fac667274d1ad64c28bf309be385a27ec5df12420d72130c4fd02a609840e886b516fa06cc3fa46b584c213f40a9885f09fa054c13081d1114a2ddc0da86b4914b13f40d9815304c207443fac4af06063c8235acb77095e2dcc2418b7511161ad2130c4fd06ba098426d87f5113a2fba3fac35d0cce2b4c27e826109b622745f48a9717221fd244ec195111f14146da426186ba13f4333826115a62f244478b73150219bc3fac2010fe9223e20380210366200c8ba881f06624094861877517bd09861ae84fd0cce00845bc8bfb17ba06cc337902522621b7c40f876502020bd456982611535025e33386cd0652025a43fc4af1e4113f64bd835d0cce13f2376c1b50dd91fe63f287f9192d1ad635a812f1d4d21d647f884290e3136c5df486d97b62c3c0d98c9890bf25ec26f8bc0905707140df903f000e052c4154859873e331497c41058cfa041242bc65b0cbe35aa428c25f13a9212e28686ca900b0b7c402456785be0b5c0e1874f0ace02c2417c7750b65206e1a68df9000a2fc440d81bf10c21d3c363481b869a37e40028bf1037e1d3c293937d0d961954217886919e520162af874f0acd149e1a68527202d015e282805688f7220ca7f8e0a86bb0d745dd40258cfe173c3038de50a7e49fc0f88355004911de2d28bc486bb11ec1ae8bc31826008423b80210a7e0e6c3058a0a804b144c04e8ac70e05001e00380248fd3001c6e2446b800e11aa278c00709e11f76003884a8f8b001c42b47b7800e206a3c8c0070f21086600382188f07001c9da42b3800e0aca3bfc00721f11c0e00387028ee7001c48d4767800e21d23acc00718b11d3e0038c648e7f001c5cb4715800e2ae21cec0070739043e003810e8e13001c97246e3800e4e6a35dc007273d1a86003918a8d27001c9974643800e4c1a30dc0072665185e00392608c07001c94845ff800e4a6a2e6c00724d5167600391a28ae3001c8204569800e46d22afc00720fd02c600380b08063001c0184559800e407a27cc607049a13e229fc607194a093432e8655244241640ee86c486bb11ec5e18bbd1826008422c8bc9270a40941cd8407103a181c1ae8ca5178a2c2429f95508a4f527c363447b88f6042c2708bc3177a13ac0ff8a0a88f72f0c23d8527072225fc08384eb03fe24a2293c66309fb13dc5e144f984261b1227bc32925a6429c036447b89ee0ca49c084f9179211eca9f44f9800e1414430888b0ae113de5e4897b0e7e2ef2275d43527cd12c60d98362890713943e3447b89b22efa07ec505115a03f426844778b4a101c54888110fd22f1479a84131f1d1026823859c880f1794548439b8bc22f1a1c8c4e112f50e3e95082f8832b181c28282f9032a46f432b8029062e22b21b6c1ff066b1504199c2e52aa2525a175c56929510b862f285e1153d0b660038c6324d652d2129c0cb02f5084e910836d005107be2f3855b11f62d0c81c840b005e13e20cbc3271bd500860108699179502f61d893bb0919016604393970096016a01bc3290d26120a010c0370d3600845ea86a10c8649dc5f04021817a19fc01b802100b2190c30385e70e1249fc17c81f10b560cc4271819703de2dc44be8bd1141a06dc0ff876683df25ec0f78b6e832f065c5e741ef8d42190408582e0832f) (ReplayFast.packedGroup 6 0x2e0252dc4df184d28361f08ff4940b37b495349dfa28232ba17bc9df05ee31fc2728c9e93d7018450e49b99bba3b224ccc3a31545264e1d18c0c8d631ac49ca496b8afa16ca4aad21b0a7925462428c7c92933c2c11c8f12928325041f083e51fe525067f783e31fd9249e0de83e10afe000449381571c4d24f696d93d3121924e61f283e31f61249e71b83e11c7124469888ee8854f08e4153454f8a9e27f2473c8bb0a021182471d053220521fe288887e91133de41f18f7c90ff13f47f445b78bae176403985b6905b08b4878837a8faf50a47b9823d1e7d1f0e7b483e31ec90ee602883b88e6b072c3a741458e6a08ec0a247359cb204cc75f470f8766202236ecf4f07c63d4a36ac34f0e051ac611d8f931b8e3eba2cbc597072d192e04d80ab039d18de9f48a3889fb13f44448be517ed17e62fc83e507c63e122fcc7351f1505d63eb942302e91636904932703e1153e0928a4489cf139c7e8454793de049451544e787c23f6a25bc94509b62a9a023c6a3227e0b14023415d88ca05741c684d28937136c4c944719266136c52444638d622c6215dc2bb0d8d0eae87d8b1e870f253c0858abe86332ee449c43078bc64f62164c5490bea32f2151c5ef26ed09b635582c88487328426d89b884472b0c5dc8a3883b71a6c4b5415d88ca244474c401180222c940ae80110c6d05767b3815d0ce21a2440f8765002201b452d8bb915d5057660486710d12207c3b2833f00221b3463780dd146903e63b280dd83fe54aa023c15d03f609b2008c1db0022037402389ed0d1e20a43c3881f0eca03e449f84b1040b040411e82f483b7011c06e801112aa27ac534810103f61b72023c0dd0022011a07cc68f10521e1c07c40479ece011a07cd13f03f604dc36e4047808e1a3c40f88290fce1d943c380f9011a51ac53b913f026e0bd207cc9f70f9a2742023c9eb008e2c0a06ecc09002227b459080478a8617840ff87c2802303e400880dd008e302410286710d1220943fb881f0eca20742cf81db17720c649b6894d044625220edc7650b3e1a6c9b68243126e1524aa883ab125e117449e889d1261011e60486710d12207c3b2804703b5088e2a4822284874db419f892c844708741e2858c808f2ee402342058b3e081411181d10d0e0c1c43f86710d12207c3b2881d0ede0b94473911b2929088e0e88687060e387443f42058d0e0c1c3388689103e1d9434384af0bf2238a0edd36d124d06967958185914e18d207ccf67002103d67958233114e2ada06ec5ad0021010e0fa9442806f08ec53d40118ce21a2440f8765002200dc8b886710d12207c3b2952b0d6a4db473e403780860044343830701ba03843388689103e1d949b580f705ca20743b7869b256a44c44a8854f09ce0bec09683311da20ca43878223029600dc87e852f201103763388689103e1d94a958687060e095c2f782a3095a1c141ee92d302fa35f42d38635114e081469f4043802206143388689103a1dbc40f876505ca1b340218f3d159255649ae897505fa0cc4577821d0eea2ba2021c18500221b3407086710d12207c3b2936b2a5620743438307110a28fc02180f903b6126c1e280f48023004441686710d12207c3b287e728d607fc06e936d125900460c2882d0ce21a2440f87e728d6322c3fd92c50a8617843b2869b226207fca9692f901ba00440d2845708ba28e4516864b119506163388689103e1d940c289990ce21a2440f8765030a20b428b936a830b19c4344881f0fce1d940c2824285473a349694243848628345024243908e51aa0c2c5ef0ce2090c069818484871a2440f87e728d607fc4ff4185830a2e7206ec5e12042207434d867105ca11c48984047a6d604044a04011808e4b142a1869b26d607e497c838701ba004436a915908c612dc2a392690546090a4ccd36d12e111e61d18478830f04bc97d912b013206640c34185830a2e522fcc5f9025e44ac0cc88d292d7178c6e948e3a6da25aa24dc81d0ede01b424d82e511c60cdc9ae40f5903e1d94194936b01ee049407a449b905a3072021c043288503d640e87bf103e1d9424d8457198a4334766812d025e03b407a40438086517a4b6ca951321215e42b89548c6f16144cc40c7818e36ea115c637045524560688bd889cf00b427348e3804a2ff21b0c4df06c11b3e14e86ce81e302ac078422b8d3e08aa2c2c6710b0910ce16084328187030c7734003831e000a42cc5eb1bb50a9e15388e281f30b943b78583024a4d74021897506621dd448a404380860b9434d80f887430e842a2856a90af06ec4ae482d8d1e207c3b287e70d36150c42c8c8a8e6f195c42b46d18c0605e22a7cb21024a307224fc065105911c62a18bb708e21b5a22fc4d709be26ca111c14b2816549401580e712d9076e24f8a970bf103e607c876f024a4d7417e81db054a088c39b86d10a9e117c36b48cb9196286254dc14b25c50eae2fa83aa952f04b4895846909112a5626b8992951f2d5426f895e951b0b944944a7b85321d6a466cbad1199284e338866d16b9284608484d092a325446074a0f8a161b2a3ffc7ff186528365dc8a8893ab2c7c26e8b18939f0c141bb498792ae137c58f4985943e137c49549818d3226024c1c6990d362daa4c0c69b139d25fe50c84e1125525f60db913e91ab2354145492989c2042caad463b9522)) (q (ReplayFast.packedGroup 6 0xb360e1847c84930f1c124824703ea510c12381f50f82177c3e68011163e255c57e8a6d059a13fc86182e3105209341b043c78b1e0f1a310c0b7049a08322c7c6710c42091a1e3c249048e261c4ab81f51d6218e458c83c716190926124824703ea510c00885e7048e07d43e08b0d0b1e0b361668b228b1f091c0fa90c3103e1d9419382f512421fe2124c249048e07d43e085e128862c92124c2470bce20bc05b88fb0c0a0834597832b05b62724124858f053e1dfc00d81c30806216c3568507062e5432417c24703ea1f0412381f52886091c0fa8b23161a430c585881f0ff25182415c48d009e20868e68112848f00a41238805932a1614590461d92ce54745bf44c3995a42dc6444247900a091c03e8687060200440ff8c5b0986187458187f91c8d09862f380b711760982402c9ed0ce201f449580110d16207c3b287cd0a56275c30e8a188ff3255c0858b188f232a8c27089448eb312244368905090d13ae08384ea8937135c24d474f80de220a381c43d10550226331808883df18140f74351813a23da157c0c52059004e157801284f721d49634263933238520a6c3e11b2101f6014827b029a1a1c13185ef05b6487c03e89cf06a20d3c3a7870311521a0c2d94263829a201413180e08b83316c3e689d684c7201413d814d069a0cb4131424783fe510a0a6c27b029a1d2c12388fc8ab7487c2ad85c114f9156e90f82db0bde272414f844d089e1d644174247869a091c42d8cb30c2e184c3fc89c8829b20140a6827b00520c941a682632a72316c4c287cd13b6400c4f244c39686130c586414d8052201413d834d064a448c34382630eea54e44468a130ab60534410879110ad156e50994c922610536333834d1bf20c940a689210ab60c1410a48218d12207c3b2882114ed2016343827b064a0d346fc8859100a02b41828b2c90b30c1430044e989d228a213dc91704f628a40148c4309d3313462d427b90b209ec43185ef13d20b6c892881d204e207c3f3866b16d6025c6448a2f09d230b48068a1c945f1f9c5179129184d28be634900d145d2dce6b6823d1a6d2166431827b0bde27a416d9125103a409c0148b6b012e21642748c2890b319ac633912919411876126885905222c0c00b801b25861ce432e861d25651ce607987390815218e431827b0d0e1d2c47e8305286e06e482980c90d752dc62f08a2501ba2c92431c27b0e9623f43438247060a50dc0dc81c30c2e0cc4226886310192c2e3338618922f09ec16d8c888a332c2c28c44e9922e54f427449e983921a1c53e4639845618e4898427b80522dcc5b8827b13d12dc60148b7316ea00a45b88b7394422dcc5bb4b798c5e1fd25bbcb6312362bba5bac7cd15652aee00c882c94ef2aec4a5852b14ed09ee13d89d693d327a43e68a5e96e3449440f876516e12dce892881f0eca2aac5dc8b2096e32d0c62d49cf865a273a5b5c14b295e41dc2718653107a0cc42484b4381ba2c324c9c99318652cb66fc83790386157a588d3b104020f6a460c8c114412c3e10089e288db02ec2364ab9895e4b7a0a7c14f02b90c4e2aa85e90bb60c4c230485390a60dfa014c5ed173e00a2455c325069a098a410c1fb1772261c899402980521cd62f686378cca4e9a2fdcf55047a3eb22e0c1c30e69156631a853d197e11f60e582b28053004402d802905232164026829083e7068c05840298b3e00a20adc63315b62082014c68700220c042d6805b073e00a463e815b25061a2440f87b508fa156418081f28ab325fc2fd863688fb1a8c343801100b60c0401485ad18fa056c9418689103e1ed41cf81f3143241ac23e892e83e716b42f484ad161d056e9cb88e70c0e2c440ca8b2d02b5055e34288aa8053004402d83b1075a378c3848687002200a402d83b10aaa378c33281f30ab21702014c01100b64e5c2f485550b5a2ae44738687060200a43038b11032a248418884af02ad2cb61fb84a6962b11fc2e041f391ce07ca588c90d0bd2145431a8ac727992c3e7aa8239047a3dfc7d6862911351456313851512192c362f28a6c918317944eb484b8c4e20223fcc431085e1b2a2adc55f248a212a130c6070d06169c2ad826082af07447bf8f211bf63fac7ed8f0102ae161c46046c18ff251aa16cc5ef0d821b0c16c44f9849a2c3427c461d8c3a054246ac4dd15450016795800488bf117c50f47d18c1a169c3e842d58bce3892163c34f058d0ad62f7809b05aa0ad446a49399336136c6174913a22204bc0cc885a91530d3c1a888a91391215e89193d888bf135c50e41ed846222ec0f6802882b707446fd8f7f1cde3c8470e815b10ae08744604103843a0494081424388be090a31fc939122518f631e901c8aff10dc36242d38afe0b4c00042bb845e18fc15d4b0d8caa00a22ecd0ab072a14f22aec5d70bb215742054b0390b2012414842278072089a57dcdb31c852bd615985d694f717944a246398c72412a2c5c5410b1526fe38b814092ef29ec4bb81bb137d2baea858c4a92ef29ec4bb41d79e520f940eb4ac386360d5c18d81a10641046e242811a95734b6c8ec85d4877302bc1174075826601d208dc11b077128365068ff0956f3f242998e08953f02bca6f4a9d8d3253b254bcc0f0bca2a8a203c40717852a5654a8c710746310254ac3a3182929ee0da81b3175529a66128b1b066e) (q (ReplayFast.packedGroup 6 0xf418f49678e761a9248bc0d11efa0a6c14e82971eea3e0c7b689171d2a12ec18b8ef8925f23dc0688f7d120b02cc221479f81a23df47c0841b120a37c406580c91ede1e7c0688f7d083602cc3d3891f81d6247c352479f91ee03443cf8f7c920b03447be8f81083623dc0598065120a3ae40c9903a920b03447be8f81083602cc48280eb123f4bec77c4917801e3dda488c0351ede01940688f7d083623dc059846d0886096c3d38f6d01d6022c77c83171ee9241647b80d11efa02cc8c748f79efe23dc04e890524ba3dda482c0d107ca3df247bc0d1111123be40b8f6c91bf023c7c148cb8d4a04dc8ab8e5281a303443ffc09906710c7e18f86a488973be497d8eb886733c3c3528137063f1cec72940438896232c0fd89d50896010c47788cb058a0ce489e86a3177247dc3b483310ea60ca40a58cd3063d010e021913d065a1ffc8f48b588fff179c225825701c244f2225c8df089644f496a8b59008701144ea87ff008600a246fc33911be2d64225913d0022065e0a5819691df2b9c5c248df88964b5489e455b860a156a46cc1011259235e32180071b7d23561aa8a0e91a70a5c15748cd820e372496c470f8e1e0092463c5ad0b3e0a3c455c63b225d22a64e98a0a914f0c24737488d8afa0eca43dca2703f62ac243cc3dd219a0f5c424802d025a244227fc6951dc901d603a84ff15f521d600c922c8e9312cc288474393ce29740fd8aec8e7306a4321424b849603822fcc2e5066e55b22abc21d0a9b2ee416288de89bb1374083941705e50a462d585ad052210460148bc8852316b42d58bc90aee15f40fa85ad07ce3d9c2cf85ed051e207c3b28c0902ca236417a857301ee016c96180a4851f1a2c892866d18050826184817480b70f9c2d585ad0b3e17b402d81f50afa082414790cb0806102c1828290852b29aca778aa085234b6c0ba8e7f14162c245e2874317950a3e2d583050412016c7b381b900220a448ee828e84df18a41378460852308240dc801107ce3d9c04d8099013a102c0168327049a4dfa104c05b0afa0f9c2cf85ad25b616ac104809d0816442c0b283050522189c3a442918b5606e42d68f6702ea2c5c6038b7d0b862622104c05b0aee15f41f382090b5616b47b3859f25b601cc2f691dd0522432c2018411081602bc056843715ea452c02782950c6a4cf45e481550bf2258c4e5821d12750a560ba8bc88523016c2d6857d07ce167c96d85ab0e560c041488175162e301c50b8b7d0a9a3002148cf6723ba18cc14a840e80b73d9c2f6855700b60a442f6855700b60f9c2d585ad279a02b41c682090e72005c02883b102560c1446b4739813a02bc3e294a0841316ac7b3859f0bda199410485570aaa016c9e68313015a408c3428dd0841315dc1048739005a054404c91dd051e21e4084428f864e17b46d7824d0c520a3a39cc739082108268658ab52706102a103c209040e00c23cec699134e33ea350d517099d0f9e43a927f0cfe17248de84350cb2181c2aa80730bda16b41f381e30d4218d44b4826f0d262ad4865820b0cba21e443d804f123a243c28284a70602234a350c87507ce15f42d6927f0cfe46f421a8665111a0c04350852d0a62142c3ce488da37a22ac282880b219621ea350cad90a26440c55c84a70f390f9e43a85550b5a49fc33f85c90eea46f421a88b300e617b4332858100524f34287850507ce157c3508301019e12bc3cec12f28ad0f9e1cf927f0cfe1dd411a91bd09c619a416a844107ce12769d3830087cf1e2c5308a1713fa29141e283e7118e1e7424e48838fae289a43ac665021210d45698adc90cb300460385f51809211e4238de103f62a222e0c6cd10ae158ca9c85c090c71b341064859808a004242bc667107b0ca4853482f905e233464d465d9ece0832079d2b30cba03ca41bc417106d20be46689de8c43066c0ce942a885b2a6c28d4397872e10b431044e9825a545c00b802d09d1206e1cb88088ee718ac3b94807a0ae20c2144c8bb1e560a223f6c09b24310cee404869106751f067018f6504be3ee23bfc7d5114e4252081cb09141625ec5dd8bc502062ef20aac15507c606f2213c429084e3f72338c065158910967bc84251f01187e2e8861e8c7301cc03888910d62247a310c4390a71182619881b887bf21241ec932716a50b4e16981bd07be05560aa8ef502aa377c71545fd8bfa1fb22adc55b06f117f61f183e51ff9171e56a8ac70a3515fe33a901d10ca51e20f3c4650cce24740f3457383c207622b0ca5509be24ea2add18706ed15162f2952689ff00046d9825f1cb5002e0058561025513a61db848a88fb179423e449b88b2171a23ec2012095112e46a8aa886a311341a88634873b308c1e28c4685f725b424d8a5a85471384497424f8bce2bd210dc0ab015a187a10cc1470641085e10c857e829b05346cc40d9805e5212022c2490d0e158c022847105b6156c40d404584921a1c23e82db049e01f44e781f5066213a43359125101a20f440f881d08521f9c3b2876f28d628945928b7105ca524ca619555205e15cc17d821b042e011406c85450bfa201c47786d2849f158c124832d08fa0a8c16d868700fa273c310824f0b66112c304839c88970cb415189c908960e72127c5ef049a093a23ec56308e3083403e43c7849a2b0a1b0c47109be5242124c5630491) (ReplayFast.packedGroup 6 0x3eba064d2fb11ea1a82061c3eb219902d630180958a0a0be415e86c880ef391c11e8e5e8083068c38682b3121900f621e86c31339007e41a80c30ead004e4528510801f10f4058400d8b6618cc11340039efe003c6f880b500ca000c7be80951e1e00342998013039e471c0c0819b03323e047ba8eb9003e0f741f683f31ef210947bb849507060f243ca910705520a6c7c1862b1edd007e04a8f0f001a000c7be853300262b640e7401382a6003c6f88035016a01940018f7d012a3c3c31386331f063dbc14e801300ee1bc437c875f059e0d648868915030236547c0401384ae097c32e8f3a8007000c007c0951e1e003c8558e52801f025478781330079000e0208f77000602b47bf925d00823ddc0648f7f1d7202547878003033a3e042208f79111212541fb8bbc80073dfc0208f77001e032475c8df1012a3c3c0068d3f0266394c028801301a2073437f801f02a605c42978ef91f02037c0018f7b071a1b8a068cd3f012a3c3c0208f77001e032475c81331ca6004c242805101a2074c08e40d1801e025478780c91d7234fc00680411eee04cc72980131eea06446f880bb039e054c0b490771df2037c0688f810836000c8748f7b1eda172c13a80e081a302ec032800d1ff63de420c90e91eda001c7c182a90db64c4a064c0950e8e3c3a007cf7f012a3c3c007803d8e8e3ae2007c03d00823ddc04a8f0f0266394c0b481711df2062c2428df108820fdc007888901920eca007cf6f00ca003c6658f831e761e2c46d40c99ede37c42be85791e761e2c1498850818f038c451403d80823ddc01e83f71efd00f67bf800d00823ddc04a8f0f1a7e00f43c5857d0236394c0998eb903320734405820c807b0254787800d238e3e0420d80411eee3dbc6f880650882031c444800f1f060a7401e8a15093e095c79d857d171500f60c7803c818f00d405d91631c3d01061f28df1012a3c3c69f8041018e027c05080131bf239e2063c0951e1e032405d80c704ae39d492540c7812a3c3c06480bb018e054c73a8ac0818f02547878d3f00263dd406480bb2a9611143d387af018e070c1b980c90176019469f855f248a3e0c15487e1011606440c68f811d723be428194b0818f0254787954b06e634fc0098f7500ca461c0c08707055249147c140419be23dbc063878d1ede37c402080c78dea1e8c3d5881519022ecc12b825b1e763e0c7b681e3102e0adc12a8f7b0b6a0e12020cf6f0082019404a8f0f0f2a1bac0d8878b047a031c729804f01a2035c7bc914f1d723dfc1f880eb0d9e237a075c1231779035e72980951e1e0e0c20c83cb074e2d7c1d4867908de150408a914f0e5a05a475c87f31df2062c367858a81a3394c01680d701c6039475c8f7f1df2062c3678f830fa63de41c1841907960e9c5af83a90cf2152c2c5872d0fe5031e04a8f0f1a7e04cc7bf8eb901a23de41f880c722a200b4077904f07ad03461c183a90ac63c9c8a840c9883a106c7c1873f1f0102560d581371ca644ac352400d81320ce404a8e53001a04cc0638eb8812b026404d809d0c2e37c401a800d0cb2197c47b80d11efa025469f80e7019203ac0f287dd0702084410585630afa095c7bb924b0f1e0ea2075c0990136027430b8df1006a033c7b788f701661e2c79d81b104be45f437440c9819e3dbc04c809b013a185c6f888f701a23df402780510f163cec7bb81b104be451492540c781da454203ccc91158100367bf80c91be2031c7bc800d01d63c3c0688f7d083223dc0598e75012a027404d86930a5e00d4059807902a6074430091be819300340648148844f15f43c5414991963c3a063c00d013a34fc1f885972411003604e8d3f001a3dfc0638f7907e2023c1ec8737209d031e7c080c71ef6026404d809d01a23df42908f0f0c2e37c403280cf1ede106c47b814904ae097c12d8f3b1eda205c93e8f830b6a0a74367883909e6478c3d641498132026c04e80d11efa148478786171be2106c47b80b31cea2052063c0d11efa148478780cf1ede026404d809d0c2e37c420d88f70712031c40a86f50de21e543c4877709ca0ffa063c0d11efa23dc059809b04ae097c12d8f3b1eda49f42da8744801b03447be8f81083623dc0068df101d63c3c0678f6f006a031c7bd891108da0b0c9e140c7806a033c7b780c701a23df420d88f70166110c9e187a90f1643d440a825704b623ba075c1ab063d031e7c1839300ca03447be841b11ee02cc14e80c70f4e1f84075803d8326112a006c03d1ef23e0447b80d11efa032c0648f6f1e1e05247bd806b001a3e0c14e82ae801b3dec1c480c91e1e032c7b780d11efa3e0447b85f3001a089c7bb400d883600ec41b93c30f561ea4006823d0f1a1e8414b83a90d820e12113cf7b00d6032478780cb1ede03447be88f7044e234c7b64227809a032c0688f7d04fa089c13c8e9a844f1e2c1138f3a84fb1bbc3d7827c829303447be841b11ee02cc0a4844884fb23dc0688f7d083624120a4c0c901a23df420d80b30f561e9c3ca891f01963dbc0688f7d013a34fc14d829d052e3dd47c18f6d0ba210348008381278a09f440c86bf0b060f3a01ecf810f3e00f47bd814907273dbc06787fe863f0c7c09b8e5282930e4c14e82971f0605247b6431f8132259a01ec0d11efa106c04c892f0f521e8487a89171ede032c0678df11e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f6006804b0a72167c2d5853708fe15d4313866510aa196458a80a38faa1b2a050d2cd18290036604800c813f0874513400d8b561cd401384e3013e2e3400686c3185e167c6238041184619e47fb91df0bda199422e8a2718962ac443d8549058a392c49c899b0142040417a40a18ed21d8c3a987c90dae09a426082e3048233da006c02718460034013859f188e02842a48a2715621fc459340a18b3e16b49048041001a009c39a8c47180a0f141848fde813f01040138ff70e6a003427185ed0b8e3d9c49c859f144e311c02d8071043618d42968fc1171a0b1454e8af880e345fc8c08634804f010439a8010801b16ac00680a1004e028c04f851b0b3e08bc2f9807100de01040c0834d0602004445a800312320874448400d82aa003405e87350b5617b40a1859f188e16b40209515241203142c381a5000503162f985ed0b3e311c02580410cca14747ec8f1b1fae36f45c68e4b00d60314625899b0bee06bc22341558e6a489a0a1c633001902f62d680290bda199405e827f0d5902f602080110b3e00a4865814302aa00a42be86330cca17b483b8041245602f20aac5090a16157a006c5ed0cca4e9c2f985ed0c6a11342cf85ab053e16b4020951500960c040088c47001a142c42485cd02aa000c2c38fa71e363f5c5c6835b1f8a190c7cb85bb14ca087459241558b3e0ae411a8231005607ac112400d8be617b42d5859f008200441808635089a16b4432851b0022311c29684e3015608cc4248155001a139a0aaca6514ce15fc52240d7966628cc5dc8abc809717b431b804a817b05d431d873d27d22f2a025c1550c4e18cc298853308a6113402585ad0afa167c2d580410bda19946048e4b219648e40ad80bd0b5a00845e480d7118e1df439e415b91aa1b2c86883530602004431c80b082ab302402585ed02aa18d42d685ab0082432c745822700222f2206bcf670b5a035a0aac04b25ae09fc7b3954a81af0e444638bc8809716ac025405b8ce619e464f404b80b6012c7b38c092a95016e025837325ad01665c78f5680971cd42f686651c9617b40258635005214c414f859f039a066c3658423061208cc3c58a671276281c2e189fc809700a418185010415010602c815b0082012c48e85ab009e005c2d684ad0a6e455453f404b82b60164020891d0cca429c2aa805303a63d9c027805b0b5a167c43483d90096189c299853108c22434185829101ae269c702404b82b60164020891d0bda15542d5805b0b3e15cc2d6886907b2378c31a82cd095a0c2411388a8808305942aa805902b6014c2d581d31ece016c2cf81f508b6006c2d6886907b2378c205890d0c4e0104166830902ea055414a40418aaa01640ad80530036016c434840b121a189c22d816503a6167c027804b0b5a0f646f180d50566084429c862701aa17cc7b38de309c601042b88e9703ae055455041d78c7e075c169894106b625e20e9c6650b92181c48683e70616429a0b2c5ab0b5a09445e4415b80b216ac00c805b0b5a167c2aa85ed005216040ec83b1095a220a0aaca0b12f60a3c414878716de0b14258405988b605542d585ad0aaa17b402c82910bb6452c208405988b616ac02d815b1ece01642f6863502aa155443485ad1bc605940e98c2103c612b429a41e385aa15c406a91bf059a0294453416580b60b547b380590bda18d46f181650ae20354166810c82cb17b4490805b0aaa21a4185830d240e3a64545415b88b605542aa85ed0c4e1184486914b05220594379830b124105560f1815b0a5a055402d85ad0b3e155443483d90b561cd411341558b56016c0f1815b0a5a3d9c2f686350a5e167c2aa8de3005216040aa8c0900b203541598507062608d410541558b56016c2cf8029188e15542f6858103c6056c2968f6712d214bc2d6886907b2378c2568951075a08cc913872b00b203540208155127603bc6ff415b8b56016c2d6859f0aaa21a41ec8de302b6189c29c82cd044e00a4128c061144d089e2be820882b71994853805b0aaa21a42f68461121a18d40ad8665214e118411382772295089e4b785550cca429c23086f306223a620f1c25500b615544348de30cca429c137872f0a6a189c23082510fd2089c4b784cf1d3211ac0f186f2844f189c486822708c1094613785350c4e0944230426f84aa16ac02d85ad0b3e155443483d91bc617b4298855906123bca12ac05b0b3e14f43138461046a114c29b85ab0aaa21a46f185ed04aa141c05892b104de15f4014888284df15548a5858084ab189c48684610cca429c113c5550bda056e28a840b0b0209dc0b240bd8612139a02dc5ad017a2b346f185ed0cca167c319862911360d9c478805b086a141c2af40bd959a411c2f680bd0b56167c314889b02b600a462383090006289c11c886e82b718a4230826f229502f656685ed0b56155456d86330c523294846815b0a72131c05e84ac84230d2c9fe420b8f16289a0e9c017005a2ad437941cf988e29141e28a16836302344e8820113ed06665b68a5f03f62bba0c7c9cd138e258c6f3893a830352fc19141718e8634aa0a4c6a90ca60c8208ec17b07a24c0a08dc1b727721a3c1988d0b104d012602480e502da044a08ac21d000503be4d783c5131103ae07583c503662df2075c1b31741037e31791e881af283457183e120261acc80a40d18476) (ReplayFast.packedGroup 6 0x13c0b986970cae2314134835d090e045c12a8849265109a62d585b11786013c462903d04d22cfc5b18b55078a13bc7ed92091fd109a6134804e844f16ac11385b117862314866804f04ab09540308a3e84ab0f147ed422783b223142d890cd044e158c331820d03620c9413682550f16282c14387c284ab0c9406f42298a8a29aa113c2e5009e15041cf817305e208a43b487eb0ad6158c0ec88c080ef0f5c1ec802f0771013e2d586970cae01dc113825502e6231481e804f04ae08341378b67199e066417285e51a5a4272137c545187909562438042809f231402781d913c5013e03b88c5207a013c5a08b6716ba2d5c53c81ff079a2d94a3587e5204e182435c404f84aa07fc7aa8f2702e639bc02782270d2e195c9ed4255844e01dc0b98697118a40f465c8c95199e13bc7f4904525be51744674227918a089c2d5820d04aa2ba44f181ff1ea909562d5839f02e6231412a82270b5608340fd8f5484ab27e452c82e504022322113c5ab044e09462d883b2844f0f341138077118a40f42d885ef286e06e416d9103136d089e03b86cd20a650da03bc6970cae01dc1ae85b10b561d6203bc1d906ba045c2d5820d0b6205cc11380770c6614ec47a8c3e844f1d1c61f407786fa01dc888822682e709bc0b988c5020e30420b9c2510d2e1964462810702e609bc12a8a2a84df1a5c07b8657091105ce34b80f70cae12240b94255843a0954001417382e6054c08382510d2e196446282550006087446c4255846a08563ea8db682e7041c34b80f70cae2314137825504ea140411a87d504623cac136801900560df410a832b02e616dc2448947134617d4390427584de09541288003043a24aa12ac10704a21a5c07b8657118a0cb41ae8489181a13bc1368003043a151c12a426f820e094434b80f70cae40f42448269147109b63ea8f2b06ed09a6462821d00063bdc79585fa84ab149c7f442518b5616c407b86970cae094424588dd025a30fa128cb190b5616c41d985ab0b622c2459083a31fa102ee2d282db01761f5a127c00d041909360fd8ac8841f083c11e823b1c8108be0b48116844f0ecc209945a844b0184524421787462332108c5ef0419082e2a0847c83c7150406e81ff26e1077e06c83d683b3198c40541d7820e23620e7c101131906f61b78954835f01441108113212215d437241a18b62282a0cdc93713f22a3451940b9836e042c83187bd0f0e1ca43b6836306be526c05c82f4832b3bdc14441899c02093a0c0c66f12050596076812c82b7142c16c415583921c0a0a1c8791fb504a631388070d8902d608492d3064e02d415a8cac821309343298baf016903f62df8b5a81d3010c2dc8c0c81773bdc11a874a816b0c9c1e340a183ea091a04acc0d008613aa02bd2dd0942147a02acdab00aa015c3138c5680ab141417c8657099a07c402b8c570142025402a83f9095a065493c40a18a0a10ac218838e812b141415080a100ae315c05a82f90862025407e40b598ae141432b84cd0442540204ac0570a0a1b2404a80b48143218402b8c5705f210c404a85050d92028405ac1a10e9d028602b8c5705f210c40ca80fc80af4d8c28280570142071c0b488ad09a2195c04a82170169028602b889d022d01e605d807880af14140ca80570cc65234399942b03be03f202bc0e90212066c02b819500224d8c2828613057a17fc30d8303113a28441198003134a4bec05040e9832a141407482f88213065428286c901d3195c08484cc8147269412493b08143397c709823b0a9d016e28684372545012e81e836b28550106247864101c1009e3a3911106f50036025800d0b5616b40138055014612b2013c0270b5616b45e480270b56167c1ce80270b56313c02080270b56312c3328ad30b3e009c2d58c4700b615242fa85890fee21143f987fb001a02840208ff70c79028600680270b56196c23280e90bda16040208c091ece3fdc1cf85dd08ae539c05040e9801a11947b3866501d204a4142953a825300342d585ad08ca12b42be865f009616b43328657072e009c2d58f670a6e13245e48927133503be7588944817b15f401440a3801a010444740238c521b2a006c00d009614dc2d685ab095a167c2d585ad001a012c02085391092103c319802301460c1405e40c59bfe289a05ec0031fae3c6c7ee8fa700d6108411d801f1f8a04dc734812927dd028e2f6859f001a012c29c85ad1092008c29b86330c4e010420785ab0cca08d45278f67014612141ca849d1bee3f5c78d8fdd1f2e3e9c7e5842103124942051c5ab009600342cf80a31ece17b429c85ad0046248429b80ef1092199405e826d08fe050a05ec57d268646a424680ab204606f44cd40238b5602f42cf80c5004603be77b8028804716ac025800d0b3e03140518f670bda14e449080230a6e16b462380ef02aa507413692fb235202a20aac6650902050e3428854814714e431380a2818b008c006804b0a6e14e431986270082103c2cf85ab0b5a17b418280c5004e311c0e781430902055449086cb0616000c358821d16d105562cf85ab0aee19947b3868520c219820a1c04b0b560c142469517283903ae9d38010818b00a43c581ce817b17b4332849c8047003402585370a7218cc2cf85ad0b5615f41d884850052311c0e792d71caa02f416e8f67133603ac01181370001)) (q (ReplayFast.packedGroup 6 0x4c3c0a24033809e083c02b8005004e198c05d803306763b843eb8375129100ce0218bc303fe3ad4092847b026608a2002c04f008200cc243848f08ce0444002836b02d21f12002c5a500820cb433190a7009601040198487091e044419693550ece00149f18057049500ce01985790fe900ce03a80330b520852019c07518ea00ca03ac04b004e2de43eb404b809615ec3fa404b90c60106020804b00a615f406c85b1076d012e02786910b56015c02085b100ea09ec3318823091613a432f8a7f009601dc27e8e8f020225ea03bd0532206206a020c041091e16ac03b820f2256009c78580890fae015c16d808c811321d402b8027041e20b40a1832b0b42023203bc87500ae036a020c04f01120dbc1b48077075e010408980e701ca0c72020c04f01120244013836f06d2010412a40778112024403b807504f6015c08740919e5608b42d085a918e9022604485a5042902163e781b51cf901de03a867f202d01d60278663014e015c03a846511fe144403b8f7121de021443a848e80ef01d4234808903b201da044c7d7004d021601387d70efe16842d482c718ea43ba03bc20d22be15f42474075809e01d4013848710da1224089887500ee05741e68ab5010a02243ac88e70fad02262d482310fad0216331836f214d01de244848700ae198c82285b1035d01d6264886d29aa122202bc07500ee022402b8091010a13241df8488812301dc03a808900ae16c429b81c3001a22fa044c04f0cc6022429a853706e20a1a044c04f004e032c1b5837506e247a404485a10bd2024410887d681233b84048408980ea16c402780cb06ea021403b80270cc61d64232880b0112083428d87d7015e169411940cb8a7a021403b80750b620034170875908ca4602042c04f004e198c055819d0352216c2d2800d037a083411987d680ef0cb43318287211501d603a81c9009e0cb484580270cc605cc83b81bd023a0394987811915761f5a03ac1230b4a16c4013807500ee045c0308102810301845e9883f162501d602781170cc629fc1b886ad0422013c08b808114fe0dd40428027041e095445d819500ea0f6c727800d020902160278117004e46a406690ed003208c412a4081809e045c2d88027029e032c40480a514fe0dd404081830109032e1da925b0462032c44687d6829f045c2d8814f076a08c40278027111a09520a7c04f022e16c4013820f02b214f4404825506ea0e4445d819500ea053a0acc04f022e009c77b8a7f06ea05120a7ca93107e29aa0a1c00510ea08c2082c10504e9022602783710111048e3a388f50a6d023673e808d0dda1f3a087c02707d2018427e410583f607fc2c840db804e013c1ba864b21de1f5a019c5a50461009e107816b004e03dc0198457024627b4092810518360e2a019c033004e036c2d78823021e048c2ec88fc824705ac013810f029e03dc10789ed05ca1bb49b58a490ec611743b787bf020a4d7425a84e3066250ac52b40db81b6043c019872b0eb1009e087832b02d600cc013816b041e05640b5820f0202386c0918a7f009e05ac080810f04ae0d641b583751cee398c14d83410ef21d74165410f82d6036c019820f021e050c0b7810104ea16842d789f9141609a4a38416f841e00cc06d816b021e050c0acc1250202386a0a1d517025a1d1c1e993970915043e0b58033041e03dc89588750442203c0a189ed0cfa049475a85b11416043c2c1805f02b2219c4f082e50dda4dac1c587cf03f21d8c0d5876f030e0bf20acc04f041e05ac895803310ea0884407814313da049475a80f70b62282c087805f0b0619f40b78ea7036a08043e7888505ca4dac0fb818702b105be1ba90d502dd061e0278a0b02d6083c753898f035a414427f83c320b608dc1528ec706d23b5a0b7cdd504be3b1a0a1c0f70b4216bc50589ed0286288a0a7c03301b6198c42192df0c32053a0b5c0331255036e107803301b625fc9f387bd0eda075c9b589ec804f04b43a3802707a5036e0eb8117125a151c4f7838b1c3606ac096812f07a6005c8b340339bd20cb4019911100834bec0b2831c8067036c0b7803300821b340b5416f944208344eb82011d6905ae08c8cd5143101062d28a2313da083c0208a19020e050c0d04041865a198c3668111214e0102087c143161e2962019c13f01b60cb401993550056005c016810f236e3b7c2d88412827f04b44898017030d036e13c820e8067013c107835906d60dd40df81c503924b543a38153041a09e475a8ed71d8e1f3c14d902b1baa05bc0b59247010609d4749848f1dbe00cc05f806701b632dc20983dd0e02018c20a84ed0dce3bac38b813f0a2509e609289ec84eb083470d8e4f024a06c2107c20f1435095653f83750fad083e2d88254804f04b401380171bad060e10782310466065400c88ea800300041068e4f1cfa023410e818284df0b6c10642118af60842134c3d7219a4f5210ac2351dc2085212ac061177909360ff824c800b1f5400242278b560eca0b9c32d039205e497d8a7e828704941e288791dca44ac742404f809e09540ff85ab0b62089c0b986970cae231481e814306ba121c0ec8117041a393a0a1c1ff028621fc7378f5525be3c9c98742558b62089c4628a0b0287139c424932a809f16ac2d8804f118a2f0c12a89f7147e0f14092814284ab16ac2d88bc3044e) (q (ReplayFast.packedGroup 6 0xec44b58029188e044408991a1030a0312089c59f0bda0f7c4b580291792311c5588c23078a1f02062c029179203145678a450b8a2e82062c3c5018904462d5800d095d043e020873503a617b4006862928aa2b1c56a86c70d8a144c2328921061a134a082cbbd004218ec9c28bc88083074c39a86830cfe17b42d683df060200440828ef7008104166238c231792289c1e28f4f047208f40018f2b1f4d040e4a78eb1157d007e1068246803b007400f408b803a022a07ec01d0e0d024e00e809281e7007436940e7803a435a072c5e50b25002e2b1800b041a1694a4c80e50d5e032c0058ae50ee6024407386dd0ee61a543e140e78d5e02441ee858c81cb1abc04883dd0b4a002ca4c80e501ce16342b1820d0196373c07e80f31ec903f600585630d5e0834a4c8dcf01220f742d280e501ce163406586951e9e03ce1e28a3b058a2e62073c6af00162774030809081cb1694065800b0ac62e9456b8201041a29341628dce81b71794aab40cb8cfe032c278409d8d2a05d2005c09d0d5e076400580910ac616941ee858d0d2a1ad4387409d8d5e02441ee856301ca0ecc0738ad901b616941ee88490139039e2f7867f0cc60374356852d06564c5a072c0e505a2002a072c0cb05fd037631381f081b71154418948c813b0f7404e84530a2612a442581f0801740f40058627212a07c40d486fc8017002c1aa86af012216941ee867f00161884331942b2412069c06e86cd01b605d2005c6630016181c16a81f1042609c4853400b8ac6002c06ec6af01220f742b183b30b4a163460c8c0b27da30aa005c6af012216941ee867f207a198c25086cd001616340e8817507ba036e0d7941c81971a5400040bb8952000498b40a78942000204fc0012a9102466188091013e0094052c5b1185d027e2d685ab17dd02460488735008a30a2048c091177e16b400886870bce169c106830103da091c04f94991a56392a04fcb4b19520454525409189f20042046cc19163a20fc6054089820e505a043c08704ba097c6ac40879a4e096c694408196a210cc12e8f4280fb549408b406b93f2298c5208a53024a10242778649121101a619280678cfe0c14011cdf90cae0de41bb80cf0046016c16b83e700ca1b2c26a86130fd1016e341826d000619fc02d81b9041a01f404f8c4680cb1434349405b804619642d1802300aa1a0c136800306ee0de433f805b01fa2d844fe8b4503fe0204317892080b7015406781ab0d0601140328b3f12be2a3c3e38eb109c62cc43658e9900b60ac43f4402386ee0de46fc85670045019665c8a51043a2d52011c06506ee138c01140658cfe01a451386830cfe09b40018379035606e40328067043a01aa040cb37020e0d1417a406b8cfe2c9c034c37903561a0c13681b90cfe0194033800300d2087403583ab0f8d01ae1bc81ab0d0609b40dc867f00ca019c0348003043a2c7a034c3790d0606e40d5867f00ca287c22f87c680cf19fc3418c4700d2019c5298483149901a65ab84831699019e341867f188e0b94033834915c1019e241891b15ad0196136806500ce311c5208acb12362d02033c00300ce286c10e8b3d09ae32d2033cb45022a2912032cc851676045451d4057885e07ca027c00d15d5009e184811703a225dc013401d803a207c027902100ae007440f80871171015e044804f003a207c861826111d9007602b87cb0eca1d44033806b00ca01a40468091003a07d417a82ef01ee1924961889904d60204472401d811a013c3a8806500d20072048c08d009e1d44032806901220076014801d11d102461cf81f50c8e15f4474408d8112015c19385eb1241015e02b88e081031a8c262405780ae01ac03387cb24ce1c8c044806511ca2ec40cb885c80af023402b889903ea1d44040806500d2099c1628872811b23a43a8806500d2007600e88988113013c04083590021021e027866b0d16013a040c8bd0e6a013c02288e880af00a4027c04f00ae0204479886700c216c444b405780ae06cc043805711e6019c032808924e6058c0af888109b6138407b887d25ba21da044c7252106021c435936d00ad021e0fd82c500ae0194034826703661d4c3c2913e80af015c42e4081a52623ca027c04f1179015e02b88f280ef041c2fc4075820e303202bc3290cc6015a027c04f11e5015e7b186ac809f3d8c187404b808a013c02b87cd15fe207c03a8a830f9621641248045032e012c5c14075809e01145c2404baa36012c80d4057808a2e04027c04f0b820922027c04f0d1e207c3b287cd00ae29b406e89d680af14fc42c404f8d1e2074813881f0f6a010c42c82490f9a013c0cb805718762ca460b8c2518620b9483582eb1509015e021868f0f9a2074813804f27d221641248197065e1a3c4148787103e015ca54944305c62c6458d828d1639015e34c92ef10b201140fa85651912130c16082e30d6e12fc4098a6908b22c62027cab3155229b45048aa4809704ec1fe80f280830c046238a27022a2c9a018c0310e12328a019c5d71a12176a013c9a51c65003e67c86ac800b067400740018b4a16ac002825100020764106400180ae00042d887ed0466009c31987d68003015c0028043004e083c02786630b6200cc97d912b02ca04b43a3813f12260cec01580170102021c0528231000100ce2d88005004e00cc77b8f2704de) (ReplayFast.packedGroup 6 0x1e601286630cce38c2015c63300f2095c01582ab0cca198c3338d7f267a14f40218cdd1a6e09949ec874280f300946e5402b804a198c333802b04ba12b469b402b804a198c33384ad1ac10096015807901020dd40124081819e21c40e64079805602040a980cf07ba198c438830903aa18a46c2807919ce34546ad8d7f07e20fe46bb8d7d01820a9c00182ad02fa423203cc663061235fc28e83dd07e20fe41fb852f084e35f403c8d748103198c3338375010100ae331830500560242007c667022e1aa433186a701360c14007409b8cca198c33380a280fb198c182941c8057347c35486670d4e00ac09b819f001e038c03e40919a3e1aa4353802b026e1cec00740818392357a02dc6650cc60bdc025882e80b31e6c07e402b8056340a023c6650cc608340b840258cca1aa433186670d4e045c012402b826a347a012c0a3001d008601285a5178a00ac19380208057009401591e8804300942d580471786008450584070c15011e02380250cc62b4c5484047941600942d58bc31e6a1fbc3b681fd05ea1d543c3802b061e47a4194804712ca04dc3cc404780560094187804716dd00ae35580250056158c23d805b16de00942f38bc700b217d423b405980b22a4410086251611019634a8f4c80b700942d280250002282c0ec85ab041a1a54355826d0c5e1e2a02cc6ab1be60092027c0591eb100ae7ae8bc2804b2f24012802b10b22f0a015c00d00562f0c02d874d10be013a02dc025009e038442f404f97920094027802111561a3a027c02b18122f0a015cbc9004a1a3c40f856300420e6c4018043012e217a012c04f178600945e485e7008a00ac0848b092a8e2a42027cbc90d1e20a43c3804f001a3d9c505897b17821cd44be8b6e809f074c7b3800d1792302454c8aa11286137c39a8a810f722ef2015cbc31c960922013c091009e00ac01381230046074c02d8065181a2dfc4d08c6d036e19b4940929480cb074c091805b0d0e00ac02783011d62257c4e18971126a08742a6811512961f5411881eb1959016e0158248809f167c01580270086013c347881f00b601944e2869b2a26200a032c123004e008c0748eb102362dfa02dc04f004e048c011805b181a2dfc08d80270056010c4d194f11259016e027868f103e1ed43f380270b4e0094015804328ea3ac49ce89ac809f009c2d380250056010c347881f0fce1ed402780650746016c23a4065804e1a3c4148787104e1f7c0158123181a2dfc370898c80b71914050856e809f1a3c4148787104e1f7c0278123004e00ac6068b7f0dc22682027c02700864d6c08589950057008c04886070d8a49fc0d48de50b9e0ca4015814b0f4a02c402782d50b3a03340bd404f80ca094a015c0230b9e048c013804b0122074c01186070d8a138c93f8331008607bc509868b104e1f7c619852308820b541608f11170d009e013802318c60154048860724fe179c362855d0a160c5c46b81c7053e0ca41294027848e093c02a8023012249fc6318de50c0e1b14285815b0426026c32140238056013c04080230196009ca218b20804f009c02a80230196510c586805a819700ac2f380230c9a07d4725824680b744cca2184628047009c0068022805703c433f8091010200ac5b080cb03fe27f2015c0270c9a4b4c33f809100aa1a0c623808100b6477c1d2802b2aa21d8c295818e81e319fc0488683188e020402d802700aa477c1d287430666032e33f8091004e0154426802b09d62d12048c1230021020600680268057009c006802700aa19fc3418081188e0e9459b8c71005628da040cc0f024619a4346881f00221a0c3268249010210fc0128a970ba6098c55e4081804e048c00882490c9a10fc54b80550cd21abc1ee80910d161a7440f91310eca55842314027804e048c06586690d1a207c3b2804b01022cc4a9581f518aa1f2c60680110caa091c30385e70baa0ff480d886118b9032e013804b019619a4758868d103e1d940408c2910c2091c95f895e819719a48944081804e048c0e98010809f195432c804e80d30014629405b8a821524668404f995a1afc6524027804630240e980e100d219fc0134023804619fc62040238046013c33f8a26809f19fc3418c470056013c22c8c14809f19fc611402b86da1a7c0f140238cfe2c9a002c34d1bf20c9401180550392072c01590170d8e03c4002402b80460724065812300aa016c027834d039632cc19286570cb236e4487802b134a048c8ef8939140a3052015c05502a200ac1df8921091238448e388bf0d9617c4a9a402381960d341928081202e008c659834d064a032c2ad408181960d34192808102aa1b1c011c023139d02061a68cb3064a156a033cb510102370c6fa405b80ce074c1a6832500b649fa033c36b06e2019c93f412380d245242784069869a01a208cd0710d1d0446837852480470dd401140b99ece27f40068a55127604445338561023228dc05c8a4482333024020411182221cc2089c08f0c6904462778a44821f0adca3f861e81cb080407241058cbe4b8a069c5410cf603e43b887f32132500c65e40c58cfa04943b787bf26ba53fc24c40418b5a043c2d580410e6a074c2f6800d0b3e0f7c062811103ce04a431a80d3095e212a069c10501a60bea088c5ed018a16ac00685810cb65032062c7350bda167c1ef85ab021e)))) (q (q (ReplayFast.packedGroup 6 0x4f413f827706a21572003c64d001e001c00986270d8d004e048800e800f0164009800f089e224c228842f000e0094332864f0c9a1aa433186670d4e19440d481210daa190c2898189004e134ca80802f06021004023400f800e016401286a70ca218d401a84d3001e1b0c0d4917e801f003c01a80250cc61aa41bd80191af60c246be8d651ae2000c68f841704760072007c651000e00d42698059004a1a9c31a843d0026016c81f91c30a5e18541fd8cc30c06003a01ac059004a1a9c31a843d0026001c00c805b07ba198c3338073006a00dc30a86c30a1e015405880b30072185c2558da11aa235b46cc8d8719de346411d8299083206343384039804a004c01b86a70c6a0164039843d006a143c30a80b100aa016c331866701aa0eec25583fa806f009435386350026001c2d3810f029100d60398059004a1a9c31a843d0026001c32785a70d52199c01a851122fe043c055821b0066003ca6586d0806b016401286a70c6a001c32986a90d860c72003c059000e132c21a81a30026009435381dd00e2113c16a910a800f01640d1805b002600943538037006a00e431a83fb000e00ec06a80590a5e09ca01dc03700721a9c012863500b210f415b81a30c2e4bec024807c8073004c01b8059034619342178451089e189c3db86c7248100d6332866719fe0064043839f006e090400985a700b2009433386a707ea18d42f9843d006a00ec01384bc806b0094353801307ea18d42f98019010e016c1ee805909c600d46b38d471a620a6401c875b04ae01e201ac02500260fd416a85b500b2068c01b86a70c6a001c56f803d0032021c00983dd00b2013401a838900ad00d601a803919c1015e20f80630dce1e248d684b30809013600c808700260f740128d691a9634cc67582990072097c3ad403d804a004c1fa82d500b2068c01b86a70c6a001c1fb804d109e14f4461403b8cca198c53288b114b900de02c80130c9e169c32986a90d4e176c01b803d063500de02c81a300de004c02d80190b4e0f7401286630cce1a9c31a83f508a2015c15f8081004e0d3c66683010076011c6b2800304ae00da040c013004a1a9c31a844f2482016200cc6670026022c227845100b210bc012864d0d52198c353809b004e1f4415d82350032078414591a101022ac204dc08b0123004c2278059085e194c35485188117004c35385a7034901e633286630cce1d0c013807880b7004c1f7805a80f33a5c0cc405b802600941f583f10b4e2b7c353863507ba199405182451166036403c808700c61bbc3d7801307ba368444a8d9e80270164045801300b6480c6c8405b80b200943538ea30a5a044a009c08b00b2009433186670122004c02d8d6c8027022c0098091804a1a9c08940138cce19943318021152a009c02c808b017e10e432890470a5a004a045c02100b2138c33286630cce0ecc0a6808b07ca0f8454a8d970a5a010c08c89928117008433286670766053402c86630136016e29684a680b3199433380590042024402d83b30299016e02d809100b2022c05fc6650cce0ecc6c8916b19be354202dc091004a35b202cc08b0cc6199c382864d0182022c22783dd004a032c31386c51b4a35b46cc8da7085202fc14e805b1a1e12540c980592421016e32892fb099e016a065c08b07ea3642060c3ef0115024604586630cce1c12045c66301160c146bf408b804a2b7c06083dd0122198c33384ab0a3a14e43a38d031a023434689830908360dac2248d070f4e0a6c04540c1804a1a9c31a808f0042198c33384ad1a2d026e6c583e31b1d024601286a70c6a199404d820d012203043318c228183198c2f980250cca194c33380270182315464d8eb1101a26ac1988cad139e0042060c5f30cce009c060880d184903063338027008a29a2048c0250d4e18d4332809b01b2028c1068257233602446d18d6f1b3a355414c83e3083208ec3b040918326125404840a3887647ca048c0251b2e359c6a3809108360a6411d80e68137009435386350be6199435486630cce026c05180870b2a08d4122828b01821d0c01381991d2e125411e8d66818334ec24a8d308147198c51386650146198c2d982470cce009c01286a70c6a17cc0608a1f199228a2060c6630a6a14e40e483f106123602051c0250d4e18d42f986650cc6199c302860d0c1e169c30880210146221c52e8a3114be33247588a510f0624d2051c6630cce216451b889114ca126c02184e10f0624ea04dc0250d4e18d433286630cce026c302860d0b4e16540108087147e29145158a43148e0e8c483409b9436009433186650b661a9c31a86a9010e08d4122828b01360fdc0518d351a7634a46938d311a5e2b7c0c9841b1b621e545af40a38cca093204dc02516e502460128ade810f021c11e823b1a49021e0128d29047234f2040c025010e3394670825919c500ae96889fc804b009404090470cca198c2d9817d11f600ac01280210cca198c3338aa315622aac55781811549020601280210cca199c3198081076638fa040c633004a0084332866707c60a02015c66504ae08340154079807600e4697402b805618cc01280210cca199c03c8ced07ca33a203cc0250cca198c2d9866700f234d40408599198e35346c782390825020601280210cca199c37d4079804a0084331866707c60f9403c84ad1b31) (q (ReplayFast.packedGroup 6 0x446d6407b8022269203cc011253d01c60088b2680df004455840638022308a02ec0111719014e0088c38809300444cd40478022313a022c011144d00ce0088c4a803f16f40054013917608c43ea8972802300441948049008900460228011064e0122008c01f00c61cd4019800d0086091c8658687008a074c00980110c3a0b14037800d07ba24f490684a7249e18cc02e4033801a018c00881fb0d1e207c3b282f501ee1a1c03882472196011400985ad127a00842aa85e90d0e1cd4019914b00a6011c1044063801a091c0fa80450026074c239881f0eca0bd41ed81f5002601140e98473103e1d9417a80f721961a1c2d6893d00c601c63fe92c680c716b401081d3219615542f4803300c614448a583b1008e17f201bc03715f9004e009859f008a179c1068041048d004e02285eb016e015c0138277048d004600885ad002501be2d680208027004c510406da586002a009c01d0025012e266800a80733a6400540138096004c194804900d9004e037801308ca158c123891d00722084708401380161a743e6868f103e1d942b18247096e07d440182f50202004a037c68f103e174c12381f50456158c3c880ef152e4f62031c00b172620ea030c4a50001017e7e98fcd09763bea02dc09f094a008402d805f013a027c2508061094a4804a65850b0a12482c29780fe80c3027c25284a1044e027c0f8805b094a008434a808f02e9017e04f84a50942089a02dc05b013d017640483fb0041016e29680dc80371294010801b24020272003c0070685016600384f680af001c9694049800e429a020c0071c9500fe003922a807b001c14340298cfa1bda013c0070d590046008800d007e3d9c0148c09007a154c013868f104a1fdc40f87650086010402b8eb10092154451a830713b1015e013898127b2015c4b083190205015e2f1805912450106013868f104a1fdc07489bd126627044dd82c912b900f6008859f002200a4604803f1ece00342f6805b0b0207d401392830d12207c3b28057008254ac01e89fa80af009c9418689104a1fdc02b810300b203a4024ceb10091015e01392830d12207c3b280431772010417a898300ae4f6408585e312c1016e05e801080b3254c4a682c9127d012640f876501ae012402bcb3512b2076c5374049904a1fdc40f8765004e0874111945f17721c441c34041aa5603a44ae4029802200fc014888d0022167c014803f1812432c49e8687001a0084253830509cd00fe00885ed0d0e008401f80410b3e01142aa8029219624f402493bb101e452c0f28157006501262be90cb2586011c1828174808f189c201890c808b001c00885ed01d500fe6048010807b27440ed8924806f29b44ab897d163d0046003801109ee0922008c037007a004459088570b1d00f601b8045004e00f44148787103a1dbc40f8765007e2dfc5988975273204c49b5403f804e00f440f8765007d01160138b63120231ca01fc33f164100f68928c9c807311941238b8b105500de2388037008a201201bc007065a0ef201ac1750041002e00589eb00410096012952c80330184010400b8b62001c0058c2f003220f40084019985e011400c8f6700150066617801908e1009619b87630eca409c3c08ba72381003e1d1802080172644005868f103e1d9408080a105e9002e00580a50041002e0078c2f007204045c88035001606cca748cab0dbe1a342c28c7b0536207c40e882705ce0ba439187650f7e1c4c1028139007e017402f819102be050438d871f0e3a1c2c079877b0126049c1e0834709f6513a005c00b004a00345d14035800e00e408080250d1e207c41387e70e461d942e994610e2603ec4c58203006a06cc5698a86806b04e402f803501e60e84351816702c201ec0c589bf0de100d637a871b102a057c0c58140803b001c569400f8072003c00e802505fe40f461880610b8627ca00ec02500c22802007c00b004a1284007801d03662dfc50080490b562e8a00ec00b094224c44cf80490079003e012800b0942045c10f86951c6636348e483dd265247c4743400b803a003c2d58035001619fc4d98ca104862d2c690936c806b007461880351362256c1728337081226a201acc31006a2d2459d8101006d00d661885c30039003e007801d804a2e0a007cc27185e00d400781d31862449441387df05f626440db92bb1831003e0078991185a158c347881f03b60072007c025001e015c35184df008d015e65d868f103e200c61880570bc226d40db91910221015e34788270fbe26cc0db92bb19050136003880a808f26cc62d8360807702243ed40358492163c5a54025806a00946174035848e07d4a218b1c804b000401a84a1004a008401d8b3b1352314417285ab12520e8c641403b808e0094010803b0b562d2c4f9804983fe085a01dc5ab0075011e0008035094200940108061145900ee0838459067e20fc3b588110f7611e201ac025004200ec01a82251862002c02385ab1695011e618800b0dda00f62d589b2807700940108061147500d601a803b0202264201dc025004200dc01cc061126100de27786750d32137c0da86ed15e240c43ed83310e461d943d8816705e204ec9a482e327c229ca01ac025044a0082012c00109461294021808c803b2a9c00ccc091851004e53d8994801f091c0088027041a14fc30385eb00aa) (ReplayFast.packedGroup 6 0x24c018884900fa18b405b809d01ea1fb40228ad9067a1e4c03f852913f102de4e9809b9dee17ea049c0930136030c7ed409381263f42006c09b0019016e0cc809f1cfa37640d8400d80b6003205ac0c5001902ce2d7800c8003000490a40b1800202d2055c77f001902a60008a9e814f000428b40a580023a72050c0011c39027e0008846813b40f4006408f80020432046c4a50019022e340800c811319fc006408789460032042c001175102060008b7e80ff00041ab407180020742037c001160901b60008a0280d71a5c006406580022c0202cc001160d01360008bb480971284006403f80022e0201ec32900f200f201cc001006a0ca403c853900160704082403580020ca454f810d035214bc39c803500aa0c54a92403580022a7c194842c806700145144031805200d40f48fe50062411c36c8064806300340198f1f006a07a47f28039094214bc1178031011d00e600080331e3e00a401a81e91fca12a40e893d10902012c0b480a1010d00d601987471e3d00ce014813711163f9473680c701c600d48aa904725f61cec01880ad0072532c8284021801a1a5402d80211e31003e17f8001801a000434a800e803727d441f8a3c801f003401980010036003c9c4401b801a16c4006804d007e01640198117006e00040318e69003602440cd404d809a0032031c0c3115e399c0498e6c807f0034019803f145601362d88018807f00342d88019007e0164151403f801a00142d5804d00b200cc01f803303ae23047de405f9e9a0e7c02f8093115e3d4a02fcf4f00423d3202ec3d5006901660068029065a00cc00084a901be01fa029c09b1cd100ce00680010d2a01640298033272e0034019805900a60cac8f4828310a500ce026800d006618b41874033801a016400084a30b4a43342d5848500a600cc3a380a503d10166006805d00da1694000869500a6128c05380050e92016401a904707b20f5c056802d1216017a02cc00d014e0004251805311c6003400086950b4a22bc002863306fa44443ea805880bb00140068053014e000402e90530946169411083d70d2a440c01a405d801a000425185a500a608841eb88750d2a00d4895823100b3003400086950006169402980a70b5618cc3139437041a0df43c58331097201ac38c80850b0e016a029c00d014e025a024c5a10019009e3188026808f3d2c11e8fa4808b089c00640378b4a0032014c5b1001900462d5800d803a01c402e8011001a0014023806f00b201c40318053011a012446887e30f0e44fc02240118102007403780110052027401b4071800a01c203ecfd100423f6a038c05900520134038809f002101c62cf873500e2013403e4071809a022404580110a8215b43f7876d2a5601c2025c48102d200c402540a5813639347344033841a00cc97d80a91cfa02c202fc0310126017a03dc03101363f7477e84bb1fad01ce049809b1f9501967e780211fb101863c394ba80b33d9c040401595ee005201ec493001500c60528fe0803f01e4194803d003e002c039865b073217c401882071bde160201ec079011d006e0108e68801f006c055803d009a006c055800d00f60004588820d276201ec1d98065001e073a01ec06100f5006e196803d001a0cb407b81c90166006c1bf8365211e020200dc2d703920cb40bc856921160b7c006804d02fe491c041805900360042059c1c90a720cb401e40ab814e00340088059015502c67a7809b1ea502ae08080a7009102967f384bb1dfd028e27782e5024a19da050c19d2485027e0378047013b1a64072402187c2008204dc3e30041024e1f2802081230f14010400b899e002a047c4d10015021e269800a80f3052c00540698d56047202ac329012500fe08b879c806f00140234029808a012403882e500c600dc04380c9060a4db42e18101024a1d8c02e8e130ede0c949ae8029066223e411c8eae806f01e40438055008d00ae60f89db041628fa003c33713e1001600385b10cfe001401180970175001e00e80050046001c04580e103a600442a08068800b00dc0158005003a001c01f808f0b56022c037855700e1023e61e8aab0aae2c8201fc05d0b562e1a01bc03f0056001400e80070ac616cc04780371712034c57e408f955a034c53640378056001c00e800503fe008c2e982c50e821e043ed823f006e08746f38c35132e1b84622403f803a001400380230b5a16c403e820d011601e4008808906021504696904a805700ac00289fe805700fc047801d007e008c002807900fa00aa034c06f01b601c2015c08906020834696802a807f00fc00e85ab13da28842a080db13ad00fe0038a22800b01a400293ff0c5e00fa02dcf1b0d2a3cc2019c59b2839001e3ba834d0b3e00742d2826100fa1dd4198802300661a6c003809080470154005805b00c6117400e806f001a004401180330a861a7440080708103016400840238046015427c40238c0e179c02a800b00b6003400880231242018c037845d00e208040408c6324fe0c2c2ae408180aa002c34e805b0d060cd404540238046350c02a805b0102002c34e800d002201f4031806f00e2080435e867d05ca07bc870808a81270bb410c409180f202348ba805c80230044620402b802200aa047c01101710236008897681170044623408980221d0a043c0111271020600883a480fb))) (q (ReplayFast.packedGroup 5 0x10c606801b09c613d441f8075012a07ec0ff8a75003e0022013c08500da009c032402f803a021c6068043003600bc01acc93183e00d459e402f803a021c03a8c0d008602540ff80b30011008e00e8021010e008c01980258002007401080870086009401f8081005e00e60028058806b02ac08a402f85ca19f422c812527ce22843d98771016a0bf410e804c804b000400e8021010e010c012802b800200740108087008600ac04480b309ba0bcc07c8c0e8057000400e8021010e010c0158c1f107e31e2015c007004f004c08a4025803a021c0158027004900ae0028b38804f4eac27587bd047a0182012cb471656022426e402389de00fc60f80231636005610e8337002a000a011c03f13e201dc5154021800e00040028011004228a434c802300ae230401280970086104c4018f4d10821f3c0d8809f141200aa012c011000e000404b83b28047001c00880228043001c00880210047015c10640218002001c00880210f1618bc0204021846608c405787ed005e31d402e4007806e0074003800100e2021c008802310ea0884242882304620f5c010805f000608e40504023800201c4a0e40078052000400340158faa3cac77b804680132d54a558c8c800f12a400e4001806e005400e804b000e045c01180091372023c0004015803a012c0038117011a008c00a8063004600740258007002a045c0468053006214cca0e4015934e1fe419b80a6800f001c00e808d0031001e00a800700610056012801d004628a42968533156e047c35980410c461c62003c025004628a400e804b011a0054003950f29961c5400b8051004e01cc1eb8439087601242098b4e800f009400e8023145250744dc852f2822001c27a803c800f001c01f4025804628a434c801d009600d4054808f0082177c0128031007214e435d8055004e504427a89f114561364a284027803a012c04694cb0e4e4144039402580460ca4020801d009600d45148533004e17bc08f8069283a051c03c816d062e4c3c27a806713b500760148045003a01fc31980371092022c01280910022083403e8c7504621f5c511402580d600fc00e807f0c6600dc4248011041a01f444f80b913e2276c0128a3e811701fc01b88491fb501fe01b80310052024a035c07f00d6022c05b407f80fe022c035407f8022027403f804d1452333c035865916ce379c66c8fad058a02c4579407f80fe027404d8a2880ff02ec014807e81770274514878b0176004401481de8177000c0688587216502e601f809d0f1608d43ea819500ce3f24538833715a1011601b8029016e011403fc62700fd02de014863300ff024c01840458052) (q (ReplayFast.packedGroup 3 0x2c419807a80070f5c1ec802d015a04aa000c037000e000400e8021010e010c00f8009002a00fc040908700de19e49f387b30026409c3df8003092e161c61b8038802b00040038021003e002400e8087008600540dd85250fb61ed400d89f127ce27ba00dc1bb0a4a1f6481391c10065005600080070042002400d8023002a307c051802a804700740438b18803700040038021003e002400e8087008600ec3cb40158002001c0108009002a0092004c01d010e010c60680270036008c03a809503fe00440044023983e2cf400a8034803f000400e8021010e010c0038023181a00bc013801b003e307c00a8b3c803f) (ReplayFast.packedGroup 2 0x3c0148001003a000c05292fb11ea00dc008800522564444097812d116e026400b80ed1e4e189c319878b1452013c9f084910106016a001c001006e000c000801d00624bec47a9517002201cc0638747001a001c29c80190141001e018807302ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35819 : (runProg 6 (evenMask 217) (s35819,get4 s35819 0) p35819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h4 h12 h26 h28 h30 h38 h44 h64 h68 h76 h84 h90 h91 h93 h102 h107 h110 h116 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35819 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3808,(R Z7808 u44 44),(R u1 Z4 1)⟩,⟨(R u26 Z882 26),(R Z5119 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1894 u38 38),Z5700,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2850 u56 56),Z7017,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4163 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1114,Z5235,Z1114,Z1114⟩,⟨Z2166,(R Z5789 u107 107),Z2166,Z2166⟩,⟨(R u121 Z3046 121),Z7152,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z4602 u107 107),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5436 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2427,Z6190,Z2427,Z2427⟩,⟨Z3385,(R (R Z7358 u28 28) u44 44),Z3385,Z3385⟩⟩,⟨⟨Z705,Z4994,Z705,Z705⟩,⟨Z1659,(R (R (R Z5599 u38 38) u102 102) u107 107),Z1659,Z1659⟩,⟨Z2611,(R Z6558 u28 28),Z2611,Z2611⟩,⟨Z3615,(R Z7594 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z938 u3 3),(R (R (R Z5142 u38 38) u84 84) u102 102),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u7 Z1992 7),(R (R (R Z5721 u38 38) u102 102) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7055,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4248,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z5257,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2280,Z5817,Z2280,Z2280⟩,⟨(R u62 Z3182 62),Z7194,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u12 Z499 12),Z4730,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R (R Z5458 u38 38) u91 91) u102 102),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2463,Z6322,Z2463,Z2463⟩,⟨Z3449,(R (R Z7449 u28 28) u44 44),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z745 71),Z5015,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1715,(R Z5623 u107 107),Z1715,Z1715⟩,⟨(R u116 Z2694 116),(R Z6674 u44 44),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3663,Z7668,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R (R Z5160 u84 84) u107 107),Z1023,Z1023⟩,⟨Z2030,(R (R Z5741 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u57 Z2943 57),Z7082,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4434 u107 107),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1182,Z5275,Z1182,Z1182⟩,⟨Z2318,Z5843,Z2318,Z2318⟩,⟨Z3256,Z7227,Z3256,Z3256⟩⟩,⟨⟨(R Z625 u29 29),Z4924,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1574 u29 29),(R (R Z5476 u91 91) u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u57 Z2509 57),Z6415,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3509,(R Z7502 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z788,Z5041,Z788,Z788⟩,⟨Z1767,(R (R Z5656 u38 38) u102 102),Z1767,Z1767⟩,⟨Z2741,Z6895,Z2741,Z2741⟩,⟨Z3718,(R Z7729 u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),(R Z4086 u107 107),(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨Z1089,(R Z5185 u84 84),Z1089,Z1089⟩,⟨(R u57 Z2099 57),Z5764,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7121,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4515 u38 38) u102 102),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1229 u84 84),Z5293,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2367 62),Z6046,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3337,Z7269,Z3337,Z3337⟩⟩,⟨⟨(R Z675 u30 30),(R Z4962 u91 91),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5497 u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2556,(R Z6478 u44 44),Z2556,Z2556⟩,⟨Z3551,Z7543,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z840 65),(R Z5067 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1822 4),(R Z5676 u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u62 Z2777 62),(R Z6928 u44 44),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3763,(R Z7754 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,Z7818,(R u1 Z13 1)⟩,⟨Z909,(R Z5126 u84 84),Z909,Z909⟩,⟨Z1914,(R (R (R Z5708 u38 38) u102 102) u107 107),Z1914,Z1914⟩,⟨(R u120 Z2854 120),Z7038,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4170 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1123,Z5241,Z1123,Z1123⟩,⟨(R Z2185 u110 110),(R Z5794 u107 107),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7157,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z457 26),Z4642,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5443 u38 38) u91 91) u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2435,Z6199,Z2435,Z2435⟩,⟨Z3424,(R Z7401 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z714 7),Z5000,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R (R Z5603 u38 38) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u52 52),(R Z6587 u44 44),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3620,(R Z7608 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z943 u3 3),(R (R (R Z5147 u38 38) u84 84) u102 102),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u7 Z1997 7),(R (R Z5726 u38 38) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7061,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4330 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R (R Z5261 u38 38) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5823,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R u126 Z3206 126),Z7199,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4909 u84 84),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R Z5463 u38 38) u91 91) u102 102),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6358,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3458,Z7463,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z751 71),(R Z5021 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1735 u38 38),Z5633,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2700 116),(R Z6699 u44 44),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3690,(R Z7691 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1053,(R Z5165 u84 84),Z1053,Z1053⟩,⟨(R Z2055 u56 56),(R (R Z5746 u38 38) u102 102),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2947 57),Z7087,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4466,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1203,(R Z5279 u107 107),Z1203,Z1203⟩,⟨Z2334,Z5849,Z2334,Z2334⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7248 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z632,(R Z4928 u107 107),Z632,Z632⟩,⟨(R u93 Z1581 93),(R Z5481 u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2518 57),Z6423,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,(R Z7518 u44 44),Z3521,Z3521⟩⟩,⟨⟨Z800,Z5046,Z800,Z800⟩,⟨(R Z1787 u3 3),(R (R Z5661 u38 38) u102 102),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2749,Z6900,Z2749,Z2749⟩,⟨Z3733,(R (R Z7737 u28 28) u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4130 u84 84) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5209 u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2119 121),Z5770,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,(R Z7130 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4531 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5298,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2404,Z6070,Z2404,Z2404⟩,⟨Z3352,(R Z7283 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z679,Z4981,Z679,Z679⟩,⟨Z1637,(R Z5504 u91 91),Z1637,Z1637⟩,⟨Z2579,Z6510,Z2579,Z2579⟩,⟨Z3568,(R Z7557 u44 44),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z849 65),(R Z5072 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1846,Z5681,Z1846,Z1846⟩,⟨(R u126 Z2803 126),Z6939,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3778,(R (R Z7763 u28 28) u44 44),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3833,Z7826,(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5130 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1922 u102 102),(R (R Z5712 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 Z2858 120),Z7042,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4184 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1127,(R (R Z5247 u38 38) u102 102),Z1127,Z1127⟩,⟨Z2200,(R Z5800 u107 107),Z2200,Z2200⟩,⟨(R u116 Z3106 116),Z7173,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z484,Z4670,Z484,Z484⟩,⟨(R u93 Z1481 93),(R Z5448 u91 91),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2448 u107 107),(R Z6219 u44 44),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3433,Z7416,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5004 u38 38) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5609,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2643 116),(R Z6614 u44 44),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3642,(R Z7627 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5151 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2013 71),(R (R Z5731 u38 38) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2920 120),Z7069,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4350 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R (R Z5266 u38 38) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2294 u76 76),Z5830,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3228,Z7206,Z3228,Z3228⟩⟩,⟨⟨(R u12 Z547 12),(R Z4913 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1553,(R Z5467 u91 91),Z1553,Z1553⟩,⟨Z2489,Z6374,Z2489,Z2489⟩,⟨Z3491,(R Z7470 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u12 Z765 12),Z5029,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1758,Z5641,Z1758,Z1758⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6887,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3703,Z7705,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3935,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1064 93),(R Z5172 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u120 Z2075 120),(R Z5753 u107 107),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2952 121),Z7096,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4484,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1207 u56 56),(R Z5284 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5858,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3319,(R (R Z7253 u28 28) u44 44),Z3319,Z3319⟩⟩,⟨⟨Z647,Z4935,Z647,Z647⟩,⟨Z1589,(R Z5486 u91 91),Z1589,Z1589⟩,⟨(R u57 Z2525 57),(R Z6434 u44 44),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3528,(R Z7525 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5058 u84 84) u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1797,Z5666,Z1797,Z1797⟩,⟨Z2761,Z6906,Z2761,Z2761⟩,⟨Z3739,(R (R Z7744 u28 28) u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4146 u38 38) u84 84) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,(R (R Z5213 u91 91) u107 107),Z1104,Z1104⟩,⟨Z2141,Z5777,Z2141,Z2141⟩,⟨(R u57 Z3022 57),(R Z7134 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4546 u38 38) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5305,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2408,Z6103,Z2408,Z2408⟩,⟨Z3372,Z7299,Z3372,Z3372⟩⟩,⟨⟨Z690,Z4985,Z690,Z690⟩,⟨Z1644,Z5588,Z1644,Z1644⟩,⟨(R Z2585 u58 58),(R Z6534 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3574,Z7581,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5093 u84 84) u91 91) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1852 116),Z5686,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u126 Z2816 126),(R Z6961 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3784,(R Z7772 u44 44),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3841,(R Z7843 u44 44),(R u65 Z22 65)⟩,⟨Z921,(R (R (R Z5138 u38 38) u84 84) u102 102),Z921,Z921⟩,⟨(R u7 Z1984 7),(R (R (R Z5717 u38 38) u102 102) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2865,Z7048,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4211 u38 38) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),Z5251,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2212 u44 44),(R Z5805 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7189,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4704,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u93 Z1490 93),(R (R (R Z5454 u38 38) u91 91) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2452 u107 107),(R Z6278 u44 44),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3443,(R Z7445 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5008 u38 38) u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),(R Z5617 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2649 116),(R Z6638 u44 44),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3649,(R (R Z7648 u28 28) u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3878,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R Z5156 u84 84),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u71 Z2021 71),(R (R Z5736 u38 38) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),Z7075,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4367 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z5270,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2304,Z5838,Z2304,Z2304⟩,⟨(R Z3234 u64 64),(R Z7217 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z4917 u84 84),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1562,(R Z5472 u91 91),Z1562,Z1562⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6387 u44 44),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3501,(R Z7485 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z776 12),Z5036,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1762,Z5649,Z1762,Z1762⟩,⟨Z2732,(R Z6891 u28 28),Z2732,Z2732⟩,⟨Z3712,(R Z7714 u44 44),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4074,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z5178 u84 84),Z1077,Z1077⟩,⟨(R u57 Z2086 57),(R Z5759 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),(R Z7103 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4499,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,Z5288,Z1222,Z1222⟩,⟨(R u62 Z2354 62),Z5865,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3326,Z7262,Z3326,Z3326⟩⟩,⟨⟨Z657,(R Z4956 u91 91),Z657,Z657⟩,⟨Z1606,(R Z5490 u91 91),Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z6450,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,(R Z7530 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z811,(R Z5063 u84 84),Z811,Z811⟩,⟨(R Z1816 u107 107),(R Z5672 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2769 u125 125),Z6923,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3758,(R Z7749 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4154 u84 84) u107 107),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1108,(R Z5217 u91 91),Z1108,Z1108⟩,⟨(R (R Z2160 u44 44) u58 58),Z5782,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u57 Z3032 57),Z7145,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z4558,(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R Z1363 u28 28),Z5312,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2417,(R Z6130 u28 28),Z2417,Z2417⟩,⟨Z3378,(R Z7322 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z701 u110 110),Z4990,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1655 u128 128),Z5592,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2598 116),(R Z6543 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3610,(R Z7590 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z5097 u84 84) u91 91),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u116 Z1861 116),Z5694,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2839,(R Z6995 u28 28),Z2839,Z2839⟩,⟨Z3801,Z7797,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,Z7809,(R u1 Z6 1)⟩,⟨(R u26 Z884 26),(R Z5120 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1895 u38 38),Z5701,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2851,(R Z7018 u44 44),Z2851,Z2851⟩⟩,⟨⟨(R Z296 u102 102),(R Z4166 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1118,(R (R Z5236 u38 38) u102 102),Z1118,Z1118⟩,⟨Z2171,(R Z5790 u107 107),Z2171,Z2171⟩,⟨(R u121 Z3055 121),Z7153,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4614 u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5437 u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2429,(R Z6194 u28 28),Z2429,Z2429⟩,⟨Z3386,(R Z7392 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),Z4995,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R (R Z5600 u38 38) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6559 u28 28),Z2613,Z2613⟩,⟨Z3616,(R Z7596 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u3 3),(R (R (R Z5143 u38 38) u84 84) u102 102),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u7 Z1993 7),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2907 120),(R Z7058 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4318 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R (R Z5258 u38 38) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2282,Z5819,Z2282,Z2282⟩,⟨(R u62 Z3191 62),Z7195,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4904 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5459 u38 38) u91 91) u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6335 u44 44),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3452,(R Z7450 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z746 71),Z5017,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,Z5626,Z1726,Z1726⟩,⟨(R u116 Z2695 116),Z6678,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3665,Z7672,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1044 u29 29),(R (R Z5161 u84 84) u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2052 u38 38),(R (R Z5742 u38 38) u102 102),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2944 57),Z7083,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4446,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1183,Z5276,Z1183,Z1183⟩,⟨Z2319,Z5845,Z2319,Z2319⟩,⟨Z3257,(R Z7234 u44 44),Z3257,Z3257⟩⟩,⟨⟨Z626,Z4925,Z626,Z626⟩,⟨(R Z1576 u29 29),(R (R Z5477 u91 91) u107 107),(R Z1576 u29 29),(R Z1576 u29 29)⟩,⟨(R u57 Z2512 57),Z6418,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3512,(R Z7512 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z794,Z5042,Z794,Z794⟩,⟨Z1770,(R (R Z5657 u38 38) u102 102),Z1770,Z1770⟩,⟨Z2743,Z6896,Z2743,Z2743⟩,⟨Z3719,(R Z7733 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4114,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1092,(R Z5186 u84 84),Z1092,Z1092⟩,⟨Z2105,Z5766,Z2105,Z2105⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7124 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4518 u38 38) u102 102) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5294,Z1235,Z1235⟩,⟨Z2401,Z6054,Z2401,Z2401⟩,⟨Z3339,Z7273,Z3339,Z3339⟩⟩,⟨⟨(R Z676 u30 30),(R Z4964 u91 91),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5498 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z6479 u44 44),Z2560,Z2560⟩,⟨Z3563,Z7547,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z843 65),(R Z5068 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1825 4),(R Z5678 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u62 Z2781 62),(R Z6936 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3764,(R (R Z7755 u28 28) u44 44),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,Z7822,(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5127 u38 38) u84 84) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1919 u102 102),(R (R Z5709 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2855 120),Z7039,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4172 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1124,Z5242,Z1124,Z1124⟩,⟨Z2186,(R Z5795 u107 107),Z2186,Z2186⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7163 u44 44),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),Z4646,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u93 Z1475 93),(R (R Z5445 u91 91) u107 107),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2437,Z6202,Z2437,Z2437⟩,⟨Z3425,(R Z7407 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),Z5001,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R (R Z5604 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u52 52),Z6602,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3632,Z7613,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,(R (R Z5148 u84 84) u107 107),Z956,Z956⟩,⟨(R u71 Z2007 71),(R (R Z5727 u38 38) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2914 120),Z7063,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4334 u91 91) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R (R Z5262 u38 38) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5824,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u126 Z3208 126),Z7203,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4910 u38 38) u84 84) u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1541 126),(R (R Z5464 u91 91) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6362 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3469,(R Z7464 u44 44),Z3469,Z3469⟩⟩,⟨⟨Z758,(R Z5023 u107 107),Z758,Z758⟩,⟨Z1740,Z5636,Z1740,Z1740⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6884,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3691,(R Z7692 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3903 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1054 93),(R Z5166 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u120 Z2062 120),(R (R Z5748 u38 38) u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7088,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z363 71),Z4474,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1204 u56 56),(R Z5280 u107 107),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨Z2336,Z5852,Z2336,Z2336⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7249 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u93 Z635 93),Z4931,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1582 93),(R Z5482 u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2521 57),Z6426,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3524,(R Z7522 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z804,Z5049,Z804,Z804⟩,⟨(R Z1788 u3 3),(R (R Z5662 u38 38) u102 102),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2755,Z6902,Z2755,Z2755⟩,⟨Z3735,(R Z7741 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4131 u84 84) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5210 u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2126 121),Z5772,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),(R Z7131 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4532 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5299,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2405,Z6078,Z2405,Z2405⟩,⟨Z3353,(R Z7287 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z680,(R Z4982 u107 107),Z680,Z680⟩,⟨Z1638,(R Z5505 u91 91),Z1638,Z1638⟩,⟨(R (R Z2581 u52 52) u58 58),Z6514,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3569,(R Z7561 u44 44),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5089 u84 84) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1847 116),Z5682,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 Z2807 126),Z6941,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3780,(R (R Z7765 u28 28) u44 44),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3835,(R Z7827 u44 44),(R u65 Z19 65)⟩,⟨(R Z915 u90 90),(R Z5131 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1923,(R (R Z5713 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u120 Z2859 120),(R Z7043 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4186 u84 84),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1128,Z5248,Z1128,Z1128⟩,⟨Z2204,(R Z5801 u107 107),Z2204,Z2204⟩,⟨Z3107,(R Z7184 u44 44),Z3107,Z3107⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4687,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u93 Z1484 93),(R Z5449 u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2449 u107 107),Z6222,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3437,(R Z7419 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5005 u38 38) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),Z5610,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2645 116),(R Z6615 u44 44),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3644,(R Z7633 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5152 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2016 71),(R (R Z5732 u38 38) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7072 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z334,(R Z4362 u91 91),Z334,Z334⟩,⟨(R u71 Z1167 71),(R (R Z5267 u38 38) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,Z5833,Z2295,Z2295⟩,⟨Z3231,Z7210,Z3231,Z3231⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z4914 u84 84),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1558,(R Z5468 u91 91),Z1558,Z1558⟩,⟨Z2498,Z6378,Z2498,Z2498⟩,⟨Z3495,Z7471,Z3495,Z3495⟩⟩,⟨⟨(R u12 Z770 12),Z5030,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1759 u102 102),Z5643,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6888,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3707,Z7707,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3939 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1067 93),(R Z5173 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u120 Z2076 120),(R Z5754 u107 107),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2953 121),(R Z7097 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4486,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1210,Z5285,Z1210,Z1210⟩,⟨(R (R Z2346 u110 110) u125 125),Z5859,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3321,(R Z7254 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z652,Z4936,Z652,Z652⟩,⟨(R u93 Z1594 93),(R Z5487 u91 91),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2535 121),(R Z6435 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,(R Z7526 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z808,(R Z5060 u84 84),Z808,Z808⟩,⟨(R Z1813 u107 107),Z5667,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2764,Z6912,Z2764,Z2764⟩,⟨Z3754,(R Z7745 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4147 u38 38) u84 84) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z5214 u91 91),Z1105,Z1105⟩,⟨Z2154,Z5778,Z2154,Z2154⟩,⟨(R u57 Z3029 57),(R Z7136 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4547 u38 38) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5306,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2411,Z6107,Z2411,Z2411⟩,⟨Z3373,Z7300,Z3373,Z3373⟩⟩,⟨⟨Z692,Z4986,Z692,Z692⟩,⟨Z1646,(R Z5589 u107 107),Z1646,Z1646⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6535 u28 28),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3575,(R Z7584 u44 44),Z3575,Z3575⟩⟩,⟨⟨Z859,(R (R Z5094 u84 84) u91 91),Z859,Z859⟩,⟨Z1855,Z5687,Z1855,Z1855⟩,⟨Z2825,(R Z6972 u28 28),Z2825,Z2825⟩,⟨Z3786,Z7777,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z922,Z922⟩,⟨(R u7 Z1986 7),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2866,(R Z7049 u44 44),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z321 71),Z4227,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),Z5252,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2213 u44 44),(R Z5806 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7191,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z491 u90 90),Z4706,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R (R (R Z5455 u38 38) u91 91) u102 102) u107 107),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2453 u107 107),(R Z6279 u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3445,(R Z7446 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5010 u38 38) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),(R Z5618 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R Z6639 u44 44),Z2658,Z2658⟩,⟨Z3651,(R Z7649 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3879,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5157 u84 84) u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u71 Z2022 71),(R (R Z5737 u38 38) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2940 57),Z7077,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4422,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),Z5271,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,Z5839,Z2310,Z2310⟩,⟨(R Z3235 u64 64),Z7220,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z599,(R Z4919 u84 84),Z599,Z599⟩,⟨Z1563,(R (R Z5473 u91 91) u107 107),Z1563,Z1563⟩,⟨(R Z2505 u128 128),Z6390,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3503,(R Z7491 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u12 Z777 12),Z5037,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1763 u102 102),(R (R Z5653 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2735,Z6892,Z2735,Z2735⟩,⟨Z3713,Z7717,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),(R (R Z4078 u38 38) u102 102),(R u12 (R u4 Z155 4) 12),(R u12 (R u4 Z155 4) 12)⟩,⟨Z1079,(R Z5179 u84 84),Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z5761,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z7107,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4506,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1223 120),Z5290,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2358 62),Z5871,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3328,Z7265,Z3328,Z3328⟩⟩,⟨⟨Z663,(R Z4958 u91 91),Z663,Z663⟩,⟨Z1614,(R Z5492 u91 91),Z1614,Z1614⟩,⟨(R u121 Z2544 121),(R Z6454 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3547,Z7532,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5064 u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),(R Z5673 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2770 u125 125),Z6924,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3759,(R (R Z7750 u28 28) u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4158 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1109,(R Z5218 u91 91),Z1109,Z1109⟩,⟨(R Z2161 u58 58),Z5784,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z3033 57),Z7147,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u26 Z446 26),Z4582,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R Z1364 u28 28),(R Z5431 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2418,(R Z6131 u28 28),Z2418,Z2418⟩,⟨Z3380,(R Z7354 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4991 u38 38) u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1656 u128 128),Z5594,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 Z2599 116),(R Z6546 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3611,(R Z7591 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z5098 u84 84) u91 91),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1866 u68 68),Z5696,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2840,(R (R Z6997 u28 28) u44 44),Z2840,Z2840⟩,⟨Z3803,(R Z7799 u44 44),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3820,(R Z7812 u44 44),(R u1 Z7 1)⟩,⟨Z887,(R Z5121 u84 84),Z887,Z887⟩,⟨Z1897,Z5703,Z1897,Z1897⟩,⟨(R u120 Z2852 120),(R Z7027 u44 44),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4167 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1119,(R Z5238 u107 107),Z1119,Z1119⟩,⟨Z2177,(R Z5791 u107 107),Z2177,Z2177⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7154 u44 44),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z4618 u107 107),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5438 u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2430,(R Z6195 u28 28),Z2430,Z2430⟩,⟨Z3388,Z7398,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),Z4996,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R (R Z5601 u38 38) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2629,(R Z6566 u28 28),Z2629,Z2629⟩,⟨Z3617,Z7605,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z941 u3 3),(R (R (R Z5144 u38 38) u84 84) u102 102),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u7 Z1995 7),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2908 120),Z7059,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4322 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5259 u38 38) u102 102) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2285,Z5821,Z2285,Z2285⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7197,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4906 u84 84) u91 91),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R (R Z5460 u38 38) u91 91) u102 102),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6350,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3454,(R Z7452 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z748 71),Z5019,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1732,Z5627,Z1732,Z1732⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6690 u44 44),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3670,(R Z7688 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,(R (R Z5163 u84 84) u107 107),Z1046,Z1046⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5743 u38 38) u102 102),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z2945 57),Z7084,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4450,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1193,(R Z5277 u107 107),Z1193,Z1193⟩,⟨Z2320,Z5846,Z2320,Z2320⟩,⟨(R (R Z3258 u125 125) u128 128),Z7243,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4926 u38 38) u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1577 u29 29),(R (R Z5479 u91 91) u107 107),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u57 Z2515 57),Z6419,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3517,Z7514,Z3517,Z3517⟩⟩,⟨⟨Z798,Z5043,Z798,Z798⟩,⟨Z1773,(R (R Z5658 u38 38) u102 102),Z1773,Z1773⟩,⟨Z2744,(R Z6897 u44 44),Z2744,Z2744⟩,⟨Z3721,(R Z7734 u28 28),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4122 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1095,(R Z5188 u84 84),Z1095,Z1095⟩,⟨(R u121 Z2115 121),Z5767,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7128 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4523 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5296,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2402,Z6058,Z2402,Z2402⟩,⟨Z3341,(R Z7274 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R Z677 u30 30),Z4979,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1633,(R Z5499 u91 91),Z1633,Z1633⟩,⟨Z2567,(R Z6494 u28 28),Z2567,Z2567⟩,⟨Z3564,(R Z7548 u44 44),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z845 65),(R Z5069 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),(R Z5679 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u62 Z2790 62),Z6937,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3775,(R (R Z7759 u28 28) u44 44),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R Z7823 u44 44),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5128 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1920 u102 102),(R (R Z5710 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 Z2856 120),Z7040,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4176 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1125,Z5243,Z1125,Z1125⟩,⟨(R Z2187 u110 110),(R Z5796 u107 107),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7164,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z460 26),Z4651,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u93 Z1476 93),(R Z5446 u91 91),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2441,Z6214,Z2441,Z2441⟩,⟨Z3427,Z7412,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5002 u38 38) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R (R Z5606 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2637 u52 52),Z6606,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3635,(R Z7614 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5149 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2010 71),(R (R Z5728 u38 38) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7064 u44 44),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4338 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R (R Z5263 u38 38) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5826,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z7204,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4911 u84 84),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u126 Z1542 126),(R Z5465 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2485,(R Z6363 u28 28),Z2485,Z2485⟩,⟨Z3470,Z7465,Z3470,Z3470⟩⟩,⟨⟨(R u12 Z759 12),(R Z5025 u107 107),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1746,Z5637,Z1746,Z1746⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6885,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3694,(R (R Z7693 u28 28) u44 44),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3927,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1058 93),(R Z5167 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u120 Z2064 120),(R (R Z5749 u38 38) u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2949 121),Z7090,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4478 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u56 56),(R Z5281 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5855,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3317,(R Z7250 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u93 Z641 93),Z4932,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1583 93),(R Z5483 u91 91),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u57 Z2522 57),Z6430,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3525,(R Z7523 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R Z805 u76 76),Z5052,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1790 u3 3),Z5664,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2757,Z6903,Z2757,Z2757⟩,⟨Z3737,(R Z7742 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4138 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u30 30),(R (R (R Z5211 u38 38) u91 91) u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2128 121),Z5774,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),(R Z7132 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4535 u38 38) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5301,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2406,Z6082,Z2406,Z2406⟩,⟨Z3357,(R Z7297 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z683,Z4983,Z683,Z683⟩,⟨Z1640,(R Z5508 u91 91),Z1640,Z1640⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6518 u44 44),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3570,(R Z7568 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5091 u38 38) u84 84) u91 91) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1849,Z5683,Z1849,Z1849⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6942 u44 44),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3782,Z7769,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R Z7829 u44 44),(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5134 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,(R (R Z5715 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u120 Z2860 120),Z7045,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4206,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,(R Z5249 u107 107),Z1129,Z1129⟩,⟨Z2207,(R Z5802 u107 107),Z2207,Z2207⟩,⟨(R u116 Z3117 116),Z7185,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z488 u76 76),Z4691,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 Z1485 93),(R Z5450 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2450 u107 107),Z6231,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3439,(R Z7440 u44 44),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5006 u38 38) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),Z5611,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2646 116),Z6626,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3645,Z7636,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3876,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z969 u91 91),(R Z5153 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2018 71),(R (R Z5733 u38 38) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7073,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4364 u91 91),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1169 71),(R Z5268 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2296,Z5834,Z2296,Z2296⟩,⟨(R Z3232 u64 64),(R Z7211 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z4915 u84 84),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1559,(R Z5469 u91 91),Z1559,Z1559⟩,⟨(R (R Z2501 u110 110) u128 128),Z6382,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3498,(R Z7479 u44 44),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z771 12),Z5032,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1760 u102 102),Z5646,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2719,Z6889,Z2719,Z2719⟩,⟨Z3708,(R Z7708 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4050 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,(R Z5176 u84 84),Z1072,Z1072⟩,⟨(R Z2078 u102 102),(R Z5755 u107 107),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2955 121),Z7100,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z386 u68 68),Z4490,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u120 Z1212 120),Z5286,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2347 u125 125),Z5862,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3323,(R Z7256 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z653,(R Z4953 u91 91),Z653,Z653⟩,⟨(R u93 Z1595 93),(R Z5488 u91 91),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2538 121),Z6438,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3534,(R (R Z7527 u28 28) u44 44),Z3534,Z3534⟩⟩,⟨⟨(R Z809 u76 76),(R Z5061 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1814,Z5668,Z1814,Z1814⟩,⟨(R Z2766 u125 125),(R Z6913 u44 44),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3756,(R Z7747 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z247,(R Z4150 u84 84),Z247,Z247⟩,⟨Z1106,(R Z5215 u91 91),Z1106,Z1106⟩,⟨(R (R Z2157 u44 44) u58 58),Z5779,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u57 Z3030 57),Z7138,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z436,(R (R Z4550 u38 38) u102 102),Z436,Z436⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5308,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2413,Z6114,Z2413,Z2413⟩,⟨Z3375,Z7302,Z3375,Z3375⟩⟩,⟨⟨Z695,Z4987,Z695,Z695⟩,⟨Z1649,Z5590,Z1649,Z1649⟩,⟨(R u116 Z2589 116),(R Z6538 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3579,(R Z7588 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z864,(R (R Z5095 u84 84) u91 91),Z864,Z864⟩,⟨(R u116 Z1856 116),Z5689,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2836,(R Z6982 u28 28),Z2836,Z2836⟩,⟨Z3787,(R Z7778 u44 44),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,(R (R (R Z5140 u38 38) u84 84) u102 102),Z926,Z926⟩,⟨(R u7 Z1987 7),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2869,Z7050,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z322 71),Z4230,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z5253,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2214 u44 44),(R Z5812 u107 107),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7192 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4715,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R (R Z5456 u38 38) u91 91) u102 102),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2454,Z6299,Z2454,Z2454⟩,⟨Z3446,(R Z7447 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5011 u38 38) u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1706,(R Z5619 u107 107),Z1706,Z1706⟩,⟨Z2665,Z6642,Z2665,Z2665⟩,⟨Z3656,(R Z7651 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u4 Z982 4),(R (R Z5158 u84 84) u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u71 Z2023 71),(R (R Z5738 u38 38) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),(R Z7078 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4427 u38 38) u102 102),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u71 Z1175 71),Z5272,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2313,Z5841,Z2313,Z2313⟩,⟨Z3254,Z7222,Z3254,Z3254⟩⟩,⟨⟨(R Z620 u29 29),(R Z4920 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1571,(R (R Z5474 u91 91) u107 107),Z1571,Z1571⟩,⟨(R (R Z2506 u110 110) u128 128),Z6406,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3505,Z7494,Z3505,Z3505⟩⟩,⟨⟨Z782,Z5038,Z782,Z782⟩,⟨(R Z1764 u102 102),(R (R (R Z5654 u38 38) u102 102) u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2738,Z6893,Z2738,Z2738⟩,⟨Z3715,(R Z7723 u44 44),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),(R (R Z4079 u38 38) u102 102),(R u12 (R u4 Z156 4) 12),(R u12 (R u4 Z156 4) 12)⟩,⟨Z1082,(R Z5181 u84 84),Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z5762,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2962 121),(R Z7108 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4510,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1224 120),Z5291,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2360 62),(R Z5939 u44 44),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3331,Z7267,Z3331,Z3331⟩⟩,⟨⟨Z667,(R Z4959 u91 91),Z667,Z667⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5494 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z6455 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3548,Z7536,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z817 1),(R Z5065 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,(R Z5674 u107 107),Z1818,Z1818⟩,⟨(R Z2771 u125 125),Z6925,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3760,(R Z7751 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z287,(R Z4159 u84 84),Z287,Z287⟩,⟨Z1110,(R Z5220 u91 91),Z1110,Z1110⟩,⟨(R (R Z2162 u44 44) u58 58),Z5785,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u57 Z3034 57),(R Z7148 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u26 Z450 26),Z4586,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1365 u28 28),(R (R (R Z5432 u38 38) u91 91) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2423,(R Z6155 u44 44),Z2423,Z2423⟩,⟨Z3382,(R Z7355 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z703 u110 110),Z4992,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1657 u128 128),Z5596,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2602 116),(R Z6550 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3613,(R Z7592 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z877,(R (R Z5100 u84 84) u91 91),Z877,Z877⟩,⟨Z1871,Z5697,Z1871,Z1871⟩,⟨(R Z2848 u56 56),(R Z7000 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3805,Z7800,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3821,(R Z7814 u44 44),(R u1 Z12 1)⟩,⟨Z897,(R Z5125 u84 84),Z897,Z897⟩,⟨Z1911,Z5707,Z1911,Z1911⟩,⟨(R u120 Z2853 120),Z7037,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4168 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1121,Z5239,Z1121,Z1121⟩,⟨(R Z2183 u110 110),(R Z5792 u107 107),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3071,Z7155,Z3071,Z3071⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4630,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5442 u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2431,Z6198,Z2431,Z2431⟩,⟨Z3390,Z7400,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z713 7),Z4998,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1668 1),(R (R Z5602 u38 38) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2632,(R Z6586 u44 44),Z2632,Z2632⟩,⟨Z3619,Z7607,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z942 u3 3),(R (R (R Z5146 u38 38) u84 84) u102 102),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u7 Z1996 7),(R (R Z5725 u38 38) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7060,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4326 u38 38) u91 91) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R (R Z5260 u38 38) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2289 u107 107),Z5822,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u126 Z3204 126),(R Z7198 u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4908 u84 84),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R (R Z5462 u38 38) u91 91) u102 102),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2478 u64 64),Z6354,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3456,Z7461,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z749 71),Z5020,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1734 u38 38),Z5630,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6698 u44 44),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3689,(R Z7690 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1051 93),(R (R Z5164 u84 84) u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z5745 u38 38) u102 102),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z2946 57),(R Z7085 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4462,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1196,(R Z5278 u107 107),Z1196,Z1196⟩,⟨Z2332,Z5848,Z2332,Z2332⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7244 u44 44),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u93 Z631 93),Z4927,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1579 u29 29),(R (R Z5480 u91 91) u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u57 Z2516 57),Z6422,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3519,Z7515,Z3519,Z3519⟩⟩,⟨⟨Z799,Z5045,Z799,Z799⟩,⟨Z1779,(R (R Z5659 u38 38) u102 102),Z1779,Z1779⟩,⟨Z2745,Z6898,Z2745,Z2745⟩,⟨Z3722,(R Z7735 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4123 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5192 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2117 121),Z5768,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7129 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4526 u38 38) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5297,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2403,(R Z6062 u28 28),Z2403,Z2403⟩,⟨Z3351,Z7275,Z3351,Z3351⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4980 u38 38) u102 102),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1634,(R Z5502 u91 91),Z1634,Z1634⟩,⟨Z2570,Z6506,Z2570,Z2570⟩,⟨Z3566,Z7549,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z847 65),(R Z5071 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5680,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6938,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3776,(R Z7760 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,Z7824,(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R (R Z5129 u84 84) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1921 u102 102),(R (R Z5711 u38 38) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u120 Z2857 120),Z7041,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4182 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1126,Z5245,Z1126,Z1126⟩,⟨(R Z2188 u110 110),(R Z5798 u107 107),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7167 u44 44),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z473,Z4659,Z473,Z473⟩,⟨(R u93 Z1479 93),(R Z5447 u91 91),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2443,(R Z6218 u44 44),Z2443,Z2443⟩,⟨Z3428,(R Z7413 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5003 u38 38) u102 102) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R (R Z5607 u38 38) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2642 116),Z6610,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3641,(R Z7623 u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R Z5150 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2012 71),(R (R Z5730 u38 38) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7065,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4346 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R (R Z5264 u38 38) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5827,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3211,(R Z7205 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4912 u84 84) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u126 Z1546 126),(R Z5466 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2487,Z6370,Z2487,Z2487⟩,⟨Z3472,Z7469,Z3472,Z3472⟩⟩,⟨⟨Z761,(R Z5027 u107 107),Z761,Z761⟩,⟨Z1753,Z5639,Z1753,Z1753⟩,⟨(R u116 Z2706 116),Z6886,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3696,(R Z7696 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3931 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1060 93),(R Z5168 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u120 Z2073 120),(R (R Z5752 u38 38) u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2951 121),(R Z7091 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4483,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1206 u56 56),(R Z5283 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5856,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3318,(R Z7252 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u93 Z644 93),Z4933,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1588,(R Z5484 u91 91),Z1588,Z1588⟩,⟨(R u57 Z2524 57),Z6431,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3527,(R Z7524 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R Z806 u76 76),Z5053,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1791 u3 3),Z5665,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2758,Z6905,Z2758,Z2758⟩,⟨Z3738,(R Z7743 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4142 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z5212 u91 91),Z1103,Z1103⟩,⟨Z2136,Z5775,Z2136,Z2136⟩,⟨(R u57 Z3021 57),(R (R Z7133 u28 28) u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4539 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5302,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2407,(R Z6086 u44 44),Z2407,Z2407⟩,⟨Z3359,Z7298,Z3359,Z3359⟩⟩,⟨⟨Z689,Z4984,Z689,Z689⟩,⟨Z1643,(R (R Z5587 u38 38) u102 102),Z1643,Z1643⟩,⟨(R (R Z2584 u52 52) u58 58),Z6522,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3572,(R Z7578 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5092 u84 84) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1850 116),Z5685,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6949 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3783,Z7771,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,Z7831,(R u65 Z21 65)⟩,⟨Z919,(R Z5136 u84 84),Z919,Z919⟩,⟨(R u7 Z1981 7),(R (R Z5716 u38 38) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2862,Z7046,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z319 71),Z4207,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),Z5250,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2210 u44 44),(R Z5803 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3120 u128 128),Z7188,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4702,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 Z1487 93),(R Z5452 u91 91),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2451,(R Z6254 u28 28),Z2451,Z2451⟩,⟨Z3441,(R Z7444 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5007 u38 38) u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),Z5613,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2647 116),Z6634,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3647,(R Z7645 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3877,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z971,(R Z5155 u84 84),Z971,Z971⟩,⟨(R u71 Z2019 71),(R (R Z5734 u38 38) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2938 57),Z7074,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4366 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),Z5269,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2300,Z5837,Z2300,Z2300⟩,⟨(R Z3233 u64 64),Z7212,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R Z4916 u84 84),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1560,(R Z5471 u91 91),Z1560,Z1560⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6386 u44 44),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3500,(R Z7483 u44 44),Z3500,Z3500⟩⟩,⟨⟨Z774,Z5034,Z774,Z774⟩,⟨(R Z1761 u102 102),Z5648,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2731,Z6890,Z2731,Z2731⟩,⟨Z3710,Z7713,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4062 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z5177 u84 84),Z1076,Z1076⟩,⟨Z2083,(R Z5757 u107 107),Z2083,Z2083⟩,⟨(R u121 Z2956 121),Z7102,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,Z4494,Z387,Z387⟩,⟨(R u120 Z1217 120),Z5287,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 Z2351 62),Z5864,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3325,(R Z7261 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z654,(R (R (R Z4955 u38 38) u91 91) u102 102),Z654,Z654⟩,⟨(R Z1604 u91 91),(R Z5489 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u121 Z2541 121),Z6447,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,(R Z7528 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5062 u38 38) u84 84) u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1815 u107 107),Z5670,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2767 u125 125),(R Z6922 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3757,(R Z7748 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z268,(R Z4151 u84 84),Z268,Z268⟩,⟨Z1107,(R Z5216 u91 91),Z1107,Z1107⟩,⟨(R (R Z2159 u44 44) u58 58),Z5781,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u57 Z3031 57),(R Z7141 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z440,(R Z4554 u107 107),Z440,Z440⟩,⟨Z1358,Z5309,Z1358,Z1358⟩,⟨Z2415,Z6115,Z2415,Z2415⟩,⟨Z3376,(R Z7303 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R Z700 u110 110),Z4989,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1654 u128 128),Z5591,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2590 116),(R Z6542 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3609,(R Z7589 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u26 Z869 26),(R (R Z5096 u84 84) u91 91),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u116 Z1858 116),Z5692,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2838,(R Z6994 u28 28),Z2838,Z2838⟩,⟨Z3789,Z7781,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R (R (R Z5141 u38 38) u84 84) u102 102),Z935,Z935⟩,⟨(R u7 Z1990 7),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2877,Z7052,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z324 71),Z4239,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),Z5254,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2279,(R Z5816 u107 107),Z2279,Z2279⟩,⟨(R u62 Z3181 62),Z7193,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u12 Z497 12),Z4716,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R (R Z5457 u38 38) u91 91) u102 102),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2458,(R Z6310 u28 28),Z2458,Z2458⟩,⟨Z3447,(R Z7448 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z742 71),Z5013,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,(R Z5620 u107 107),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6658 u44 44),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3661,Z7660,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5159 u84 84) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2024,(R (R Z5739 u38 38) u102 102),Z2024,Z2024⟩,⟨(R u57 Z2942 57),Z7079,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4428 u38 38) u102 102),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1177,Z5273,Z1177,Z1177⟩,⟨Z2316,Z5842,Z2316,Z2316⟩,⟨Z3255,(R Z7223 u44 44),Z3255,Z3255⟩⟩,⟨⟨Z621,(R Z4922 u91 91),Z621,Z621⟩,⟨Z1572,(R (R Z5475 u91 91) u107 107),Z1572,Z1572⟩,⟨Z2507,(R Z6410 u28 28),Z2507,Z2507⟩,⟨Z3506,(R Z7497 u44 44),Z3506,Z3506⟩⟩,⟨⟨Z787,Z5040,Z787,Z787⟩,⟨Z1765,(R (R Z5655 u38 38) u102 102),Z1765,Z1765⟩,⟨Z2740,Z6894,Z2740,Z2740⟩,⟨Z3716,(R Z7727 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),Z4082,(R u12 (R u4 Z159 4) 12),(R u12 (R u4 Z159 4) 12)⟩,⟨Z1088,(R Z5182 u84 84),Z1088,Z1088⟩,⟨(R u57 Z2097 57),Z5763,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2963 121),(R Z7118 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4514 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1228 120),Z5292,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u62 Z2364 62),Z6030,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3333,(R Z7268 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R Z673 u30 30),(R Z4960 u91 91),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5495 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z6462,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3550,(R Z7542 u44 44),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z823 1),(R Z5066 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,(R Z5675 u107 107),Z1819,Z1819⟩,⟨Z2772,Z6927,Z2772,Z2772⟩,⟨Z3762,(R Z7753 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z294,(R Z4162 u84 84),Z294,Z294⟩,⟨Z1113,(R Z5221 u91 91),Z1113,Z1113⟩,⟨Z2164,Z5788,Z2164,Z2164⟩,⟨(R u121 Z3045 121),Z7149,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z451 12),(R Z4590 u107 107),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5434 u91 91) u107 107),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2425,Z6183,Z2425,Z2425⟩,⟨Z3384,(R Z7357 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z704 u110 110),(R Z4993 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1658 u128 128),(R (R Z5598 u38 38) u102 102),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2605,(R (R Z6554 u28 28) u44 44),Z2605,Z2605⟩,⟨Z3614,(R (R Z7593 u28 28) u44 44),Z3614,Z3614⟩⟩,⟨⟨(R u26 Z879 26),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1893 u38 38),Z5698,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2849 u56 56),Z7009,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3806,Z7802,Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35819 ok35819)
