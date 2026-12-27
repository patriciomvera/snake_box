import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s35280 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178841) (lf 7453232280287582666764) (lf 57349)) (node (lf 15235113123) (lf 136348770959460) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 136347495727156) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032805) (lf 137999044444186) (lf 8121032805) (lf 8121032805))) (node (node (lf 900799099506311300) (lf 3473789) (lf 81369766608916) (lf 900799099506311300)) (node (lf 1351106279510409228) (lf 109958276907032) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707854109071898132620) (lf 9150620990736868098106) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056403) (lf 16443179056) (lf 2056403) (lf 2056403))) (node (node (lf 1712273) (lf 837764092583575563) (lf 855774093315014692) (lf 1712273)) (node (lf 101717107957927) (lf 954848890023739420) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364932) (lf 116555346903124) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249018049) (lf 1130534362313244752) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043618171440365453450) (lf 900822184887795723) (lf 12348751920) (lf 8043618171440365453450)) (node (lf 864796144299327662) (lf 9150593961442522431532) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101321375) (lf 1130531058946473992) (lf 15101321375) (lf 15101321375)) (node (lf 3244331) (lf 855758700152225800) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138823) (lf 3440993) (lf 675621311187435540) (lf 1138823)) (node (lf 1368103) (lf 85768618082328) (lf 1368103) (lf 1368103)) (node (lf 127557309112516) (lf 7527172402059630149686) (lf 127557309112516) (lf 127557309112516)) (node (lf 1630363545428901930) (lf 134702523777060) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81000833945388945089052676) (lf 9060122648) (lf 7674593214670058078230) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 123152013983768) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 8486484164185122619456) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 134706147213360) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 1116987274648551468) (lf 1071957877390688292) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 94564711301164) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 9150621011627589025888) (lf 66526426865737) (lf 66526426865737)) (node (lf 3383707) (lf 828743704423596040) (lf 3383707) (lf 3383707))) (node (node (lf 14832345237) (lf 1116994971498381370) (lf 130849266401328) (lf 14832345237)) (node (lf 17248559289) (lf 1116992771199516724) (lf 17248559289) (lf 17248559289)) (node (lf 17248821457) (lf 134699570216972) (lf 17248821457) (lf 17248821457)) (node (lf 3424567) (lf 855758701897170952) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3359083) (lf 738671707447132180) (lf 1409392645)) (node (lf 7046832167) (lf 100059182432280) (lf 7046832167) (lf 7046832167)) (node (lf 8043708269824413548682) (lf 9150593966940080570422) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407076245678) (lf 137999849750566) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385035) (lf 9328951320) (lf 6272631660065350516762) (lf 385035)) (node (lf 4362477615) (lf 864776894657495068) (lf 4362477615) (lf 4362477615)) (node (lf 123709085524113) (lf 9150539933640156676168) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956185273) (lf 138001460543550) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237015) (lf 123154631229492) (lf 882806693175001126) (lf 1237015)) (node (lf 105015911276715) (lf 837764095804915756) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224209946) (lf 1103463281693196296) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293455) (lf 675614716802023432) (lf 3293455) (lf 3293455))) (node (node (lf 10671579287) (lf 1117002668079775816) (lf 1044946176573243466) (lf 10671579287)) (node (lf 55530505183301) (lf 1035933474257109044) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 134700106907668) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473729) (lf 8781695088973470040072) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7231862348606289805445) (lf 3424627) (lf 882786895388868628) (lf 7231862348606289805445)) (node (lf 102816082665643) (lf 100062672109592) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 8043699252721969889338) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 1103509463195516966) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 954848891969896476) (lf 8781587012478017601562) (lf 1433759)) (node (lf 12550856883) (lf 9150422815860589019164) (lf 12550856883) (lf 12550856883)) (node (lf 1794259) (lf 8486484170782192386124) (lf 1794259) (lf 1794259)) (node (lf 2105533) (lf 134704133701702) (lf 2105533) (lf 2105533))) (node (node (lf 1269787) (lf 918834384642424843) (lf 8781695105466144456742) (lf 1269787)) (node (lf 1564735) (lf 918828888695078956) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 138001058430984) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 8560027915313891016712) (lf 3244315) (lf 3244315))) (node (node (lf 1008911880251736208) (lf 119853479051275) (lf 1071964470836396100) (lf 1008911880251736208)) (node (lf 954875284410613892) (lf 981901273039798324) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1108013067185963174) (lf 134700241125398) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3195211) (lf 8781316788803793485836) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548869) (lf 3359067) (lf 101164465389580) (lf 548869)) (node (lf 6778298403) (lf 1117019160754192486) (lf 6778298403) (lf 6778298403)) (node (lf 44535120437257) (lf 7084387493895012302902) (lf 44535120437257) (lf 44535120437257)) (node (lf 860233) (lf 137999044624410) (lf 860233) (lf 860233))) (node (node (lf 221195) (lf 3383707) (lf 936830092259754004) (lf 221195)) (node (lf 130303739076749) (lf 112156897542168) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 900825485704495168) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 134703328297008) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 864785695783780396) (lf 936838887815643172) (lf 1812127763)) (node (lf 101717107859607) (lf 1035913683048103964) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653250196) (lf 1117009263874359380) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3195139) (lf 1130534363252768862) (lf 3195139) (lf 3195139))) (node (node (lf 1279038238836817932) (lf 954865384912748602) (lf 104459510726704) (lf 1279038238836817932)) (node (lf 860289795624386718) (lf 1035922479409578028) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843297) (lf 1130484879725854732) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 936823494652854280) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3539297) (lf 675621313871790100) (lf 1204363)) (node (lf 127005338427555) (lf 94561490010136) (lf 127005338427555) (lf 127005338427555)) (node (lf 127557309112456) (lf 9150503894947532996662) (lf 127557309112456) (lf 127557309112456)) (node (lf 1957999) (lf 134701180829732) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 102263641554968) (lf 765694405930991638) (lf 112711552868493)) (node (lf 7449468967) (lf 136347495727128) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 1008911876761583680) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 16443179078) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801155093) (lf 102263909990452) (lf 1071946878650351652) (lf 46732801155093)) (node (lf 12886417590) (lf 6863008545114027376684) (lf 12886417590) (lf 12886417590)) (node (lf 53332287234073) (lf 136347495776356) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260681) (lf 666607517547266056) (lf 3260681) (lf 3260681))) (node (node (lf 8117414155484147122316) (lf 981890277923356679) (lf 104465953390654) (lf 8117414155484147122316)) (node (lf 5033730115) (lf 981886979388424244) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 137998105247756) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 8560172030501967134728) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3506539) (lf 747678905225494548) (lf 4630683653)) (node (lf 7046733833) (lf 112155286732824) (lf 7046733833) (lf 7046733833)) (node (lf 981897982089117834) (lf 9150620988537844842550) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449944145) (lf 1130507971215212582) (lf 7449944145) (lf 7449944145))) (node (node (lf 81605370723245044590002182) (lf 9329000472) (lf 7674611231267590848538) (lf 81605370723245044590002182)) (node (lf 4362477613) (lf 85768618278940) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322190992) (lf 9150566955237920948296) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1121531563521933496) (lf 1130525565012131902) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10256632915856673923078) (lf 126452897726516) (lf 101166210547750) (lf 10256632915856673923078)) (node (lf 9224227824150620029098) (lf 8043645201829859950636) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245066955) (lf 1103466580228128776) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 693629112627183624) (lf 3227925) (lf 3227925))) (node (node (lf 14966579351) (lf 981901276059746388) (lf 1071978769453793374) (lf 14966579351)) (node (lf 97926681115941660810297348) (lf 954873077803057204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798886) (lf 1130507970007253012) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178821) (lf 6124985642184786214924) (lf 3178821) (lf 3178821)))) (node (node (node (lf 319495) (lf 3408249) (lf 855785094202769428) (lf 319495)) (node (lf 783720904639398026) (lf 981886979388424216) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793849485) (lf 8043735281518988918842) (lf 121509793849485) (lf 121509793849485)) (node (lf 679987) (lf 138000118186026) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 1008892084880637963) (lf 7010510435711887654948) (lf 1187857)) (node (lf 12550824083) (lf 864776897073512476) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 9150593979034708475980) (lf 14698569875) (lf 14698569875)) (node (lf 1941725) (lf 134705744511046) (lf 1941725) (lf 1941725))) (node (node (lf 85232590831888008332066826) (lf 981884783653765174) (lf 93464394334250) (lf 85232590831888008332066826)) (node (lf 4362592287) (lf 8265096202707324796972) (lf 4362592287) (lf 4362592287)) (node (lf 14832803997) (lf 1130511267736879112) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 7010510420318724866056) (lf 3440925) (lf 3440925))) (node (node (lf 2885984291) (lf 1117012563684425818) (lf 122052099637318) (lf 2885984291)) (node (lf 12027736542807803314182) (lf 116555346772020) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274597) (lf 1130507970141470742) (lf 7047274597) (lf 7047274597)) (node (lf 3457357) (lf 6051225687487578062860) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 855760900920426508) (lf 548883)) (node (lf 6778429477) (lf 774704900767711256) (lf 6778429477) (lf 6778429477)) (node (lf 48933703852041) (lf 8043618185729653817398) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638249672) (lf 137999044771866) (lf 15638249672) (lf 15638249672))) (node (node (lf 1269899) (lf 3506559) (lf 6272586621870053474326) (lf 1269899)) (node (lf 1062952877763674252) (lf 116554944118808) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5302214727) (lf 918839884214009920) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 134703730999344) (lf 958565) (lf 958565))) (node (node (lf 10403094675) (lf 954857688331354156) (lf 1071946878650023972) (lf 10403094675)) (node (lf 100617327796375) (lf 819749693805723692) (lf 100617327796375) (lf 100617327796375)) (node (lf 14899888278) (lf 119853881786458) (lf 14899888278) (lf 14899888278)) (node (lf 3260675) (lf 6272523563778688778248) (lf 3260675) (lf 3260675))) (node (node (lf 156132597465100) (lf 1008908580441292858) (lf 5906153520) (lf 156132597465100)) (node (lf 175926223028272) (lf 864791188308672564) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556818512) (lf 1103473177566429196) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375413) (lf 1071931485487235080) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3457381) (lf 828747003763834900) (lf 1597587)) (node (lf 1035923583015338118) (lf 900814488306286616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979607107) (lf 954863183674900534) (lf 58829979607107) (lf 58829979607107)) (node (lf 909415) (lf 1130517866685792292) (lf 909415) (lf 909415))) (node (node (lf 112711552966797) (lf 109960223064088) (lf 101165136805910) (lf 112711552966797)) (node (lf 16040452267) (lf 774704901304713244) (lf 16040452267) (lf 16040452267)) (node (lf 6510223433) (lf 1116998268758032448) (lf 6510223433) (lf 6510223433)) (node (lf 16577781943) (lf 138002669437008) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670547) (lf 112155286732807) (lf 101166210220070) (lf 117108525670547)) (node (lf 136352328261814) (lf 8043600165833586163756) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691900403601361141784) (lf 137999045009434) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3244301) (lf 6272568599774962565128) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 105562445217856) (lf 936856486981271620) (lf 6375596059)) (node (lf 13624713411) (lf 102261695397940) (lf 13624713411) (lf 13624713411)) (node (lf 126459072495778) (lf 1103464382010146836) (lf 126459072495778) (lf 126459072495778)) (node (lf 3211583) (lf 1044909887320539144) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074084997) (lf 3408241) (lf 747678906701889556) (lf 11074084997)) (node (lf 1333122667527831560) (lf 6711312408) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 42336231399437) (lf 8043645209526441345082) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317522337872) (lf 137999849930790) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1433745) (lf 85770967089180) (lf 882806692369694746) (lf 1433745)) (node (lf 1466419) (lf 6863008536317934354460) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 1117002666804543560) (lf 6107603027) (lf 6107603027)) (node (lf 3113076) (lf 138001863196740) (lf 3113076) (lf 3113076))) (node (node (lf 12282224791) (lf 9329000500) (lf 7674728331454972461094) (lf 12282224791)) (node (lf 9224227823600260169882) (lf 864785693569187884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 1103473177297993736) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227927) (lf 6272631650169745866760) (lf 3227927) (lf 3227927))) (node (node (lf 15101075615) (lf 116557561495636) (lf 936856480001867844) (lf 15101075615)) (node (lf 117111747322053) (lf 109958276907060) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805726957799) (lf 1103509461987557396) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211591) (lf 7010429357724455305228) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 3506553) (lf 101165002588180) (lf 1368199)) (node (lf 1417261) (lf 981890277923356696) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 9150539925943575281722) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007267) (lf 138000118366250) (lf 2007267) (lf 2007267))) (node (node (lf 3288473609) (lf 85769020735499) (lf 8560036937906308562980) (lf 3288473609)) (node (lf 11363716796102272647188) (lf 900805694092541980) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48933972254741) (lf 1117004865827848268) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986864191) (lf 138002265997386) (lf 7986864191) (lf 7986864191))) (node (node (lf 120407194837147) (lf 100064618643510) (lf 999900283755282474) (lf 120407194837147)) (node (lf 4228309023) (lf 9150539918246993887276) (lf 4228309023) (lf 4228309023)) (node (lf 6510338139) (lf 1130514566271811592) (lf 6510338139) (lf 6510338139)) (node (lf 3227943) (lf 8191102041038283653128) (lf 3227943) (lf 3227943))) (node (node (lf 11208532131) (lf 123154631311456) (lf 1071971067906162768) (lf 11208532131)) (node (lf 44535120453701) (lf 119853881704500) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274569) (lf 1130517865746268182) (lf 7047274569) (lf 7047274569)) (node (lf 3244369) (lf 7010456379322219577356) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 5682272796012252938260) (lf 1138821)) (node (lf 94569074278532) (lf 864776894657298456) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035269) (lf 8043645207327418089526) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030076604459) (lf 1130494776941264932) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 24740957921293) (lf 85771235328024) (lf 738672805482364950) (lf 24740957921293)) (node (lf 3288719403) (lf 1008926169741606936) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 954868681233039424) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 16442392624) (lf 2007253) (lf 2007253))) (node (node (lf 12013723795) (lf 94567060504620) (lf 936849888569327652) (lf 12013723795)) (node (lf 135801968320663) (lf 918828887084269612) (lf 135801968320663) (lf 135801968320663)) (node (lf 135254830104726) (lf 1117012562409242714) (lf 135254830104726) (lf 135254830104726)) (node (lf 3449251) (lf 5682263782215928414216) (lf 3449251) (lf 3449251))) (node (node (lf 86322065875085) (lf 102263641948218) (lf 114355115524144) (lf 86322065875085)) (node (lf 12953575609) (lf 981884780365135924) (lf 12953575609) (lf 12953575609)) (node (lf 141302345490641) (lf 137998104920076) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506485) (lf 936849886690279432) (lf 3506485) (lf 3506485)))) (node (node (node (lf 872488965) (lf 3408231) (lf 738671705970737172) (lf 872488965)) (node (lf 3288653861) (lf 1008900880973791256) (lf 3288653861) (lf 3288653861)) (node (lf 113813212455107) (lf 981884781439172662) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449960551) (lf 1103512761596231716) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046286980976582794) (lf 119855827861528) (lf 909809594007109654) (lf 7527046286980976582794)) (node (lf 1071961176664260774) (lf 774704904525938716) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709085573321) (lf 9150503904843137646664) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264583272) (lf 138004280049768) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 116558702747794) (lf 116557561364532) (lf 999890383049981990) (lf 116558702747794)) (node (lf 1414164371814629418) (lf 9150404810258172526636) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909840411) (lf 138002266234954) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 7231799291609604079624) (lf 3162383) (lf 3162383))) (node (node (lf 1302683) (lf 109960223293512) (lf 12348751942) (lf 1302683)) (node (lf 15235375299) (lf 954868679756480564) (lf 15235375299) (lf 15235375299)) (node (lf 13134604253569890156580) (lf 1130493676355878932) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3350935) (lf 8560226073697495678984) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3506545) (lf 765693303735009300) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 954863182198259736) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495237412451287052) (lf 9150449853951027707962) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974965) (lf 1130517866820010022) (lf 974965) (lf 974965))) (node (node (lf 1695883) (lf 837755296490422283) (lf 7674701303260138422298) (lf 1695883)) (node (lf 3557187603) (lf 7084387479601361141788) (lf 3557187603) (lf 3557187603)) (node (lf 1745107) (lf 8265096220299510841420) (lf 1745107) (lf 1745107)) (node (lf 2056381) (lf 1103509465208782916) (lf 2056381) (lf 2056381))) (node (node (lf 48929945346057) (lf 837769595309211702) (lf 999890383050162214) (lf 48929945346057)) (node (lf 12953559213) (lf 900814490185564204) (lf 12953559213) (lf 12953559213)) (node (lf 15101305051) (lf 74774642819080) (lf 15101305051) (lf 15101305051)) (node (lf 3490073) (lf 738665110377365512) (lf 3490073) (lf 3490073))) (node (node (lf 15101075601) (lf 1117009264881107028) (lf 1071964470836248644) (lf 15101075601)) (node (lf 954875284611965122) (lf 112156897542196) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 135805726941351) (lf 1103472078725873686) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342663) (lf 7674512144379207122956) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4899151881) (lf 3375485) (lf 7453367392674450538516) (lf 4899151881)) (node (lf 26941055082509) (lf 918844280247222296) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1008908577824047162) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 1130525563669954602) (lf 2023651) (lf 2023651))) (node (node (lf 1187981) (lf 94561490010123) (lf 7231889378995314442276) (lf 1187981)) (node (lf 11437512784544503578662) (lf 8043735265026314502172) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544308434414017740820) (lf 9150566961834990714964) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 210014640652350) (lf 134704133767248) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 120409073868947) (lf 100064887128118) (lf 107764488110128) (lf 120409073868947)) (node (lf 106115691405471) (lf 981879283881033772) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913153249393756454942) (lf 137997836812296) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3424553) (lf 765686708141637640) (lf 3424553) (lf 3424553))) (node (node (lf 11476983971) (lf 126450683117579) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 123152416636980) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121032805) (lf 1130493676758532122) (lf 8121032805) (lf 8121032805)) (node (lf 3424597) (lf 8781343810401557757964) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90117) (lf 3227993) (lf 828755799320117260) (lf 90117)) (node (lf 8338730055520019054755) (lf 126450951569419) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 126450951569460) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258185) (lf 138001058578458) (lf 7047258185) (lf 7047258185))) (node (node (lf 109960827576454) (lf 3506557) (lf 999880487445512212) (lf 109960827576454)) (node (lf 95119232770189) (lf 1117002666804314136) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 8043681241621995257920) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 16845832240) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 837764098019508268) (lf 882795691481890852) (lf 1204243)) (node (lf 101717107957911) (lf 9150539909450900865052) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364884) (lf 1117009263874310228) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17248821441) (lf 134705744511064) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043618172539877081226) (lf 918836583665713163) (lf 122058139484208) (lf 8043618172539877081226)) (node (lf 864796144299327646) (lf 1035922479141126188) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14967070927) (lf 1103512759717183496) (lf 14967070927) (lf 14967070927)) (node (lf 3260715) (lf 882780298319101960) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204359) (lf 3473761) (lf 828744804740546580) (lf 1204359)) (node (lf 6912532515) (lf 1035913683047514136) (lf 6912532515) (lf 6912532515)) (node (lf 114362699776136) (lf 900819987743703094) (lf 114362699776136) (lf 114362699776136)) (node (lf 1630361895557480490) (lf 138001058660388) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000834017446539126980612) (lf 9328558104) (lf 747680007421476886) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 1117015860944044056) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 981890278997311552) (lf 14966972619) (lf 14966972619)) (node (lf 974951) (lf 138004682096688) (lf 974951) (lf 974951))) (node (node (lf 1220629) (lf 1116987274916986924) (lf 936838888352776228) (lf 1220629)) (node (lf 9076653869361651826838) (lf 1035922479140732972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 1117015860944126048) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178761) (lf 7010429355525432049672) (lf 3178761) (lf 3178761))) (node (node (lf 12684861581) (lf 900825487650652224) (lf 1071984262045827120) (lf 12684861581)) (node (lf 1153027620231151800) (lf 864793387331960884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 137998105100300) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522871) (lf 882780298453483528) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 3391851) (lf 7674584206371291693076) (lf 2483134469)) (node (lf 7046750217) (lf 102258474123288) (lf 7046750217) (lf 7046750217)) (node (lf 927853687049044106) (lf 1035927976699265078) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040706222) (lf 101166210785318) (lf 16040706222) (lf 16040706222))) (node (node (lf 647179) (lf 126452897726488) (lf 738675004505620506) (lf 647179)) (node (lf 4362477613) (lf 900805692213329948) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322191048) (lf 8265123239698251857992) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058410315284712) (lf 1130514569895690302) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 84022336846697872777953286) (lf 9060515892) (lf 101166210400294) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 9150422824656682041388) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558295504352788506) (lf 1130484879457419272) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326223) (lf 8781325793804024987656) (lf 3326223) (lf 3326223))) (node (node (lf 12819095707) (lf 981896874993221643) (lf 114361558040656) (lf 12819095707)) (node (lf 55531042054213) (lf 105560230330420) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 137998641790996) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506497) (lf 5534689831825006821388) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3473779) (lf 909808493555744788) (lf 1105927)) (node (lf 102815948431523) (lf 1116992771199516696) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849541) (lf 918836585276473402) (lf 121509793849541) (lf 121509793849541)) (node (lf 974899) (lf 1103512761730449446) (lf 974899) (lf 974899))) (node (node (lf 1695903) (lf 954848888546885643) (lf 6272640672762163413028) (lf 1695903)) (node (lf 12282388643) (lf 7379562406379015110684) (lf 12282388643) (lf 12282388643)) (node (lf 1728707) (lf 981896876067078220) (lf 1728707) (lf 1728707)) (node (lf 2007277) (lf 138002668585030) (lf 2007277) (lf 2007277))) (node (node (lf 50031738724379) (lf 954863185621057590) (lf 101166478655530) (lf 50031738724379)) (node (lf 35738356244535) (lf 918828889097732140) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 1103486371437723656) (lf 15101305037) (lf 15101305037)) (node (lf 3277083) (lf 8781388844198808289288) (lf 3277083) (lf 3277083))) (node (node (lf 123158188507280) (lf 1035947770123173978) (lf 114355115524166) (lf 123158188507280)) (node (lf 954875284611965060) (lf 1008922871206674484) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1108016365787996326) (lf 137998776008726) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3244363) (lf 6051207673089068548108) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 76971719917580) (lf 155659)) (node (lf 3557138469) (lf 136348502524010) (lf 3557138469) (lf 3557138469)) (node (lf 48933166948361) (lf 7379535399074901999670) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835915977) (lf 909811794976522266) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 352267) (lf 3408255) (lf 8560226080294565445652) (lf 352267)) (node (lf 846771849111306380) (lf 1117004865827602456) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465223) (lf 9150485886046581620800) (lf 5436465223) (lf 5436465223)) (node (lf 9224480056518695862450) (lf 138001863180336) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3422773267) (lf 900814492802809900) (lf 90165859450916) (lf 3422773267)) (node (lf 135802102669479) (lf 1116978477548732444) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967005335) (lf 1008926170010091610) (lf 14967005335) (lf 14967005335)) (node (lf 3219847) (lf 5460866824533992112136) (lf 3219847) (lf 3219847))) (node (node (lf 156132597514260) (lf 981886982408585274) (lf 107756837699632) (lf 156132597514260)) (node (lf 1581121) (lf 9150620983040286703660) (lf 1581121) (lf 1581121)) (node (lf 53332690018385) (lf 1130488178260787212) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440941) (lf 74772696662024) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3375461) (lf 8781325800401094754324) (lf 1335435)) (node (lf 127005875298467) (lf 819749693805658136) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 8043735279319965663286) (lf 1663051) (lf 1663051)) (node (lf 7449960551) (lf 137999715713060) (lf 7449960551) (lf 7449960551))) (node (node (lf 95118293049477) (lf 102258473893899) (lf 82469278056470) (lf 95118293049477)) (node (lf 7449600047) (lf 126450951569432) (lf 7449600047) (lf 7449600047)) (node (lf 5436448841) (lf 9150593972437638709312) (lf 5436448841) (lf 5436448841)) (node (lf 2040055) (lf 16845832262) (lf 2040055) (lf 2040055))) (node (node (lf 46732801187861) (lf 105557411659783) (lf 8781650068370359042084) (lf 46732801187861)) (node (lf 136352328261814) (lf 7084369473998944649260) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769369) (lf 1117019159479009382) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 8781316786604770230280) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 981890281211904064) (lf 1044939579503476798) (lf 1302559)) (node (lf 5033746499) (lf 1008908577555300404) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 1130525561656688652) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 8781532959386884407304) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630814725) (lf 3539307) (lf 828753600833699860) (lf 4630814725)) (node (lf 7046832137) (lf 116553870114840) (lf 7046832137) (lf 7046832137)) (node (lf 1679437) (lf 1116992771199942710) (lf 1679437) (lf 1679437)) (node (lf 7449944113) (lf 1103489671985922086) (lf 7449944113) (lf 7449944113))) (node (node (lf 1187979) (lf 136348502523928) (lf 84667093352474) (lf 1187979)) (node (lf 4362477585) (lf 1035913683047710748) (lf 4362477585) (lf 4362477585)) (node (lf 1008921229322158224) (lf 1008916274405441608) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410180968632) (lf 1130531062570352702) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10256632915856606773254) (lf 7113965575) (lf 999900283486847014) (lf 10256632915856606773254)) (node (lf 9224227824150620029082) (lf 8265006130714777223212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066907) (lf 1130488177992351752) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326229) (lf 828747002958528520) (lf 3326229) (lf 3326229))) (node (node (lf 14966841503) (lf 981901276328181844) (lf 1071984267011932264) (lf 14966841503)) (node (lf 97926681115943860034904068) (lf 981894675969933364) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214755541699262988326) (lf 1130514567077117972) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195205) (lf 6272559594774731063308) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 3424633) (lf 101165002440724) (lf 581639)) (node (lf 837765199746654346) (lf 102261292744728) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886871693) (lf 8265096210403906191418) (lf 130305886871693) (lf 130305886871693)) (node (lf 13651122103079349665842) (lf 138001058709546) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1140957193) (lf 85770967482396) (lf 747687702794911780) (lf 1140957193)) (node (lf 837769598262853778) (lf 8486367050803601473564) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1744981) (lf 112157300392012) (lf 1744981) (lf 1744981)) (node (lf 1941693) (lf 134706147213382) (lf 1941693) (lf 1941693))) (node (node (lf 85232590957989897477251082) (lf 1008906381149601846) (lf 1044928579018031146) (lf 85232590957989897477251082)) (node (lf 4228341815) (lf 954857685714108460) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 134699301781512) (lf 14832738461) (lf 14832738461)) (node (lf 3473693) (lf 747672309632122888) (lf 3473693) (lf 3473693))) (node (node (lf 2886000675) (lf 123154362826848) (lf 127550328864838) (lf 2886000675)) (node (lf 12027736546106405347334) (lf 1117009263874179124) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500755045) (lf 137998776188950) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490125) (lf 6125012663782550487052) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548899) (lf 3539291) (lf 909804095509413900) (lf 548899)) (node (lf 55528894341157) (lf 85765396856856) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874249) (lf 837769592960401462) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093896) (lf 1130525562596212762) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1400971) (lf 3539327) (lf 828747003898052630) (lf 1400971)) (node (lf 8707709974640019669132) (lf 1035944469373550616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989323) (lf 9150503900445091135552) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 138002265882672) (lf 958549) (lf 958549))) (node (node (lf 12013707411) (lf 981879286095626284) (lf 855785095276511268) (lf 12013707411)) (node (lf 105015642742935) (lf 837764092583641132) (lf 105015642742935) (lf 105015642742935)) (node (lf 135254830104726) (lf 1117012562409193562) (lf 135254830104726) (lf 135254830104726)) (node (lf 3318163) (lf 630578717843881992) (lf 3318163) (lf 3318163))) (node (node (lf 10537361557) (lf 102261292744711) (lf 122052099489840) (lf 10537361557)) (node (lf 21475369008) (lf 900819985864507444) (lf 21475369008) (lf 21475369008)) (node (lf 193520556769360) (lf 1130494775330652172) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391797) (lf 855785093397463048) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3506533) (lf 693635712381304852) (lf 1597603)) (node (lf 1035927981061849222) (lf 918828887084204056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 9150539923744552026166) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927759) (lf 134701180977188) (lf 7449927759) (lf 7449927759))) (node (node (lf 6346382602072256233604) (lf 112159246352408) (lf 855766397270605846) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 6862963500321660567580) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 1116998268758081600) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023607) (lf 16443179096) (lf 2023607) (lf 2023607))) (node (node (lf 117108525670533) (lf 112155286732811) (lf 91264163119142) (lf 117108525670533)) (node (lf 16644571321) (lf 8264961094718503436332) (lf 16644571321) (lf 16644571321)) (node (lf 12691900407449987383320) (lf 137999716098084) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260685) (lf 675614714117668872) (lf 3260685) (lf 3260685))) (node (node (lf 4228112407) (lf 1035933476472012864) (lf 107764488273988) (lf 4228112407)) (node (lf 14161584323) (lf 1116994970222805044) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 1130485979774369812) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244351) (lf 1071931485487415304) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221568645) (lf 3441009) (lf 7674593213570546450452) (lf 13221568645)) (node (lf 1400875) (lf 126450682724376) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 864793389747929146) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317522337840) (lf 1103492970520854566) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 1695889) (lf 85765396856843) (lf 909828290133966874) (lf 1695889)) (node (lf 3691421747) (lf 7822239228152575868956) (lf 3691421747) (lf 3691421747)) (node (lf 5704933395) (lf 1035937872572366920) (lf 5704933395) (lf 5704933395)) (node (lf 2105595) (lf 1103496271069052996) (lf 2105595) (lf 2105595))) (node (node (lf 819742003734659206) (lf 136348502523956) (lf 882796792335859750) (lf 819742003734659206)) (node (lf 12953559227) (lf 9150449846254446313516) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956933029675162) (lf 1130494775062216712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277079) (lf 738665108900970504) (lf 3277079) (lf 3277079))) (node (node (lf 12953297041) (lf 1035944471588290644) (lf 107758045675588) (lf 12953297041)) (node (lf 112713432342661) (lf 1117002666804314164) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407277777063) (lf 1130531059751780372) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227975) (lf 7231790286609372577804) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 3539321) (lf 999900282278887444) (lf 1122313)) (node (lf 26941055131685) (lf 105559827677208) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301325) (lf 981886980059775034) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007251) (lf 1130514568553513002) (lf 2007251) (lf 2007251))) (node (node (lf 5435957257) (lf 1116978478555529244) (lf 8781397866791225835556) (lf 5435957257)) (node (lf 1387172460461588500) (lf 9150485866255372320796) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12544308436063486623812) (lf 8265123246295321624660) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986733119) (lf 1130525565817438282) (lf 7986733119) (lf 7986733119))) (node (node (lf 102814874558611) (lf 1035927978913873974) (lf 1044936280029069354) (lf 102814874558611)) (node (lf 96111964126363120197550110) (lf 8265123224305089069100) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510338127) (lf 1103496267042521096) (lf 6510338127) (lf 6510338127)) (node (lf 3309863) (lf 8560036922513145774088) (lf 3309863) (lf 3309863))) (node (node (lf 11476967587) (lf 1117015861950873696) (lf 8781695128555888640080) (lf 11476967587)) (node (lf 48933166964805) (lf 1117012562409111604) (lf 48933166964805) (lf 48933166964805)) (node (lf 860263) (lf 1130525562327777302) (lf 860263) (lf 860263)) (node (lf 3342673) (lf 693631313126834188) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 6051207677487115059220) (lf 1204357)) (node (lf 11074289796) (lf 900805692213133336) (lf 11074289796) (lf 11074289796)) (node (lf 114912455598217) (lf 864791190724673590) (lf 114912455598217) (lf 114912455598217)) (node (lf 58830516477995) (lf 1130496975964553252) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 24740957888517) (lf 94567060045848) (lf 747680004737122326) (lf 24740957888517)) (node (lf 3288719399) (lf 119853479051288) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 9150539929242110165056) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 16845045808) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 94567328940076) (lf 101166076330020) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 954857684640104492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 1035951066443448416) (lf 53332287332425) (lf 53332287332425)) (node (lf 3482023) (lf 6051198663690790535176) (lf 3482023) (lf 3482023))) (node (node (lf 121506572230797) (lf 102261695397899) (lf 1044949469739221040) (lf 121506572230797)) (node (lf 141300197744825) (lf 1008906378532012084) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321425) (lf 134702523580428) (lf 15101321425) (lf 15101321425)) (node (lf 3522869) (lf 101164197281800) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409359877) (lf 3424615) (lf 828752501322055700) (lf 1409359877)) (node (lf 2617548809) (lf 94564711235608) (lf 2617548809) (lf 2617548809)) (node (lf 120410416455883) (lf 9150566945342316298294) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960527) (lf 1130534359360454692) (lf 7449960527) (lf 7449960527))) (node (node (lf 7527046286980775231620) (lf 119856096296984) (lf 936831191771381782) (lf 7527046286980775231620)) (node (lf 3288719405) (lf 9150359765465805717532) (lf 3288719405) (lf 3288719405)) (node (lf 123709085556937) (lf 8265096218100487585864) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988264583256) (lf 134706147819630) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 116558232961156) (lf 119855827861556) (lf 1044926379994775590) (lf 116558232961156)) (node (lf 1414164371814629402) (lf 7527109346167288709164) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 50033349713947) (lf 138003608412254) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 675614715594063880) (lf 3211535) (lf 3211535))) (node (node (lf 1302679) (lf 109960223342664) (lf 130854232637510) (lf 1302679)) (node (lf 1613893) (lf 981890277923356724) (lf 1613893) (lf 1613893)) (node (lf 13134604255219358924836) (lf 1103473178103300116) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3375425) (lf 8781587002582412951560) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 3539313) (lf 828755799856988180) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 981884780365135896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 7527172404258653405242) (lf 114912724082885) (lf 114912724082885)) (node (lf 958563) (lf 134701315194918) (lf 958563) (lf 958563))) (node (node (lf 1302663) (lf 837755301926486044) (lf 855768597501820954) (lf 1302663)) (node (lf 3959873587) (lf 7822257242551085383708) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 954875277900152908) (lf 14698586323) (lf 14698586323)) (node (lf 2105589) (lf 1103512763743715396) (lf 2105589) (lf 2105589))) (node (node (lf 48929945329673) (lf 837769595577647158) (lf 936839987864404006) (lf 48929945329673)) (node (lf 12953559197) (lf 9150485875051465343020) (lf 12953559197) (lf 12953559197)) (node (lf 14832853205) (lf 134699301601288) (lf 14832853205) (lf 14832853205)) (node (lf 3522841) (lf 7453223270889304653832) (lf 3522841) (lf 3522841))) (node (node (lf 105563720745104) (lf 1117009265149542484) (lf 936856480538820676) (lf 105563720745104)) (node (lf 7822338331541218279556) (lf 1035940071326974004) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365787996386) (lf 1130493676490096662) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3408201) (lf 666609716570521612) (lf 3408201) (lf 3408201)))) (node (node (node (lf 79791760533807327459983364) (lf 3391869) (lf 7674728321559367811092) (lf 79791760533807327459983364)) (node (lf 1351106279510458404) (lf 954873077803057176) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8707854109071898132676) (lf 1008908578226700346) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023635) (lf 1130531061228175402) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 94567328546860) (lf 7674611236765148987428) (lf 14026940557)) (node (lf 11437512784544503578646) (lf 8265096193911231774748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544308436063486509076) (lf 1008922871475208276) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 210014640521278) (lf 1130525566220091472) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 6862900449933387776138) (lf 1116992772206690358) (lf 12348604464) (lf 6862900449933387776138)) (node (lf 106115691372719) (lf 9150566939844758159404) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321435) (lf 1103503963624030216) (lf 15101321435) (lf 15101321435)) (node (lf 3457321) (lf 7674611221371986198536) (lf 3457321) (lf 3457321))) (node (node (lf 12013854883) (lf 126453166162020) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874311) (lf 1117015860944044084) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258185) (lf 1130494776270176282) (lf 7047258185) (lf 7047258185)) (node (lf 3473749) (lf 828752500785184780) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 7453250294686092181516) (lf 155653)) (node (lf 1351717) (lf 126453166194790) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 1117019159478976564) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121032777) (lf 1130507970409906202) (lf 8121032777) (lf 8121032777))) (node (node (lf 1138699) (lf 3539325) (lf 7674755343157132083220) (lf 1138699)) (node (lf 130303739125925) (lf 954875276826345496) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898083468) (lf 900825485301841984) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 134702925594672) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 864785695515344940) (lf 90164651491364) (lf 1543675923)) (node (lf 105015777091751) (lf 981870487385358364) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098995421161226388) (lf 1035944469642133588) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303889002688) (lf 134706147213400) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1286173) (lf 954865384644313146) (lf 127555697705008) (lf 1286173)) (node (lf 864796144299262110) (lf 94565114347564) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14967070879) (lf 1130534357481406472) (lf 14967070879) (lf 14967070879)) (node (lf 3309867) (lf 74771488702472) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335431) (lf 3490145) (lf 7010438369321756573716) (lf 1335431)) (node (lf 6912663591) (lf 85769020735512) (lf 6912663591) (lf 6912663591)) (node (lf 1044949476249731208) (lf 9150485880549023481910) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906480301) (lf 1130507971080994852) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293082253) (lf 100064618266648) (lf 8781397859094644441110) (lf 95118293082253)) (node (lf 7449468971) (lf 126450683117592) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 9150566950839874437184) (lf 16040714443) (lf 16040714443)) (node (lf 974903) (lf 138001461477438) (lf 974903) (lf 974903))) (node (node (lf 29139004497941) (lf 100064618266676) (lf 8560226089090658467876) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 94565113954348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 126450951569508) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211529) (lf 7231790284410349322248) (lf 3211529) (lf 3211529))) (node (node (lf 14832345229) (lf 918839882200645643) (lf 909831590682116158) (lf 14832345229)) (node (lf 1597507) (lf 900822184887795764) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 1130514566540247052) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 7674728314962298044424) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3441003) (lf 738671708655091732) (lf 4630618117)) (node (lf 3288637449) (lf 105557411659800) (lf 3288637449) (lf 3288637449)) (node (lf 981897982156300426) (lf 100062672486454) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131407076245678) (lf 134702523793446) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647199) (lf 9060565016) (lf 828753601236353050) (lf 647199)) (node (lf 3288702993) (lf 954848888547082268) (lf 3288702993) (lf 3288702993)) (node (lf 8265082710607389065360) (lf 981894676641169480) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9445854497302812360888) (lf 1103496270666399806) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10256524826167014998022) (lf 6711312395) (lf 909828290939273254) (lf 10256524826167014998022)) (node (lf 105015911211163) (lf 7379562415175108132908) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765570287405265141786) (lf 1103464381204840456) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178773) (lf 6051225685288554807304) (lf 3178773) (lf 3178773))) (node (node (lf 14966579355) (lf 1008918476045942860) (lf 1044949475108126800) (lf 14966579355)) (node (lf 55531042086981) (lf 1116998268757737524) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 134702523645972) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 5682263784414951669772) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73735) (lf 3252619) (lf 936830091722620948) (lf 73735)) (node (lf 102816082649251) (lf 864793387331960856) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886871749) (lf 8486421110491804434490) (lf 130305886871749) (lf 130305886871749)) (node (lf 811091) (lf 1130534359494672422) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 954848892238331932) (lf 747687701318516772) (lf 1695919)) (node (lf 12282388627) (lf 7822284264148849655836) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 9150566957436944203852) (lf 1728659) (lf 1728659)) (node (lf 2007261) (lf 134705073340486) (lf 2007261) (lf 2007261))) (node (node (lf 50031738740763) (lf 954863185889493046) (lf 882798990016774186) (lf 50031738740763)) (node (lf 4362592315) (lf 9150503889449974857772) (lf 4362592315) (lf 4362592315)) (node (lf 15101304989) (lf 1130507969201946632) (lf 15101304989) (lf 15101304989)) (node (lf 3293467) (lf 747672308155727880) (lf 3293467) (lf 3293467))) (node (node (lf 123158188490896) (lf 119853881704459) (lf 999913472794427462) (lf 123158188490896)) (node (lf 12027628456416746422278) (lf 116554944118836) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108016365720846502) (lf 134702523662358) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293515) (lf 6272568601973985820684) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548875) (lf 3440987) (lf 909828289194442764) (lf 548875)) (node (lf 6778363941) (lf 136347495776267) (lf 6778363941) (lf 6778363941)) (node (lf 57729259970569) (lf 7527109351664846848054) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080093896) (lf 1130514567479771162) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 614411) (lf 3441023) (lf 1044916484390453268) (lf 614411)) (node (lf 1062952877763674276) (lf 981901273039798296) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6376005711) (lf 8043699256020504772672) (lf 6376005711) (lf 6376005711)) (node (lf 2007157) (lf 16442245168) (lf 2007157) (lf 2007157))) (node (node (lf 5570256915) (lf 918828891312324652) (lf 999889283538354212) (lf 5570256915)) (node (lf 105015642841255) (lf 1035913683316555804) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577716375) (lf 8486511200076538052698) (lf 16577716375) (lf 16577716375)) (node (lf 3227907) (lf 6051162634893771505672) (lf 3227907) (lf 3227907))) (node (node (lf 156132597514252) (lf 981886979388424203) (lf 107758045659184) (lf 156132597514252)) (node (lf 175926223028272) (lf 1116987273641803820) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315920) (lf 1103472078054785036) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457325) (lf 999873890375565320) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3391845) (lf 6125012668180596998164) (lf 1597579)) (node (lf 127005875364007) (lf 837764092583575576) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979623499) (lf 8265096208204882935862) (lf 58829979623499) (lf 58829979623499)) (node (lf 909419) (lf 1130514568150859812) (lf 909419) (lf 909419))) (node (node (lf 112710479093893) (lf 102263909990424) (lf 855785094336987158) (lf 112710479093893)) (node (lf 11745452199) (lf 1117019159478976536) (lf 11745452199) (lf 11745452199)) (node (lf 6510223437) (lf 1035933474257403968) (lf 6510223437) (lf 6510223437)) (node (lf 16712130743) (lf 138002266783818) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980732527781374738436) (lf 105557411659787) (lf 8781695104366632828964) (lf 83418980732527781374738436)) (node (lf 136352328261814) (lf 7527091331768779194412) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426767385) (lf 137997837049864) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 6051207670890045292552) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 1008911876090232843) (lf 107764488126532) (lf 2080595991)) (node (lf 5570617411) (lf 102261292744756) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 1103512759985618956) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 936823494653034504) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 7010510426915794632724) (lf 9463472261)) (node (lf 1333122667527847972) (lf 119852807651352) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 44535388921925) (lf 7379562422871689527354) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449747505) (lf 1130511269750145062) (lf 7449747505) (lf 7449747505))) (node (node (lf 1187975) (lf 774704900767711243) (lf 936833390257504282) (lf 1187975)) (node (lf 532529) (lf 85769020932124) (lf 532529) (lf 532529)) (node (lf 1008921229187940496) (lf 9150593976835685220424) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056411) (lf 1130534361105285182) (lf 2056411) (lf 2056411))) (node (node (lf 10671546515) (lf 9060565044) (lf 1044936279760633894) (lf 10671546515)) (node (lf 9224227824150619963546) (lf 864785693166534700) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245001371) (lf 1103472077786349576) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 693629114103578632) (lf 3162391) (lf 3162391))) (node (node (lf 12953313437) (lf 1008922873824018516) (lf 882809986475393086) (lf 12953313437)) (node (lf 117111478853827) (lf 1008916274136809524) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407277777123) (lf 1130517865612050452) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342661) (lf 666609713886167052) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122439) (lf 3449251) (lf 909828289731313684) (lf 1122439)) (node (lf 837764100167843978) (lf 102261695397912) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510062301381) (lf 954865382295502906) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023669) (lf 1130507971483648042) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 85768618082315) (lf 7674593222366639472676) (lf 3288473613)) (node (lf 1387172460461703204) (lf 9150449837458353291292) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 48933972369429) (lf 1117004865827799116) (lf 48933972369429) (lf 48933972369429)) (node (lf 1810621) (lf 138004682096710) (lf 1810621) (lf 1810621))) (node (node (lf 85232590957989897410068490) (lf 1008906378532012043) (lf 909828291207708714) (lf 85232590957989897410068490)) (node (lf 4228341807) (lf 8486457131592242069548) (lf 4228341807) (lf 4228341807)) (node (lf 8265136760400524181660) (lf 137997836664840) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3490077) (lf 7674593206973476683784) (lf 3490077) (lf 3490077))) (node (node (lf 3422904355) (lf 123154631262304) (lf 999913472794493008) (lf 3422904355)) (node (lf 12027736546106338197510) (lf 1008926169741606964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274597) (lf 1130514567211335702) (lf 7047274597) (lf 7047274597)) (node (lf 3178833) (lf 6272586616372495335436) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162463) (lf 8191264172823892541452) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 819740897712504856) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333745161) (lf 837769593363054646) (lf 57730333745161) (lf 57730333745161)) (node (lf 16644907208) (lf 1130534358689366042) (lf 16644907208) (lf 16644907208))) (node (node (lf 1663115) (lf 100064886702087) (lf 6125057705276382412822) (lf 1663115)) (node (lf 1062952877763625100) (lf 116555346771992) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731147) (lf 8043735284817523802176) (lf 7449731147) (lf 7449731147)) (node (lf 958517) (lf 134704133701680) (lf 958517) (lf 958517))) (node (node (lf 14161191059) (lf 1008900883591462956) (lf 882806693040783396) (lf 14161191059)) (node (lf 135802505322663) (lf 864785690750517292) (lf 135802505322663) (lf 135802505322663)) (node (lf 16510501014) (lf 1035947768177016922) (lf 16510501014) (lf 16510501014)) (node (lf 3350935) (lf 630578719320277000) (lf 3350935) (lf 3350935))) (node (node (lf 10537361549) (lf 102263910334522) (lf 111056580591664) (lf 10537361549)) (node (lf 106115691421881) (lf 918834384642424884) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025212113) (lf 1130496974353940492) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424565) (lf 882806691161735176) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3539301) (lf 6125057704176870785044) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 954857684640038936) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 8265123229802647207990) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 909391) (lf 1130525563267301412) (lf 909391) (lf 909391))) (node (node (lf 7526974222789667537028) (lf 116557292929048) (lf 855766398478565398) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 7527046286976412385308) (lf 16040452263) (lf 16040452263)) (node (lf 114912858317001) (lf 7822338331533634011208) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039929) (lf 138003608961118) (lf 2039929) (lf 2039929))) (node (node (lf 85771907383428) (lf 116557292929076) (lf 936839987327270950) (lf 85771907383428)) (node (lf 1531963) (lf 819749696892747820) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 138001460928574) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 828744803935240200) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 105560230330379) (lf 999906881764573252) (lf 6375596055)) (node (lf 15235326147) (lf 900825483422728244) (lf 15235326147) (lf 15235326147)) (node (lf 13134604255219359170628) (lf 1130488178797658132) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3277119) (lf 909801897425715208) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 747678907909849108) (lf 10000375941)) (node (lf 58827026571307) (lf 7113965592) (lf 58827026571307) (lf 58827026571307)) (node (lf 1495239061920104516) (lf 8486367067296275890234) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 202317522141232) (lf 1130514568285077542) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1302667) (lf 85771235524636) (lf 936849887898239002) (lf 1302667)) (node (lf 3959857203) (lf 819740900799725596) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 9150620998433449492552) (lf 6107586627) (lf 6107586627)) (node (lf 2056429) (lf 134703328460868) (lf 2056429) (lf 2056429))) (node (node (lf 13745439023113) (lf 136347495333899) (lf 936839987327451174) (lf 13745439023113)) (node (lf 12685107373) (lf 7822320301741961707564) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029609626) (lf 1103475376321282056) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326231) (lf 828752500516749320) (lf 3326231) (lf 3326231))) (node (node (lf 15100780689) (lf 116555346771979) (lf 999906875724578884) (lf 15100780689)) (node (lf 117111478853765) (lf 954875276826345524) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805324288167) (lf 1130534358286712852) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260743) (lf 666609715362562060) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1677860873) (lf 3187075) (lf 855765297758978068) (lf 1677860873)) (node (lf 26941055131661) (lf 105560230330392) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 8486484160886587736122) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007219) (lf 1130517867088445482) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 1116978478823964700) (lf 828755800930730020) (lf 5436219409)) (node (lf 1499191) (lf 7822338307344378200092) (lf 1499191) (lf 1499191)) (node (lf 12544308436063486623764) (lf 981901273710936148) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7449862207) (lf 1130534361910591562) (lf 7449862207) (lf 7449862207))) (node (node (lf 120407060603027) (lf 100064618692662) (lf 8781505956480817807402) (lf 120407060603027)) (node (lf 106115691405495) (lf 981879283478380588) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510338079) (lf 1130517864806744072) (lf 6510338079) (lf 6510338079)) (node (lf 3326247) (lf 8781397851398063046664) (lf 3326247) (lf 3326247))) (node (node (lf 12013838499) (lf 1117015862219309152) (lf 1071984262045827160) (lf 12013838499)) (node (lf 57729259987013) (lf 123152013983796) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032807) (lf 1103509462121775126) (lf 8121032807) (lf 8121032807)) (node (lf 3375445) (lf 7453178237092054122508) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 6124994653782087483412) (lf 1335429)) (node (lf 94569074278532) (lf 981870486713761816) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595131529) (lf 864791191127326774) (lf 128106595131529) (lf 128106595131529)) (node (lf 1630363545429098570) (lf 134701180649508) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 42334217805837) (lf 94560952975371) (lf 828753600967917590) (lf 42334217805837)) (node (lf 4228259887) (lf 119853881704472) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 8265123235300205346880) (lf 14027448523) (lf 14027448523)) (node (lf 991351) (lf 138003608223792) (lf 991351) (lf 991351))) (node (node (lf 12013756563) (lf 94565113888779) (lf 999900283352629284) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 981879282806980652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 123152416669792) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 6124985639985762959368) (lf 3514795) (lf 3514795))) (node (node (lf 10537312397) (lf 102263910383674) (lf 122052099637296) (lf 10537312397)) (node (lf 17248559295) (lf 100062269456436) (lf 17248559295) (lf 17248559295)) (node (lf 17248821471) (lf 138001058463756) (lf 17248821471) (lf 17248821471)) (node (lf 3359031) (lf 1044936277747367944) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3457383) (lf 7010501419716539875348) (lf 2483101701)) (node (lf 7046750245) (lf 94565113888792) (lf 7046750245) (lf 7046750245)) (node (lf 120410282221763) (lf 1008906378800791606) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040902862) (lf 1130496976098770982) (lf 16040902862) (lf 16040902862))) (node (node (lf 253969) (lf 123154362794008) (lf 1071939182068957206) (lf 253969)) (node (lf 4362477615) (lf 819740897712701468) (lf 4362477615) (lf 4362477615)) (node (lf 114912724066449) (lf 954873078876897352) (lf 114912724066449) (lf 114912724066449)) (node (lf 1693419988130267224) (lf 138004682702958) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 954848892909928580) (lf 119856096297012) (lf 1071947978161651750) (lf 954848892909928580)) (node (lf 1414164371814563866) (lf 8043618180232095678508) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275530) (lf 1103458883646619656) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244303) (lf 7453160220494521352200) (lf 3244303) (lf 3244303))) (node (node (lf 1564831) (lf 109958276907019) (lf 111063023157322) (lf 1564831)) (node (lf 46734412128323) (lf 1008911876090232884) (lf 46734412128323) (lf 46734412128323)) (node (lf 1892455) (lf 1130494775867523092) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 1044909887320686600) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 765693306419363860) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 1008906378532012056) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510062301387) (lf 900822186766958650) (lf 121510062301387) (lf 121510062301387)) (node (lf 958547) (lf 137999850078246) (lf 958547) (lf 958547))) (node (node (lf 1433735) (lf 864776894657298443) (lf 7674755346455666966554) (lf 1433735)) (node (lf 3959840803) (lf 8043618171436002656284) (lf 3959840803) (lf 3959840803)) (node (lf 14295916739) (lf 9150539935839179931724) (lf 14295916739) (lf 14295916739)) (node (lf 2105581) (lf 1130534361507938372) (lf 2105581) (lf 2105581))) (node (node (lf 1261021641035644936) (lf 864791193073483830) (lf 8560226090190170095654) (lf 1261021641035644936)) (node (lf 12684992669) (lf 8043699245025388494892) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 137997836484616) (lf 14832853197) (lf 14832853197)) (node (lf 3162395) (lf 7674584199774221926408) (lf 3162395) (lf 3162395))) (node (node (lf 123155906789520) (lf 1008926169741606923) (lf 8560226106682844512324) (lf 123155906789520)) (node (lf 918844288368394372) (lf 112157300195380) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394278) (lf 1130494776001740822) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490121) (lf 8191020978444014092300) (lf 3490121) (lf 3490121)))) (node (node (node (lf 79174032212100) (lf 3416479) (lf 882786896731209748) (lf 79174032212100)) (node (lf 1351106279510458380) (lf 1008916274136809496) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8117504253868195217548) (lf 1116994970223149114) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023603) (lf 1130534359763107882) (lf 2023603) (lf 2023603))) (node (node (lf 1187977) (lf 819749699509993516) (lf 765702102512386084) (lf 1187977)) (node (lf 11437512780695877238806) (lf 954848889621086236) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 117112149942421) (lf 9150593983432754987092) (lf 117112149942421) (lf 117112149942421)) (node (lf 210014103650366) (lf 1103509466014089296) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 8043492070650799079562) (lf 1116992772475125814) (lf 111063023042608) (lf 8043492070650799079562)) (node (lf 105015911309487) (lf 1008900881242652716) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025195727) (lf 1130525561388253192) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522857) (lf 765686709349597192) (lf 3522857) (lf 3522857))) (node (node (lf 15235080355) (lf 7114358795) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 126450683117620) (lf 44535120453641) (lf 44535120453641)) (node (lf 860261) (lf 765696606900404250) (lf 860261) (lf 860261)) (node (lf 3490133) (lf 738667310608580620) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 286725) (lf 3342681) (lf 765688908372852748) (lf 286725)) (node (lf 3557072931) (lf 1117019160485757030) (lf 3557072931) (lf 3557072931)) (node (lf 57729796874309) (lf 136347495776308) (lf 57729796874309) (lf 57729796874309)) (node (lf 991337) (lf 1130511268944838682) (lf 991337) (lf 991337))) (node (node (lf 106507) (lf 3359103) (lf 909808494495481876) (lf 106507)) (node (lf 130303739125901) (lf 1008918473160097816) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 8486403099391829803072) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 138001460478000) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 864785690750451723) (lf 909817289648767012) (lf 1812111379)) (node (lf 105015777091735) (lf 1008892085149630492) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 9150621005030519259220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 138004682096728) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 954865381221548043) (lf 130854232637488) (lf 15944730714125)) (node (lf 864796144030826654) (lf 1116987273641754668) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 1103463281961631756) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375405) (lf 909801896485978120) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597575) (lf 3514795) (lf 7453160227091591118868) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 1116978477548142616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127556839309448) (lf 918834386253217846) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906472108) (lf 1103489671851704356) (lf 15906472108) (lf 15906472108))) (node (node (lf 112710479126669) (lf 100064886702104) (lf 765694403246637078) (lf 112710479126669)) (node (lf 4228243495) (lf 7114358808) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1008911876358930496) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 134703329247300) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190542357) (lf 100064886702132) (lf 1044925280483475492) (lf 46731190542357)) (node (lf 136902151184567) (lf 1116987273641361452) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769417) (lf 1117019159478976612) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 666607516339306504) (lf 3227913) (lf 3227913))) (node (node (lf 121506572181645) (lf 954868679756480523) (lf 936853188446388286) (lf 121506572181645)) (node (lf 4765294659) (lf 954865381221548084) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 1130517865075179532) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 882780299661443080) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3457387) (lf 8781388850795878055956) (lf 2483200005)) (node (lf 7046832165) (lf 109955995041816) (lf 7046832165) (lf 7046832165)) (node (lf 981896882577490058) (lf 1116992771199893558) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407076245678) (lf 138001058676774) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647215) (lf 7113736203) (lf 828755800259641370) (lf 647215)) (node (lf 401453) (lf 981870486713958428) (lf 401453) (lf 401453)) (node (lf 941365585509941392) (lf 981894677043822664) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153058410315284664) (lf 1130517868430622782) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10256632912558071889926) (lf 9328951348) (lf 936849888703545382) (lf 10256632912558071889926)) (node (lf 102816351084699) (lf 7822284272944942678060) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350219) (lf 1130485978969063432) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195157) (lf 6125012661583527231496) (lf 3195157) (lf 3195157))) (node (node (lf 12819095703) (lf 112157300195339) (lf 130854232637528) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 918844280247222324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 138001058529300) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 6051198665889813790732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3375481) (lf 81369766428692) (lf 188423)) (node (lf 6862972516324592599178) (lf 954865381221548056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 9150503897146556252218) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 134701583302698) (lf 811059) (lf 811059))) (node (node (lf 7600842271574581133446) (lf 981870486713761803) (lf 828753601907441700) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 8043645193033766928412) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 1008918473428697164) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 138003608223814) (lf 2007229) (lf 2007229))) (node (node (lf 85231410240267290920763402) (lf 981884783385329718) (lf 936842186350526506) (lf 85231410240267290920763402)) (node (lf 4362592311) (lf 8043735273822407524396) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 1103489669972656136) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 828753600028393480) (lf 3375389) (lf 3375389))) (node (node (lf 1335331) (lf 1117012563415990362) (lf 1044949469739221062) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1035944469373550644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 138001058545686) (lf 1908841) (lf 1908841)) (node (lf 3375437) (lf 675616913140924428) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286739) (lf 3473755) (lf 7453340366678639755276) (lf 286739)) (node (lf 3557072901) (lf 136348770959466) (lf 3557072901) (lf 3557072901)) (node (lf 57730333810761) (lf 7822257256844736544822) (lf 57730333810761) (lf 57730333810761)) (node (lf 16644907238) (lf 1130517866014703642) (lf 16644907238) (lf 16644907238))) (node (node (lf 1155211) (lf 3473791) (lf 1071938082557329428) (lf 1155211)) (node (lf 1062944631225090188) (lf 1008922871206674456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747535) (lf 918839883811356736) (lf 7449747535) (lf 7449747535)) (node (lf 991349) (lf 16844898352) (lf 991349) (lf 991349))) (node (node (lf 10134659219) (lf 954857684640038923) (lf 1044925280483147812) (lf 10134659219)) (node (lf 105015642841239) (lf 9150620974244193681436) (lf 105015642841239) (lf 105015642841239)) (node (lf 16510599378) (lf 9150593986731289870426) (lf 16510599378) (lf 16510599378)) (node (lf 3252619) (lf 6124949611188743929864) (lf 3252619) (lf 3252619))) (node (node (lf 1279038238836817932) (lf 981886982677020730) (lf 114354578571312) (lf 1279038238836817932)) (node (lf 21475369022) (lf 837769590141796404) (lf 21475369022) (lf 21475369022)) (node (lf 193520556818520) (lf 1130493675819008012) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522861) (lf 1044909887320358920) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3424613) (lf 693635709696950292) (lf 1335443)) (node (lf 819750800901554310) (lf 864785690750451736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979639883) (lf 954863183272247350) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960495) (lf 1103496268921569316) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552835717) (lf 105557411430411) (lf 936849887629803542) (lf 112711552835717)) (node (lf 12819226795) (lf 136347495776280) (lf 12819226795) (lf 12819226795)) (node (lf 5436448785) (lf 105560230625344) (lf 5436448785) (lf 5436448785)) (node (lf 2023655) (lf 134704134553680) (lf 2023655) (lf 2023655))) (node (node (lf 83418980840614172431630340) (lf 109960223064116) (lf 828755801064947750) (lf 83418980840614172431630340)) (node (lf 16644513974) (lf 7822239236948668891180) (lf 16644513974) (lf 16644513974)) (node (lf 12691792317210304249880) (lf 137998105485324) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195149) (lf 6124994647185017716744) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 105562176782400) (lf 909834889216999492) (lf 4228112411)) (node (lf 6644359235) (lf 1035930175722176564) (lf 6644359235) (lf 6644359235)) (node (lf 15504007331) (lf 1130534357749841932) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 74772696842248) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 3375473) (lf 7231871355800711905300) (lf 10000343173)) (node (lf 1333122666856742920) (lf 123151745187864) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 44535388921869) (lf 7822284280641524072506) (lf 44535388921869) (lf 44535388921869)) (node (lf 7047094321) (lf 134701315047462) (lf 7047094321) (lf 7047094321))) (node (node (lf 1302673) (lf 774704907143184412) (lf 84668301312026) (lf 1302673)) (node (lf 401425) (lf 1116978477548339228) (lf 401425) (lf 401425)) (node (lf 1728595) (lf 109958277136456) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 134703328313412) (lf 2056379) (lf 2056379))) (node (node (lf 12282159251) (lf 7113965579) (lf 1071957877524906022) (lf 12282159251)) (node (lf 9224218816401005428890) (lf 8486367059599694495788) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 120410684874907) (lf 1130493675550572552) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 6125057697579801018376) (lf 3211543) (lf 3211543))) (node (node (lf 15100797085) (lf 1008922874092453972) (lf 936853182003937342) (lf 15100797085)) (node (lf 117111747289283) (lf 109957874253876) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608643239) (lf 1130525562193559572) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162439) (lf 828743704692031500) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 3473785) (lf 936849887495585812) (lf 1237127)) (node (lf 837765199679471754) (lf 954868679756480536) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306155323589) (lf 954865382698156090) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056437) (lf 1130511270018580522) (lf 2056437) (lf 2056437))) (node (node (lf 5435957261) (lf 85771235917852) (lf 747687704002871332) (lf 5435957261)) (node (lf 1387172460461703188) (lf 7822320292945868685340) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 46734814781461) (lf 9150621000632472748108) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445858999802391134396) (lf 1130517869235929162) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 102815008792731) (lf 1008906381418037302) (lf 101166478983210) (lf 102815008792731)) (node (lf 4228341791) (lf 954857686116761644) (lf 4228341791) (lf 4228341791)) (node (lf 1826911) (lf 1103492968507588616) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 747672310840082440) (lf 3522845) (lf 3522845))) (node (node (lf 6644129827) (lf 123152416636939) (lf 1044949469739286608) (lf 6644129827)) (node (lf 1646665) (lf 119853479051316) (lf 1646665) (lf 1646665)) (node (lf 8121032807) (lf 1103496267982045206) (lf 8121032807) (lf 8121032807)) (node (lf 3211601) (lf 828747003226963980) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 8781559983183671934988) (lf 1106053)) (node (lf 11544076450) (lf 837755296490422296) (lf 11544076450) (lf 11544076450)) (node (lf 99135754527527676485861384) (lf 9150422830154240180278) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 61030076801099) (lf 1103473179177041956) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1155085) (lf 85770966892568) (lf 6272631657866327261206) (lf 1155085)) (node (lf 1433647) (lf 1117009263874179096) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 954868680830386240) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 138002668585008) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 1008900883859898412) (lf 909828290805055524) (lf 10403111059)) (node (lf 135802505322647) (lf 900814488306352172) (lf 135802505322647) (lf 135802505322647)) (node (lf 16510599318) (lf 9150621008329054142554) (lf 16510599318) (lf 16510599318)) (node (lf 3416479) (lf 5534689829625983565832) (lf 3416479) (lf 3416479))) (node (node (lf 12684861595) (lf 1035930177937129530) (lf 1044946171204288560) (lf 12684861595)) (node (lf 12953575613) (lf 954863182198259764) (lf 12953575613) (lf 12953575613)) (node (lf 15101321437) (lf 134699570036748) (lf 15101321437) (lf 15101321437)) (node (lf 3473717) (lf 101164197134344) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1089541) (lf 3359079) (lf 6272631656766815633428) (lf 1089541)) (node (lf 8486322024707295297670) (lf 981879282806915096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 981884781036519478) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 909359) (lf 1103509463061299236) (lf 909359) (lf 909359))) (node (node (lf 7527046280383705464964) (lf 116557561364504) (lf 8781505945485701529622) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 7822194192156302082076) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 918844281857867848) (lf 123709085573325) (lf 123709085573325)) (node (lf 13872496543863466164312) (lf 134705745166440) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 954848892909928580) (lf 116553870114827) (lf 91265371078694) (lf 954848892909928580)) (node (lf 34638576050203) (lf 819749697295401004) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905995) (lf 16845283398) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326221) (lf 7010438362724686807048) (lf 3326221) (lf 3326221))) (node (node (lf 6375858207) (lf 1116998269764829248) (lf 114361557975110) (lf 6375858207)) (node (lf 14161633475) (lf 918839882200645684) (lf 14161633475) (lf 14161633475)) (node (lf 13134604255219359170596) (lf 1103472078591655956) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3309887) (lf 936823495189987336) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 8781397857995132813332) (lf 11074117765)) (node (lf 58827831877675) (lf 136347495333912) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920104460) (lf 864793390150582330) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 202317119488048) (lf 1103496269055787046) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 1433739) (lf 819740903416971292) (lf 101165405241370) (lf 1433739)) (node (lf 3557187619) (lf 8486322014807327686684) (lf 3557187619) (lf 3557187619)) (node (lf 6107586579) (lf 1117002666804592712) (lf 6107586579) (lf 6107586579)) (node (lf 2056413) (lf 138001863344196) (lf 2056413) (lf 2056413))) (node (node (lf 48929945346069) (lf 136348770959412) (lf 91265371258918) (lf 48929945346069)) (node (lf 12685107357) (lf 8265042159511796252716) (lf 12685107357) (lf 12685107357)) (node (lf 9224362949183415074970) (lf 1130496974085505032) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424537) (lf 7010501413119470108680) (lf 3424537) (lf 3424537))) (node (node (lf 15101075613) (lf 116557561544788) (lf 1044942872669372484) (lf 15101075613)) (node (lf 117111747289221) (lf 1008918473160097844) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526567) (lf 1130488178931875862) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293511) (lf 7453151215494289850380) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4899086345) (lf 3219847) (lf 855765298966937620) (lf 4899086345)) (node (lf 24741897609229) (lf 1116998268757737496) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 981886980462428218) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056439) (lf 138000118513706) (lf 2056439) (lf 2056439))) (node (node (lf 9731940489) (lf 94567060111404) (lf 7010528450110397169700) (lf 9731940489)) (node (lf 34638307581975) (lf 8486421093999130017820) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974708232082422267924) (lf 981901274113589332) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 210014640652382) (lf 114357061746768) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 120409073885339) (lf 100062672109579) (lf 104465953177648) (lf 120409073885339)) (node (lf 106115691405487) (lf 8486484153190006341676) (lf 106115691405487) (lf 106115691405487)) (node (lf 6376087631) (lf 134699301928968) (lf 6376087631) (lf 6376087631)) (node (lf 3408169) (lf 765686706665242632) (lf 3408169) (lf 3408169))) (node (node (lf 15235063971) (lf 126452897726564) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 1035951066443415604) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274569) (lf 1130534358420930582) (lf 7047274569) (lf 7047274569)) (node (lf 3391829) (lf 8191048000041778364428) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 6272568606372032331796) (lf 1597573)) (node (lf 11544076420) (lf 1008892084880637976) (lf 11544076420) (lf 11544076420)) (node (lf 128107132035209) (lf 9150449851752004452406) (lf 128107132035209) (lf 128107132035209)) (node (lf 1630363545429098538) (lf 137999715532836) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 80999653353768227677749252) (lf 94567328481304) (lf 7010510428015306260502) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 1117012562409111576) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 981890278594658368) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 134705744511024) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 94567328989228) (lf 1044936279626416164) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 1008900880973856812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 1117015860944076896) (lf 53332287332377) (lf 53332287332377)) (node (lf 3547567) (lf 666607514862911496) (lf 3547567) (lf 3547567))) (node (node (lf 12684861589) (lf 1116994971229945914) (lf 127550328864816) (lf 12684861589)) (node (lf 12953559225) (lf 100062672109620) (lf 12953559225) (lf 12953559225)) (node (lf 15101305041) (lf 1130507969470382092) (lf 15101305041) (lf 15101305041)) (node (lf 3408183) (lf 855758700689211400) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3539303) (lf 7231862348601457147924) (lf 4630585349)) (node (lf 3288653833) (lf 1116987273641295896) (lf 3288653833) (lf 3288653833)) (node (lf 981897982156300482) (lf 1008906379203444790) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16040902830) (lf 134701314867238) (lf 16040902830) (lf 16040902830))) (node (node (lf 647185) (lf 9060515864) (lf 6125057707475405668378) (lf 647185)) (node (lf 401455) (lf 837755296490618908) (lf 401455) (lf 401455)) (node (lf 123709085556881) (lf 954873079279550536) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905775456441) (lf 1130511271360757822) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 116558702747780) (lf 123154362794036) (lf 855785095410728998) (lf 116558702747780)) (node (lf 1414162721943142426) (lf 837764095402262572) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 1130480481410842632) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260687) (lf 7674521149379438624776) (lf 3260687) (lf 3260687))) (node (node (lf 1826975) (lf 1117002667811340360) (lf 999910180299456586) (lf 1826975)) (node (lf 46734412161093) (lf 105559827677236) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 1130496974890811412) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440961) (lf 1071931485487562760) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 101165002260500) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 100062269456408) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323595) (lf 9150485882748046737466) (lf 130306155323595) (lf 130306155323595)) (node (lf 974947) (lf 1130525563401519142) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 918820090991050763) (lf 8560226083593100328986) (lf 1695879)) (node (lf 3959840787) (lf 837755299711893532) (lf 3959840787) (lf 3959840787)) (node (lf 14295916691) (lf 981896875664425036) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 138002265882694) (lf 2105565) (lf 2105565))) (node (node (lf 1261056275853262868) (lf 900819990092513334) (lf 1071947978161979430) (lf 1261056275853262868)) (node (lf 864795044787617948) (lf 8265060173910305767468) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 14832853149) (lf 134702523547656) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 738665111585325064) (lf 3195163) (lf 3195163))) (node (node (lf 123158188507292) (lf 1008926172627337306) (lf 999906875724726340) (lf 123158188507292)) (node (lf 954873085387358340) (lf 1117004865827602484) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1071984270166999206) (lf 1130496975025029142) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3162443) (lf 8559955859918876213260) (lf 3162443) (lf 3162443)))) (node (node (node (lf 900799099506311300) (lf 3441021) (lf 936830091722801172) (lf 900799099506311300)) (node (lf 1351104630041640972) (lf 109957874253848) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707800064226900869260) (lf 1035930175990972474) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056419) (lf 12348989488) (lf 2056419) (lf 2056419))) (node (node (lf 14026940553) (lf 837764092583575559) (lf 101166076002340) (lf 14026940553)) (node (lf 105015777091763) (lf 8486457122796149047324) (lf 105015777091763) (lf 105015777091763)) (node (lf 121510330671253) (lf 1035944469373681748) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018081) (lf 1103512764549021776) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618172539944263818) (lf 864793387331960843) (lf 114361557975088) (lf 8043618172539944263818)) (node (lf 105015911309471) (lf 1008900881645305900) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321423) (lf 1103509461182251016) (lf 15101321423) (lf 15101321423)) (node (lf 3195179) (lf 101164196954120) (lf 3195179) (lf 3195179))) (node (node (lf 12013887651) (lf 136348502524004) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745223) (lf 7114358836) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738633) (lf 1130496975293464602) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539285) (lf 828753600296828940) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p35280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dc672a85c51dbd4dbe43b872ea44719ac368922310b94db639086faa6d7481c415536981f6015c059536790ee1dfa9b2c73910ea1cb29b1c08f009a02ca63fc6cf0c5a31fa9b0c6d90dae4d7e026804f035149b624e926ca6bb125424c8ede8e2b1f6406487150e854d6e38793598e7a03229abc0c907ce1cf49aac8650fa549b604786cd24d94d461d583eca69f4b5c1579347805e09ba996c1d70b0d4bae24c8e8e9cd702449754d9da65a4c7c97993471b3a39aa995c10302124c146ff4d9da69e4bdc9969347263e0acc36781bd070a0e2417a831326563672927c051249d4cae6f38071265606b4084806701da09d4152808b26a24d54073848726814d5608093538c9a3ac29a8c095123e1864756532b80e2380c96b9313003600bc0e9807d042a4caa9a7d3471d054d36027807ca69702549a4c49d01cd4d1e159930ea6874d0c064534590ca1d429a1c73f24f6050a996d32726594d06064873d0e1e1d440a5533f8c9a35d299ec64d1be14cee3268e0ea67306b40d88df2a66f02240458dfea66b03d40788d74a65b06f499653339bfe06b46ef52e9811e0674974474d90ea1d32996c2b30d9e0e24182932d009a4caa986c06726194cc61598071060a08ba997c84d0ec54cb615980710d9e0e2418280f900fa4cae71193239d0609146b052ff860a0e0297bd2f725fe1b6436a828d055e4c3c75e52f7837a3a8c9918d850d9e4bdc1c282b3047e3992994c19526254c8e991805724b54c9e02b932583e2086a991d31f25fd4c8643b875ea63f1b6436a86cf05220a5404982af26354c7614a931b83e609ba923c44b0d9a119c2308eed1dba3c04035848b074e0fc498c8f090946161c2c492468f9f21d43e75319891601ac0d8931781921cf438793158fa60f92989c6cf0d9a4c46048817ea5cb1a0c33b806f00e20c84972530f8d9e06f41cc8384a61b0424985c0c926131cf4387875102894c1e07b807ca60b070c96b5303821e054a980c8770e8d4bfe75e8ea3037a1b3c10b8e3b0472399497f830507114bfe1598e651d4608e410b8e3aa5e71b3c04992f2a4db11842224773812a49b2389c7130ee54bf6026807ca5f7222c97cc87d10854bde1cc8ebca5eb0c1c0a952eb8d9e1b3497552f3855e09aa10fd2391e11085e10b801d043d4bc6367830725df0e641c052ed81224bae08b8182a5d3015405952e7892e3bb2972c6cf01b603741c452e3819e03441c452e180e20acc0f8823090ab194c38dc71b10a94b7e90486b6a5bb014c91a52db8df21c86443872110f321e436852d981fa01f296bc6cf0d9a4836048818287071a749064381870603841c047a38d320f442b385008e3f1c7c3d152afa55e1e9296ac6990d8d07ee0fd81fd0d154b4e34b92d18c161b0a35dc4f50ffa1aec38ec71d10e14b3e0538484a59b058c0c552cb90ce1c8444392c98d3a1bea963c869258b21f43c952c381a2078a3cac6d10b221e5443d52c18d5a1a5c38083270d8d4afe3e1838ea57b0d841c752bba4de00d295cc7210f754ade35286faa56b1c843dd838e8f3b22243ce52b38b1a4ac63fb879590fa207a38cc795071e1c643df52af91121e42956c2ef24e31b4493887948e2f1c5c43d86d0a5571a3c35d486190c219aa954c7690ff321b43fc47598e3a1d62953c05b04314a963fa880991122022951c6cf06960d341738268a5431da494fc86d0f294a7601780310b614a6e10082b104d14a661578266a52f0ab413452958dee19444438889109d20862c684cd90d621b441044c38986034c266529386964a2404981f3055e09a2948c11302694a3e0878134a51b4a347db83fb1f5d1b2e37f86caa51b103c7dc83ff1f594a2e09a802f04350d3e3678355069d4a26367834ea50f033c0698586a50b1aac364528386b21bba940c0d301c60772207c40f07f23ec293fc06d01fa01fa000c009000a000424583f907ca051493ec7d524f721343a95279837e161a93bc0d901be00d293ac6910b7649ce368882f24e321b443f526f83ea07dc345526d89461122935c6ab0d8549a607e81bb03b5499e25380e6a4cb158c24052638e021b2a930c6a90d91497e2b88590a4bb03f40dd81dca4b703f492cc06d00f9495e29a92392479205643a8814a4ab043c09b52538ac612120f2c0cd01b607820efc1e5019e077a928cb5306aa3162927c06d083e0202926c59b2497127c265524980da1074040524787ca491625987cf10ea1fb228bc5170cf61442921c5a10b3e1bba920c5990b2a1bba91fc49f0996033c2c3523d9ae214e46be523b837e076c0ee87030b2e1bba919c095076248ca91cc1bf0b3648de24f8586a46b01b407f841b00fd48ce22d849d088148c6368838d10f621f43de522f8d4214ac35d522d8c4a1a04339922b8ad60d7437752298ad61bba913c53d244b1b444049223911221e2910c1f904cd487e2168620a43b1a3c35c85b7243721a4416c87d1059486613d92178da21e3442b8880a42b1a0433992138c4a158c37745458aee151424a86f6a42310b42a144c189721304073520f8d1e1a742f085e50bce18a4906c6b924171be4904c867240f22244435205823e05f2901c6850cf617842ed82b5045d480634786a10d75137e26e84df006947fe1648656a3fb07e41568236a3f70b2413d51f9844a093235bc68f0d6d47de25584b119d1) (ReplayFast.packedGroup 6 0x4efc0aa815b1c2225e43668c390d9e39ac0dc92d71bc605fc017823f03ae377461f822f0ae203942c38df29b6736cc3d2899906de0db44bc86cd187225dc9dd93bf0d9e352c73581b925ae4ca46a3817f020634fc0eb8c3f0ae235f42c38d5d090e03b49a04db3983a26643d280fd12ea1b5c3378681182a01f402880530a0e31145cf8c31042204a46dc4c1d8d9a1b3c60e80911c4525d61b58974983b26643d28adf1bae305460e8d359a9631ee036804f25b130760ac8e10982b0dac5304adf80de31ea4ccc6cf1332305460e8dd715be31ee0878c6f8376054a56fcc1d0f4a4eec9df86d70cde1b3c3408db515be31ec2818e1118de147c5364adf8d9e29b469a81d718de049c56f4d358dae19bc3408502983b39ac60a87a5183a044496b80e101c607146f986f50c8637da60ec6d70cde1a0428186cf18de39ac60a8db317621b3c0948a6c8d771a3c26885250d751c7638e87fc899b13342c74c158d9e30543d282f713324eec9df8c1d1a6a36d46fd93c31c020ad49ce822f1a9607c41228df89a6b1b3c4ce86cd1a6a388e0888193030134d660e8dbd0d9e26644ce86cd18ee06e40c1817f005e075c1178c7b01ca15c42c38dce983b1b3c5d88a6d0dae19bc34081230252140c63747a58f4a30747028ea506521b3c5d886d90daa3a1c9ee81b92652389414a820b1681307636783812792070c1c482b3183a4f8c7238e830472388a60ec6cf25dd1e963d293cf27aa34d41cc8c1c9a6b1e949e793d5183a1b3c6f38e030282070c9e8838901ca4dd23d2d3d5173e34d49ea82d506761e94444879105da084462253e58d3a1ae29f1ce0327c306f49829329005e006c98f8214a7bf00bc00d821aa7bb024436c86cd0daa1b3c0dc818302fe4ca401780230036074c10a807d05223594137823f055a392297ed2fd1c814f6e43e880aa7b319dc3408512a7af18a42ee53d5a7ae4f543cf53d785b61a9417d814127a24adc44593d590fa1e9c9d553d38c022ffa9e7d3cf256b0b6c95a53d18cee1a042b78512a79f2e7c9e6c2d5256b4ad419d53cb859a0e3295ad2b50f494f261cc8e02a78f05640ab8d4290d721b443553c58e8203226f4ce051cd637a26f3cde71cd6380a3fbc87d0fed4ef634a82d505dd4eee1c586cf277a4eea9dfc6cf277d4f0e70a8e010d9a1bd470993c1a4724cea9dfcc57277b0dac1b28c1ca5730e3495c87a4a7770d9c60a53b98b7a18f29dbc2d505d94ece04886cf27654ed60e18388a76709b4135802f01c24b5a9d8c25326521c1c6cc82771c3d4ebe0dc93289cd7070473553ad81221b343678111033206029d5c2db06d60cea974c0f925d14dee15b93538942190a3a3c74710ee1c9275ccdff0c323832387d37b1b3a4bdc3878e47047208fc1208e231ac23ae407e924f26a54dee38782b72756391c11c823f1c463584028937aa47b48f46a553ab8d9e0adc0de838906264ea633b8681274f14649d2c4a70c854e8e25080e6a7430a6414d8e3ca73f129c2c3539d809e4dea9bcd37907114e6e24b8e50a7271b3c0e3830707114d8e1228e18a5e303dc9b1470f8e1e4bc497e5389856e190a9c1c1112609495e34a9256a6f701b403e80d30c854bd603781c725e94de60718642a69f121c321470f8e1e4bc615b930e8e1f030c0d5870f00da4bc496b933580364b62978c1ab24b64d841cc80fd03b5495e16a93888e1f030c0d586cd0d9e1c3c5bc8b41047e4e540b28d4b25ae00bc00d82188e1f18b497b470b828604240828db48e0f4e4c9bc8d9481874bf497b938325e20a7c36786cd037a4c3c1cc80d101ae0394157838103b60bd40c280c30e164c7c0589329088a1c1c38780f1266a355c6a592570c320b2c651470fa66e4dea383d3371c1a37b46b8810901e24d02061c6cd017e030c2478495093612646b6934f0e0e1cb438793339dde48e4779470f8d9a11149bf844b00720282385c6cf07320e0417a930f055e039406b8069053e1b343858449270a00c4982933701921cf43878771047e355c6b6932b83d61714113470b8e1608fc6b8470b8d9e0e641c082f5261e0abc0de92f100d20a7c046870b26524cac30c933326f708fc6a38d4b02124d02999c6cd01e24cd46a59257058a2de2995cddf26564dec999470b811a01a414f939701921cec39e870b0e1e1dfc3a8939d1bbe4cac999819327354e76046829f03d6186411f825b04ea34fa9cdcddf1b7e355c9ccc15502854e5e07880ed1a7d4e5611c823f1a9d4e4e13c82751c354e0e03681bd073203f40ed807d26c2006c96b472790ca1c9a9a7c069053e1ce40648499047e35b297ed2f11b3a4d3c97e92f70d9a37749c181b51cbe48e49c8c64d1cb14d3e36780850112022c6fd8e3d03864d3a97ec0e901e2354c03692fca70736746ee938325ee4e3414f86cf07320e0417a9340a71f019c0a2538d893239429a0c06726814bf607880ed1aa64bf46c95383820604249c1538b81ea03229c4c2ed255e0cea9c3c8890f494e1607880ed266a49b469f5383a60a37ea9c0c0e307114dfe3668095088a368c2308ee2a6fb1a5417692c70d714cce046933326814dee97980e901ea03c40768e751aae36540de839900da013403f808f016e12ec0f153758d9a380c9ba8eb4a6f309cc6c75377809e49fa9bad32d26254dce36786830cee06f498783210711)) (q (ReplayFast.packedGroup 6 0x3cc24680c90e7a21943e992e72803191c2de8edf27ff123403283fd07d54b9e04485391dde03cc0d88065091a032439e88650fa61cec43b877f0ebe1ce443a87ed00de03640698edf07fa004c12c93fd02ce079e00883e4802701940f3801303d60f9c9738e54a7fb061436b86d504e24ff405980b900b211ea9feceef091a369404e857109654f9e29c93c3281a500473853c38d9e39cc04984d727fd4c6698c93c3056e505476453c3a82a3b249878eb4a633058c0b2808900ca4f9c98c84a9282e0a5c15b82b1279e39b49e18e8701d600e413a8e23013d4c669f380890dae1b3436a93fd012a12942228449074a0ec42428097282e0a5c15b93cf26323b02a0bd41327fb4f9c29c8ec3056e4c3c75653e78a721b34367833727fa0094010802701ba037c13793e6a7274e4c75a54158d9e0cdc73c809309ae0ac471ac26f1cbe07cc11d8e34a8271294321540b9d860adca05541181f2039aa05d3931d594ff629c86cf066e502c738809309ae0ac413781f3281a4ff2a07c0fb052950363678093056209bc01986cd094a11229fed3fd1ca9502e19b853902c6059404493fb00ca1b3424b94010952040425094071ce64fd404a844501d600e4073844b01420a5c71154018a724fec36b86cd0daa502404a84a5088a112401983a507621214a0080f92806039c1588e74a8131b3c739809309ae0ac49ff5407894250161588642a807022498cc0f307fa4c62a00c6cf052e0a741378e68a7ff09bc72a81f327fb08ec71653fb837e06ec9ec53f99b5649b477d53f79b5e49b478053cf9d923b1c6cf8539279d4fd673c8d951cea14e49368e72a7c737dc9f18ecca7e71bd473e4deb9bd639c476093e382120cdc0b647438e86032269dc3370c3214e429d825f1a761bc49f153f19be614e46f653ef8dea3b9a9f6d3311cda0a9476653eb889611120a2c1550289373e6f98dcf1b5604240c381669d7305fc75c8e14886f186421b533185464cc29f4c2f5045d4f9e2248e72a7cb1c9c3f853e383de07b491153dd85460cdc008801302da10c412f4edd87ca0fdc76e4999874a0ec44cc83e4a6bb4d7477684911de94f5639c80c8a79f49b476153c9a6ca0a7473653c3892e3b029dfd3bf05520aac72453bf9cca0a9c76653258b8a4c9242fc87d10be19aa991c36726454eee36686cf18320dac62853b180b604d29d6c33706e54e7607180e10c854dd62de8646a6cb0a8c14c8e869b7b00e401d8d93275a36f2998c2ab1cf94c961fb83e6a5cf16f4118449b89364b9a991c6cd0d9e0d946084761a68a1d8262bd3bb18ad1d063a082590f0b206c3c2531b8d9e387c734809326354bfe70a83371cf94ae60f98290a4af043c97a47d98f721f62741c19d251d388e9b280c89c37015c1418e1183e608526eec73b0191376e73483371d0d36e636792fe982b024c26b488783e24cc23d3c06501d61e9a405c1551b8d1e9e04f807b0f4b1c9c39844d5866e09621b6c08b04b105fe3d2870b02fe39ac04886d90d0619dc36a81b926524c7c1b642078d1e4f920bfc70b1cd6081c26a8ddb01221b3436781b902fe064c6dc81550e1606e49d98e1b276228f226ac70b0f4a135410a8e6b0d0619dc01781f1260a0c922a2c2c30725135604886cd0d9e006c0dc818286db0c9426b829084b70d941c64207848a081438581b9265236d49d98207276239a2103c70b040a06e49948db50d9a1b3c12485450d1e4f944338889110e21a443e880b0f4e1a7401e8065164a2de448e8b41040e0b5419d833f06de0db412d84d500ea28f22a2c245040a1c2c3d280730d9e06e49949323182a082c6da8b41171a15141938b509b6b1b6436a8294982b1c2c73587a50d9e301c5d893d1064e2f0c1c983650f7a1f1443e87c70f4e224c19d87818cc61bea2a2c3651b69135e3678c1489ab1e043bf886510ee1c3439d80c90a8a135426b80149b6b0b5492b833b048a4ae26d9c87d0f4d34d602d821a8e171c2c6da8d351c021c2c6da8245047e37e46fd8d3180b64c923c9c7f30f721cda39ac78510361cd2385ce030f2637e43858d4b14db014492d4a2590d61efa385ca250e161e943678bb1178629541b281551c0a0c1c6eb4a2594da28946a54a6d8f261c2c536815b1c2129b63678a6d14ea0d9492b47938f2628946a582451c01289609186d70cde1a046988503144934c603686d90dae06a49b093068f271c2c3d286cf17622f0c52a8e0306ca381418387928e171e947018d310e162952698ce030f4a34c4385c70b1bf2380411c8dfb06121e4e6eb81571c211c2e38587931a9534c63858d4b1a621e4c6fc4d3184222a9a60ac1f9055a09ba3c9cc1524b51c2e3d28e03064e048c69886cf1b6629b44638a55155e1c2c43e88690c0e4f92385c2d500ca34c43d282f50f261e9c176833b067e081c105823b06da0dbc12d8dfb0f020c244328dd70ea21c2a6d9c1551bae0c2460ecdfb047e380260ac1230db21b5c337868100be015c28381a91603289452a8be9024e2b32512ca25024a04a45804a25952a04ac512499987ee381a4bac6b910f71b44434887d10f51dee3cb88570ef51e964ba899906d61e924bacdb312f21b3461c8c1d0f4a26644ba93bb277e1b3c60a8db503724b5c0bf802f03ae30fc2b88dc31b9e08fc2c38dbd01ca08ba60ac7a5133230546d989752776) (q (ReplayFast.packedGroup 6 0x15c05d4e4da6e231fa15cc0130572393477a8f07894e34ea726cb0d054602240d7806501921cf443287d30e7621dc3bf875f27ba506415a935a85730ae49e14843908621f444586f685732c341518089035e0194064873d10ca1f4c39d88770efe1d7c129836100264f7472694131e0e0ae49dc83eca8332c341518089035e0194064873d10ca1f4c39d88770efe1d7c00993dd1c9a3c1a9add35b07c93c1e032941307ca0fb420085bd0c8e3c1aa09c49f094e3c02726c06528352c360d7801301122c3404a8e4d27f2135ca06941328323bb2a09c49927e54fe63668e71091648e473a4e4d8d9a128c04a844907620e941b0806527f2135ca0693bf01921cf443287d327e6506403283e507da0fdc2e28e4ca7f31b34251809508920e940328e71283e1f4c432873d01920a5ca099330961b004c3668b0d27f2123c24a9421a4723bba9fccb0d055606bc044806501921cf443287d327f230547398e71182a0eaca0fc06507ca100473b541b87fa0f929fccb0d27f2004ca0cce8f0d9a19349ffd2391dc54fe615581af27864fde044806501921cf443287d307563b741f284011cb9491e04986cf04de07cc9b14edd87560194064873d10ca1f4c76e4b0d80262c343668ef5248e12249e7d2391e01491e73e809309ae0d849df81af01120194064873d10ca1f4c77683ab248e4d6e2008f06a48f01941f24b0d894e2c3469dc2b50c852c362539405281d0a9e14e82a71c81004e0098b0d1a764d6c9f58ec9248e4f3a9f5d3f7011206bc9f553f781d603cc9fc53eb9e120a943668ee70932025403280c90e7221d43968e9d0c9a3bec936849d264a36aa9adcb0d1a7639e404a84d7282934ee5868d3b01e23a7269dc013161a3bcc69d8ec926b64f3e6ce8e5ea6b72c349234d3b80262c347848495011201940d782ab01921cec43b877f26b6305469d8e78a6b72c34a0a5247847e3a7230bc61724453b762e283ec961b004ca0d8b0d1dba491c9ad80eb01e636749e7535b961a004ca0d8edd248e3b341528095093606c404480650d9a032439c88750e5a3674743864d1d8e4d6c9e7532584ea4c92923c1b10112506437a849b05460194064873d10ca1f4c39c88750fda1cb47768ea3248e025436693f71e024d6e13a849d264b4faca0e4edda836508c009941b27fe3b7476680950d9a039422483b1074a0a5c24d81b101120194064873d10ca1f4c99293e726b6171497e532580263b340328ec11c924c9475f4edd812a1b34072844907620e9414b849b036202240328edd0192506607580f30dea4fda76ec6f50e7a21943e9849b00ca3b7477653ffa836508c586801328423b3415286cd2836025424d81b101124fec03280c90e7a21943b893e727fe507c24e8449004e50629ffc49b011206c476682a500ca032439e88650fa650942e293fea84b392497ed2fd1c8d507e15293fb00ca1b3c72c8ec703d617141c482f5044d491e03283fd012a1b342b883e509660e942258446961b4fec33b86cf0d02491c5868c151cda0acca01c38906261462586d247281e2c3415793f59c92363e11f8e86961b503c00992471d9a506ca0f8b0d05530a7c1548e40961b1b3404a86cf04de00cc223844b03e609ac13886770cfe179424d81b101120194064873910ea1cb4a0e8d8f016218b43188c7f02c62c32766d2f71d99491ea0d80950026126c0d8808900ca1b6436686d5248e039414b84450892112c019801f074a0ec4a108c151ce239bc7349403007e03c49fa80c9012e1ce414888750e5a028c10c8706a84703c4079941724da3a5aa10c0130dea4fce732823f1d45491ea0d8013283e491c60a93f2a83f02549fd86cf01d203c407580f327ea09bc01280e7093a3a5a923c01306c24efca0d849b0362022403280c90e7221d439686f5248d507601c80a29b1f364c11d8d8ea48f025404493fb0d9a1b3c73e826b04de09c401981f3088e38ec2259247007a028c6d7541b802614e477a86f51d8636749e154198202039a71ac64d1d25004e0098e352832504a71ac01328324d4c0098e3528330ad4a0ace9d280308fc72f4e359c6a190a9c9c48900ca0eac9c953f180ca4e4e1fe83e69c6b004c7798efb01b23b9ca008ec91c6a39e49f8939326714fc61fe80131de60eac244806527e23bcc24480f3011201943e988650e7a032414c8e9ca803004c77383fd0756036424480f3011201940d78e351cf20a8c064873d10ca1f4c9f8c3e70b7a18fa71ac6cf09ae38d2009d3f100260ad414b80e501ae14e40d880890d9a5004222926d08b611241d294170c7a16f49f3935b80ca125c9ad9414a82f03c40758d98a82b01943e983e707ee393411f8e8aa81f39a4a05c23f1c79500615a93c2a7e3004c15a829701ca035c29c86cd278611241d293f127fb396411f8e96a7e3500c9f3ce51047e3a3a9e1ce93263308fc72a40138c86004c29c86770d021294a05851880274d4c00952e78d9e024c1378025281d004ea0993c305464b9c29c81b12632022403293f11dde0424079848d01921ce439d873d10ea21dc43287ed0ebe1dfc3e9816728023bbc24680f301b2037c0698edf07fa004c9fe8258a78714e436693c327ce0254252802708914b9e9a992e6a81f1b6436a86cf012609ac13780e703e6503a973c06f26324f9c15194130a7206c404480651dde) (ReplayFast.packedGroup 6 0x79e7478e87035e022403282a91d460aac064873d10ca1f4c0858771182a079a3b8cea31d2e3b4424f81ee85533a3c74381af02163a5ca0381e79cd2079c2008e9a8217042c243848b091e3a3c24582a88c370cdc17b8c1082cb08fc97e410b82ca042c30d93fd25ed186e3b8864d0216186c60a93ed011201943b88e4d035e032439d88770efe1d7c0b08e7d25fe2c323b8c1651d1d042e0b293fb0d9e042c15b838927ce0c14755410b82ca004c04480650d9a1b3c747861b182a34ec9e484a7094a4ee469b8edf1dce3b040858e708c3705949f342a9847e39420b2c0130d9a19fc33b81650552367497b85e50c9a4dc472042a982ca004c1548c150c363bc40b282a9182a004c3b842a982ca0aa40448065277e267406481af26b63b324cec73d10ca1f4c4ce4ed19d0e3a8c37a8e9c82cb0aa49c482a91a7605940d7941882cb0ff4044806502ca4d94064873b10ee1d7c3bf81e7161a10fe19b823f1c91079e044806526ca032439e88650fa61cec43b875f04a6004c6ed81e682cb10fc0b282a7053639220b2c43f0552022403280c928165034158937502c910fe7438e69281a4fba154c0130552305421f8d9d0c363b44778c1af1c993b4600982a9182a10fc6ce87718c364fb4044806501921cec43b875f0efe1dc458683371c9b19347664b0d802602240b6800f058e096230dc6cd0d9e376c30d8ea28ee339a43268e7c887f0aa407293fb0d9e129c21f93b91cba4ce221fc4a7055203949fd86770d9e1a04a0184a5011201943b8936501921cf443287d307fa019421f8ed11d851dc625282a9182a0ff4a0442a980261b3433f86772742179415481af03623b343268e411d3a507c2e284a31a2a18649e142a9a7420aa4072808927f6019436780c9282a1cf44328771161a0e2497b82f526564bf2586d3a105525054129808900ca032433b867f0bca004c586941b047e397c7248e6509460cdc7788e4ca83719dc33f85e50d9a1b3c7208ddb1d46171463a4b0da83608fc5868e48a8373a1c37a8ea285534efc15492f6a82b03949d0941b0c9a4fca9d0c4a7274206c4a0a53a1a842094ca1193a105423902a11c4a5278602240328ed6a8431b3c07280d90112503c13781f32842507c14d9362a8430394252806501921cf443287d3283e18fc2de823f27263952a0fc0e52837390411d931aa7df0ff40448065054e4fbaa04c08900ca39a4736829d27df10fc0644d339a6650249f78ec0a8133bb42508ee282170cdc08553f58c323b7a9f5c01301123c2473c93eb1de64fc61d584368c3718b463b410b98ee032430d86f30e7621dc3af810b02d94ee60d781b11d91059639e88650fa61cec43b875f27264fc40b28ec2a6e317149b8410d82da186c379810b821a042c91153718c5a345277ac7d11a7321dc3f04445812a11124cec06507fa26720f3c1e702d92c3637a8e64933b0f941f583a50756504c9b88ef4887f019439d873d10ee21943af87d307ca05960d78013011200441d5816d066e5022009c013133a004c0b293b905664e946ce416582ca1b34586801283db4e2476641659a72059469d8d9d277105960b281ed087e4ff476653b982ca07b4760443f9a724e240f693f482cb004c69c81ed087e059469d8d9d1c6931fe06487390e7a21d443287230fa601ec00483e482cb10fc69c81ed0026022403286cd27723b3424c81ef05521f4c432873d0192059491c86770cfe179472c85c518fd38d63668e34a77310fc69c81ed00261b3432182b71c6b48e4763443f9a7207b421f8d3b27723b3221fc3fd09161b3400993fb1a72161c2c481ed01120194a0c8ecd055238d40b280c91de210fa71ac6770cfe179471a54198c860adc9fa4e5d86260e220f7c49900ca39741d283ab28264dc40f783eaa8271b349ffc09508914b9697280e69cbb126403283e507da10042e28e5c887f126436687390e7a21d443287ed0fa612cc1f283eb08960e9421f93709a7307b400984a71d9a34e469993fd8c9a3a3a69cc1ed0026129c24f8d391d8e3a5c6ce93f7847e396269cc1ed0026129c7668d39277336749adc64d1d0d34e600984a71a71489e3188c7e9de31cf443287d307fa01947684ed781921cf443287d307fa3b461d583e49a7307b476684a3090e19fc33b85e51a72059471acc7f0b8a19347204d3985524fdc71a4d33893e3b8a0f6c01303da267607980f105731b3491c8e9681771d7c3bf87e1017507b600981ed09460ae44ce93e7075a123e2478d3b1dd9267615c801303da128c24c848b133a34ec697c6cd161b48e49fe499d8d9a4f3c00942b98d9a004c9fd81ed0946161c2c4809508920ec41d2844508962c3415181af0112019406487390e7a21d4432872d0fda1f4c15c8ed1007e3a3c29d937f04ea028a29dc40909650ae603283e508020fdc76b41ed802607b415c8edf002607b415c8489075b1b349ff42b98d9a1244245942083db2c3415181af01120194064873b10ee1d7c3bf87e103da0ae405d8ede857307b400982b91dda34ec9f342b9894e3bb20f6cb0d054602240d7806501921cf443287d30e7621dc3f0877f0ebe004c2b782b9017634e40f781ed07c907be2008ef083db0eb491340bb866e0a8c0d780890d9e14ec9ee8619086a097c4ce825d0896003c0f481ef03da09c43788167030a02749118d2f1a66)))) (q (q (ReplayFast.packedGroup 6 0x30440bf808d028a392460a8e6d09ae186476682b5050605940da8f071d910596032816501910a0e2488ec082cb019439e88650ea24fa40a141459b1e042e00993fb0d9a05142478c1509ae126c0b2810b0946161c60e8e6b1c0238542cd933a82cb1b3404a801327f619dc367868102ca0a0c70441658d9a02549fd86770d9e1a043a981650c750ae6032873d10ca1d4432682b91be118ee00980650c751d4e00980651cd618ee70093371c2a03c424c80c90e7a21943e9863b1332504a31dc0131c2a380424e933a8937129469d448f828a10fe366809527f619dc367868116ee0a0e7358165830600c422484a30a310516009817f02ca0a0c60a8a691cd6216c0b28283182a29a436686cf01224fec0c1811102063044735933118ea01940a28ded1b9639cc0aa808b087e0324243848f09364cca21fc065261105160b28283182a29a436686cf01224fec0c1811102063044735933100ca02340a280c90926125424493cf1e110516009817f182a1f84032873d10ca1d440a286191a5d051639e88650ea201940a2428382ca004c3668b771cd60a0c0d9810b1bc637dc91c933c850731d414193191d1d0a0e0b293bf18ea2ddc3a9828309261254244843f1e010a0e9d98271011a1b34367809127f6060c0888103262606146088e6b00ca032439c873d10ea219439687510c7608fc6de809f1b260a0c9b1463b80ca378c6e1863b1c811d4e3a98eec98eb0594009817f18ea30545348e6b1822216c9988a690d9a1b3c04893fb030604440818e6b26ba004c0bf80651a2a0234064873d10ca1d443f08d330c3205160a28dd49a670194697c1451b7d1f863f08df69a2b01947398ded1b96022c0aa930a98ef3a4c73486191d4531d60b293bf18ea4d7400986cd1c2a38047068dfb18ee4f040854c77811a004c70080f11db905960b28c759cd6307633b86810a2930469fd9329282d05960b28d3b16ef004c60e44d7a6ca4f247344165894e135c00984a7021612840b2848700ca38047068e0f1c120a740468ed6961b0eac98b47538d9a1b3c04893fb030604440818e6b002605fc032808d092a186471e8dbf1bbe055417b81430ea6213439f80c901d64ca46ca4a6980263ae242dc1b31bee37b43f0c6191bbd18ee17b939889af39ac9ec43ad9cfa171471e42b9828a3732154c7cf0e4507be00993fb0d9a1b3c7028e6d012207ba10fc01327f61b343678e0d1ce607be9a38182821706cc0db8df31cd6384a03ac065011a1c549c94013a7f6004c08580e901e203cc03a94171d2e023c154816b856e128498792e480eb042c07980f100ea05aa0f6c85b03cf1f1c3e2839282d70ae4768407583ce128408580f127f603cc0b580751d0d079e085816581e603c474b4075866e042c00986cd0d9e01d4534410b82ca042c26b92f71b3a07b411f938c8217059400986cd0d9e079c26b849b075a042c19b8c770c76087a085c16509ae126c0858ecd03de3b2226bc16509ae0ad49a744d78fc21b3491c8b0d2802135a586c16509ae08fc9cd499d84ea2cf23f0c10b1dc605942438d3b0216125c6978efa89af05942438d3b09ae3a3a3b8d3232775135e0b2810b092e34bc74e41e782ca1b340f3849b075a10fc24c92391dcd10fe366821e875b059424d810b1e023bec0f7c499075907b69758ea283cf05940f38e71092e4fe473c41e7890e50120b5ce971cd20ac4973416583ce05ac0f68d9d02c907b60b582b702164fec367838903ce07b414c899d26a60bd40448e59062637c408481ad268107b60f3810b02d64dec73a809309ae4fda0b5c1e70216004c04480650ee207b460a93c901921cec43b875f0efe07bc21f87e11d8234cc9e4877101121b34367833718ee263c0b6816b16ee003c083818504b209c413a827326fe4fd458647e1887e07bc0858771011201940f381ed182a4f24064873b10ee1f8439c88750e5a004c3668c111d8e3b349f88ec3012a49b424e93251b3d304621f81ef02161dc4044806503ce07b460a93c901921cf443287d30e7621dc3bf875f00261b34367833718ee263c0b6816b0022003c083818504b209c413a827316ee2c3431c83ec961b37546d78e3b00b62c325bbc6cf0d9a31dc3168f00887f07b460a8e7103da30540858e751cda07bc73e8771011201940f393c901921cec43b87e10d9a48e437a93ea83df042c3b8808900ca079c0f68c152792032439d88770efe1d7c15a81ef087e3b1c25086470ba6092c765443f856a042c00980890d9a1b3c19b898f02da05ac0078107030a0964138827504e64d4c6e68da71c6234ec02d80d3016507be15a8c151cea128432385d3049639ea0f6c1ed133a39420f6c1ed03ce07bc21f86770cfe179400986cd0d9e31dc63a863927e52c3607d80b283df042c0f68771011201949df80c90e7a21943e981e7133a399471e81ef01ca491a4cec23f03cd07b608581ed0ee306bc71a93b883db1dc40f6936503ce004c04480650d9a1b3c064873b10ee1d7c3bf823f1c920cdc4c7816d02d6003c0c2825904e209d41398d9326d238623b8c1e703da501ca0541ed83ce042c9fb41e78216004c74b81e703da0aa67478d9d1c823a8c36c86cd0cfe19dc36a86cf0b8a179468a8c7504760aa4129861904ae3a4c5bb926d05210aa673482af263507b60f3836102163a5c31484a103d9) (ReplayFast.packedGroup 6 0xad422481f11a9e0a3413980b3167a0734933923c88930ad403886770d0208bc18493a6887f004c6ae8d710db21b5c36686d50d9e0a4469f875304ea48e45a08b3d09021ce2217c07f182a01c40098d5701fa39cc73486d90dae1b54536807d051a013c026936100a636fc6ca87071cde0b16241818708a22ad20a2c1451d590ae6038805125b10a9e24484951e0109b6367806b132623fc1068e2a84d7032439f884d103215e203fc07f1bf638040098d4b14da08e46fc407f80fe392474380131aca29b411c8e2484ab1a94911416b8562191a086c06d00a20202085d23904d901fe086810b00fd05163678337087d042e366923902d609ac0a2826d00da042c53680fd00da024c36c86d50d9e0952135c16b0d9a48e413593910d9a48e41368a6d0c9a08e4718426d80264cfa135c67f0cee376c2f2922682d7004c6c2816b1d4501fe009807f1ae239547498a6d047238b203fc10d00fe0a9c135861b050509ae04986d90daa1b3c13580dd01a20a0c5368255852a0954136428380260a0a153c145002636140b5ca6d0589051604980130d9e357407e8a6d028a00740268db504d9051600992591ab901fe009807f1aa605ac24d407f821a01fc2248495028a186c15c414580d201fc08682a7035e02242178d9501da0514064444980261b6436686d50d9e361473e92ff1e1229b429c828d1c7609cc59e407f80263574734807f09350b1673282391c7509ae04986d90daa1b3c98e826a84b30cdc044877f0176096413a8dae821b1b5436c810d01260ac4367826b04de07cc14a8025003a0b1498386cf0562024c13781f300264e546a942c580264c1c6ae410da73a0a9c0d78089002604346b88e551ce601a40f583370c3607be7398e930db21b3436a86cf0522369413a80ed167a09643bf88770e7603242bb8ef324723bbc2458ede821b1b3422492390ea201fc217861b021905ae366923902d5043619b86cd24720a9c0d7808900261b3c6a981ef247a35f403481eb0926043443b873b0f62032416282cb18a10b160378337035e02241c593ad05ea054c081816d0ec621343c182c504b110be19b82a7035e022436c86cd0daa1b3c1488753091e09d40768b3d11fe2d0429c842f1cbe03240f587408ea7004c36686cf247a267469f407f866e0404366923900261b6436a86cf0d02357474e806d0a72263c536828d1c3e2cf413b8d99009a02dc974807f246a1e8c6e18e8b1d3613c463447518d9a48e415381af0026355c7348e3d1cf201a424985390c36004c6ab86cd247239e408080891b2a03b4064873f109a20643a881dd0b1215e23a8d36124b518ee39f80c88893112431d8e3d066e186c7208e3d1cb21b6436b86d50d9e0a442408d93089e09d459d463b8892126c30d863a8e7b12249c5463b894e1b342c3858900d20a9c36c86d70daa1b3c14884810ea20cdc31d8e971b4e09d45a08b3d0e7310b459d463b80d206bc04484890e7236646d480f501921cf4432863b1b451ce6244833701fa01a403681af01121b3c077844f01922cec39c827504ee21d470f87ed00a212cc1f7807e8ea30a9c0d780891cd2365473a8e7701da1224064873d1ce2219431dc3ab07f24c5224dc49b0c370134036930689371b6436b86cd0daa1b3c148848109360cdc247861b1d2e3bec13a85391679123e36c86d505221b343678d991b5614e42478b3c8c371b34367844f1676318413a85391d39126e36c86d505221b347348d951cf239d429c844f16ba123e536870688930a9c0d780890026354c6ba8d571aba01a407a8489066e07ac064873b10ee1d7c3bf825904e209d41398d3f1a9e023c02b92e901f2350c0598107030a059a21fc61918ad0eb624f80e68573004c6c282838dea35f212ac01d00f9087e71180a283df1a0c33b832500261b343678d531a8e359491e861a82cb0594934417fa66a054a0b5c6770d02143a0b2d36125b104363bf875f0a72004c6a98d651a5a07ac19b810d04bd05167398e7d092a38f4034873d10ca1f4c73883ab075a0fb2085c04d260d030675685391d69004e00980c102ca042a009c10b01824fec60a81ef26524c7c009870f27c21c1a009c0c1021636749fd81ef01220acc03893130d9e0e141c481d301ce129c18980131bc606d474e40c182164fec36686cf028a02545bb8e6b030600c422480e526e5004e08580130182059624d8d9c818310fc009c01318220592009c10b028a4fec36782b307120c4c1c28c15043e0a0c0489313270606146ce932903a64c7c0b582b900260aec38740138182004c0bf8dc31cd236647478e970076055412a83fd0f4d0ae66f182991bbd0a0e9d48a68843f042c0a293fb0d9e0acc1c2807100ca1b340f780912626060c9c1810303a6039c24382830192022c046821e8507042c9fd86cf05660e2418282f500ca1cf443287510506202c0a1428382164fec36782b307120c140098de683df042c0a293fb0d9e0acc1c483050026380a0b2c0f1002638020a2c01302fe042c5bb8145055e0adc63b92f7281e186498c41459cd64dcc085c01327f6019436686cf021638147438de9012239ac0c18c11005e00c40818111028a3b0c22480e5090e129424e84a303de09bc9f68ecd1d92022c0da82b901910516009810b1bd2381436686cf01224fec0c181111b9205540818023005e)) (q (ReplayFast.packedGroup 6 0x499a69bc453014134ce20e927e9a5f159c2814d2d8e461d341474d158066086a63bc2ed258a1ef41c64015a71e49ec00a41a781f6069c23980b487370e6c3774c75a70e21e2637c03307b931a6278812c98c30adc3224c57910a1d1260ec025042930461d383e696ef02d421781e096830e641944b3d838e1122147c1ad02124e3a145c28f0dd60a2a559d2730b7129a607d8471016d267608081dc93331b444c9c7c5071d263e1da83b30d1523fe0d887de91130adc1c348858e9a4e3a441c7210ded2206138821690ff013c92c487d90b620942c64877821e4ec2191c6b306390c6e18d867d064521d6084814a843f021c10f4075892201d226ac08b09a914ee079853a90db124c9a847a7810e1e9a432c6972509218e2f3928c90c3016c945485d8d9e4a4a42bc0872839103e208840e80f7019403d45b98d2216e20b3c08902cd028e04380a282d302240b4416d811205b21f4c06b07d10f9e03583e6813f021c04f4435811a10d21f2c06b07c90fb603583ec87d701ac1f5422780d2089a0a5c0670295051e03381468293019c0a4414380ce050a219c08d0865028604380a085e31a5417842ef8d2a0bba179c69505e513de34984f689f71a4c27d44f98d2613e227ac69309e90bb634a82ec84bf022c12f46b98d1e1ae235ec68f0d7913ce34984f284bb022c12e45bb8d2216ea2dac6910b6916de34885b6909b1a5c935484780de4d3241dc86d10c120be436883a8f4321b43d0477990da1de23abc86d0ead209e436882e8f1321f43c4470d90ca1c32401c86510051d2643287488fbf21d49ea47c790ea1f7a3e2c7c70f891ebe3e387ae8f371f1c3cd478f8f8e1e3a3bec7c70ef91dbe3e3876e8eb71f1c3ad4825904e2092408c82710211ff641387fc8fd7209c3f547dd904e1f723b6c8270ed9210642b8846907b215c41e47e990ae1fa2418c85710611c464448710906f22244204807911220da3dcc7b9100d1fce3dc87f28f9b1ee43e64805909a2012384c8770e111f2e43b87ca8da32214368485b91061b4240dc8810da1206643f86d08cd7218c335471190ba19aa00ac71100291c3638680148e131c2400a480b8d2a4eda3f2c6a925a51f8635592d48fa7024c94d47b781264a5a3dac09325311b2e34b86ca8f671a5c93047b180b64a423c6c69724c51e0e080924c8883025422040b7811e02da117c071045d110e04a8442888f0254223423780e208da119c071046508c60388230846b01c411a426f812609ba133c09304cd09a604982688eff024c910434b8d9e0d2a361c6970d85140e34c85028aa71b342a945558d9a15522abc6cd0aad1546366855082a701bc0a9408380da020a05ac08f016902ce04780b28173023c05c45098d321422282c6990a09140634c85008a0f1a64283408180da0202362c6970d891b2634b86c88d8f1a5c36343518d9e0d421a6c6cf06990d2636783488ee30244902417d812205f20bdc09102f5060604881808ec703fc927475f80e247f23aec0131b091d4e0098d788ea3004c6ba4741802635b239fc0131ad11cf60098d5c8e77004c6ab47398026354a397c0131a9d1c1e0098d468cdf004c6a14647802634fa2bbc0131a95135e0098d648937004c6c04495856e4e8a247d26f043911260379302887f1e5c21bc8570f1910be23a9242858b01bc63742a78c4a0a320bfc06f037605fa141c04d00de4c1a12cc62508f507be2c384e10aad060e08084c682cb206c3db41458dbe1bb41d1410b90ea1d72064c08701da09e4021809e80fb01f404880130d9a1b3c0dc81830046006c96c8d711aca02340dc9313032606149948e6b00261b346ae8d47272e34fc6a1829d00ce06cc020810b013e1cbc43b873b0e7a03246ba8493247235f2085c01304e209d49d98d56818300c41f040bb8026358203fc211243901f603f80bb1c1a382403584911c02381470180131a9603f460a8dff05464cdc0388a6d00fa37e400d8037009a014c139826d1b16381c6eb80ed08a206cc10f40bb817601fc74380131aca03f460a8e6d1d8601c436c86d70daa29b403e8e25051a013c026936100a609cc6e48d9f058a3afa05dc42f00fe01c43418677021602ec0f78165063e03040a28ebc81830ad43418677063e1dc49d280c083df03f436b866f0cee1b4c041807d26c2077c0ed8333037e1b0c20f85a28177042c07e842f066e01fc60a84d7035e4cdc03886d90da61b54367838b074629b4041807d051a007400d804f009a4d840f7826d087e0bd49d687b70f6a1ec440d884d10ee1d943f2878301763a4c6e58da50e0e061c55940bb835e1b3414193dd24720a9c05d843727c502ee05d8ea31c7607a412c443f80e219bc33b86d3065e4b441194283866e06bc6e785390dea4f8a136c07103760c240a941ef821601fc03880fd0da61b641d1807d009a013c00e808307de1b5460a8a6d051a0e2c217833709ae06bc99b82b5046208bc13685bd05ea0c249d293ad0f661edc3da8865103621343e987650f06373c1418e2d03d207ba141c1af27ba124c29c83e71bd5042e217833700fe305400986d90d9a1b543678d5d02160a0c21f8c5105862cf46b0828d03e2112221fc0131e0e48f2141c07f0db21b4c1d18449003a10fa085c0131aba1b346c2810b050510fe60a843f01f2023c0098d5d00e21b6436686d50d9e) (q (ReplayFast.packedGroup 6 0x17f42db48ad811e00a400c80930056024409d81a90dd2157c1488215115a272c45d89130252082c80d903505ee40f2456c2d3268e22b44c48991269b04a4177933926794d1e169933f277a0bb49a381290416227a9a3c20b12214cfe34a9270a67b147c99bc4d109e94ab64ad88a7124e1a5480fc2d5255a023c0488123025206a42b4896482bb4bfc0ae901989b224e6355851491cb0254048855b266d05763ac815d12b6249c16a82ef0f321db446b80d5019602540ee818b02c6236e6cf89688eb31d6446d88a3025622da46dc127024a24e23acc89911aa04a4472415d81ae00ac11792ff203e236c16d88d505de1e643ac88990052006409a80cb24b2024c048839902ba4cf480c501f8052006409a80d7005608bc065925925fe407c456892905a60bbc3cc87590732057499e901d047e408299ed34702b20bdc82a415d82ba3c8c17b8f1ca647035406581dca03f00a400c8135267a4bfc06b802b045e4cfc065801924b24bfc06b80d5012602441c4901f20334064812501f81224d1c17b901f26454d1e791815920ed407e0b1902ca033407c19b9018a67f0b6c04888a311760bbc0b18791203240b49c382f706754cf698480d5019615640ee533b89ea0bbc99cc79b0ffd4306047809301223fa4860827521854cde26d8556a66b023c049828aa667173434553318d2a255a994c701265137f640d871b0ca10cfe0498091067e37f463a532b84360a4a42ac85510354ca61b5897ca64b206c41885b4a6470dac4b4531d803200ac10d531b9c1e187a98cc81b0e36195298ac0951226367c48b5011a0ee061c80853138e3e21ca987c2d525594c2e2b8853ea6130254048930789c2155a3d2c03900f61e9442b5303811e024437486eb15be06a297fc02901aa054a38ec71d09e94bf635586c6a5ef20ec44652eb8e36206a71ece3d10314ba674e84f29c071a3c70152e7855a07e4118433984ae21e49c3833883ff07fc100868aa5cb1a2c1009288a5b3022c14c93c4a5ab07c411852d18d461be294dc1bf01cd099e0f98266a533134429f529780de145a949c5a90b714a4691e80e701224a22945c44f089a3f4a815d02b066142f643d9200a1530b24918505d8e3621ba815c6ab037a4a2a6dfcdbf07c9362e6c5902b02aa056c85e8619215140ae82e8159203e1864815505da0ba1864847528d9fb605647e1528b83c64a1637f9266a4db1bfc935c6ab24cf0ca43635263820203e47ec5261889e0282927c53908651cd613a8734a49b016c09d4735813e1cd41b65249835a04240b35247904a216a634c04918d148f604982af01cd48d6159822ea44f13c42974747881613c403d874702593d0e08e920c9e7b3d0c30c8f3ca443019c985520580be086a8fec05f006945d62d686b10d1542e606980d10c85409e24c85bf07cd404e30f8f0986c2094c1a44f079022224440788410c5a1874780c65f0ded0d0e1c283431a953bee94f87be9de7095c31691749de30dd417083489ddf181c2fe8c009ddb18c42f986529dcf169c2db4ee38b923b7e403882a9dbb163c41288909daf1c043774ed18ac2140209fc11102f504e609f801b02713b3631686f89d971bfc4264ec989b61e8a763c8411cbd3b0e15783869407136c28049f993f21a445014ec181f6132275fc4b10b253af630886c29d7316d475ac82710893ab617886670b710f8e34a881a87b30f6400f83e29d57206c38d86569d470b4c3cd82ec9d3b1ff442d4a039c1e280a74dc5710b1d3a5e2ad84db0a053a3e74788691ce93a4e33385b49d1f1a3c38b4e8b8fee20b42da866509e50cf61b2833c9d0f05dc0d4462190f220dc3104e7d8d66146218fc6b3063d39ee26c85049cef1c0c2d14e758d3a39c630386b89cdf0d9c17d4e6d903621043114e698ac2399626c85028f531ea494f93bc9cbf18b43104e518abe394272cc8370fcd395640f858c9ca305dc2a94e4d8ae21502724c089011a378c2688e41901a38f63fc84f49c771a749554e35855e0e12718c1330a0d38b6254858c9c5705dc712c4e10aa5388e1aa86ee9c3f28941c74e1983aa073c073427d859209f2709c12b031d383e420881a9c0f1dbc3684e0590f20b549c3833e9c0721ec35b4e0185aa0cfa6fcc1f304d1280e5018df313f137de04680871bd537ce046808b1bcd37c643588449bdb21ec9554deb895a115a6f4c089010e06326f3c5a90c45378e26885429bb70abc1a293b49baf1fa43b54dd5811e504223dc6eb0dda11ea335c5c9107a19aa6e7c0590169373622293ff0762494a6a9c1011aa5372e9b787d0875b06fc08083ac90db019c436927d029537263a6872c9b8700fc1fb83e71b7f0aa403d4dbda02e17148094daf809a02d26d5c117058936a60e0811702f5369e31284828ee3152c3b84da380a649220a1c1b305ee050a6cfc4e10ab215ec2a84d99822206e40c9817a9b2703bc02284530145363e2d8868a9b17362c0aa815b2171362e8138159210d36162b486ee9b0313642804d7d8b36078a6bcc02f026935d601c840908a635c603d8d6d8f4a02826b4c1c902a5359602f83e09ac3006c92c4d4b870a0e1c1ab8d4a9abb03840ed4d57837a076a6a9c59b03c1353e2b386ee9a970b849444d4786f2039a69dc1cb1a75350e26c87a29a7f0e9c1f24495838e01bc24a4317862e0c3c3454d3b856e) (ReplayFast.packedGroup 6 0xbb29b4c0df01b601bc9b4539586c20c929c8cf1b02ae3cb29c6c23f02b640e29c5cf3302ae3c7a9c1c6ab26e94dfe038806f00da4dfc797815b20394dfe038806d02b2055c78e509580e201bc0368f4f02b242529bac06f26e3136428a49d393a608944b153698a2a13842c352ada55a22929b2c6430bc54d8e94b80df01b601bc2c386ab09c214529b0c023002e04ea9aec0db019a4d6e0f1835b03b94d46903933b8c621bda998c367256e4ca61c693238f8a224a98ad2c505dd4ab611288c2a5071bbc2b4856b07b528164f88a04a453157c37751c1a6724ef28b9c23f047643fa871c017004a086a72ac93d1ca9435e06f80cd0995002639487d507fa0f94004807aa18f09bc134909385c242461aa834a9de30e9c1f983e49cbb04ec09a87658ad2140239ac04d1de11cce07180d303c5152e1598e5c89ab119c0b3c3b10881003e14f80ed26b1001e2a5920c800b0cdc13a800702ce00140078734800f1d9499787850e661354003809ea0b70d5c91450038a7205b239ac2990e6921d60d688749fdf0e641cf83489e97138c1dc868a9e0f007409a42a1819a032c1d8805d0069089e15082269de706cc0a54ef181ee020275cc81b10821872756c841101d3a4e1a98ef0941328247498a2102522bf2749c12502562a42504ca511592049c5f24a05912e22d409588a093e327c4468812911c127c609381251269250e106820b128527a603882310056039a4efc869105a16d24edc6cf06a61bba4ebc69f0d6d274626c89c58d661a2a4d0c703250525f63568ebc89ef0f0c4be84f70cca19a42dc89fb05dd25f63fd87ff10621e6c75649798b5216d24b7c6610cc64cea4b4c5f912d220c42db865f0cce1ae496382f092d31e5c43782f10cc61ae24b2c1bd2479256e2b8895b0cca1984421861c92b715c478388f4927b146c2fd83c31d1513be33284ef0b7124a6428865692271acc2874911a53e209c74982ee921b18b42d48eb90c39242e01a84df0a0604c40ed48f58ae214f2477c62b0b56187246dc35d0c4a02c414840c18036030246bc695255922de7b3914107ee450a44cc15d113222dc3558898916f1c0436348998c1e2262456d12f228a18648a748999132057406c80d7012a024c4569173238219045028619239522b644c80d702ba036432080d7005608bc45688b7239523564138852916f18ac4bc48ad844a453244cc6071132179c2f98a09113f1c04426489991321aa430388729133181c0ae85e7067e21ce2fe8a008c5f1aa419fc7010d890ce640c82dfa53e0bb204cc09905be26844ad86a112510b7e380815d25f902660ae83390e064bf416f809901b2035c06a809312460e2432188b7141d0ce604c862f02ba0b7c16d8873141e248c998825711ca27a419c833f06c24ca40b188f506b60e8a439c0990c5e248c16f89db10e6283a44ac6a70b56488a439c69305b60dac19c47af84f2400a3acc20d0b7518be06a80cb03ba0d6c380815d01ae03541c483a288630254048855f0aa90b7e04c815d026e25f216ed2470b1d04de38092fc81373a7499e409982ba4bfc04a889f113221cc09b88d712de1d6446d89650d1e058c2688879101220dc6f1853f0926058c44a808f010a024c048897904ae10c47f69091067e026404d81b50cce0b7c16e861f0e1218bc6ee475991ca25a40b180930122431c12b8978826f4bfc0ae889f113221cc09b88ad0f5e239449e868f0da21e6c3ac93bc8f5f1a3c06b802b0122058c16d90930da21ebc19d82f7045e4312456c8d50d1e1b443cd88ad11dd04de44f889925fe057443990e31216095c16d808f00520064049833f2006061c09b905a9217275c350868f0e2e21a49558525119123f690386f8916f0dac779487383ae25bc43981d7012a024c45b856b0abe27144ef89f104ae10b48b648cf8ffa13ca45bc35b011e00a400c8091114f04ec0d448738d42075c1ad808f012215a40d4812312824ef43cd887313a1226646788a7113222da456c2131015226634788fd115a226247ec68f011e02441ad85690352048c36887170f3621a491793bd114522de4538589116e147434790bc91f715ac24048a791ae0d6c45348cf830a1624991489f91fa244447e815d25fe227c2b485612645227e4728913012a023c048889f11f6233c0b18fef21a6424c26c93231da2435c296815912163d2c3d1841b121a113c86a48fb8d1e023c048835b03ae06a448b8123245e23ec43492c52779244647d889f05b61a3c488852502520bbc3cc879b0ffa21cc27a922f09a24c529a7c2ef0f3621cc955532b811e0064049802b265527ee418879693a34aac35c85f90bde23044fd8525124e27429a3c2d3024a0bba99fc2d305dd407e09181a8924f136445dc6af0a29229e3478927203e229a3acc75911ca22ec092893ca55b49c440550f790d243a6962880aa1c72354350820b10161e6c4398e7082bb057419749cf8416438a494c68f125126462d485b6925321ec73848b78d1e22dc4b289cf115b21ec917415da5fe035c065801900564964117815d06b60e6495688ad1252430410a88fb1322438e10689469323024c4c848ad86b60e640eb808f012222b42b481a9024640f2860c0190056086c99a503d85a63d5e99f82ee939710b430e4991a182264419b90e91eae08fc8804991a1ee425c17b90e29313))))) (q (q (q (ReplayFast.packedGroup 6 0x491c2c945e38a9a05f21b6c36d0f0a4b62239c12d08e60ff420085e3233201c411f915a8bc74fbc1f780df019a132c0098473025a0ff41fb840102460fbc8ed93a7098b01bc28b80df01b63cea239c12d0026048c036847307f20fcc2628fa5139a0f6e1f780df01b601bc01380170a2e178c1ed8f3b9d2e161a4e6c12d08e60fcc1fc806d098a3cec7d244c5802611cc09193ef07de037c06684c50bc74f749b189cd0a3614844f9447380da04b400983ef01b603342398fa707e23edc2f193ef03c5178e09190d70b3e1424502447380da004c6bb80711ede1d4c2f1812307de036c0668027002e11cc7db8f3b03ba078c9ae83a107323e8417b928307de01c403786e9274e140c9db8f798cf63d3634483249e77004c1f7812327cd178e60e85e29e2b47248df861922e13b96082938e98af06d49c74473a7de435a096c12d21c611ca60ed3ef27a928160eb8a04930b2614204840d23cd26168e8841323ad23860d186ee88e73b9489981e5847644120cdc017183904b603680131f2e01b47d7812d09d601b42788fa307de4e9a096c06d00de3cec0ab812301b6008c9f9812d1e2a07947a6817d0336399445a41e580da01bc79d815702464fcc0968f151ad61d04066801718ae02d405988e108e61894037851727ba27240b1898506aa1bbc1d0859d03c911ce036847308ee3eb42028fa291c34f744704c5780da01bc79d8157024622d40a1c5691cc904b6036806f1e7604140968f4d035a315c9f8412d808201b40378f3b020a01c47b580db004605f49068185025a1d143a4874d0e62050c9c78f9f017a0d1404f8f7904ea3e129f9c06f1d2e145c2bd9363139b273429389d8a7e301040c3812ca7d3159c28451eb81be037432251e980e21abc2f043f587f60fd28f2c6af0a31475613c80a2a32701bc34286790a31463e1ab817ca2b31e6c17951578d1219f428c4013802615bc94b51558d724b1c17745e3a7e6178c2008fbb87fa470a2f1d1b90b2b10448db446d88020ff420191ee80270fbc7dd85e327e211b41fe83f70802004c9fa91df0b2a476a009cfbb0bc64fc423693f7002544d6011801727d1420e10988bd85e616664fd85ba80270fbc1fb8401117a16640099082917b455476a401388020fdc00983ef0dde22f42cd91dea107100420183f707fa0fbc8f791eb23b511b67dd93f108da41fc1f79156917b037c06688bc88db4fc42f18fbb0b3611b2772c23f226511b62cc801307de037c06691e91dca102c20891d523ca11b49fb91348b33420c8ac918f0b32464a8c7d18f082246428acc3fd080246742cc9198a107420c1fe84010b3a16848f6508380e208fc8ac859921054fc67dd83ef00da4fc443193f922ae3ec29fcc06d10c60fbc9fc91571f794fe6036886307de0fe48ab8fb8a5974b2c1035157a2ae4d829fbc023002e067c09a53f5804e005c27f856307b54fce0368f971f360fe47cc53f18bc64fbe2cd9296a7d30d7409a53e389b23b428f5d3a722af4f649c1860ca2ab009c00b869907bd11b6013801708da13fc1ed51358dde22f623784c68bff05dc170834a8bc722f42f193630bfe27ca45ec8bd0bc64d8c4f983ef01be033403689cd0a4244d48aa8fa707e24f8a8aac5e326c627cc4e6852100da44d41f783bb21ae218c9f486bca26b178c9b189f3139a148445e83ef274e0fdc1fe83ef01be033426591da917b22f42f1936313e618140368fb107de18524b5c5671b0117fe4f585ff0bc64d8c4f99375127e1acc103896b10d24b1499f508380e2455c89a9154a0ff41fc208841323d541fe8f1841523cd22f62f188bc9f773eec0368f27210641fc2089080a7d321a43fb84faa1073eec841859b27a93eee7dd83ef27d2435c1fe93ee917b01e445e53efa7de438c82153ef80e208ec82953e987de3eec1fb84011cd24e9c83e4fbb80da3eec9b18f2907e64fa47924fbb8bc63eea9f5c6af0bca1a1428a4fbb80da3eec1f98f2527d222f429689f2a7d30fbc9f3ce69274d3eee0368f2880171f549aa927b26b2002c9c745e38b12178c25883ef01be03340368fbb09963eb21fac3f51f494f8e2658fb69f77178c1f780df019a132c7dd53518d0a19e428a4fbb89624d8c06f80dd00e201b47b68fb70a4e4f8c50385c50c8a3eea891c54d0b0d422e2d385b48bc7422c20085e309620fbc06f80cd00e20094265915b1a6a08ec891508ba6c64f9c84585270a36281c4ec937512a61a6c359897b267e4d443c8508b89620fbc84553e789620fbc9b1908b27c7149c28d89d927b31abc9ba508b81be033426591e28bc712c41f780df019a4f642f184030996422a9f0d2c505e5178e25883ef01be03349f045df8bc619e42ef53e1899641fa9eec5671cc94f661f793630c29208641086bca3630fdc8d853d587de435a9e7c69d0ded4f2631280b109091c5638a83ec88670eac219530d835a4c329e1c92112a6084c4ff53c1a58a0bb29dfc21110154eee9d68f96a76f12c44b553b58e324ef29d8c0db019a078a9d6c3fd081246b29d4c7230f9e0f926e5cdcb01414e9e013801707bd4e963568327067d31de1698c76a7430b341c94dc3874e370a899c07100da3dac875d0eb048a44ca89ac07100da0fe42088f6aa1db01c40368f6d21da091489a495d859a25729cdc971044a27da9ccc23904763e2a9cbcee713f6) (ReplayFast.packedGroup 6 0x20d43cd87fd29360bc2a00c49d0b4525be4b79400a89b0d9ca26549b8cd213e2a4cc3610719525e2f586b8a92b1a546f654938d9e0b848ba54918842014c21449939326224aa47c5a9291b49cc2db4eb98b523ae2711c6cf1c454b7e96f8516a91712742655489a77a0bbc1698c12a85b50b49555487812a137c2808503076204c401a5485a7fe127424253f5812a00d409a93f4a907149c2958a7e9c63159c1eb8e30a9030d6476b547f8d1e1a4460049bf802626fa4d1c013134551f60718152a8f700bc018826f01ca4ffaa2dc0e101c6516aa3cc2af28ef070c1c254758062007c09d54738352048c177547185a60bc225ec4bd01cd51be09482ee8d771a7435d5467804e519aa36c6970dfe1bbaa35c4e300691aee09486baa8d31a941b386f8a8cf037c9ff546587724ffaa31c6af0a1d518635785e4a8bf1a54987545d89f24fce3fe8832a58f4ef496382069cdb1294158945a8cbb39b432d865d0c463ab42a14e6d90f239b440493f2a8b709bc01993fea8b317bc99d9283a50622324ebc5ef13ad515e34286790a1d51560e09453822e05f2a28c367173d50069558869258a1fdca00544f8202132aa26c719267d512e7a593fea893169c2f49324a88f3a7427c544582c20d8441d82d12121510e97c944190a21942a1fc4b10ca14cee351933aa87b16a4499543b9c12194ca1cc2390b9150de355850ea86b18c46825433a53e0bcaa18d259084550be1db80310d2e1b3c35585191e960b840a9542da7c221a2a15c4d111e94a9601a82e908db1394345440f88da103a279c4d11bc64a942795429822e1462a13cefb072550969038dfe80ff180403f5423803e086a76bc6971dad4abe07081e29c033804957880aa17718b42fc90baa8430d9463e541f8976168aa0ec05f09090f4e1e98484a837397c3168841111e1be2a0cce1f2401501e3528367280d505e347869317d5505631892d0a82306e4073540f8bf24ce638b8869040d287e094812b143d24be009892e9c1f383c72f4df19be2397a27dc4fb26720bcaa06c69127e1502e0fc82ad04dd5026088813ca80f089479f5403a77a49420f0c1b903c1500627a93fd8cd20bba9f8c5a91cd94f4634e8dec90f721ec35e53c98a3a147c52b53978bd24e5a002c29d000931fe0248c7e9dc717a4771412d8bd604b2004c0f300114e9e07e8082801f021c007486d836a21b203ac0f300e945c62549170a3ab010c8ea43f588060fd24adc62d12b5400e0d8900293a31a644e84d3781de34da6bac0ef1ae938ae0a093d08f4f00e43d343838d1e0e0a70ac55f27e138362ad93a69593071456445e3838a178a262ce690989152e2b593c8838f071c2a54e098bd23b9a6ffc367256d22260e588889bf7157c7154d53837e354a42bc0eb10ad2476044808d1c1a38240458dff182a37eca068e150cfe19dc48e53fb8d9a1b3c0c080312622038c9ff81c300f94dce06e806f004e1b3406f93ff00e24dcc03e522f8d1e48ba003c1c5000d4fe637f92fc8ee307143b841a780aa069a3bfc2ad0efd4fde222844309b64fd61d88506a7e719942a153f182ee15529f7c17727cf154c3449288a7ab02240458e00a5b3129c15880e69da33b447ad823f220d3b4611c823b1f0d24762e285e513f1115e310891d08ad02e607c80b8923b4b642b7891d0d2a0224046808713fa206c43c87e9101237dc22c854113de0eec1e289e51da2275222bc621123a1a54046808727aa206c22b92d913de1ba436e84a90b454f5648e8df70fd20f8a9dbc089011a133c26d854313b94e9e0bb9122a5b302340458df31cbd491e0f8822e9be71a5470744578fd2115a48ec91d0d2a27f44c4ce0f011a022c72f491d9be624743128989138d37ce0458087042609fc3c786950da1247648e89899be616a4422882712652516170831c926708444c44621a48e18844998625274d18863108945011a021c22b87e7106e4b62310c945248e1934348808d011618844a753a7858e23e296fc91315bd4b666f9894ea48f253c31692469da3136c768528390d6081a923c945129e37cc2fe92f910a2194a6dfc5ed041a3b9a63fc4f1025d000e63f8003001a36fa904c02f0d9e0d441a481fb06ae13840be51d783e208ca8e4c689064140ae1cc902a87d30e9c1f451bf8396161a113c1eb044d436e1e29292a023404486d46058bf617c43028d26a2e30ff44c2507f8c6218b466948638c0e17cc66a446d88da218a207c46d1f72103c7de446d88da41fa304c6090c0e3342899c8d50ca5001e08f80069b5f03dc6d7512389b6154a09fc1c5027d4416345898f21d716bc01a50bb8d3a4b7c37b4f4187120e1c1a992888f6f07e43db454f823e153c90641e5a1d608fc0f24ac98946448a55ccac91562084455c4ac9841608345644e5d803e0ec472e463f821e0c0c0a9463d8c7a039431f4f3f8c621be444687a1105e0be433385c89dc7169c77386311dc5307602c80b293bf1014229804501de122c1d38ef10fa24d543e587f1078e147c2594473874e122c6c9873126aa0f921edc1dd1342076a096c69f0b4e277c35c401380de004c096847307b610041fe8c1d21750f6e037806d02463d041fc83f31e7e3ce49f783daa1af159c2834f9f832a02d27c7c4d109e53dce40f85929ec31bdc90492aa9e773dcc7c782391ec127360918e688f0b)) (q (ReplayFast.packedGroup 6 0x25c8fd881b10624a4c30c83bb2b9e4c62ae9c6ab0ad61a5c1ab84d91b024e0c09995d325c9578e38b95e18f7a1512855c1552155577e41695dd877616e2aedc21304fd55beab795d98b52187aab7c84510824a7c447956f05dd575e34a936d0cc63d5aaeac55f02ee1a5c1ab86ab261237ec270858525ca0b84ac5d2c32b154b9636792e529dd574e1e7954696b32d64ae68a3a83db07b432b51ff859247fcad8d5b10719574646a86569cab12c472a55cf895211f2ae6c4b10f09572e1e185fb09a2233aae4c695169252e464f55c79df60bbaa59cd1116f216ec4139520a7e716ac353862b243f08942e444bd86ae487ca7744b5896a12f2756cde31d5a1872745c4f927e625e219cc2130671298651e94ad14c11fee1e194be8fb704a481e44179d161f6c20b47dd90661f7420b44f3885a0f147c784f30ff6058442094b3251157162568eaaab87325c5dc8b470d2252e2ae0c20d169156fe404882aab7b1a44a4755bb878a3e3cadcd3f30b7556de349927321b502de00e802f016d56d602a813a89f704a427d47d38d9e1f4a648c4ad1921482e90592aaab6714a466055b18e361f02ad7c523179956b608081e301c61322ad0c65310a2568442755ab89461112ad4c2c70ca5569e271868aab4b058498555a3a6021f42ad0d2f9240e54d298cc2c92631567e404853eaa2f1c5c4289516ab3b0074017813aab3720343fc8f8eab3301640d455178c5a545aacbc7b7060a0d2205bc13b016d3b0e9448ec30695565616491ff0ca612c483f5593859a194aab8c2c90ca5487e00e802f2ae12d7e5af921f16e52d2e1668b4aab2318f4888501390a2213c97c92070dee1bf432f9012ab1f18b435286f6ab1b1a943168882ab170e1c9515589859212b43169318aa4f128c221505d8ade38524ebd52720ba275a437c86f107a1722ac3c129267956165c682e106960d8437d86632a5942f685e8b98ab07489494c40b7835203e405b553186ea54c2ac0c4d1242155fe285868aaafb1b443cd82ed0cc637b2985c4d1261555ee28e85210a4a29f2abccaa30a3e148c66655778ae24a52abac6a51e7d55ce56f8510aae304ecaaa556f8cc61be2ab6c2c3071955ae68784d119f92a8e5518a830a362a5aa76c0d529d922c600988b0804302440109550aad3551c1a45567804a080c13280e6aaaf555caa555658122035406b83872aa1558e048802b29dd558608092ce9283250449f954aaabf12b42588bc6aabb15c45f8555b895a1e12aacc4ad0ca1555e06e8268aaab0d5caa281bd0695554e347887aaaa30d2c1a680932a8d553e04880930699553606580d503c5552e1ab9547006a55260b994eeaa8f0b9c1748034a8fb1114a3e8518aa8b06a407c81e2aa870b245c65485a90a120aaa0c25306991f4e1a487d30d1554fe43c8809242154f61d88442a69f1a749a7553b8d2a54e621688f4aa6f10b44ad47858a521e129fed3fd0a7d54d62d5863920264b42a99c66106c2187c29f94bb84a652eaa98c6b3128954be16882ecaa5b082c176521f8c5a10b490f95230c3a094c1b08665069a0584908552b885a383c40d887904a62104903834906c2548aa94c5691b01549e31885ef0ca153b607081cb254523d643c8809103621042b88e4d11ea058433286610c464db412994ecaa4b05842a147bf8f7e0e4aa91c62d0c3a197c37c552185920d5c3c587bf23f6094ca4c8348aa3f1a54a8c501f8256062a13fc6951032206c94f843705e209fc04b901eaa3b082ca55551b8d425252a8cc7170f7a0e4aa8bc2c90ca95456367803505ce4412a89c27905e52a062958527150154465bf8d1d0426543e2fc950d8d3a4872a85c3b1088d542626c9436a7830584a524c778592084c63b521d840e487443486672781541e2b8936caa0b084417955038d2a381aa75c6cf29d5539e10994e6aa03084ca6e54ff96f652b461d54fd98760d9c65254fb8ae237faa7cc2131d4553c635294f0a9ef1ac42d7868aa9eb1edc1a454f38d1e2fbc5df8bf5173a15c434e94f186ce4db2a77d28906960abc13454d98cd2536298ac123262953b61b0834c899b133495554eb85c22742a74c2d329cf2064a6cd29f104e0bc4a6c85b8a9cb0ec4a71c05d07b9538634793d0a9bf0eec09194dda6524a4aa6dc6af220953661dd81230a0d4afe3b692bea9af0b841be8348a9ab1ac488254d3908a20bc2e454d18ab6136c02f805b0a0d3a8e34a8ea2a99f18e447792fb25a1533634b86cf05c21ab434554cba53e52aaa64c6950e2d531e1088e20919f25e44678832a59f15ac96754c5a4e625e282dc6cf20b5530e02f83dea98318e435186f6a97f134445354bd878a3a2a974c20d243913be2779222a08f14749745041a06a411c2e29040a97705841a654b98426523aa5bc0f9016552d633686710bb552ce1298de689ef148c27b54b185c23a4c1ba86ad064e1edc18e532993f60bca974c69d2929286e9949468914f1a4c97447ff8252286a053c0a7114d1d6e3ff875b02bd52be31c8c04a92f1a7ca4b54ad842652ae16982ec88b30f14349885b10324fc43f5882708b209dc86d53ef8abe0d5c9f75159a2b21b42a54c81b108223baa53c21305e53a8e75186d0a94b0d4c17083750695528e90b827e92df04ac4b7495f8026257aa50c0570169527e1b38998a93b27ec178549b9066) (q (ReplayFast.packedGroup 6 0x1df48fc409b81360b7c5be85f1296230f45fa89058d2a0b4c40c929f2a5917c604d82df1a3a0d5c2f88ce7120a0b84aea8d0b17ea1a54a95490585be026c61e890519f615a45fa8b2b85a62a667ab8a1b82463992482c2df0136286c5be45f181360b7c6538d1d16fa27b44f5869706ae1b3c2b582c9153230f417087590c5a241467d84d91a8653ac6c08e3119960ed4a6a954b1a36080435185f10692194c1b088fd91fa213a482c09b05be2df41ab8693103610dc5fa890505c22df41a48253041647ea54cc2df0136329c5be82c9119e347250dc69310324a7ca8e8bf4919f0d9c3168a1a85bf026c16f8bf9119e52c461f94f916fd233e04d82df19522dfc5fc835704261a4440d8ea3086e30fc59591fa85bf233c16f809b06ae2a62599c42d0c5a3ae254cc69110f2481c404883716be276e10686910bfa523a467c2df0b521a4404d8357183652c44ed88cf163e2dcc5998b690d4a0b4c2688711105624ca467c7011532233c38086911caa52e2467c5a90d222e6c5f18a4f0d4a134443c9223119e481c41b82d1179a54d4426860b17ed2a665f68c351532084c169884d272e182c6864a9997da2a646618cf3042613de09484f69837026c60d8b1f0b521a448544c1b8ad6026c60d820d187318b45304c1b8d222ef42fe94b8928b0b84a7a894494c31a4498c8eb8919f17ec1e18523119d24e62fe82cd226626423acc357005e552216fc69706ae05dc3558dfb09c24b942c282e11271026e04d94b105be1d645ff8c45154e0b4c80989db1a224d34680491182463d5a3acc2df013652c486d89db12221d624edd4b10e021a5c2b4938313b6338c31349118d2a1c5c4458357122215c453a958f185d244661b8a9b0fb633d23accbef0ae23b7216fc09b2962436c3ac82df0d221aaca58870110324a7c3fc8c3914c2306c2b48d810d8639941dd85e702462442530d58714c1306e61894ad16dd0b7e348870106ae306c40c95a5253e3c0416f8213166228dc52dc2d328dd0b7e94f82df05e60b4c0948a5a9e032d9c7808c2a8eb3436c348809b0d561c0490c955d164a295440d883126062fa42b48d810d860eec2f38758a607147c16e5219a1b6026c1ab95a50e022c7410686911caa523a86dc09b20271aaca58869706ae05dc6fd84e10b0a4b9449cc2e902a624e261ccc39295a2de2780c21329953b765908bff173a1c04316958f111e1c6c16386531cab179c4264ce38ad61a5c82d86ab1a8613646c08e310d8639941e78611026254549818514990f146c72a47dd8c0601e43ee875896eb3b7437d4b59abb24bec37e409b86ae575404d8b59190e2dd42b88ce32a6e2ffc5c286950e2e21e444588091bfe31141708c8904a6082c161921899c715c46758bd90d2a1c5c43c888b101220dc6ff8c2705c2324664482530c5a3c0430f4b7596ea344466f8bef0d2a5622643c357195e323c64f95390d2a2efa60dc6ab0d2215a46c086c30776179ca624459885a11625b1c51f0b1d2d66348809b2baa0d5c5ac8c1b0ae256946438b63095a1e52643c6910da221e43c7879b1012321c10991fb04a654bc644c57106924a241b0816126da198429f4c878e2e207c5ee84ad24bd306eaea809b16b21a4499e86910592217c67184ad0bfa3aaa5accb590ae21a441ab95a519221e525acc691191a328c5dd8b490426572440d85e710624a4c86d884d07763254555c6df1b0129d6316891e8137026c2b595d52a9a29d45ac8bff15562e125acd5d506ae15ac04d954d14ea306c3168c8716421a5448f8b591a862daa643c6cf06ae15ac60d862d0ae24d8c35586970592247c6438d4309b23604732813102660f3cae995472a9654540b7901303fe565428a83490bce054c18386c8990f547c5f24c1b96ea2fbc555c2c92a3d29d6355869706ae32bc64f89af177e15c431686950e2e247c4458c972b1e4cec26c8d811cca04c40998c1b195a524ca8a491f8ae21a4c38b8c8911163c0204dc6910ad6026c643857126c654ccae7891f0e2e21e444588091bfe4cec59b82e1155629d45b755cf990e57361ab95a58d221c5c43c888b101220dca5d55338136334e34895e295571aac2b586971a8613646c08e65026204cc1e795151556573466954bb8ae216a431686fd2a661bda643c6912baa321c99ecb1d16f216a4854c81b106224ca643c09b0d220d5caea86d110be1e3c5f882131d4647ec61c8b2b84a60b841a4890586c242a242fc6910e2e2144164862d2b9d1fd616695ce81371a442b595d52a9a026c5178b4916a22c542b885a9120a2d1c094885f267a2cac3fa82e1101229d6ad284bc920b18b4482856b06ae350c6c08e6502662d141e7943f2a8e404a04dd54d0d2215acaea95e50ae24d8c64394bb178629d4094809aa97757541ab856b2a9a57942b89363190e1a442d4862d191315c438b88791116202441b86fd2616187c1b094ba90bf134427585710d4a563c44593db10be4c2c16881610979321e2b58c87178632641098d431b0232241dd85fb24e9321e34886ab0ad61a5c1ab862d2bd2350c26c8d811cca04c409983cf2a8e5454809943f176a321c2f494b8abd317f4ae155e58d22328c5388bbb0c5a084caf28c952bcf04a48ac55e59a86360464183bb0bf650fc46a8978a87f17eca1f55cf8bfa194a98cc42b05921a44368878f0502) (ReplayFast.packedGroup 6 0x28dc1b3852b28311f4e26c88f48f6f1edc8238b668f6f3434a7c851d1855187e30b861f097b0d5c0bb84bd1bf5187e58e8a4d0a56343230bc09b06ae1b3c05b86990ad2185c29a84d9123e187c1ba8e93294a1acc10b816f03fe1f4c13480e50b0e15c43db88f5171a0844316912a91eb1a4447a47b7980e276c593461f86ae1a6426c85690d2215c43db892302c2255c109881910b6204430f853e92af15c41ab8b8d167216a4352895704a60d241b086fb1116223c9ed871b1c9a10b430c8b651a8650fc5ad49578ae23c02491c69106964b941b0869b26d91ede1ab869909b215c46038ba10d4a248c0b087b704a60d241b086fb1116223c9ed871b1c9a10b430c8bdf1a8650fc5e947b78ae21eda491cc0706964a24972836104a61abca578b5891eb084c47a8818923f02dc26c86170d320d5c34886cf123e1acc972816f10b6204464481ff258609a248fc0b709b2185c2b4809b0d2215c448f88190e2e23d4445821316a637fc59c491f978a53c45d048f5904e4a7c17982ed0246199caee850690bb2c9caf18bc48f6f301c5d085a91e01187e33294d88c2f02dc2b4869901361b3c30b84d906722fcc5bd8d190426187c61d8e930d6607fc7328b7b04261a641ab95630d9e048c09982f32aae1e5c8ba8831187d187e2d484d90ad21a44a744617816e15a434c809b06ae1a4430b84d90d664b940bb8bf316f63464109861f0246141c1dd92732525187e26c94dd0776140230bc09b0c2e05dc6714617816e13642b4869901360d5c1a592891d865554972836104a653b409186af1c1a345c5f98d190c7255ba25ec5851d85123e02f848e86730d5cab1833884ff180497440b781360d5c05b8d1f1a0634a4349827f0d120b441708c470d4a1c5c44583791a26134447a8617123d0de66238d291ca215bcac7427f816e026c68f8d031a520d5c13f8a751a2509fe3ac89ff06ae05dc2af834b251253bc00e80331bf61384a7685830aae48f40538442816f026c05b8b8117f609fc10982e11d46310213fc27f013602dc5c08bfb0426348c2d4869106ae0de4ab5948f0e2e21e440c85e7111620dc41d95351882348474982530f6e187c31485de86f3026c4fa837884ff026c05b8b8117f6084c6918edd0d220d5c65584bd1a1e2fb436888790ad61e3c404931904a6486494440b781363b743488357195202dc5938b8d0b52217434482e1167209fc5bd84d11076488a13fc09b171a16a41ab81771ca215bca76858304fe248c49083770be1217604d835710ba2dec268857112ae05849858cef101920ee16986a51075255ea52834b16720d8416986a525ee4ada42ec09b12460de61ab833982ee4a2442e94ef0f6e0d5c0bb928904020d2c1bc8dfb0b06074cab340b799523b7405b82e105a21a24348833901361a441ab8c07174216a4352895717e6134441d9223901a211444694ba92af026c60385a906ae05dc728856f29da160c277c95312ae0d5c0e980e706ee09feaa08f00816f32a476e809b0d220d5c05b827f1a3215c438b8879111620249858161294a0d2c6258361256d09fe13f8e9304a647e213fc5a901361a441ab827f04261b4443c881b0f36202441891f904a6322461d82d30d4a13bc17851f98d22417643c8837202716a4679c62d0c3d09fe04d835717422fcc2b8827f02c24c2c40888912b1d09fe2b885a92512094c78040b78d220d5c0bb94a506960d8405b8c071896084c13f40b786ae05dc944825306960d842af86910b5202dc38b95db27e2222c331842b20ba1bea05bc35702ee4a243db94ef10ba157cab180b702ee52945d0835725120804129834b06f2074cab3843b20263852654cedd01361a448fc8ca9164e2dec40c8cef8ff2561c51f4ca9a3f2026c76e86910da21e6c67782d105c233cc671869110f22024985816109a21b443cd83570b5232a4911856b11ea247c35286192bb62e82677c09b0d223b7443c88090da21e6c38b888b23f20d5c6778c071a3252b42b8930b18960584ac24cef8d22026c76e8879106e2024368879b0e2e222c8fc83572a6a4c2495e8ca919ca2f7c677891f26163224a5c86b10c5205843db85e70bba0804a7752bd86ae026c76e91f90d2221e438b88090da21e3c3de92fb02c24c2c5f98ca52632094c95e8348a633084c8fd52fb813647e41ab928929de1edc97d53098d2254e4981d5b704262fca654cce308b232a297dc5a90d2221e441b83572512094c30f86290e2e222c1a58361040254d42b592fb0ae24db434d86632bb61794a5752fba8c2345a90dc1bd1d8548660b093191bc547e625e90db8abe05dc1ab868905c2394498485852b1512f60bb855f097942f62719174a02715bc780427f8abe05dc35282d306ae09fc9b682530ade4f9a780c62d2b1e4bec30f4edd8136342467e83571dba569467c4edd81362fac1ab817716e2084c68486910e2e21e4a5c8ea3111620dc2f38c3305c24a24a77953504a61edc1008d072bb21ac49eb4d0d8d2242f4109957c99e7301ca568c4a99c71a445f9927129fd330e6038cb318ee312a654cbdf295a30a23e3c7c70e593116348871710f2523c42888370ca609ccaec4bf797ee1af21b6c29906d930fe6df8d16986b4a4c60dc4f105e52fde90d899097db348c6878b8108b233a25b9d5bf25252d7eacf87908be3074c07342df906a)))) (q (q (ReplayFast.packedGroup 6 0x411248bc2c70f7d0806ab1834b29de4a2418282012acd185e30b8ca2922b49b403f48c9919232645b782c9042e083488548c980fe1bfc355842f8d86179c464426580fe073c0ea82170dfe0d5c2b286cf28da1a5cab1941f0b464a5c4be8083013610bc237837d06960d240c9826500c242f4aab48c9ab86225458d88a38c5a084449c48958d220834a4747d3841a2c6a3cfca61114e16cc62244bd80fe0d5c0bb834b25120abc0e784bc8c2f2de4a59821317e113be35486ff25a512fe1b38721282912f61ab956300fe05dca7781d5004a039c21d857d1c290de6390946886730f0c65c40b786ae52641a5409b897e12dc073407f867201fc05b8d1d0136347c1bc868905a219f434382e117ea30f47ab8123097a33ec276c5690a0512f6350868f0e2e21a435c85e70f3e13b444a8d1b0bc21454110814105f90de603f80b71a3a026c68f868f13d627b41ab86cf0eb20de434c856917ea12f438b881b187a222c42095351a361ac426c8e650a0204cc88244bd8ad22caa1bcc33900fe02dc04d8d1f19f61494550433980fe02dc04d94e11a3d02de03f809b016e34a419c852b154d0ce603f80b70136538469440b786f219f434480b700fe0ce42b484bd0a56520c732850126ea230409983cd2a8d0de619c83790ad20d5cab180b700fe1b3c2778e9309b2274410094e1290614041e683d52aad13be19c8569016e01fc26c84bd0a56297c13f8a50897b538405b4379816e01fc25e868905c2436c1bc856909dd12f605b807f06ae0ce425e86168c3f14ac26646178d1e538429594831536350ca9c8a8889df53cca70827f0a56297a19cc0b700fe0ce4a7043798d1e1c5ca70888b0a3a30bc64b94fb19e90ce628e852b152109fe1698c3e816f01fc04d8c010d2a09fc34482d105c2311c05b8d130ae2563205bc07f013602dc2b4835702ee39441bc85570b06222c98a861e84ff09fc03f809b18021a541ab83391a2615c438b881b10f2222c4208809192109fe03f809b18021a54658827f05c2311c352836721b6541c689427f80fe026c6588c010d2a02dc34c89ff14020d5c3678759097a344c2b895390e2e206c676888b108254d46ff84d91a4e2fdc623407f89de01fc5fc809b16fd01fe277861705d20b9c168868904fe15a4451807f0a0614040918133077623243e98915122e28e401a852d079a2d5a464c27f0c2e1a242b4807f0a0604cc28088a309de0b9c52789410a5a0f345e6407f919201fc45148c98c2e13bc45182e117361a8461548a3813613bc30b8bfb0d1209fc2b48b8105a22a6213fc27f114613bc30b82e11192228c05b84ef1245232661a94f9185909fe05b84ef0c2e0b8458f8b9b0d4209fa277c61705d20b9c344809b09de27d42b48a750a0614040998a0b150214ac1e688c51192551a505ca0f14162abc01a8529079a335a53ac61709de29d454e82e105a21a44368879b05da084c5984a9d94ea27d42b484ef0c2e1a2404d88f5171929d6277869101364f4460349f589de185c17080b7114614745f48c3129f22dba451c957016d1f4e109949d252513be3e9807f09dd1f4e277861705d20b9c33e868913ea29d429588a30fa529d64ab84ee93eb13bc4fa851d14ea2c6a4facca909de27d454e8b1c995756aca3e4ca98c2e1a246fd858505c20ba433e81530a2901fe2d4807e987f244428147d38ad2149c29593750a0614045238133079a00d2277c7d309de02dc30b82e105a21a2404d8357187e2ce45bd85710d4a32a4a9d8b649953350c5ad862d096217ec94a4c3f8ad22a623e9c09b09de57345f944ef8fa602dc2b4861705c20b9c168868901360d5c70681770aae15bc2c285830c3e04cc277856915322484a434a998b52217634894e689df16a42778ba08fa702dc2b4861705a22a64348809b10b9187e2b485070352119c9fb46178136185c30f87d316ff544469147d38fa616a461f47d38c2e026c5c08b7f0c3e15a43e94c898d5e1a2c2d6c5ad21d52dfe30f861719122dfc109950f016d32262d480b7187f187c03fc69d00fd30d6348821310324a7c4138c3498571a446f64bf79c62524ca7b8034897b1a641ab84db02ee4b9435984bc8c3f185c30f8bf897db05dc1a5461f8c2e2c7c30f8a758d3a09fa053c0a70979248e5b485251471247e1e785068c3f185c04d8bfa8c2f0d5c30b861f124629d4295891f0ae228f434e869104264db440c885b06c24a7c408834b05da058459bc6690a7d2cc6a8d8b36953b15c485d427f8b5209fa491c61714ea14ac52a891fab9a187e30b861f0672247c2b484d9124629d42958e650a0228dc54e812307765402491c61f0672185c58e8bf1149a14ac4fa491f8c3e0ce430b869d123e248c53ac9570c2d27d6106860117ed247e19c8bf10b522c7434e827e8c3f185c1ab86910c3e1acc48f86990ad21364972817713ea1a7453a8a370a5637b253ac4d9042629d42958e650a02537c54e4a758d3a1b3c4e885a504261364a1692ab024621a4aef850693eb0d5c26c86b30d324b940bb8691149a14ac9e8491f8c3e185c053891f0d3a255c491c51d124633da4abc69127a1248e2d4807e923f1a445f0851d27a1029e3ac835702ee13846fd855f069653bc2ab85850b060df400e80250066110c05392908f6f45d4a7b954a8c3f185c30f84bd0f6e15a43e98b491662) (q (ReplayFast.packedGroup 6 0xc7242fcb31138905d60ba885e938b13844e24ce383de1552387d2f30e1e09d439d4cd3808a34da661d4a5065d32ce03c8fa69957070c9064ca9876200d264cc4410946145a648c2af04dd31de019802f0d9a483498280e318b3504c03e4c45876e110238cc71905d930fe7cd9181047e452261dc695282d30e61b2838e986b55b477d880a922f157c2748175122e30c6a938556922f157c48b8553088605d493b417182e2154a53aca7520ed2cce3588b310d15283e5078b32985700ec03d4a6194c23d548b990e6983f082c4054c1b81a2033c1c24bf7a302446c139916e971b0c0c28a4b7f8d6611b2598c2e316fd225603880dd112929a602c8a6894c32cc45304b7f85ca00d25bdc2b504612de65bc8a7b0a5632ea5bcc5250a3a29f25b9c69d24152dbe34e8f6096af0ccc05d4b45837e5512599cc5906d6307a551d579154656cc67e4b31848a08e47b34b2b9f3a461411f914c954f1acc27282e50d152a7e2b484df006a04c42814a9d97d638046384a99816223ea54ac91315031acc344831c94ef1a547024a75a16a05547d04a61a26245cc7bf4a3d85d6263a001c06b000528c602e813a941f0d9c1b28c169417054473e49ff8aca51b2089c113022a1a2a3fdc7fb2262090c7bf49418ad6369a48bc55f0aa1245687b820691930b3499848a38d16046428a489580de036c1c2831a90bf13a42a9485da7c221423fdc24104963d9a3dfc2cd10a91d6694193ce897b0ddc6a3442f802e009c03683e1084509962738442814f01fc0eb8265014e1a641ab82e10eb201fa053c42f014e2dbc3488b2510324a7c51e81292a09029e290807f014e0994359842f097a334c3488bc31966084c37f86c30bce1de640c9275253e306a25ec6b300fe34245f48c990dfe1b0c10982c90bce2a5410b84bd0fca32fc03c82510ef21efa25ec63d1a0a18c4888442f8a4216a413286b3014e12f4348807f13b610bc42f86b305c20d5c37f86c30bce1fec3488357114618b440d885b298a210438d88110776576432882530952225494447fb8b522c54517852312662d1441587e5240e20dca9a8b4e885f2dc437f842e897b0b8425e4439a4ca373421c877284cb0994290c691281d0de61bc85210a4a28c21bccb550a5a28d2132c691122a245c1328b5306f22ce2279c7211d99099648b85a900fe159427988c91282099416984d910b909961328c2489e7245c2d4869100fe159441984f313fe084c3fd84d1103220ec61c8c1e93ff2f145d083798c5a0de24fac45f0ddd232676488c8937f166417640a78c2e029a4bec5151ad2143a4abc42929224962053c957014d23262b283d109761e8c28484dd11921b740ce8484919315942d1819d0ee611f23dbc213243911660bb8556814f029c34c807f06ae116417087599cd21364359819325c911663db80a700fe15941ab89170eb239a426c8833024604cc0988501065a232433e82e7195608748de911b08b210b43fd8bf291930eec48b869111921feca6e8b3308b123265f9952b17bd1d6648b869900fe15941ab86cf1192558c3ac8e6909b2350c0998501065a26fca6d863d0c5a471a464c3570d1214043d18e31079e26fcab295468f6f01fc37f87b70cfa0b8493347b7814e232403f83570aca1b3ca3686270dfe1a6473484d92706350c09987b712f9232603f80a71192064c73449ed96e6484248bcc4b19660d9c48b47b786ae558c36787b692832c9c1328bd2922f330c5c648c980fe0d5c0e78ec28f3f0ccc1904459841a2d9219cc5a90c39029e4ab80a684ab08348fd4201878a0ce2053c0a704020b8433a82d10d2201fc2b283570d9e1e7c31386ef0e06245c46484590ff61344a5f83c519e230a42d4825488b32f7c6038b2708b22fca48bc07f0d121674728479f80fe075c3cf48c98d2234246198cf90b52095431686910e2e3ae444585372b1d1e7e03f883305c21a442b284f30f3e1fec268885b0ffa13d40948a77293e298a3fdcca516f630eca7e8c768f3f2f146038b270f3e2fca279cb7117d653e4619420180fe0b840eb867d2509029e348807f014e080441988c909e633c468c83c51d3a3e3a279c07f014e080446481d700fe20cc1ab86910ff62504254891709e62d94a8b8c928ff701fc4198357122e13cc3fd8cb892831a4448b84f316ca2064a5f8827077610842f38923841a264248bcb7b26063392464c0a7040201fc6848cdd106633e434883572a5520ce2bd8dfa840301fc2b283570d9e189ca3640a78402029c30bc1d700fd02de4169440814f1a4403f80a70c2e20cc6598d190e2e21e4a5f87bd10120eec1e18cd709762254aa180b6912b15940b08de30856065423e48338b521a44419885fa1522c9a419c0a70c2e01fc2b2883310be1e7e268862d0f3d217e30b80a717e6084c5f98a9f2a4204a4a1948338d2232945e2883309a212eca5c88a70bce0eec2104833994a572c645461799362dc442f8d0884cb17ec44a420180fe075c05388c9122a20cc132807f27f2085c37f86ab0d86179c36783570aca1a5c2d181d5039e15fc100944b032a11f41dd94bf0c2d20ce03f93f9042e1bfc35586c30bce1a5c419826580fe166c132483380fe15941ab86cf0b4607540e7857f289608040c9819508fa0eec4bc8833104e1ff47c78923122e228e4518b1c924757045dd8a710252) (ReplayFast.packedGroup 6 0xccc2788d5f17d6340c53694c6960752e458153398d2e075c1998eb71d4e357c0ea8da299fb1a5c34c947f19f91a36a25868d0d2e295c34c8a9709e22aa410892748d1b512c3469338a97719b4339850e85530aa48b954b98d2e14940948127159d52ce2c484c8a9631f3c3e454af891649169229172a95b119c1f040f7884e10a407b949d88e2373a6e5c0ef22e6113c6e5549983663b92a49c5a7264943d607990f4a9230f045ea46b98d421ae2a47c5250bf229faa41c5f9197951fe34b851f02522fea581c6970d322fac54b8125160551f65818129159d512e2fe944b0d2e181c6008129155103de07d80f7085151be34b938ca8971a5c34c94438bfa181c68150b3809242caa20c6b1064924561088914a43f1a9c90f4d858d320d746c2543f876e15249ff4113822600d2a1dc263069d31be00e8c6ea7ef4fdc732542d84225432989c0fd03b92dfe5bf8034a27757442dd45f586d61a842fa861f2626081a878c4e11889187e112861e9e773cec878823f0476443a878d0f1048a44eaa15c0330056009400e83572ad11ede34e87b6a84f15642b2817ca83f1ba43768290a50b15a49424b3f967e0844589541998b20ec403e541789b23994280940f80ba4a3aa00ce690ac24fde02e8500a713129c9c453f18d261a5452553e78ad2141a823c0930562411a9f0c2b104dd4f5e9eb88410c3a548c32d8720a7af223c40d86590df131c61298161066e0d3463853d1878216d29e7c1010b454e8e3498716a71b181c9c6539784160834600538d8bfa17cc693409f8072027a9aed26f1a694d360848168a693128c0b353438a6a05f299ec5cf0d154cc639488050a5d4c8e1d5849107cd4c6601c807aa613006c984531585b60cea986c08b01123fb2984c03107b928f6019803114791cde3e68736a60b03f40dd81e2a60703fc20f84cb0e6a130c24e8482a46f072491b52fb83f20ab411752f781a24962979c1bb2a894ba6027928ea5a7013c09d52c381fa078a4c9c99328294af61d895268ae718d42b986f6a5570ad411a52a98afa50042a8421d80be08721dcc6850aa6155c1dc95268df74bdc37d52a38946110251cd2a31472147451a4b8196e22e0428f8a3ea54714ac2928b68902f15e40b49321102d4a4e31680b713214a4632888d50b694a1626f8500a50720f4447527789ca1452933c68f267127ae2d48831108227ac2db5223a886187290ec7730a1d486602f8ca89d83118476052118dfe1b0a905c357069619d41a6809320b618949515209875a143a8fdc1b9012204049a451e1837205ea470c1a511c1477e0cc817ca3bb07ec11951d5836a3b928e6c4971de146f62458ef0825f1d3c980812ea30b024c15680e6a2e712441d583e49ae3102c2288d70a2df045c2f15123816a007c221474780761d1a1cbc39d072e1bba85bc1b5029542ce1d383f309e20f1a84fc55b224541d68a482f723512fb62b7858e96df4c8c61c499f8d5626da4b8c0f5072524461ab834a8d370b5419d461f85b60be2262c3f723b909fe038806f216e427c2e290b2825b1aac30f812d12a61aac359897b05a62444262412d8c3e1abc359867b01be036c34d812d12e64a5c2c3855b04fd24d62b38500825b187c35986af0d361acc06f80db252e161c50183bb025a156c33d827e825b04b44b8469b927e252449288a1245e219c90392970ade4cea30fc6ab0d3624fc94b856f0c3e254c26689348c3f1abc49f899f0c3e230c94b856f116a14743188b6e899b1474266461f927e267c94b856f0d36187a4cfc0df01b64a5c2c386af0d661aac33e893f019a281c4ec9361119604a428f899f20e24d748158bed03b9267e4bd80dd01b601c44cf8389277a0dac3c8904d20ea481c2e292d08cf3036c06681dc864301c403786870cf20c828b4c2d50e211c7638e86b693e720b497c8ee713d757641028253051924fe49f89eb04224d8ca8789f2911b169c445888d111e20b4417871b2875458e19286890a29431e15881ff218d44ae2b1941e9dc71a8c7714009891600224a0c0b1128111662af8458a22703b48ea4cf78ab233da0bac55f02e9280e2ad8a02a1fb1a54a3f4c778d9e31da72ec3b71cb92dde07d8b76a1ef0b9c90445b380ce4d0a005c067001511fe11d938c88fb11fc374847c87ff011c1ff83a70b6613c41e450f5881200fc03d50eb81124c3286dd427277942f638b88190f7a4a7ca898392a1771a4438b50b5809e0202854c12b2779411e08093a29c3f4b3495093bc8d73387c35c500789a2049c27a92a925993ff6ae38c389f4341c47cd815521613d8605282949df7014c93f4edd829e4d42751c14f06412dfe5988b7e9c631a2418f41218cf619f40904d4b8cfa1452010c3570122024c06a80d71a960082002c0ed000917662ec868a9c2b134427c4e0583960e126ffc1bd1c6937b6223807c9a8f04540d44d37a63e01f2691c0d1255d34860dc920c9a330b949064d17806a05ccaa84d0f8d66569a686d59b285533662958cd884af095c13d4d05832e33de2bd8e248e1f1364a6d46478e7a1c3c3234cf58dea444a236c6af08d933c60488093251130d61b28c34938b27148e647afa2c61ebc87a4ca9812a32a242fc6cd10bd33be6779169201609dc8854cef99de09cc13c900699df3ff413a90fc99cb0d9419d49c5a3be1bd48f0431d8666))) (q (ReplayFast.packedGroup 6 0x12847ec9517018e040c018801b004600a46c48d870b7a174c7ef83fb07ce1f4499081c7066a551c80185d7023e3f120e3c5d90b7a12947eb84a71fba3f54a8b8297020600bc03b826f1f960a8c7e88389038e0bd44368fc28bb3545c14b8023005200bc03b80e70bb209bc7e582a31fa208c4a7d94f28bb300a414b80232a2e00c400d802f1b12361caa384e50462175e2eb85d8aa2f3f2414d8fccaa2b0a8c7e54b7996f23f24a89c7631f992de601f83a709320fcc2de83e70fb21cac9aa806b1f9a03c4122807b1f8e4a3444383091fa24bec5bc94f11f9554461368fce8017002c1f2550f81fe020aa82c0f303554cce1f88d3e80ef06ac03b8fc9047e3f32945c1ff04dd16ce22d84c6854b03c40d5d4e71e1505269458fd080ef539c785950501c23c2c03b92d5029101de03b81bb1f8501dea878fdf0ba63f847ea84991e1601dc78580e1045e07c40a4cfc7048a3f3203bcfd51fc216f40d582f502921d543ec83eb07da01dc00680110b660aac15293331fa1543e785824b1f9954363aa87d907d554160dd928caa0300347e583ed0b7a4b9aa7fc2f5045d4cce9998fcaa9cf539c7ef8a6d1f8e091c7e654e7a9ce3f245368fc704723f32a7ecfc306263f42a7dc5d31fbe53ec78580ff29be3f62a7dc5d304923f7aa7cc48b1fa953d60da81b11f8636ac7e254f39f9e221c7e354f181160a8c9ac51fd931e47f2a77c64d1f9953b607e82451e15539ea738fe1056a174c11894e9803a496aa73cfcd01fa020c20f864d1fb1537e3278fcca9bb014c92d54db87f23f6aa6cc3091f9d535624c83eaa87f13849ff5421894650fa999d2fb25170c147e74763848208e411f8fdf1f8e3c2c32687631fb149261228fc696f30b1408b8fc51f9a06c40d78fdd1fa20e64815888924c62a8e3268fe08d371ea434d476190ea1d8492445d18ba24cca547ca8f1f4e0ff48ed4a8f87e20fdc7db452795462de4abd852d0a4e2a3a7f3c5250a5633ea7f1c24b048a449a64dd421196131b664b836518d9070e1aa81c297032e0413b82731fcd2e067f1827521312ade64d8aed02562f1251cca3917012ac694594d5156e04a455854d5824a049c58d528b946a28440958a2882e3157c0b8507ba51641ea842d4d5210a11447ec54d588a611347eb54cb9ace48846b747a581d61e92a56c0550279488602c86992441512e02e813ca4430ec4a564e639cc617042e18eea9cc7398c2df8e4e9f5335dc3468d409f3b0ccc18f4f55a442002c7a7c01107c92cae595911f229a08ec7ce4b2b9656090c11e8f549657439c1248f6683870d3c0e183489447288c57f812915951fee3fd8b2a9c8308f41218f628a7b1344720853c99c7161c67180e69e773cec7d4944b1e9e3cec7d4944b1ea54d2627883f314f53ea679d8247049208f47b24f4f84823d3a2a3c3fd07e23ea2231c4630a8e4d22a63c3df00660872a5cc01d00660f7a2cbc4d12a7d15b62cb856ca8ff12b42c9545382563d5a19fc607067d4e963479518a4570eec6c04ce38d9a036406a80950122338a826c27704ea40e275cc6911d713ff6312922a81330d641a980989e830554834498585aa3ff2439c5e70806261219fc873067e179c06a80cb1d96078a317c15520990cfe2f393a5067e05743178898867f035406b85e7274a024c0488f511e8219f41cc833ea897090c125824921c950b610d828aa79b4d548b9533985c233c2788cf111e7b3cf478682731e253cf613a82771ea53cc679e8f309ea3024c0488f509eef024c048835506993d461a9834c9e233c447a882791eed4cc605483551dfb189414a4de592662b02300c601285924362428481077610ac48643d18f460f4426e948482f30d540bc82632ad105e601a81792aa1366e1b293cc9b1b35fc6c68efc948303f40864a15948229640958a149b1b0ff47744d158bf217bc5fe4d09837a0c7a67ec1851b9533e607980f11d29051e0828146998730041068b2698e32fd41068b1e98d7017c68a83de96fb08441058b7c9607199c176483f8d2e183a38fc71f107d2bee998807a953b1a5c30a49158f9e2002346c68d28962a74292852b02b61b9c34c86e3122a186c5368afb160631ac50482950d322ae409287d298d703f4041861b0d2e075c99c83331d6e366c20f8eaf13be3aa2581c69919f608445f14afb81fa020c6c68c70922b1a34a258a9d0a4a14b4295815b0cda1a5c34c86731abe0ccc1978b0315f6075c65d8cfb17c6108c2879239122a31ac0bb94a495f7512c346815b02ae35146af8a9d0a4a14ac336867315f52c0e34b868d02b6357c199944b02ae351454e85250a5619b43398b0315f7143c0dd869706661a6457d8ac517c615ec5f09453198635240b18ba695f71a6450481bb0d2e0ccc0928afb0af6514c48a8cc315b52c0e34c81d719f62f8c1088cf8953b056c0ab81230d2e1a6458194b928fe2a8c67e8beb1a0608446f281d3153a31c46b38cf99a9a085c02f821b006607cc46d83e098e3496453680531c4d2a761dd86990d2e2fac68182110dce36346af8d4d0732358c54e81951c3635246388d54953b1a6434b8beb1a0608446a682170dca1b9c37181a90522058412981f3153a086c0bb801f1a12521467c953719b9363630d8a6d1b1a38dc20f8e2f13be38a26f2c697066637949828d5ea9731a5c34c81d72672) (q (ReplayFast.packedGroup 6 0x28e27e6c51b0a5228d239bc045078e1cdc0504fcb8d2a206c36888310f362c0c2db4fc98a5638ea7e3c7170f7a30e27e2c6952bcd210e31688429f8704940948ae49e0f221c2d8929d1e0d26fe16a89be9b67174c9554b378bd61a7c9be433ba592222c6d993db166e0cea4f4c4a313d106060bd8181038a15427d7c05d28ea0f7a7d0c0971702425c13c90a69abb025c13a87ae952703446ae4a53878a2f22511ca231526049c0958a5295272a4c0928be69e6b4dac4bc4f0b893a11023a3c1070e8d3bce249924e8e3f0454a35461f8c3e1c7c90f4e419c0e4b326c4c11102f9361e08881b902f9358607c886380aa02d2302c60510c534ce25581ec863319b433b83189a3317f431891331b7d304634a923096f32de48b0912d04763f025bcce411eea09248794b41878a16d2586c3d721ad2be636f84849547049486d4a99ab62194a4f4c3b127fd23be8c78348910f00c400f813490db21b457c812517c121b60938129158d215604a84a325351d8e3b1827504ee440c22991088ec71d8c13c916508a6459a3b1d0f908a643ea38ad0af20de05547cc463b85c234622eccfa10bb2408c0ad8f348bb305640ab8f208baf2a14543851d1515174647785ab29a5125654784091f5d121e0dc81dc880717a42d39290862717bc601430b813a528a152c3bb08562502151c62500fd0a6e349958284d3189454c41498c622152063c48d036e1f7a03bc11123bd01a603b8fcd00d20a747e8829b1f9253b4a79406980d23f54134807680d30a8c7e480691f9e0c145a040699f9a01a4a738f0b048a08fc0638fc703e23f22063c07701a2539c785823f045e3f22034cfd105463f247e6806901163f2c03b926329ce3c2c1258fdf08064b9a034c0c71f8606cc03b80e901a2539c785806526b24d540a480691f9a3f4c1228fc725aa3f542de816c8293498c03b4069a9ce3c2c03b80cd019601a46c48d871f9a3f3c180830b249207c48fe40c79f9a031c03495108243127418940779f9a031c03b8fd4820707c49024077a9ce3c2c0818077056a3f847e682451f8e04847e7410380ee0ad47f08fcd0452539c78582451f8e3f3c9028fd316f23f6a03bc0711f9a0a94a738f0b00ca01dc0a48fd926963f5c0468fd509220eac125824502063f1c7e78fe125aa221c9238309053e16f47e88fc303661c520a4c14929be3f7a0a4cfcd0292100e2e98aa282933f547e6807729de08c40a489e8863318944d04313883216ca156c1fb0461097e029925883d7107ca8741ab80a634ca0b6c48b07e230420a4cfe1094a3f5c2538fdd29b60eac046806b2a0a121c0fc8fcb05324c5ca7a81b5036e53f2090c499053e0a940a48fcb011604847ed8401110e475c7e883091f864a340d98f5482934b9c090c7631f91040e7e68fdf094201dca7381011e1608fc7e482b50ba627a2034cfd502423f1403484970922122c7ee8fd71fb2153491c40699f9a01a4063c1ab1f9101a6a738f0b029216f40348fc300ce040c7e682a5018e0ab47e5808b05663f440d9935926aa04847e2811f023a3f546c48d8707d61abc201825e8293040c7e682a500d23f0c1598fd103660ab47e5808b02d9040e0f58fd500d23f0c081802f29ce3c2c1fe83130b7a0fac3ea927b045e0bd4779814884bf1a2c2e78fde83d707ac7ee802300520eb47ec41eb805e0a8c7e4825f056653fc1518fc904be0acc0348fc3036a04847e280c7020607ac9a0808b1f960d14a0541eb805e07ac2de823084bf3f447ea810300d23f0c18c90b70eaa1f649a282a31f9206d403380c704be4d04a78950086330a8c7e482f500d215bc0908fc5023e00bc8f2823285473f340d5c23f035509a62459262824301a40b0812124ed07ae7ea80691f86040c011802900ee03a4a8280e71fb2127c24e8fdd10da3f5a0b6c0c7020600bc9a082f5046501a6034816d1fc20ad47e4801b01a23f3411f92591e1505b67e687631f9205b4785802f0232046c6c48d8704963f7c7e783090466175499e416d80d203446b0406985463f240f582a31f9201a418c8fdf023604646c48d870ba21912034c16d1fa20a8c7e48069022e3f1404480c70052034c243825f1faa544c7f08495094e12947ec8fdd1fae06c4a6d8b0c84bf539c78580f11f9907aea898fe082db045c7e28119020600bc1b0816d04be4cbc13484a7094a3f747eb9003066e07aa134c16d05463f2408d81191b12361c13485d11fbe0c661208fcc84d319140b6425f82da097c08b8fc5035e0a8c7e480690112031c31d94f902da045c7e281af0112031c1518fc900d2097c31d8029004601dc243926301cd097e011802900ee03a4a8280e709423f620b6c023005201dc7f0816d01d254140738fd9093e17620f5c2691f9505b67f081171f8a06bc1b082a31f9201a40448119018e040c018802f04d23f2c0f583370bae097c30c8fd7063218ec997816d0a6a1dcc2ecc6f51fb9175e04480c726ce377418cc4991fa909a6137909104d10a8ea6c82a2862700bc11842a3805e08ba063d517052e00bc1179517018e3f841558148838f0a8c0a540c7aa2e0a5c081802f0bb2128425384a51fb23f547ee8fd7018e08dc17a94db038e3f0c85b82a3a4fa45ca0e3c02f2a2e0a5c06382371b12361c08b811b06320c4c7e890c72a29031e2ec8fd5094a3f5c1d584a71fba) (ReplayFast.packedGroup 6 0x18f42d385e90c621a8c0f684bf282a17248fa856f173e0d8411086c1152919561668eaa8293195412a825d178621342f386b717a21f946018bff0d220b340a446b783b22fe45ee84ad07de130c77b955b14a9195632a8bd103b22ffc3488bf909621e1452a46558caa2ffc348825d178621342f3860b18060b3440d94931d5620c41dd84a92006152c59246578b1a01fa32ac1d904ba077a12ac25514a91636312905a84ab07645fc852917a2147c5f48d4317ba12b412e8bc30b1a2fc42b8925f104620a438d87c5059a0e4432a86f104a91636355869703b22fe44a689510d9a13842c68a550a3e2fa46a18e9714062f741dd83d5095a2ffc7d08c030c1614547eb86c9021e0c0c387458d83b22fe432b8bd086270b34a8c425d84ba2fa42c684d910422f440ec8bf90d6e301c3478d4317ba12b4385946318060c4c3188dfc8d6f16344108bd104ba2fa426c87010fca2ffc60181ed0ade50da12ec25d0b1b163443d8c068b1b1adc566858d0ad60d6c380886b0fba4bf43f2832717fe300c5cf8691044a24f476b862512962c9249ec6a70d9e2ec41b58f3e8fbb2f443ee8be903b22fe42588f7303b22fe449e8bfe8fbb07645fc8bd10962295435b8acd0b1a15ac1ad95291cca0eec02e927f17fe1d4c3ee90971dad16365ee94e1180e21ac38081d917f212b44a7856f04aa163432f86a3103e300c41687e517a24f445ff494f97ba5384603870103b22fe4256894f17e215c42c6881d240e4cec60187e5098647b24a7d4e1180e1384a1b487b8d1e4f4c43d46b78d6e3cf440f486b8e02395235bc1d917f229540c28593096212b45e88bdd1a862fa409c8127129e301c34e86b710d6408a4a7c7010fca42da4a5d2731b7d220e0f993e09043076432b8bf88eef0ad4923471d8fca1c045e1860b059a17f48cf4281886e0a02385c56f0d3a0952365c64d07251ade9e986b68c6f18a43ac425597fe17f40f68c0304aa2fa431b8bd10d221c5c0ec8bf90962207c2c686578a52295231bc1d917f2350c5ee84ad2176207c2c846358456080a12ac69104aa18a4441425583b22fe46438bd104aa09747f2860b23ea19348cf425d83b209745fc425583b22fe412a825d8a3e295212ac1d917f216344108823180e1c6c3f286570e020b345e141ed8d221c8499d41d983da15bc6598c070d96076474e8bd083b307645cf825d178609541668a5500f20e4c3de81ed0b02076c07e8d590e2d097665992c1180d07660f686a521b61c745ff86910c6e18d452a80790b0215fc1f7856f1296253c4a6895126da3cf41b583710eee2ec41a9870b059e0b1c3268ddd164a166c0ec936701ce020c12e82611ef51c2e34886cb04aa1c2c6598c070dfe1a5c1288eab041a12ac592921317b9436e0f6856f11922f0a79ed0bb17fd1c760f6856f0dee223c38d86cb1966301c37f8697252a194c25582cd058e2f745e18b250c4a1c72365ccb3180e1b2c6598c070bce484212accb3180e075c5e182550d5a1aa4a288993180509560f68cb3180e1bfc36185e70ade095474ec4ef18062ffc699c6a313d318c4446933a84ab075c5e182cd14aa07545e8808300f209545f485231f1509565e881ed0af6075c5e182cd1966301c37f86c30bce166c2b28e6909b2140412a89e904d234cc5ee4255833a075c52a8cb3180e07b45e18b250a8a1eec90387bd0f1215bc99d8c0309de31ec5e88bff042e01e479e825499674f4c93341ed83da1bfc4ebce8f180d1c761ac85630dde075c38541ed94aa3a740f68bc303ae2b3486d871d180e43ec2b0856317d204e409389d7216e4224277910317a20f645ff80ff078632ca87dc1ed17861c746038e9d03ae2b3486d8a55279e43ec5f48139024e440c4ebc52317a2275c5ff510394aa42dc2778bd1010601e479450fb83da2f0c38e8c072582380e86b8e6493af4b045cf84ef180618c42d38fd10ca11c7674e81ed1786075c56690db14aa1a7438e8e031806275c2928be917fe48ac7d04e03a1b6380c87cc6af21e713642874e038d3a29545f485251c051c762b0855917d22fc429284d1024e1c7286dd0db27a6301a86dc5e70d861b2e35485f3180507b61c581ed0bce4f4c60386cb0d861ab419441ed9d3a0b340f650d789b255ca74ec4a91d3a2fa42b085a2a18f189471150978c4a2c9274eca5509521a4c2d185650ac615645668bdd17e2049c74e9096a16f300c31e8631211d429e2d3921ea12f134427c83c517fd408e3498818a007182c6df8c028e172b3436786cd27f61c2c5d8816317e128965128c389fcb380c6034495892a478a71ed3cf098e168a69ac1f71a6927ee2db89fb1c793f8631686311a553f7e2d586390b9105c62c281709a330b1c68c4fdd8b5e09ba05bc62d016e25e247ec8fd0ca13e86318840297033e845c08fe49fb7136c7348fd98af64b7a7ebc515021e25f27e7c631282a4a0c2e44fcd8be64fca71ec2d505e12d9e9948e0883cf0b340f34b558b4e2d0231fc6931c79072626c8e650a0201741ee8031076a0ec4287851503924bd40a9863f00fa27423bccb550a3e28ec28f85e70ef228a25aacfcf1f9a179c5aa860b16d62db43518631111a4cec2b785710d562d9c270850e9fab1a844bac68f12e90e363bb87bd049a0e3411093948ef3084434987789fa708447e54fd190a620bc90f4fcf8b12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b3a033c35d0a7e1b6412d8a1300ce289c19d856f06ca289219dc35d06b21bb4370878080cf1b6429f835d06b232cc033825b14261bb4370833b0ade1e065738151037a455c7ce433b86ca29343c0833b0a4a2994562478197e61e045674a4d86ca575a509c6b3129639a409a810f26e10cee509833b149929961b2878117e628965b792c88f030d940b192cd0ece481c9c3878084b70d743768d7d0db214fc532853f06ba1b8437683591a2e15bc36c8a6f144a0b34551825b15fa1ef410890e894df0d9461c87bb240e1bf4533c62d029129961b293f11331289609489848db30d741aa86ed0db235f429f8a25174e291616686932a31289629f8a178d2a0c4a493c139129604d2485c62d1bf921b6018801f02791bae3078f3a8db3301c36c858102a2455c68446d986ba1b9c36c86eb129639a409a8edd14491bae37086ed06b20d740338ae70afe0d5465993110dce1b6437582710272242c521903110da3c84032859b20de0f6c0798c1b01f241a4034905f035e0a7401c8aed1b9a41b2485ca1715b61494570486d86ba1bb437386d90dd603f41ed453f921621b429f835506b21b644938a4505a20b4c4e88c08948b14fc73481231eae21b2512caa70269249e29f8e690246517c436490b8a7e4f8c2d2886d0dda0d641aa835d1afa0eec73482710246242ca2f8c5292171a54091881b0da220c43cd85b50bf2500a436c35906ba1bb429f8d7d101b2f1493385f9177d1aee0dd8ae68a7f361c0338cb306ba0d541ac86e104e215bc29f8a71192a14942918ca519063b2c3f285e7193e34cc650453f8a7e313c5dc8ae514de058c0928a248a7f1b8429f8a1915b22b042918fc30d762b8c9de87e50f2e2ba457588310b4e379229fc6e10a7e2994292852324a2313476587e50bce314c6998c548a7f13440b1853f101a204494f889110da2adc29290a9148921b68548a450a462ed43f2933b17811d6e0b18b5f27790cee0b1833a8a232e3c568812b181d08de0448539092609aa033c0671cd20d744a58135021e00a40178887226a32cc1ac86ed0dc22a4c28885a30b02242c07e89271cd2252c09a810f005e136460193710d660cb411b8c3e8a2348e428840678eb632cc1ae81391b0e16042bf806700de21b4840806b06aa0d74988903300de0d6437686e70db21bac1388a930b360f6c9348dd5070a42240748f29202201a42459067007206bc14e8aed043e3774843486d86aa0d74988813906b22a4c6ea8a67070a40423b0c86d151a04ac526406786aa0d746c3858106b21d841aa8cb306ba361c2c093110afe04e43ad83590dda1b9c36c86eb04e236a41ed80e901fa03e4808806714cf290c1b28a67024a321a533cbbb148a401c5dc4a439ac2299c5214067a06640a483390891e5201a40d78067053a00e457690871bba087c24590809bbb112c229816720f92bb62278aec9b5332cc91c4d179a2e2b9a6b0c125024e2e9a576c489043d28960c587690ece4a7c40493fc8eb70d741aa83590eb62afc56086ed144a2b3c5768d7d02712bb655f8ac106ca39a4562869313312b9e9e781da8eb70d741aa83591b0e16043ad87619836076a3adc35519660d746c38581262215bc1ac8d610b362bb409c875b15ce30e41b287bb239e4624903864d0df91d6e56e8adb14ce1d8426884f502821d6a576c6ed09b2252c7348123251e300c9b886b315da0cb45688ad906ce46a2576c2d5130a4d3c5764d878dc21b6437386ed06ba1bac9e783db1a2f06ec28b4ae795ce2b947e18d168ec32b64533902920ee40cc1b387608a2313642884d61942e358450c4d7d89b2300a6b0c3651ab31a544cc4d17a3824cda35dcae715ca2bb456086bb14313416a81901e944f289ca3e8127024a2faa513ca97144e04ac52b4cb386aa32cc1ae8cf71b5215ec28b4ce586ca21e49b693870cc633923c0c78119c92ade55b93bd178931d663a93aa8e33084416a83650e31175e2eb8cd98a4a3362659c35d06b2077a512ca251c75321e0958a6e94cf299c56d8129142d299e095812514cd301e1ac833298071aaca0b851497ff04b49ba4bd18af62f4471e4bf99b3233da5f8c67d0cea1a0c344928a97d30dac95b45478d463f7a1fdc3fb0a8d2f760df8d7c97a315649544823805e208a5e1c35b1ec12ec62b28d04800b06bc0024433892210ca18cc5630631247e24593328c8f159c48f421da63e191a0fbc1f704392e7e0759318964b12747604acd894a5012547c15723a929560389184804300b401049d78dfe44aa4a8c19d1ac1253e0c98d86929b021c986494b89b250020e0c1c125d924f633b867f0bc218f248bc0fb293911ce1f8847290f70d5c68b486b86b20a5241dc69324e107e60fc90f69047006c48b48218d2a20ea3eec569290d008600c80208f0b0b8ca7b471d842e086c0f9941e8e1f03e46e7470b81f23e7a378c05b25751b2609a813900ba280a04fc275013d1ade02c83b108ce0f722d9c49d0b650ac61588df88cab19ec8e44495892a2a3c20083f907e63e9224ac4950caa102c2028fac8cab47442088fa2892b12548e944bfa77646da12ec133026216b212ac41f083a152a110c2b3046905260a489d683b307243f0414983b22fe412e8bc317fe1a440a48bd1096217ec32a414997fe095438e825d1786052479e888b10722ffc34882551806) (ReplayFast.packedGroup 6 0x1c403682cb004a02d431289a11a8208ec6dd4025804e008c0c280db00e201bc036802502f60b841ba94410dd5009601380dd004a5294137828a8597009c1ac8185019a005c3748563016a0a5210ad0e31345066e0cd8185042a01bc0368023002e24849e182c721323d4c09a87df11950856038806d1e76179c037842f1286226c3db82cb21323d4c45081550429226e4a1806f00da008c00b82c721323d4c09a88bf0fbf0554190442f91ee180448c432180e201b481a8f1b047e40e210ac07100da008c00b8025042a0b2c09a82ffa0923c7c11d903885970b1c47b42bd85ea0cba142c0710c5218c4a308a06838f01c49bf9054804f438c0134063a156419a013c02700da018c7af89251f15018e031823f0509018e013807121de249489b4027804e438c0318285047e091484a4063a1c601c4037806d00c63ccc0a5cf2f04723cb2031c0db21c60bfc06681db033a064c0c293b1004e267c038806d00c6052c7b28f6b1e8e3c3c84a82cb057a02240d680c90e5a1f7c245895d0b3643b20a5c0db21c60bfc06681db03260614190806d085e08e47a4814b05ea0bdc8158f80829704240d6806d1f0a004c0a581c70e9e3b4499081690a6a519a217d0e3133e01b41668f5285ff009c037806d26fe10bc17f8239272110be0ad81590476406a1c6c15b02b2408217fc06f00da4e2a142c02700e20a140ac910b047644da142c07100de426411d909a84333c4467781591701009e4cf80df00e201b40138017004a22fc17f838d1e76081410c82850c4a231422182cd0bfa24e48cb861922d50e364cf88b112b20b3430588bf00e201b48f588c50c5a24e489e823b1f210bfe458895905fe0d842178959117e0c84458899f00e201bc0368017004a226c10c82c3041a3cec87286bf0c16458c95642ff92b222fc19088b1133e01c4037806d002e00944dd889b04320b0c1068f3b21ca44042f386bf0c16230c9568e0905fe20b41c649bb92b222c4217c69726e601bc033929727061aac28a93630dfe490490a842e936718acab845ff86ae17fa4afc48b07c92576038806d1ee2125c7b5495986660c82492c07100da091411c8f6e912b20b49628b03126518de1ae80b11df902f605e807a8bb334b45cf4321864225744cf807100de232c94b93510ade18dc46185ef25960d841b3831b11490c864af80dd01b601c4037832105ea0e1c2ec90752161176606e80db06420bd41c3806d133e01c44d981591f260bdc7b3432181b603340ed806f00da17640c9819f0246267c1908925130a256476186891a950c8619094eb112926de09d85d88cab01c403786551cf926ce0378367215925ce359937092bf01bc03693610bb12576038806f12ba195419094cd112925764af895d10ca179c4cf801312e651a4447871b2b2525ce31689ba92bf257c4aec8650c16037406f8645136625cc318895d230d26ce4cf80dd01b60e1c1b382cd22ed268e038806d14c121be2d3886e933f268c037929726a215bc9b48c17133d26be1228f6e9347268c037929726a215bc60b89b71d961bfc3f285e7136634cc4d74c178c6e51644d9463780e247a4a3085e70c6d303e2d385e90b69302602e9598898b1a44a2443fb87f63ee426291e687f745c41fd8fb0907720ec1778669288d301e2b485088c3b187432843399d6a0ce25becb7d18e11926324864f234109666d792f10ac60962601c09128212f166ce8c588f1f1e3c12b46098bfa18225c7cd130ae2347a5bfcd9d00f909ce1398ffa801b019c14a400b9eaa0034005463b810e02347fa45498a92128c62243518c760d449064b6faa1a4e3a5b4c62d27ad2d7e1aa834895fb1acc28a93510d021a2457547938912113c259879301452bb61d38ae495d7343c5bf4ae580d612649ab43c989e201241e44ae389d2139c01a4ae1a38e19348c04adb8082061c9304ad98ab21bfc27086ab0af61aec2894ad1837e168a560c05704352ade7a08f9291df1a54095915886a323bc1a84aa781264b6247fc08911fd132e06780e309951876226861c95471a646a74a8d86a60d22089c06d009e044a537c05307c129962708512949f41340344a4da3e2192c8cc4a4b8702551c76147ada4fa0a3a3bdc77916d110ce2198ef522e509463bd8250838b071425192d70062504a3c0c0b10c4a521235cc2110bfa26fa347c5fd1fa514fe347853f2b5e2f8a347ca47149e146c525453f8a52147c5e445118d2253121b1c2cd0d225462195c3632569096e96e930280cf0d641ae806703bd081e88d918104724522033c53f0f02081c033825b024639a461d83631331096e103853f00ce1e04659835d065626145f98acf02c64eac3d6876d04b50cae103853f00ce181c1b186b880cf081c1aa80670f0214fc288868f065639a426c95730ade0d9c96492cb11164b142fc948917590cae29f820706ba0d9c09c832a8d1f51345d9432b8f020d54288835900ce0e0419590688a2314fc3c08207024639a461d949e840f1e04033853f19660d741aa868f040e048c7348510840f32cc1aa806706ba14fc3c0868f182e4e941aa8b8f0d2a1b441aa8b8f182e1e6c1798a4d10d2091c1034a4d86aa53245c7468f86ca1a3c0918e69144b30ec4cc468f930a2e6455e8ba10d1e39023c0c06706b249b236cc40b07e63c9a19dcf2302b2409212dcbf3259a)) (q (ReplayFast.packedGroup 6 0x25f23b8c7710a2d25ee4bd828c928303e414849398d6a2502439c6251545101e34c893887eb21cc1fa8fa3080e3eb24dcd2e7051926de08a8a308737034407284c8872b0e541cd49a38202132210ec21d00f9267e5d583651779265e0a783249317034405a497ba9420a424b7c6b309b20dfa4b4c42d2951259e1e6881c92cb156437749639c620ab24aec4d925be39920b8c4e102e10dfe34c868b0dae140a1bec37d06fe039a4acc689062214624a9c61b00ce0a4a4a4c5690d0a09742814943851a2b041484919829e04d247bc94b07ba4f8a465c14f119522fe27188be838f071c65a432d95e24d1c53f432b8ac2380a175c57b14c909fe13f894119a2309462f869105d62bcc2908cc9065a21e2175c60904fe25046688c2505d62f4c62f832b19920cb43c893be865b0dac9039387256e15bc4a493148657317c348836b0d4a541c0eb8ccc85d709fc4a08c2518be322c175832b19910bae4a08c8b0702317c612836b065a46ac752860d128609fc26c86af12822f4c66889c10d3239a44a593e3024604c448c86790776420c17581f511ee2d6a195c8c9065615bc4a4c161213d250e66685711191250630492668a43058c63a427f84fe2f4c6128cc10fb62a0a13fc27f2906499a13fc52104fe308c5e789431282546a4a1cbcf258e04a453f427f981609fc7ea42858ad60a124a0d48f290524fea2a832492771a4499242df85be36fa49cc4d9117d24be26f8502924b034c07181da924334840d449198ad21a642818501026628f41ee48f783fe08561ae821491e749bc90248eb9b564bca13fc27f18bd1ffe21787fe8027004c55348d18026300a465c01315f923160098aea8de3004c37848c38026292a12ec01304b9215600988548e3f004c38f45ad802616b245fc013191122e6009934a916b004c90c45f1802617c20bcc01302f122ce0098b329163004c67148a980264a92452c0132509228600990469137004c8fd48978026482243dc01310f5219e0098ca890bf004c42f44bd802612f240ec013153d026e009809a8fbf004c59844b5802612d23eec0132a8d1ede00995508f47004c3ee478f80264fd233cc0132209195600989648c5f004c91e4601802637522fac0131c310eb600983ac8b1f004c69d40e78026039a260c013098100d6009803489bf004c26f44cd8026480a217c12b024e291a1d9c3c514f10e262168eb8864f206494f94ab05f7081431b42dba18e029a165c12527690af63129480850b0d740588941035210aca9242018402264213fc5f918b9085631280b1052508063c78834838f12b465d412d878a100a06fccc10402334206dc3571d0d03362ad83b880df098c2b580b100de0ecc1db8da680df004c1ab887b006a0d146a3406d80264fbc728826315c5009e0dc819303b5009618292fa80470f3c49a401792a2067409a8139022a1e8a009c0cd004a004c76585e7002e24bc7e989b8802f04b406f80db002e009c0128023270604ec06693f9064e438c037806d09de274c4a489f70252084478d901b02b24112096c0df004a033494b856f1d96179c01393f9064e16f435189e92735037e06d8017004e009401193830276033450281c681b7009406692970ade3b2c2f3802727f20c9c45888a509de1a9446189e9117d03369b1802480e30e9c1e34025804a04b419780cd01be036c2c38070819b0334012855f0cf104b6012812d042a01bc036801700464dd44db4215804a04b4066893f26ea228445a88cb0a3a25bc44b856b0abe22cc45c8215114a480443487f71f1e0f1445f421581be036c2c38654819b03340128bfe833708e46a840dd9eda3d7411c8f88819b009433c8025019a0374013893f01be036c0cd856f0b0e05dca52896304fe25ea0cdc93f1bf601c44b1897b12ce1a742b884cc81bb0334012893f01ba066c4ec851f042a37ec4f382cb1d350856352893f01be036c2b785870b1e2dd40bb881d06c2481c48886f70d0e0a120cdc025127e033406e922f0a5621c4412819b17da24fa0cdc025127e033406e852b245e21c44128e9b10d21fdc0378dfb1392085426784f5025224ea06ec6a5119622d4266856f0ae237ec45c40cd804a24fc06680dd116a09fc2b7857105f6229445c84e1033509fe34e84cc81bb0334012893f0a563f2443888250b1e09fc17d80dd12c509fe012893f019a01bc15e869d099a15bc2b882fb04fe259a038c02700e201bc16d42fb804e01c4037856f05b719543598e7d07323d3215ec025127e033435084cd01bb009449f856f00de15c406e836b131609fe2708215825a146206ec025127e15c42b780dd01b60bd41c480cd0a5601c40368b730c5208544c58e2523263664a308997044a09fc3178f68842b009449f80cd0a5615c490088670f3a15bc06e80db05ea0e24350806d05b60bec15e8ab71b32464c7128214864308942f99574819b27644658023002e04ec871895302520332165c81f0fee561c4a9421580e217d41b589e30d5e483a0cdc06f0a3237ec35788a90bea230a066c07100da0c840668f1d04723c7a066c23b048a4122012c02721c600940eb807100da3cec307889711e623ac468821112d24f644f84025842a0cbc01288bf1196180445040258336438c00b8023030a04d40668025064103360c28e6913e1009600b80270046061409a9373019a) (q (ReplayFast.packedGroup 6 0x145c27092869d0f2dac1058be49a9f017c02c8294989b1b3c99c8d4e9213181c4844bfb870201f245ec69522b117b610888bc8b9717b42d385ca94af295c5fd851f17d514ee28e8a6289131224226853a968f1d343e784971e9e315a4fac45d13e928be16382cd145d19163998c4d255e191223fc15b08fe056480e4a75859a0b1c5a3433b94ea0cec0ad81571e6d39f697d828a9cbb486c8484b3180362cc2220cf4b0881395630d82949c831ccca2746c78d5a1b1a71dc6e10dbe06a40dc92c28707181c1c14e318c62288a4bdc4a30b0d25064a0897a9c4b15c495993369c331b342ae82bc9c133a6c95893369b931acc6e44cb78d463f3a3ffc7ff095a32da702c5f30c623812644c3bb1911381697595a8998b15c46624e038d261a545f24de596e204ac55d4d0d8a9609a41dd842b1a193776108820d162d1f4e10887d2854b02dc152922298bf15bc28b48a7914e199449d48a58d120b8c17293f70a06229409a496398be130a18dc6ad0d2e258c18d4a4f80d2293c13c90589bab08341088a289b9b2aec0928a3e9b930b947514da982a206fc7188e7c9b4f221c3234d9d9b0e22926c7c569026630249f34d8782660f549f346f98c5a1be42fd8f349afb008c40e83d702661422697cd2f07ba14126b8c5e9180927ee2d389fa9ac307fc1464d4f85c222ca038d4b100e1351e2b486b11cca04cc12e85e104562292242c0ff090934ee131942a9a671a249fb4967ab7a0522462c689118922964b388a49a5b15ac056941c87a715ac05683d29a2f05cc9444d0f88461852684cce70de133be108814899cf00cca1145d78d6a175a66bcdab02a60ba44884cbb80ce0d7a616ccd7052921d61e284f88147028c6e48874950b18c452149e99b5e373c21143b393d20eca521c5ed214d25262ad89488c6b156c54244dd8b5e18d2011c4dd004508de0d8823680df024c037401780aa005a438c1851485174635185d08d7b14ac35e8871104a51fa50ec62d0c39242661689749207240c1b289088f2703bc3c947618ec228720f2c1e519763d62671c22b064918d61718634863f1accabf831e85030a043cb4bcd8956557c5e643078d661a2c28a830700f9335e146886301a209ba49fc93f2121333630d81eb08f93326015802d0b61330630d8290997707947b582391f092d4e1668b52997333b4689842d1a5132d69378d8e951733a466e851f15152d4e1638b52996712ec78547818ad61e022dac5fb0b69105e1e184169863026c93247ff89561ffa260c4c10845037e61880de95671a4455949ed878a27b2654cd030a3e347a543cc6f131e16c253cca8714f132965279036992b51dc702855299170ed42d84c2d8cbe30b2644c4a908f5321e66b8cb9085a33225a0c3c528ba2d021d9ca7b076629fa641cad103b531d62d28c2c98e3121462fd48b090531563169434989f1b349144c4d81a2034c3224c45a73e145a618cc311a060efc1e18cec98630f041e18cdc95fb47dc57e49d993b246a2363c6ff0d8d25963668964985b1a44a464c259b562cf41a54c17a5160a2a601d19b22ba08e489249918dae1b3436a807d283226425eec61517b914f62b8853c97ff18f483f91ca8b5b1abc2d685e497db11442194bdd8c12126a263c49f098d2e064be803124392dd63578fd6917f11b445f8034825f04140978ee496e7421483d907896b708fc80e4b339e3608e478e437986f22dc42918a3e966300c41ef4afd997212b466642038406004c2f24a7994f212b453e45958b2a2cc2543c4b109562a1a2e1cafd1ecd17068a48159213916fe2df85c10b8646ea2dfd1430b7e453a598d1b91f763e6a57ed14307fa451a575c40f04fd26be4d793991ebe08fc88549afa26e26bc877406395d608fc0314aeba0aa0554851499da48626724c8c4850889186606880e103b90ade15b937886730ce44c843fb9efa3efc30c8fb487eb0fd41fd48fd8c5a23f225fc4bf15d646c47cc45958b2a3e641fc8f968b2b10042ca46498c9247d48cf864d23dd2bce31283da95d74eb41f88f9495c703949c04adba502513a2dac693103620c41e185b50cca229a560cfd12ab12ade2b08aa789b239943558fd69293136c54283b10aad22ce8ba85ad116522d64a494ea90f718dc46d854b04d207cc049805f076222d443d817528f52a8e33284f8850b4cdc7c7812305090a4e049808f05252a7e00f93fe85cf03cc03d41c386aa0b9c131928903863622542c4db1862427a541c2112955299666d84ad19f529762a5886704d12966108820d16291ffe2588ce6885f10bc3ff8ac287a33b241e8489781ca225a4fbc0eb13ed256634a9168886319f44ac406d886201b216dc56b05b529360778ada813f03ac04f49b789fa26da06dc55f01b5292e0808bdc904700c4411463b811218ea323c4dd0c8d291e34a90bc940f1a4440c461f8d4e187a454c6cf115128160188e5c83b31aac0ec45d18c7217421e8c56707a1225e06c8896911b17f444649f7808a35c240bc1b1102d1d1e0ad874682f33ddc0bc49f1803e02bc02e948493d30f0c1e08a8493cf1abc4f1c4d912f9018605680608c931924526428587760a12292c6dd0dc20a3228ec5250a3a14ac52c49c98ac227224ecd0ad02b23e4a350c6a10d3e310a292ca5d0a4a30b24e9c56913931abc26c89c19fae39924ddc03109c6) (ReplayFast.packedGroup 6 0x43120d0cf67033f1004032c3ab09224ea45cf4027818e09d48a382b11ece45242e0815b0376412c56f86b300ca009c0f192c10a4e136444b944e804f391c13a914705623d9c2e0914902b6412c56f86b300ca031c0dd810f124e067c722924302f606140138cf70b36452c2d090c503ea3ffc01c80eb28ea28c48a087c7228a27d4785417b8b3e16842cd93e309b211bc44b8e3c804f009c0c9953102f501961588f670b8245240ad904b15be043c0dd8275228e031c0d084b907fe0194048819306fa05ea032d13105623d9c2e081bb04ea451c0d084b9018e0ffc317912f0532166c8a585892292056c82581f51ffe03ac03290c519ee08dc8a28a0519650ffe13a914707fe068613a914705623d9c2e0914902b6412c56f86b3021e068454088971346350c9268a6083430ac47b3914902b6412c06385c1037607740c990c5034206140f18adf021e07d47ff803901d609d48a3837b11724c1c8a29239229625743e38a3122810ffe2cd82b11ece17048a4815b20962a5456f42b184ea451c490859b2296452496e91410562107c8a69143239a1f443e58c7b14da412c1ff90e69243248463d904a9243452413a914725ba4504063812302ae42740dd925d180e248436f856b15e645141cd88b895e745240fa8fff08a2336497e8a8a924309d48a392dd024645240ab909d24ba301c06381bb26b64c148a081f51ffe06a408b8dab2a624b0449085270a6a13841f7891322862b245f6914483eb186c0fa49df9b5e2bcc978427584ea186c13a81f59ece07d482585c111ff01547414857818e097a3f6c44f248907d60fa8f6687e33d9c01c805d09520ec48a291430b8633f4947427584ea45047ff80c704be3d9c01c83f1030a4524208815b20961fb43f7ca05228a372c8a147ed87e2031c13a914104be3d9c8a4815b2096170456f86b3021e10440c28fff0072450c6e59145136e1cde04a8e451c8e1fb2285d31d1a110fc613a9141018e097c7b391490b82056ca07904a84eb09d47ff426784ce1f2213ac27522910aee22987368563031c04141f582b64522065cf6721ea1c8c3e7891f2285031e07e80c7228204048a38f672286247c3e8936f01a6033c06886011ffe114c15840c781fa031c53081f52409031e06380f91ffd031e8a48101228e031c8a080cb04eb277c8a140cb8576034489880fd1ece0fc43d2827104f209d48738df9225d031e15d913101fa3d9c1f880c70f4a09c413c827521ce44bc02f8e10818f032c06380fd1ece45247228e470b82056c825810f0a1a142c4c787ed8de2298215dc44b018e04048a3844f228a114c95e9140856344c4163885684cf1f3c48f40c78202451c8a580c70b164522063c101228e452c1f880f91ffe03f47b391310072099c8a280c705761e4a133c0fd1ece44c46408101228e12341f880e904ce12cc3f78a6126de215c13882750561099e080914701a6112c229953d2281031e7b3803900ca44c40438101228e12341f880e901a2113c3c984b304e209d43f68a61225e23fc0638267218a0d1489f4c81a262453c080864d228d0fc61f78101228e170c8a183f11df64502624c27104ea38448974c158f4a444c138827521ce0ac6158912e98172b248624c058d2221e2486cdd31ba21bba152c5a90162243425482a495df0a7432942df858e083416f4201858e08342fe820090ab21541d6826885f70bec2db48838c6e220c46d4a7b842e443a217c42f14f62bbc0928bc8971718b498d4b7f8fbe0c8a587c6cf28b64b5a572cd270d1e3012556c0230ace0d548488d330f6d2a8e2168b6890771a4c41d43d38c4a12d41e98a5c8f1712d4134427b9a4e281c94f8c0504f62a0c6244281858e547410582808b730bc4a4d87990b721ff4551427b980a349c13d8c810422235a3c3c6952636199c7ab427b980a09ec1088d2684f71e2c749827b04c62ab43c382f28f1734ac3cb8831287a349a3c3c123024a04a45878d070ad21364a758c8b0a0d09ee6958e9304a62e2c60282c7041609ec3c58787253e20dca96866719e516ce22d92330b6631bc1ec930905423a5a527c50f0a2e1394162493da2b6466411f8fb690df174c15a92d48f8f0ea42288ef30f8e0282433c6911c051cee6b88c008d3f1a7c43794968e73293c65245dd803a35e226bc539102d0e966f28b26866f074c42a42f78266137a15bc2b7272e2e1a15bc211198503fe00f80ff0176007c07f82b70d9e0bdc977807c85ef007c018803310ce1d0439f83f30ea50ade00f80ff0d9a0e9401880330bba0adc60a82331b6648d4117873b27da16f43ae873d16fe03843a0808b0c9a4e1496b875115ca15dc91c93b8856f1b3c01880330e7224f415b93e1273a135c39d92d70aee0cdc1628c0b05ee1c1a49ec67f0cee1d742f2907e8bbb19fc33b849b1d6a24f43ae85dd20fd3ad6117873d056a192c3ae40ff8d9e1cd404080d301fe4b8c4c84e09839618ba5d8c5650d9a367c2bd8bb113ea168a66ac56903b1307e28f8e08887f18c466a4257858e082c12b843f183d31061668c4099c71a4434a8bce98b71a2433d8ce298830b1c5a6435f833e0d7a29dcf0d1e2608e4787451d8a761474619851f1881217e42f8152984330841b58c5a9d4b01ac046849126b13a8e398935502da16f43074af98dba2be252cca59177e082c5a64e9d8a2a)))) (q (q (ReplayFast.packedGroup 6 0x412c7b3803b004e01948a384110b1601ec3918729100a02fc0509227228102fe3e79145094a450c8a7863129a902868a48065228e162c7b38411091a009c000904b007601ec39587f30966112c0b385351d2e0f647b39149228e1044000904b004e00ec03d8723102a1f3c2c5848d228610a42f3895f07d615e41d781b7196d01968a48f67018e127405084c90002412c01d8027018e3914723844b08c2117422d845f1ffe4504205807b00ca1c940c2818726de43140f08397226244fc60a86f5229d02867b380c7014204843fd40a18b124524000904b0076009c8a0840b09e22bea04fc2a900f5004689880a11ece004404f805f004e170c62487a68143004404f805f24b5027e00894dd14c100468a39141002210148a44011a28e450401380012096452466987310e9203bc2788c6900220aea03bc467018e373c000814308ce0ec402c83e0801300048258187020e1c8c392810b26de05a4000904b030e031c0d881af229644fc2518655001101c629a9232809f0ec4919845b1d2e29ba022c0012096041c24b8027102e14d4919914100734734ad18c68800743d49f28488800300e4001800127c604e201cc039228e450c8a492dd1ece100401c914725ba3d9c00189171ffe01740138b9f0e461ca43a68805008a13ac09e810f022207d484e4045a29200042c480270a5d00e68a191490006009c06383f900721fc43938045228a013c7ff8b9f046d013e23388628073450c01c804f22920fe4245805d000216240388f6701e612cc22583e080e3031c43f404f800621b2022d14907f24f3201cd14322920fe424580030002162406380390762008c8a28dcf1ffe03bc3f6403989fa13ac8a1914907f2122c0008589004e14bc40088030f9e1fc48b9914525be15ec25192a309aa112c7ff80ef0965000e0018132801344bc04f9130800731ec7b38039000645040c28001004e064c8628009213a33dc022914707e2170c032844b089e111c8a24045804e48cc8a49145033e450a004c027035a00242cd914b051e1d3c990934d0a6a14e49199144801304240d68027110a451c7b380270e462e7c2089148800745240c280c70006427400480450002009c20580651aea27dc2259147228a12742cd8adf0d6643c42874009908e3d9a001c00100121f5400191428013009c03b4003a37a47348a3859b2295000601380c700120fbc00080712282000c0658185009e112c2308fff008a01947b388472286427405f80a10e621cb49a28b47051e302c8a540bf8012000401383ef01960614027844b000611847ff8071228201140328f67228645240638847213a02fc77887d500ef064c93d81f480cb2e7c0758d6c809f000414c8003818e013c4238f67228a00241f78027228604fc0ce805500064954027d145000200241f78027018e4274027841f2292450c7b381a100ca45cc7ff87d510c649ec225828f0866431429a81b900ed013e158804f00b62caa158d09d228a00241f78027228645cc3ea927b051e43140c9802700120fbc8a191730faa49ec14790c5000650220d0c0712282009c0c289f7026706747ff4071800200241f7802708363d9c8a18071213a04cc8a2806522e63ffc3ea891724f606640fa41339ece450c8a48133053104fe0328ffe80e3000c09f400180e245048a38003027e4274000848b228504fe02e810f02750006038914100ba000c8a18001035a43140c99408800345248a3800907de009c00080cd0e4631ec1738f66819b1f3c3a683e500224e3a038c0c7019a451c038909d004e04fc8a14071818e06ec42381dd00e23d9a09fc7ad123d01c60138185033a01c2066d0c50326121a065c003027101c66ba8ffe8013000c00485272291002606680712282009c063924b228e002406540cd818e4bf436e86df0dc21c0406690b51ecd03368a5914900e2031c7228e47019a162c8a38963099601540ce8b76819b009c8a480712282102c53e4071819a01c2099c02708e2116c7ff819f228903360018b3080e328c4001c0032285002606390b4800701c48a481a1228e009c06383f909b2000c08780cd0b16452c9bb81bf11fe14347b38fff03ba00e40cf81850fde1cdc8a24003800606848a38071213a00249bb8f668013009c004927b051e253c8624003a29206848a383f9091601c401380c711ca04cc84e85170b0a160c073829726ee3d9c079800321d606cc862913f032604fc1bb81e08267280c02e88e500e245240d09147018e03342c5914b26ee06fc47f8adf0b063ffc0f183f101ce0dec5bf40cda29206848a383f900e2009c53e407185620fbc8a481a1228e13ac01380c71c8a350c8a18071026604c4a948da3079a3d9c004927b100a14bc2c5914b12a206fc0c98fff218a067c1479145213a025422380cd10bd01c60d082b12286350c1f79149228e13ac01380c710c63ffc0389141083a3d9c00488050a5e162c8a581bf03b901c648f804508a601c2158c1a10852068442b8420846f21fc7b341a78bd217bc55441a18342130c11b82b1228a0fbc8a083a909d636040d38fff008a11441e387c90f9e45cc8a142b183420a660638298846f06840638237053312742644237846e106c7b381a1228645248a28027033e25447ff4275922a14c211bc4c30343450c4b59149004e11c422d8fff228a4b740d041f5851e) (q (ReplayFast.packedGroup 6 0x32e67a911c818f53049418546818b0adc71040459baa011205fc2b7223d02f618a82ac816b09841e940b38c5a15ac31282a481431abc93b89e6813f049c0928b96812b25c42c9408186a609841bb834c80ef0d84849407189a20a12032cd150e75013e52f812502522b546038c2e809b158ca36404797c61a3c67d40419482395201dc03b0082499a022ca3b04162942020c6070077085c5a982b7066643fa01ccfcb12cd00a67a290bf047e430a013cb7d041a1de2008c011004e3f04122912c804f092c1238f628023468c7c8824922210026014802f1195000e083818709ad0006000904b004e450c001801100124b748a091490082301c278841f229a21943038a968013450c7b380450002412c00491452286009c8b987d90e5630ac0789130802300e4001818500223ffc0d181a5032a0fbc2e1935f24fd00e6001818500223ffc8a38039008e03cc01d4047801245148a191730fb21cac001818500223ffc01c80012096009c615803b85063d9a001c039228600248a280012096009c0239147000649747b385c3007603cc04f4003808e451c01c81bb228600248a280c71c8a391c2c48003009a3ffc077844f295e0fbc020404d9b5e277c23b82588007011c8a38009228a450c2488f670b86000a023c039008e166c2cf914b009a00248a280012096009c6d58e651b3e431429c8760809b011c2cd80010d8e167c82594571cca2a543598a2706c20e0c9078e30808f00e40dd80c703b9000e00491450002412c013803b01e6000c03d91410e561fcc259844b089e1c3c7ff4039a28600248a283ab0922427401c804f07da011c2de863c808f450c00491450756124484e8039009e0fb4023874f1a7210d431c914e80930d146484047801245148a1909d0072013c8b983ef07561244024800120960414035808d004e031c0a38c57051e526417a914b218a44fc08690e7008e013421a87e30e1a07a46ed912e809b031c048858f00120132027c0012096041400491450756124401380c70fa21f5469c927b086a051c62b828f29320bd48a590c5227e02442c7804d9bb622b2024d09d228600248a280012096009c7b3803b009201348b940499ece450c022c401229100e6000904b213a00248a291430922009c2258039228211447ff80451ece22dc0248d3f009b1f543ec927b0e5602f477240458002412c0828009228a1244013804d1b5e1c2c0c290c5229206b41f98c69019a1d1201cd09d0072451c2259143018e01147ff804f1ece106c2638516809f00248a28027033e4522022d09d0072451c004914522861244000904b004e245c0ca90c5035a44c496e8f67007603c48a4840100f603343914039889600248a2844f089a3ffc8a080590e1e1c2c0c290c5007203d48984039835a00048258105228600248a280390e9e4d149908ea502d20a5c29c914b037e1804253914f053e44c201cc1ad0002412c0138ee4802b14d49ff400980123ffc022804d2292000482580c72286005405a844b08c2119c8a3806522810056038914b2292450c000904b002a431408380091ffe009c0c2803900ee4502022c0712296005486280091ffe452421580c71ece013c8a3849d08c2450c2008081030a52cc02240818002412c01389171d1e45042788275239901c60048fff018e3914723807108d211ac04080b1037e0f6a040c00100123ffc03884672282031c8258015218a041c2258461228e02040598185004e4524634874b0f9a42cc8a140818002412c8a484f100921014013804d00ae3d9c87390f50e4a1f2c98083cb042231fa038c071003e549a038c07122821524251800120960054862810700123ffc8a48027018e391472380b5030a31a43a2810b034a111441183b90a6a05a40d681af213a44fc18b82c480e3002403b8ffe80cb099c859401580ca452c00a81850211005600a9147229200247ff80652296128c2a684d522820004825802700e242740828c690e8a1f3c8de914280e301948a5854d094602540638117038235a4170837d064501960048fff032a00247ff842b002a451c02791490002412c6d78467228202fc84e81212285013e7b380f300c9005606380091ffe118424e9123001206547ff4009a29200048258027002a3d9c075914308022e7c02790c5030e1d1c004801100e24502027c0151ece009c8a4914308022e7c39488050e4a1f2c39187cf085602848a58001209615340279233228213c41d38ef107d214c41e484990bd61a7a027c42b002a02848a5854d1ece45248a184010946451c008818522de49e4088909c802b450c00a8041a29200048258027018e020402991411cf64d2200ad14322920004825802707de032c254804f083e45048a684f1002a4274020914b239a1f5440286070a6101062cd8a4b24ba1e346038e8f152d00568a183a70002412c278806b0082021c01380c71c860414090914b037e04cc77883e9018a16fc772812f002a004c3a7875505ae44bc3e587b903d20f2459b8530826713c43ea88050f2a14ba090ca8f24fa4732065d143229200048258027228e00440c28187218a02fc84e81111592452c2c580ca8223000482580270b12032c8a581098a9a178c01887728197041424581b5168e2dbc40085330bde499a05fc1b922de49a492e8117284e39da050cf6701d601968a491450002) (ReplayFast.packedGroup 6 0x14fc5e6811514a6476a0b8c7010fca06d466a83d902162f1c0b880790a460f0c9d38fa6836b075c38087e5274e052408586970362093429f83fb1ffa085c128807909623d7c0da87d284a3276c58b424da5821aac26c8fd727b905c666a8bd4822b1f9422583c119aa130c1ec91da805700ac2de80c78e02013e3558ebc805700ac44f804f25820fbc01980c70bce1c0434b811502e22cd41268797107a3f345c2424da58200cc0638b3514b62daa0b8c5a7042224cc0058835165e1e6c094880b05e22ca416d8b2c822b28ac0058a3a818f1a54702404f8b7a4b04063861b057609c401587010d56213401985e7083e09540eb81151fa606ac30d804f185e2a44532822520a6456c0ab817f2141013e0b8822514be309c61e804f0a3e12b4844417182ba04a45448aa1095a4544278915a82bb414c034905108e6413a08ad2d3022a3f5a063d2c1026e227c01986bf0bce0fbc015824d0016031a077d54f02b9031e353863106420d841b5824f018e067c4608a8903ae09445508a9b095a55da063c32106c2093c31880c719b6075c0778046818f0c841b0824f05a61a540948631044a16f496086970c7a075c3ae80c702e2208c270815323ba3dd48af81592149031e31882250d4e0be42d585d1018e19ac29b8d0b052e337a17ccd1d19d6344428f84ad1c49093e38092c10d2e3ff49168e19170201f2126c24d0c624b043808697049e309c7fe858d11061d72127d2c103ae30f4aac94c910a1093696081ed0ade293a005c22505a61a9c2d38211126620ac41a879d100e1df43cd82f905fa17242e5824d049e51c40d982ab0c660b3c0aa800a884300bc00d929d11510fee9d3875280671aac019402b8056052208dc29500a21c72077c2250d4e12b414b95590cce214c42c87a1104a0bf40a08c5f0b2100ae09b8399005500ce26c83b309d900ae31585bd0c7a00ac38092c1039a074c0eb803322be468411c823f225229b47df4033836216ac35586c30bce042c2de851f00660b1408d844919ae13b45d38c55172e0dac30f40338362147c2de863d203231545cb8225214a2e5c11285bd18aa18f40ab8159006621fc82b40338b7a18f462a8b97044a3dd2015c7010d561b0c08592c10d2e36cc3af8233046a0074015802f006607f406880e503ae2f1492c82c501de06c427084d927fe04ec0a48d8b1e620fec0ab851f18aa3caa20dd3df2499105e81f9045080a410a1ffc85d2b510fc61f891d908023eaa1f8c3f308163eca1f6cb8304322a921f5c3c52b7221d21edc4c515c9069e0d38aa50bf22b921e9c2a5153e49621e4c2cd14e50e361c6938b1f150e361c6806282970bfc23f83c902ae052a17fc2ff1666091411f9034879740b478c823f205d00a60148f4904723d1a1e4c47f27150f1e16382cd16a10ece26c8fd6875f06ac9bb8e7a87530f0c27d43978da22acc3cd8b02870704a441d42f185e219a45a0437d9016059a1bdcfd303610de67478b38835b43f46768d1312d234a20cfc10b0d1e29aa09fc1232105030e09f86970ac61bfc86386250d564fe4033804d242a2594312819f04221cbc67393df243a01f497a8cab0a261c1c2bb873d271206b4061413f8dfe0c9c2fd8dd5027e158c1bd83bb07860de21bdc6970b7626fc41a8a2d0f360b6c50888ef05e6286c51a413f864e37542fd8a33078212ac89d8a2f258204fc5154379a7c628d21bbc21102150cb634781e8864f07a4191c68f02150c5e50483ef07820f0c1d98af5024a2f5218ace650dbe1f82173c6dd0529002600d800885af1b345874127824e307a15dd1d71cf90ac60de8da8855315a46be42a583563332101c5af04050a662718514852f17cc560428f8bae2a2a142cfe719510a0e1f7837884eb017ca63426789c21a5c37f855915b22ec45e842598aca1aac34b8d8109b2252c4c781ff103909460b88dfb0b0605dc04085f0848f074c04142378afe145a07fc6cd01fe37b20fac6951032082ca1941e983d232140fa8c231d1e4b0466841f585ea07d42b7823704a208dc1238af10ad207d42b78bcf1c1a427c62e816106d6286c34d4251998a0cac6654247979e40f40928a7e846f2f3c65e87db14fd07d60fa82370f22481cac78cce846f0cb45e741f583d232140fa81d7199507d667181f518ba1c845f441f58b1207a4642893919a21c0434b86570ffe08dc0fa8cd5197908de671887c83eb147c53f41e999c60c4a0f0c5ab139506d63018416836305240d881b506b22fd42d485fd0c5a078441888410e3627ac4bc8625143a2f5a0f0cbf50d22206a038c7f727b601c20dac1b517ea2ef40f08b9b06ce1a9434884f3029107860a4862d03622ef40f08653153221441b0899f25f20d54170834904a657645fa41e1859a2ef20d8c1b1036b17f45fa41b194ce2c7c16381490ca62144416892317e9069675c8dfd089a24ea0d1c4d91b39068634a8326833f1cd40418efb090905a6163820b04a254b20b3cc790d1e2eaa09fc3c10c0608442cc8a828267136c2ad855708ca2522097ca3f164e04a45b841219d1e289a088c2b711ad043651e94e2821729442fe81490c5a276c51481492b7a081428883bb0d221c5c4288c05106e16a46fe931b1d72187425482530856292423d82a68213158c863410794863b7c8454105825620ea077c68b0fbe4772066c2e1127d))) (q (ReplayFast.packedGroup 6 0xa479440a38a52148c0d88e6917c9013e0f4810b1df6020c9bb927f14820ebca8780d1003a28245f28417045e148c027823920cd018600587010d521b0c305802b25821a3c0f4802900c23bec041937724fe2904a8780d1003a105c117804f0472419c830840520c90186354806126e200a438086a90d86182c0f492c10272028c03c8f290a4640f461740a3952228849608a5f05a6514a030c0290e021aa436192c100c204e43548697149e19bc6b480ff27be018e2e782fe80c31c0435486c30c164b0426c8b75282e159c9608e7b26120b12014c7010d521b0c30592c1024628249ee8e7b09b24c244be402784222d9a005d2c1018e1aac013800b076600a2019c21104162d82014c4d90e02213435592c11cf61074030897c804f00a401581390016031c380884d0d564b0408d803300c601cc30d81ab083e29b492d80fd149e145400e81bf09c208cc074857f07a643c45b9802704e20a2c0ae816b044a41045ca8211184d009e09c85e7004e028c16a816902ba089459640a3981a318c16f8b3a80c700ac063800b00524b0409b87010272046c019839f073221342f386ab0d2e19bc031821705fe1d7c119823503f60a6400e80e101ca186426784e1296e1ce49ff80a313ae12ec2b7847d02e20eec19d81b501de4ef499f8b2881df1e5c3cc88310ffa422c27c8b6a814752dc09c83e10c4e26745b98ab516322cec70f8b5c80c700ac01492c1026e031c380800b027201848f0811b00660e7c42685e707de061c10291d719ce0f2c077806900c635940519055203a3c740ac85d8814704e411280a3038e042c5cb8b9d071a0f1411f8f24838f0bcc3cb88311dce235c60940a3972a309c4fd8c0c80c701a4138866f08960af438e803700c63c7478f8f17044a03b405140638f4a0e34031815916b503be960813702720e7c0c3866f051203e4077418785fe1d7c119823505760a9c00e898a82370b140bf8060813f06fc28b40338e02213435592c1149e14542708033013d03a69898619046a0bfa04fc137042e1a04267839f0272179c9609421013e0a9417f875f046648e400e8423077652dc1f6873916da3a2c5c4409f8c4e15b476b40338d5614542708681258204dc527839f02721c044269421013e186c0d5841f054a00cc5b98c6517b6387c670409f8d56145427092c1026e293c1cf8139013e0bfc3af8235057648e415380d113d1027e35592c1149e26ec04f8d650846127c2cd89a2813f1aac28a8681026e0e7c312804d1d3a03ba030c02f27be08cc17f4029805600a2019caff16122b5c56582d300662bdc312811b057900a609b839925820d4c35586971ea226ec210897d0d1213841a594550ee1009e4338e05042e179c58d8b11164218c40f68225020e15bc82a9035078a009c4eb8b1880171c04063884d0bce0fbc01592c1024600a473d8a2300622824112800b0b4e0b7c558806700c20cd471883211dc62a140f6810706e2082441c882f25f2214c3288653091a0b3c58089f32bb22874312893106d901869608031013e0184438409f957e01861b5832080531c0442685e700564b041dd8029144600c45048e31020d00a696086ab018e1c044268419083a00ac04f81230bce0fbc34b84eb156e13646a18e652a12145437486d70dda118c6d591dd00c226bc014815b048a042c34a82111542571454440298e1e00a414a853b030e2ae2030c02b135e04dc34b86b500c23d647ae8f5b1e8a45cc3e8936f149a1c3c786406182b614c44028729185603a4030409f840a4f7c4f18a23006228241128ee28063285404f8ad302522af200dc4e50062006c69741b596220dac58941718216067c508875b146d03fe27288a281df1aac09b92c10d2e293c030c39f2475013e8299055080a413a019c211078a16e2015c02b026e013c0198399258204dc35589bb0e021f941ad80ff274e1b0c2f3824f01de07340e981d70c2e0184017801b09ca0aa41ef94630f0606d2030c6ab0d86085c4dd87e50ad64e9c0a9901902e200740e3944f00c2302469084e112f90186056806108fa50fc5ba41c781ca145c253822f27d505c62f3803502760f7c0b88517093e06d624a8fd303d105c610b944f01ce08a408a8495064d03fe38086ab0d861f9466a83d9026e4b0434b8399039a075c12380ff098605c4162844902964f7c2e789af092a0bfc19381e90252056c10881c71eb905c69a886ab0a2a075c0e684e1188a1c043f284e302e213842728689026e4b041cc81d70986091c0e686ab0d8633541ec85e7036a2a342f284950a2e0c9c0f48587042203941179247003a04ec19d8c21043a362c1268cbf2b76331a126c15902b6406a10ecf631eba19347a941b5a5824bec35585e482e3138464c414b858a04642364115829626ba019c02b009e1c0435586c30bce4b040198fd318862a943ed8cfe809f1c0435586c325821a5c08a804f17fa05c416d8149175e08045918ffd245a386412a80b1170208720b8c115258200cc5f38bfd02162f6c0b8851f049905c638086ab0d86179ca5e881f28fe093208ac7010fca042c08a81e900f205c40da810b0a5209360eb81b0836b4e9c08581e900f21c0434b83fb1ffa2c841638f8a82e31aac36187e503d2042c66a8bd907b22f942558523077e3e9c0f591da822b1c040da817103ae1f9466a83d90986) (q (ReplayFast.packedGroup 6 0x184c00880050d66019c26c869900aa1894323812f13a235842d8412f819a18140974055802239a40668605098604bc02a907f0c7a47cc0aece8f15f904be03386d5025e126a02ac0050d661a644e88a870022019c26c850707ea1ba40974011819a001435984d90d32015436a862513a205740fd81690c1a16c44c793e309864ddc5bd83f520fe00420b4c15d000a015436a89d10c4a033426c869922ea173ca7188f726ee182426183f503d23a3c57e8bd3042244920aec15d01aa177c85c90b51e750576066860d26ee3a3c31e8fe116f101564b980670526001435984d90d32053c02a805d025e052c4c783dd006a07fc10a811a82971b3409b83b1243905166b08c2c80ab54a40a78067026a015414a40ef898603ba09bc0bb25ea01f206ac615019b035473284d927ee033400286b3023604dc369867f0d9a1f840a283cf0162487469b414589b21a64a858306826f001426c86990d66033406a93f71cca046c4c7935d266a20740ff821529c6005c145411b80c604d206ac0cd000a1acc03384d90d321ba436f86d709fe27444c780d10fca353c69740d18b6232d46b040cd800a1acc03384d91b0254a449a8e7b14061ba436f86d70fc21b0c4e885dd1a6a30b478385cf26a2495c0664061835a2b92002c2e105c60014030806709b218940578b0d00b60a52030c06709b24fdc37485691a9e39ec3d88c2c800b0b9417182e10d061acc03384d90d32018443980d1006a03547348bf90ac228144528d9912a24ddc44386ef03b205ec0e481850a2a1654188830f03d2046c2d693e1051600141028909190d046e302860d17fd035617180d101aa077c0d1868300ce01844398d2302363354199411b80c21f8406a82e301a2077c0d1868300ce21ccad687330236190c09b86050c1a47148e58afd14f241fc2969552826f0b9421885ac82370b8c1708bf101aa1ccc0df860128590356341806700c20b8c17080d51b0a18645f8821b0519035606a82e305ca0184170868300ce136437481370f1e0604940811b056207bc8ab413781aa4b04068868300ce018443982e30346130c747861501df182407740d5a5820b8c17280d1006a1a0c033806110e60b84359830124b6339c06a86e9026e068c30a8f3a826f136434c81350c32141c3878c1681ab0b8c17086830d66019c26c86991b0a250c30c928a81a3034447280d901aa13642c3891281a339a417286830d66136434c850b2669018626c80610b3a244a030c6dd00ce018499587de80c31b74170806700c2369c30c8bf11281018636f84d90a061a6436f86dd0d0601840e682e305c21acc03384d9033a3664148928b01ca43cc3d181ee80c31b74170806703be04dc0ce80d101c2018209bc6df03be051436e82e100ce1364323813705621c2c068c1e301a201820a2c2e505c60e84aa6803505c600b41d086df03be068c3598aab079e072209bcb4514165512097c7350529046e1878303074503fe1e68e7a81df2bf48e240e98ad2077a063d3e303bd028e940858680c7053c3599276800b45b48d2917d201a0014869406197e20a4202bcd3b00fd014e357801d040642e42d6404f941208345584037809e5374030803700ae186c07e817f24b2007491a83a315f207ac26688ba809f31ec01b804f29d208bc91a80d7028a014a027d4e900160ae401b8c7b25f6186c1458e8f00c6015c117923501a20e8c12f8703009e14741478a5707361d8c14040999b8a371c37740698d5e26ea031d07117ee04ba027c12f009d01861198235003a4bda02bd4e906b20d6c04c86ed18f600dc15c800b00a6048474782b72075014e2848053125d013e51c9070806f002c19740319d46364a015c4bd069500a614488e0803714a475f400b8e0200ac00586a90d86182c03093a702161c0435486c30c164b04027801b1cd200dc03c80290d0a17344be8149166218b41f88fbe805300a4027801b1cd2015c9608031006e1a44085869700c622ec6d58cf702961b3c3a985230145018e027801b1cd2015c38086a90d86182c085803700f200a496089bb0d0213942708063042e530c0338069242a0c5c7d381571e71018e34492c10062042c34880630146148c2da40a3958a2f842908ba680c704dc960835300c636ac97a834a80c704dc96080c680af04dc085803700f2013c00d8e690e021aa4361860b00521a4496089bb0cde3ca42918b97158a015c031868909c22f842908ba706a6028c03480c7822a4bec7f740a3842e530c90a94911e49018e354866f25821a5c345897d023222ea02bcf290d0a25f436c8b311e4900de027801b1cd200a408587010d521b0c30585e725821a5c217866f006e018c6ee8c7500ad018e34b92c10e021aa4361860b0052013c00d8e69085e19bc01b8b9315861a44085806700c601a408a82eb1176074497d8bcb0d1213940be92890a422e92034d2c10d2e052a02bc66f1e3641140a5824c806f39a45e485890bce081410b8067006e133c90a83eb178d00de10b8271040a49bc10d803700ae01a40a492930c5a1e4c19c401b8362013c014869125821aa438086c30c16028c342945712fa15bc00d853f05b9028e09b92c10d5226ec34b83992502293c62c81bf02963a740ee404fa5821aa40274029a5821aa4014804f876604e2014d2c10e021aa4361860b009e042c0f480790146) (ReplayFast.packedGroup 6 0x1eac4208e5f13dd03fe4d680850112023470585570aaa13a4273856f002233940b340ef9cbe21244088de300ca011a068c0d100c22792068c089011a393440787e91bed02a60e086970d56455c28c844101c6153a009c01306ba02a406840d5a8b651ec90640a9811a021c04586cf0d9a24740548d9501aa3692054c91d18ee1b3436780b101520124137807d01ca1112054c91d1cd602340458ddf1ce638ac0e28e788027021c0458013123a4ecc9d78d948027028c22b80a909de004c25c808513fe1bfc34b8089010e022c2cd88e1032e17d47fb8fed0c760abc56680d99fe21bd47fc401393fe0d5c4fc85650dfe1a5c04480870116168c56881d511c2065c7f680130efe3fe47f585c51fe502a6054892d0c4223e44ff80ff021a24da054c0d106ae03bc06c8129015226042918e4904ce263206cc357010e022c08689a7121e03644c3410d86ae15941af8e6481ff1a4c07ec0870116485c13e40ef810e022c457889d115603669ea87ab086e09f206ad47b05ad034622b89fe818f4fec48e40a98f524f52051c00b00b1023e76387aa80c30234043808b1bd6396472f405992aa1a54046808b1c1e2832011c02d1fb6189473493e30032136401186b708b610e496f4023800a0064015802d1fb639a402c80610b023624033894b0046023c4618aad04fe02a49f184711d1e283c19890b523523e4c20891a680c339a447f851680b3001402c802d0c4a019c2b086990902490401a40598d9e2fea01ace69000a435a016c03500560064002806709b24ddc56f805929ca145c45d8515037e354c33e802d1b3e253c3068ec315d5016601580c68007124c00140359cd200b60ef802b828600ac00c937700ca001401683311d1e0e045078f93235200d41938aaf14c6105420880d0806b0e045078adf13b100b601584d90eca00649bb80a300ca001434c802d004628f4357827f0c1a103c0eb84c2805b0014015802d09b21d94051813100321a6401a86f10c6e043201ac019006a0c6447b4035800a2b7c26c806700c2363c0988005005600b401a876500b218d409980b10081016628b84d900ce01846c78131000a00ac016803503a61d9400c8773249609a4637402d89b24bfc45d889880571364098806500ce01846c78019000a03540e9802b0f6e004459e8d4b19e100ae26c876507764ddc098802d004625f433e86af184a00ac30685170afe127c02c40d580ce25f433e921b1221034635288fc817702c44b1854a8147001426c86cd0cee1b3c5c0807d167a0e04571851303ae46fa032c569000a2a9a030c1930285016620781e9127210fc57e840304f50156033887300320762029c32f23890066002801913a643e44e484d916ea3a5c4f380a1029a028a020d2b9052900660208d4309b2014c73480191d1e3f64030401980823a3c00c40539d1e014c020801980320eec1ed40538082350c00284d900a630045548c4705a63d5c091812509da2c2a029c05300aa1a845508c3d1a360b4c2f79155024604942768b0680ab1a84a4a852b034e25d2029c10b0362019435e8bd88083001426c800b0d5649ac36f89c0803339ec00c952910c100660338d810dd2350c73d89510529004601a87dd2875001626c80050022006402086b30a2a017c359814f24b6052a020c0110d32001400c86b309b223ca00ccd811cf654a436b805b13a23c1c26c89191175004600286b309b21a640298011011e33246da868a8023014c00880552a520f3426c8d87008204c400c80cd0d661a6401a805925ce07ec19986d512a602ea02cc4d91226006406680050d661e7c0088d4300aa54a495e84d91b0e0f340208131006a006406680050d661a6402c81ff0d66019c199831d01a24a240cc828a81a3306c12f8a6080b31b3c0a5807d1836211a029c01100aa54a41e684d91b0e01040988005117643e40a89335006a08ac02940558022010426c805527ee046a02ac0110082350c00286b300ce136434c86e90dae15842ad84ff13a205140e180550b62007c14c850f246e4a1ca18405589b222ec87c923725d2108a020c0050d66019c26c86991cca03fc73d896f0dd21b5c1ea80630526101c068401980220014359806709b21a6400c804113a2015473280ff0dd2034202ac4d90d6614540208011000a00644e88cc91e0e068c0fe80cd03a6211c3754041800a1acc26c86d50cfe1b5c1bf850127ee046c0988bc30a2a211c0a540198022350c00286b309b222ec87c814f003219fc366837f2b5604dc07e88468033004426c88bb029e350c00286b300ce1a648ba8785008200640d188b30d9251549fb94a50dd2051200cc4d9117605440a790f900320364472932d026901060338e651cf61ba41ea82930069004606684d9002239a406a805527d2141c3748e8f01de019c0208f3b0d660c2428a405581aa004473480cd0d66136402c80551d1e182457e851509860c248e2405580aa01641158067002213643128b0d0c8e0a4c031803480b3015406a80591df603340338005002239a435984d90d3204bc2b38625161a0a4c0b480bb1b9219e20b4c0670c4a0a4c3598bdd072a265c33c412f9d1e130c3048afd1805016600884d900b21ba42814059802239ec0088e6901d2019c1498055000a033435984d90d320a5439a8059025e1b4c0318678825f2d5c3774055819a))))) (q (q (q (ReplayFast.packedGroup 6 0xf84238804081331a5c7408d5f028a3adc30785bd1d523acc04c823f0001052e39187cf07d1026674080f10dca1b9c36d86e310de34c475d80990932056c6e1414584963a0209bc41508163b6201fced5081a3c0a01ec03f007a389a09ace8f00c1031634b8217018904ce74782b6826318b4692412f856e36da02ac51f0ae20152077c0ef03d21a3c1b18bb4821b1a8c96d40858d9e021403f40ff80b2052207ec5a9034903be00580ee8197032c89040f5aabe06c2077c939065a2f4a06dc695293d03663da877f1ef101c63d7807104e6402205fc217017d03565be837d036103462508182811703d4246808a818f325c3478bb881773d5c334863e815f306c4c840a98d3249bc24792a70a09001e0038aec8147001c135408f800e1c22046c0070e85022e00393c48113001c9a040878d723142042c35713fd01c63d78d5d04ee43fa036c1bb114101861918aa880b317ccad0405580e2343440f8e2c80932f7c567809d164d00d630c83ac80370c04acb4007800e1a740038e7110d242ec4fe8007011a022c6f88e74800f028c003801b115e00d4092892c806b001c0448087031e028c00d95031259006e00d806d11f201b4003801b0112021c44e812503121db43e193a0800f001c46980070146237434a801b01fa233200dc049003601640518089011a015401a89ad13ba018402380850ed21d9c3d088090a82150c9db856f0cc219a435580050a2625b40a08e6e810b37a402a406193ba022404680871bc6204c3b78e13036100d600d8089011a022c0308849102200d432e801b011a022ca0689e080c3006c046808b00c2397c01ac089011a27946f1854113aa15bc01a4061811a022c4048e5f180a27f202ac049000e023404588e900aa203c4208e5f11e1015602c86ff0036001c47380c7011202346f188e30ac20152024c00700c223c4003801b0092239a030c089011a37a43b388091c9a1dbc00d802f13c10126046895a805f1a44368401b8036001c046808b009223c4047802e80930224046808b009237a43b5876710824e1c72f833d13350126051810c805f001c05180890116236419e88dc8037016400380c706aa006c024802f00c227bc2ac845728d90186003808d0116397c316884b25f21dbc4288de90fea23b2017c08500c200bc46f408591e2271c6f48dd71bed00be046808b1bd21dac3b78841005d012600d80a3136a2694051800700b2018456c89ac8037028c046808b003626d472f884107c624b200dc4e1010a006c2b780590aba001c06383550c4a51b4003808d011602a44218e5e803701642ae8007018e0d54312946d0aa2006c0428049015323c44f78de90ece1dbc3b6920710521f0c37b86cb0b21021604586590cbe2e2c00388f11c0e37a200dc007011a006c3798b6911e24afc6f4401b8aba154402c8007018e0d54312946d009223c44f78de90ede20a404289bd0036231a042c01913aa1a4c3684049887a01642ae8007018e0d54312946d011a022c72f941b106e0d840bc804910ce21e2024c0af0c4a15741e894d107ae4cc4638401384c2535a003c0590146004c003807f000e0224024806d1202366c47c4049800e241c4bf808901160122036d5e1010e022c3c4827c809324b41058e00805f188c32d86d0800f0344024806d005e18ec0e080070d5614642728d20805f001c02480d100da00bc46d808b010e25346ca80a8805f01240688e6d010a38d406a800700da0224043802e810b001c02480d11cda01b404480871bfe06e4017c0d91fed001e0df80d1009201b44bd86ab0d2e02340438da50c7648347a18007005e1a2c2c38087011a022c80280e5094e3f7406d89f88093034403680ff009202ec4bd808481770d74024856b0546033c071816f03524ffca3a83b107a202ea042c06d01a203fc1ae80490ad60a8c0448087011602147f681a913e201bc0778ec315be455a077d4cd0e665192042c0ff010a0d1446d40859a7605cc03680d101fe0d7434b86570546021452e8d2d05cd0216024845b285e1e02024c2a3010a0234043808b11f6401431d826304c205bc02493530f16403c80b923f01dd03fe06880ff2b56111c22280e3285d03fe399806d010e023431d808b200a0d14807816f01a2021c046808b200a50142c3901701df1bd480a40db9b7a08c480040d180da0344032808502ee18ec044808b010e3fb4131826101fe036c0bb863b08ae51d4a9380ee81ff157c06d8697054610ec21e806501de50840df83ad11621aac96782a10842043c45d40ef86ba036c0ba924d05290346032886713120224045899b14ee0522036c06d01620224046808b01a2277407789ee81a3023406889c312b6271a036c1950abe03fc097855f015602c4044808d011601b408681310266437486490d9055e38d464a80e304c904ce044808d011612b44c1833d0f56210472f89c6826302c409884ad06ca260a098c35d0d2e0224046808b21ba43241438acd189e4334870864b21aa1b0486f412f964a4c1a086c089011625fc53b892c80db157c042806d10460ee42b7801109ce533408689a500c226d2086c08d011604344e389610d4a0d9ca0d410d9bee01843f3942512ed03fe2af8195015602c4046808b135a03fc086806d077227bc2a4862d1cbe5334420896d111e51a2086c9ad011202340458167067a) (ReplayFast.packedGroup 6 0x6c2007c40501dd001e01a8025000e003c37386970dc6005c10b8291007a00746b98d511abe355401f8d7f0c2a0fbc2de8697065e0bd411387750fb200c200ec6e30dce085c4a1801d0522339c9ef86970d3233e4125823f1cae398430a8043083636ec0ad8e5a80870fbc2de80431c9643d439187cf02da393a021c699244235947278e5301624e4c09e87d9009636ea01ec0350dc61b9c0038017042e250c00e829119ce4f7c01285bd001e1a5c34c8e951ab6399c71f8e8119f200fc74f861507de010c7448e8d2442359474c8e91016200f49c9813d0fb23704025c72b1855010e2de86971d1a05b43eb8713065e0bd4113403d8d32056c20d8dc0806b003c01a821703e6386c138821b00be016c01e8e951ab6365c7448dc108a610243d2815b1d3100f601a81f30436017c10b82711c36001c0078697007a092c11f8e571b22392c7308d931d46393a01ec00f006a386c0f9821b00be085c13880070d2e35cc6a88d3d1ace00fc6c98d7f1d4635aa01ac007002d00c66b5932302da532a00bc017006200f46a64031848a066a00bcd5b002e3872012c0070d2e183c9c681751afd001e34b80070c1e4e349738d7f1d3e026437386e303e205e2003c025006a003c0218035000e009400782170062174c04c4031842e00c2003c025006a003c00380439afe174c6c1864d1ae5001e0128035001e001c7708ee90ba619347754007804a00d400780070ba63634077842502060262003c271004a16f400786710cda1a5c2ed861507de010c003804b1db605b43e8936f1b2609146d693271c71012e3268024800f33e434b8eff1da60a7c0038eaf065e0c141848ec5036637ba021c103006300c41228e2e806319341228e38804b00d42de800f0dce1b8c74f8e951ab6174c0798e8d1d420ff4018804b1b2e01ec14692fb1d0200941848e851bc20aac0d9800700ea010c744407b801e00d474f8e8d1d2a00c40a58e1c80973a7c74a80311c3a1b9c34b86e3012e0a5409940318d2e040c99382171d12365c1388030806b00d46ad800f1d2a104c07785e7084a040c0254043a4423a4201ac24b001e193c6b9400f81d600d400785e7084d00d60218035001e092c025c2491c39010e01a800f0086012c37286e700f635bc910845b029a03c444d8c088097179c338866d056a012a03dc0ed001e03ac03d833f0bce032407d80f70bea1322064c0ed01d635ac01a8d4d1ab60fbc00786971a7a03c40c280c90e624d5409b932281e335346ad8d3d04f21b8c37382950d32030434b944b1d1e0e946a040ed81d635ac1d5807b006a35346ad804307de003c22584711a7a444c3989355204e4c8c6c185bd056a1902075c151001d012e34b85db2719010e00785e70ce219b40a3400f8cda19cc44b8035001e03b4719403d847e385a00bc23b1c7d003e01a8043001e012c0758145083200f407883ef0dce1b8c14681170e46005c0a5c6970265045e20c87cf022e0fbc71483e91c4d045e3e783ef048a3a341f48e88821f0e2c01d40f182021952075c04b006a05142de883e80f719b433988968097003c34b8d7f0c1e19cc7d488bb24ae357a021c0350d2e18546bf8e3702e23c0a007c04b0b7a00d402183ef001e353471b8e291c66106401e8e270296005e70e80f10d2e08fc03d8e1702b2388419783091bb1003e02183ef009616f43368673002e356c6bf8d631ad610640358d67074e08e46a885d31b0612641f393550a1e356c339849f01d6003c69e81bf0c023ea41168b7481d7127c37286990dc606cc0d78d451a92040491c859b022e15342648fa92b6a120a00bc017048a3a3200bc043002e10641228e9e802f012c02180ed084e005c1228e88802f0fbc2de82451d0a08ec7408e3f0ba63a8408780eb002e0552087c2ab0932001c6e181b302b637846e0810f04d903b66bb82451d31010e01a869701de05ac02186151e05010e07780350d3205c46ad8d631ad60a7403583f31ace0f6422d8471089635bc69e8491008603b413c821f036e1e0c6bd417181de1b9c34b86990dc6102c2008ecf1d1a0f6423882951b4209e4141416b9a9a38a42008e3282d31a3448641558d1a3702075c0f101d6365a025c035107e055201ec03d1ace012c6a641559afe051674f8099848a38da01ac145006900fe12182411ab500d601a85e7013219c43368169007e05542f08d3102f636c20aad46f006900fe04c803502d2179c338866d007e05546a04169867e179c338866d0d2e1a649c68121296a17840b584a1045a0ccc0e981cd01cd055669881478bc251ba01fc697065e050434b860700c2055401f824b1b8104de2de938c807f181c2f386710cda19d434b8d310bc20c945728e630942318201ac03f07de026437286e70db61b8c09b80351d3e05c448681471bea05a40bdc6e70dc607c418492fb02f3250c10b417582d23a7a0b8ce9f1a6205a20a3ce9f01e2055461587230e9a05c417a814682e305ac0b891d71cc105c611f8e9e82d719c433694b50eee178201ac6970132183c10b931d0dca19c433686e70dc619cc197816b06121794036829128c6166c91c8035164a0654983416b8ce622ea09bcd770d321a3420d8d40807f2a7407781511afe04dc01f4169847e39820a8c6970c11053634c83b108b60f8204cc0991d4e051602f86e70d321b8c10b8ce70436)) (q (ReplayFast.packedGroup 6 0x25c075805502d903ae6008055022231f204bcb0b024a517a02ac05502962c2c04b8cb100c205546004055812e32c40308c0100aa05545854055812e05bc03f8d1f18020184004802b00aa340c1428129197214f204bcc01071600ec0ba814d01d62c2c04b8b8f1192311c0028d03025605c204bc14d001203ac585809702a233b2075c1750716049c2b2810f005605a4681816b016203ac2d08af900c20eec1c141758716326c6ac4155824a40f4a818c472782062a0a6c155029905c634a89992a060d840c5819102c2291c8498b8682ab05c41b38c4706c2052c5858c0102aa340c68288ef02c2424c15b415582e20d9c62390fd071600140aa8b8682e343f44cc414d98fa30040a5814d1309052e0a58cb121fa05c464d899882e3052c6588833024d052e0eb814b02e105b663e8c0102da517a0a5c4e100c230040158d030252052c0bb8e5108b2020419b417182e201fc63e4171970e300412b8d2882db05b4554416f83ae32c20b6c1290056340a093c12700fe00ac51241278716326c093802b00fd049e1b0838b19360d9c62382e1122205842ff80091a3e049c14d8d0282d305b441980090056340c31280b1196205bc0b98161140230040b481a11ab2202462383611bc60d442158261186105b60b08833001243f4676816d0056340c2cb8d2882db32c487e95e3170d05ae6768cb102d6311c06d8c0082d720cc00482e112220d845518d2882d31a5443c4155abc632c20a5d45f18f9049e2c4856f1bf62e3a02acd03024e01545854097871614d40c2814b18fa1894694862d0046340c09588ef0f0e0814129809682a343f422587170f7a4f2c1c58535030a052c63e835506c20d9c62382e121260d246948cb902c2094c32e414d96160494554414b801232c41b28b0b02c6008c6818c0102561a6a0a3c0b100ce189402082951a5a4f7c52e40b587ae207204bc3550519015e0e686cf012e0d541a480570169025e3128563012d05162e785d500c904fe56c8008827b46d48d7853921a104de34a87be825f125421180ee811f023c3e840c3818628ea08bc64d2871044e97c882d0b5228744bc4007800e123a014c007005102f600380bc8213001c6264107800e0ab2081c007063d03ee003830681ef001c7a540f3800e22fa078c007022503b6003865681d7001c86340cd800e4d72064c0071ff9031600388e0816f001c8ee40a7800e4b92051c0071c45026600381f8812f001c4d04087800e490a03dc0070ddd0196003868a806f001c34288c4806b001c3598b8d0d1500c62ae8008804b1ab43624009800e0024077803500f6327c0188065018e0f0c043802518321a9401b84ab0962323464e86ff05b631441b586f91945019601a807b193e002407785fb00c9021e01a807b193e002407785fb00ca031c1e1809880cb00d403d8031006e15a403295291cca2eec5a483bb027d017e25f80ee804b00c4005807b00122eec0778a71010e3274294805f004a031a02fc00901de01ec02f8ca10bee2eec01b85692a5200ac04b8e64810f021c03d805f1942002407785f7177600dca94802b1cd2025e1dd8b490246420c64f408780f600240778a711776031c2918025804a327a02fc07b193e002403d8bbb135603bc01b8a71042213dc0639529116a0eec0434009800e01ec0188037001626ac64f805f0bfa025c650860b09de351c64e8bbb0012031c53881290422147c846924d224d025e018807b0016327c02f85fd13521a8c3188d1903da22345a492d1019a06dc0638097191a0f145aa8fa1105a123425784ad10a22bbc0514097806e00c403d800b193e34645a485a70bfa1a4493982fa80bf025c01b805f0062002c03d8c9f0bfa02cc651405f8062002c03d8c9f0bfa00c4005807b193e017c64e8c8d095a00dc04b8065018e0f1404cc0b71945017e018800b00f600dc04b8065018e306464f86ab09de484402f8ca10bce323431883c5020d025e018800b00f62d2460c8905177501ee1b18a1717dd00f62fe803d059a24a203ac52901dd017e058862513ae12ec21c40319d1e00c2028c4ab01dd012e1e180ee80874e9c7944037806a00dc0288bba806f012c0218ba9187200dc3de404b8086012c56e87191609012e3478c7306ca0b2c54d4043808600d402580db00a31a3c64f404b806a2eec1b18bee8087010c01a8b9918324e843de803d186d010e0218ac70d1e2c12021c0350086012c34a80511692017c1b08ca30d2a00d431692db0cc6514c00280c680bf0b8401a8b5f1946094c82e8c9e80a3285c025c03517763a3c5f98043163a0c4c34980cd17c1010e01a80431776578c3488bee80871a3c34a87170f7a151401a8c9e807f001c084403d8422225201bd0bb17dd00d6747800b0063344c3478bf2804b08441d4401d8166029a003c0070cda19cc28a4007800e19c400e80250cda1a5c371860f0bca0ae4373861b052a00ec01b8e8f06120312012c025003a001c37286e70db61a5c3718c7b296a4e340b440258d2e009401886091e0500c654e8025803a3c1474c8007004a107c3268ef8804b00747828e990c963c0a00ec0070dc61b9c00e821700a2086c0f98cc0803b00743468025000e1b9c34b86e31c66395415b401d800e31ec37186e7003a0a540128697025d0096a5d86290ade181c3ac401d8c36001a00bc047143e) (q (ReplayFast.packedGroup 6 0x2061dd8e7a80ef05bc0a68335036901be0d981b080c305f40bd825702a9015e9c6860f00830cbc05f401f83624f240b5401d82da0d9c4064011802200ec0eb807f002304c4008801f003a075c09388db003e0d840088177154600740eb8055003e0d843488178803f00740eb8023003e2d7c12981ad00a9007e0088177003a075c17080fd003e134406380db02d1007e02a8a0701fa00441a382e105a205dc0b080550d224a7c09885a905da54fc102821510420602008c01d03ae1b3c02a835700220d34849834b04a603f416882e9026216a46798845253e007c01181cf02a6159409d81a9050e01ec2ce9156803f1594055947280230074008804103ae072c0108357003e1a241a78ec304c600da00fc01d0022010402a81310b52007c0cc80fd04a637cc67940418aca0d5c9af8c090b3604ba00fc01d03ae00440e593890ade0d8402a8357003e3b0c1c3867d0d0e0acc07e85e500ed007e09882e102120d3c0c3825316b1004600e81d70046007c00e85650d9e01541ab80110c4a02c404381a924a623ec09183bb146210ac0cc82530262379c42288270ff225e470a944280230d8400e81d700aa1a440088195003a075c02a8691078a05e2008c01d03ae04d41b0801f00aa0044170834f04a604c42d48cf3108a212c42488270ff21f143f58979008238540c280c7085a11543278390808303f4094838f018d004600e81d7008200441ab8ec30cfa0ba40a985128083073c00e4011803a073c271801f0d1200740eb80210082015c1ab86cf069e098c130856500de02ac05282870022137c03d80c10b42018203bc18f030e0432030c06101be255c30d8d0e80df1a1433d856503ae06a417b80f1136e130406f8061866604f202bc3b704010106344834f04c215941ab8625016201bc04d8c0924a5007e00e8565003e0764004401f803a075c010804103aa007a020c56506ae0d341a582610d1217d40f78008803f00740eb81ef1c12010200ec357003a007c31280ed0e0a4cac073401f803a07840bb8081003a07840bb83570e0a028c02b834d06960a1c34482e9035207e40049527003e00ac09d4057803a07840bb86cf06c201041a081c5037a015c0c88733038d015e098842b299e063c35880f70e66110a020c361026207840bb835725121a2433e868705c207e4004842b03d62224a6782b30bca063a00ec01d06ae015c31280ed0e0a4cac0204057803a0154098862d00ae0e240ba4057826218b402a85a90d220d5c2b8953700560614268805704a63c045ac80770301015e2b8834d25120d8416882e10df61a94030401d80aa17f400e80b3026100760b0801d034201540158175008e066c098401d80aa058402b8131012217f400e4091826215c403095372b1e222c9ed802b2532061202bc05500ae1a44912405780ae058405a813080af00ac170817302c2024402a8357039a03b4382813106ea015c0d5801c839b0b842b881852532203c4088841112204c431690131e121bf205ac42d1c9a56040158046810302040e981d903d20022020c56b01620734076862506ae06a404081d3073a215443d8041069612d44b182e9016a28c2073c1cd02ee02040e9885501ce07cc0c8410d8d2a04320f5c35725120d340e5834283d307a40f588b0832305dc0f081fa804f01540c8818f0496009c07e4191849601540c7813316ce34640a6409da59a06440a8809d02a909363478054849727340eb800b024109261e683cf0985084634883968343015410880fd026506260a681890341091e07e814b048e0124368876f0322048c7348120848f091440685631cee158c25d88190da21fe43b7824714260caa123c135029605ac090822509ea4cdc0c584cf02c20022122c0fd2bc60532121c3ef07c903be1fc80ee84830fdc077422b87fa03ba114c40101dd089e20580ee80f301e407742258a4603ba10fc4b101dd086e1f980ee841b104407742098a3603ba101c5350b0d080629a844683ff14d490640098aa600220fdc555001107e62ab800883e710ec00441ef8afa00220f5c583001107a62c2800883c715ec004417782ee00220f0c55f001107762ad800883b3138400441d18d9a002208dc05d023500de3408036817b02f4110419986ae06620e3d3070b0d024e0498258838b0d5472e40bd856602f207eca6700aa04c487e81c502f63bbc07e41c594ce015409890fd10363bbc3128eb9085614444858c8913d5070eac7816c838316ac35181e1085a13444228ead288a533a0dac13102de080402a41b3895a05ea0d7ccf31e123b320d6d1f9026106ae2fd80ee834f1cd400641a58a2204c20d1c2390001059e0d8816716fa235a0d0c14d207a0de20cdc4d113d906661748d16832b26640634179933205e2030ce8f00c101567478054817f3a3c05f40499d1e01220c7ce8f15c906267478dcc81bf3a3c06f41879d1e3f820c2ce8f19b906067478c2882fb3a3c5b2417b9d1e2f7a0bcce8f192505d67478ce882e33a3c55d416f9d1e2eca0b6ce8f174105ae7478bea82d33a3c61941559d1e319a0a8ce8f168505367478b2682973a3c56741319d1e05243478054824f0d14a3c41118c6204c2069c2c7059a2d3a057c0d30d9e02ba05ac3cf0169043e1b4836f174503ae5c1825717f9025e1df80ee80c3312ca9b8c2880ab015463e8c0100c2) (ReplayFast.packedGroup 6 0x1e06180068017002c0108006815f002c057415780162d2a069c00b01a5043e005810e810b021400341558016355a0a9c00b1a45054600583c6829f002c1e4414d801628ba026c04d000d052e0058e4082832194003413f8016191209ec00b14e904ee0058e3a826b002c65d41338016240a098c00b1905049e0058924824b002c475412380162b9a090c00b0d75046e0058a928233002c52c411180164b0a086d211000d04264ff800681fb13bc00340fb80165512078d437000d03b6a36800681d7275c00340e9a5fa001a073c7b3000d037e005892a81b71b0c00340cd8d82001a063c6ff000d03063568006817f1aac00340b98d52001a05ac00b195d02ce00580c68163002c5db40a98016323a053c00b15d1029600583848147002c65340a18016076a04ec00b14e5026e0058a188127002c5e0409180162efa043c00b19590206305800680ff002c5c8407d80162c5203bc00b169901d60058c5280e7002c620406f80160ca2034c2e112220584985817680c3002c399405d8016031c02dc36317c9015e9d1885080ab3b2c00340018002042c347800b00020f248bf402588f20312000c0251f3201e40058007004a3e640008055000a4fe4432814f1a46470c305917f02b641bcace924d0462068c88c4055804a3e6485781592385014e00581de804b3ac4029802d0016001c9d38c7b0c36077c69192c3260a38ec0de80250c160c6a029cc7b02fe41bc8578157238500060168001215e2b7c837815b238500060058d2300e63ac40a087152a9a0014ace822f0002014c02d8007000a5674355871f0199014e8bf8239223100e6005803900a630bc5f2805506c231b4170805716be3404129862d14121e1a02bcbe516d628240fa40558016031c9e587bd0f76481c68087170cb23b32029c00b018e0b344678d00808303bc0f2403b800e002c09f403980160d8c06340318d1e2822016d3f9000d00ae0ff84e52851002e0058006804f3c84115906a803b3e6c8d982412371001e00e8007049a01da011c04b0356229a010c7530cfe182c354874101de1d442d9807d1b724dec2f2401f928607c4292400983f2549c004401d849a03f200cc851109e4be490381ae8023078c28b400780220934003814b000a30ec42d88790eda481c00c824b048e062c2b78161294a070c0984019800a30ec0a5885b104a1db40d8801903b200742b78121003e062c2c9816100de00c4004401d800a05ac61d93c905b900660d880051876216c412816b27923a6a003c0051876091440640058042001c3048021000a0cbc0108055005a00840118007026a009c015801d09b224d473d88770031009e011802b003a218473440238042001c002861500810076010801d034a015200ec3bb003a001c01093e312d6057200ec01d00a6001c0108e41004600ea00ec027003a014c02b862508de4f8c01c4057804e014c003805d27c62b6a01cc021000e001402a805700710176029801d08e200840038005065e21ac0484027803a014c0108055004e00b61dd81a4804f009c2b3800727c64fa4ab0819d12c5009e26c846f126900760298007098600840028027005a0174406801d23fe053202ec02127c60eec73481230bda0152013c053000e008400284c311ee01a40134057826a1a4442d8189104a084c0d880750b25014e0298021000e1852029c021000a014a00cc4c302ba42bc8e1815926ee3e62003c007000a13645ba80210032063c02a938d0b4e008402a869102665232003ce6503ba1bb436b84d91cf600646a18021000a015c05086af13ce43e46d580070232118c19781330262029c88b842d00c100d61068f52804300d40104049837e080a01ac6ab000a0eca010c00b000a0ca418a400580421584002800b01d1001601080050dae1acc26c80a90042159c002856921fa015401a816110b601743b68135031a062c0928048806b00842b380050ad202e401a405d8ad2001402e4035804200142b48055006a01760a5805d02e100d6002813300690176109805c806b00842b380050ad201540ee86ed006a053402ec8bd0422048c0404035a1fa015401a805d05c20d2ca52928906c2094c185817880bb05bc09a8125013a4a84a53403582c63fa446b80488043001473280871b02002c08d809b006a251c48d89b10042273c61a8994806b026c73280871b02046c005800509b200d4052825d03ee0ed42d88c410c7a04440fe9111047a44f201ac09b000a028c590808700162efc02e82c31b024fe4a6e8e650236136439e80930069017604d80870016028c5df8005164236042a287c10e36399408d807f02922eb402e89b304ba03aa051c0051cca021c04d86950016048c62088bd2a322962049c68704ba024c051835f0d66484400289ff0c22350c31340a38d0e0d5c0c9928881371364043809b0b4a02942d480a30291029635985e710ca1b0c36980348147026c3338e6502460bbc3cb8831013616a46c083bb19de16ea04dc005010e002c6c083bb0d221c5c55987bd2742296202ec0871b021364359805d1a860f3445280650da607443f0820101f501766c0810b0362399408d805d0d6613649bb80750ea6019417187df0552092407a81c92385024609986090c2a447a043c0051cca021c02a84d9012223d40da409182460534a2f8150810f0044732811b1b01)))) (q (q (ReplayFast.packedGroup 6 0x17f402a80050022219c0d8851f103218fc01790bb104e199433087c5103e222c2db85730232147c31f84d310321d5c1c982dd012a26640af82c10aea0d9c044401180aa0042004c1e105c21b3c0ec817703f203dc0044011800a285c05980110a3e02ea008ca170d1e028a005cbfd06c6024a003c2f5003d00060668000800700140038003002602049d38026800f004c04093a70016001c0088005002602049d38139003a0054011810a800f00840088005002602049d38139003a00545588017000d005600880210ac60054312813501d900860088052802b00040098081000a000c9d380cd00a604e400e803f042e2ac400b8020802300040378001000a004c0408015019a032413a8003274e3ebc010801106120102010c14d008a008401a910a802b004c0018081274e04ba001c0050026020400193a707b2037400a80d10f060094000806f0102179c015802d044a0ddc93a402d80023e9c11f9153060a2712015c081029e01e41128fa6802b0b3404b40038002004c0408783274e033405c800b0a1e076401580c9000603740398025009600b2001c001002602043c180b9149e00aca2b93a70016145c181830928c24d4c06b80cd0192085c03684dd01e602b428784e303b2052c25b80150ac616241dd8faf08de01ec0cb802d000600c401985391f1a44e411d910c8067085c88390631f0e056c02240319e9208a48654003a0ce467480591950006433a016c14d004a0894a5f400b800202043a9800b0e7e086c3a0402b8002004c040814b0ac601bc080878309524e9c06681230242007409c8155037200440858039000e424c0cf82d528a6288401e809a8053106c31b40138172036c063801300c2012406380530dc21b7c08e4025859a02ca009c0010172036c063806102a60124184936480230204008800500260074011cab1002d006e1128022802f01e47948f1f044a04f2009c013004a004410b808101821a24014802b06760c9462d85d30036036410c8079043a005c59f401b80020d5c00d402b8002004410b802a805300040088217005200ae1828114805300040148081029612dc0e78101004a004410b80cd01820cec192822d14aa17d4468920b043204ca009c0110002085c00980c3022900960008013019a004401480250056031423a812e805703e404f80a0804b03e40128c1c805300a40a1808107b200ac11b8183025d00a60408053024e060c7348026802300140008081019a00a400881270306009a014c0130192189402980670099004e3a993c70e0d004600880c10a290046016835d2182004411b80130be9004634280c10d020d740168565005206a403281cf03fe0042014c001005a0d743408109019a430401480ab050e137401b402d8102052c0a38005005702040a5802787b204ba00fc06f0001007600e80392746578200ec01d003e07d4085401f80a604e400e80b3003e09c410582f30f2e20c401380fd042e40e40698dbf00e5009e17987990ffa02cc11293370075007e029801f00f20894021401f81fa024c68c8090803b007451180271c09007600e80310215007616382711102282402785fd14f6442c04082250071005e1b28118801f186c63d813a801b1a3c04e400181d21b74370800f00024bec00f800f00024bec0168005001a005c015820900660074038815702c245ea00ec735003a05740924033857209d408f402b8282003c0008db3238e46043168150802f001401681410166005c3bd82cd2301005e002802d008e00340a085e7043e0b1c0a2400d81d21b4c000800f017e039c05b81d9005a00cc11982210132001443392fb028236cc40c929f01aa15c4271823501ca005410191831e2a0542000c033001e03a437086df0da61b740168005017e018c0ac800d0002039c31e810725aa08c4342868903b201444a28167020600ac2b8959d019603ec02790728003000430881408003003c0a0802d0ba6005c0a58000802f2b8407791bb0c9a45ea006c159001e03a437086dd0282005c040800d0572069a00bd2d51371003600e800501d21b7463583d900c600b40068637295a11c400b4051a5ce0acc05e830d25c202940ec89b9251202149a140338562033c070800f028200b40028235045e0204a5c84cb0106017a007c00f0376003c071802d0091003e007802d0221003e5308205187e003c07381410bce00cc0288aa5013a042c318813680a300b4002805101e23f1402340f1800a147c059816319fd01460d8851f17c900ce002800f10ce039c0a085e7006603c40f687171fa6207c5f38b63021500ce0a085e7005a0dea007c169001e007608f801c801f03a436e873502d2003c520800c801f085c01680e90dba050436f825b0002014439a8af901ea081c019800f222905a677d800518d629820b1c163267603c62b7857103b203c20b1c1e711250586077821b045200048bc92dd1efd05660168152828b39fc75540e78102039a092ca690001012605f85150a2e01240ec411f823e3e5c11391ac823f086c1148f94823b2b7c0924065823e047403240dd81ba05140ac8f8a804f1a4c01c40178002009c10f801682bb08340778f9682b309048c841458436089c7c240dd9f06462c114918c8083037402089ae81bb24f40f2822901b9030e1808144812f02cc0258097015100860a680452211) (q (ReplayFast.packedGroup 4 0x2354776400d8016000c3084007800a02440038093021602cc00580810035001e04882c700fa002c2f985bd0c22001c3518631111a4b440878067029218c435181ed0b4e0b3406f82c700fa0b3c15f800d091a02343ec800f002620e42e3811706720eac12140138c62044c4f986250161003e2d3885110a620b441781171dcd003600280b3025a194405888510c4a27ca003c2cd012618c435180df058e01f415f800b0bce0cd41aa800700fe0b8400685a703da2234a0a81b706e605240b2801901161942006c2cd0121002e005810b001a001400580bf003e004c9f8810b000a0b3460888791f8e1a3c1b08809033e2a44034810d1541002e002800f001604a450b80b28017001402e80550362147c00181490c5a18f48fa85f30015004e02a805280232ff44c98090801f00140088003001e024c5228be6801f00440a48a67002600541aa801f05c20164166800e802b004405f810d001e005400281b10a3e016a00ac011017e04340078013002a005c00285fd17c9005e3498fc70bfa2eb200ac005211a04e40018061027e00a44d18648801f001400880bf021a06c4059851f00a60054846800f08363f8c8cf400f817e036c0078fbc802b17f40484013800a00444338015002602ccaf18b1a802b024459082c9000a024443395188027) (ReplayFast.packedGroup 3 0x46c0df8601015e04c200dc005002600642de8631027202cc00380a7025618f48474015802a0066318800b0bce04dc0034015802a18c4009800700ee046404e81290016179c1ff4015800a02cc31880130b7a085c74382cd2b210006000800a80271a3c00340118d46004434a82d909a61c42008c88b107218c437b85c70b92125c0358223011e090a003c013000e000c5fe4007800a18c400385f3059a16f400988670022501c7028365173a2c845d683550029005e308800a802b0b8407f401386c6001a007c0810015001e0028091000e02cc005800f0096020404980571dd9003e048800b000e00340408093181e))) (q (ReplayFast.packedGroup 2 0x1a5405a81c10011005e00280190166004c003809d02521a5498780748023001405986cf03a201d405a84d1277a16ac4ac8790801700140098019013a02cc00380a7002a16f434a800b002e179c00d851f0146019c00e80a928a623bc08293a310f2199c10783bd00210076000862501d612ec0268563024e) (q (ReplayFast.packedGroup 1 0x14349831300050016009800519fd000e00980010006021a000c0170032004c00a800b000e007c00280010166027409486a30022032405486310182) (ReplayFast.packedGroup 0 0x6800f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35280 : (runProg 6 (evenMask 217) (s35280,get4 s35280 0) p35280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h54 h56 h63 h64 h76 h80 h84 h88 h90 h99 h107 h108 h114 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35280 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3725,Z6965,(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R Z4688 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,(R (R Z5406 u90 90) u114 114),Z1827,Z1827⟩,⟨(R u20 Z2681 20),(R Z6252 u88 88),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R Z190 u84 84),Z3877,(R (R Z7154 u99 99) u108 108),(R Z190 u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4845 u76 76) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1974,Z5579,Z1974,Z1974⟩,⟨(R u121 Z2959 121),(R (R Z6494 u28 28) u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4199,(R Z7513 u88 88),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1369,(R Z5017 u117 117),Z1369,Z1369⟩,⟨(R Z2183 u108 108),(R (R Z5775 u114 114) u117 117),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3303 126),Z6688,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z650,Z4375,(R (R (R Z7693 u28 28) u88 88) u108 108),Z650⟩,⟨(R Z1601 u127 127),Z5296,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u107 Z2434 107),Z6024,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3521,(R Z6830 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3760,(R Z7042 u88 88),(R u65 Z24 65)⟩,⟨Z917,(R (R Z4745 u76 76) u114 114),Z917,Z917⟩,⟨(R (R Z1865 u99 99) u108 108),Z5443,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6362 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z269,(R (R Z3986 u76 76) u90 90),Z7222,Z269⟩,⟨(R u7 Z1141 7),(R (R Z4883 u76 76) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z5627,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),(R Z6530 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,Z4246,(R Z7530 u28 28),Z436⟩,⟨Z1391,(R (R Z5202 u90 90) u114 114),Z1391,Z1391⟩,⟨Z2256,Z5845,Z2256,Z2256⟩,⟨Z3341,(R Z6738 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u80 Z691 80),Z4416,(R (R Z7729 u88 88) u108 108),(R u80 Z691 80)⟩,⟨(R u80 Z1651 80),(R Z5325 u90 90),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2500 80),(R Z6074 u99 99),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3575,(R Z6852 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3801,(R Z7088 u99 99),(R u1 Z40 1)⟩,⟨(R u20 Z977 20),(R (R Z4784 u76 76) u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1919,Z5492,Z1919,Z1919⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6408 u88 88),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4028 u76 76) u114 114),Z7308,(R u7 Z309 7)⟩,⟨(R u56 Z1191 56),(R Z4939 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2074,Z5670,Z2074,Z2074⟩,⟨Z3115,(R Z6576 u99 99),Z3115,Z3115⟩⟩,⟨⟨Z493,(R Z4288 u90 90),(R Z7589 u28 28),Z493⟩,⟨Z1484,(R Z5231 u117 117),Z1484,Z1484⟩,⟨(R (R Z2319 u46 46) u61 61),Z5958,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3388,(R Z6760 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z742 71),Z4508,(R Z7757 u28 28),(R u71 Z742 71)⟩,⟨Z1724,(R Z5347 u90 90),Z1724,Z1724⟩,⟨Z2620,(R Z6126 u88 88),Z2620,Z2620⟩,⟨Z3617,Z6883,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z87,Z3837,(R Z7120 u88 88),Z87⟩,⟨Z1051,(R (R Z4809 u76 76) u117 117),Z1051,Z1051⟩,⟨Z1954,Z5534,Z1954,Z1954⟩,⟨(R u57 Z2940 57),Z6442,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4082,Z7391,(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),Z4977,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5727,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3203 126),(R Z6634 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z599,Z4327,Z7632,Z599⟩,⟨Z1553,(R Z5262 u114 114),Z1553,Z1553⟩,⟨(R u126 Z2386 126),(R Z5992 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,Z6804,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z808 80),(R Z4627 u114 114),(R Z7814 u108 108),(R u80 Z808 80)⟩,⟨(R Z1763 u114 114),(R Z5374 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2663 u99 99),(R Z6190 u88 88),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3663,Z6900,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R (R Z6982 u28 28) u88 88),(R u1 Z7 1)⟩,⟨(R u20 Z868 20),Z4704,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1831,Z5418,Z1831,Z1831⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6268 u99 99),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R Z7163 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R (R Z4853 u76 76) u114 114),Z1121,Z1121⟩,⟨(R u7 Z1981 7),(R Z5594 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),(R Z6502 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4204,(R Z7517 u88 88),(R u1 Z398 1)⟩,⟨Z1375,(R Z5042 u114 114),Z1375,Z1375⟩,⟨(R Z2188 u108 108),(R Z5784 u117 117),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3319,Z6708,Z3319,Z3319⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4384,(R (R Z7701 u88 88) u108 108),(R (R Z673 u16 16) u30 30)⟩,⟨(R Z1605 u127 127),(R Z5303 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2454,Z6032,Z2454,Z2454⟩,⟨Z3528,(R Z6834 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3764,(R Z7049 u108 108),(R u65 Z28 65)⟩,⟨Z956,(R (R Z4768 u76 76) u90 90),Z956,Z956⟩,⟨(R (R Z1869 u99 99) u108 108),Z5462,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2825,(R Z6374 u99 99),Z2825,Z2825⟩⟩,⟨⟨Z289,(R Z3994 u76 76),(R Z7234 u108 108),Z289⟩,⟨(R u7 Z1148 7),(R (R Z4892 u76 76) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,(R Z5634 u117 117),Z2030,Z2030⟩,⟨(R u121 Z3046 121),(R (R Z6542 u28 28) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z456,(R Z4260 u90 90),(R Z7563 u108 108),Z456⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5208,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2260,(R (R Z5858 u114 114) u117 117),Z2260,Z2260⟩,⟨Z3355,(R Z6744 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z703,Z4437,(R (R Z7737 u28 28) u108 108),Z703⟩,⟨(R u1 Z1666 1),(R Z5332 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R Z6088 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,Z6861,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3808,(R Z7096 u88 88),(R u1 Z44 1)⟩,⟨(R u20 Z986 20),(R (R Z4788 u76 76) u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1923 u117 117),Z5501,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2884 56),Z6416,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4036 u76 76) u117 117),Z7338,(R u7 Z317 7)⟩,⟨(R u56 Z1197 56),(R (R Z4946 u90 90) u114 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2080 u120 120),Z5685,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3121 u108 108),Z6592,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4294 u90 90),(R (R Z7593 u28 28) u108 108),(R Z518 u43 43)⟩,⟨Z1495,Z5239,Z1495,Z1495⟩,⟨Z2332,Z5966,Z2332,Z2332⟩,⟨Z3415,(R Z6768 u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z749 71),Z4558,(R Z7767 u28 28),(R u71 Z749 71)⟩,⟨Z1736,(R Z5353 u90 90),Z1736,Z1736⟩,⟨Z2635,Z6136,Z2635,Z2635⟩,⟨Z3632,Z6888,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R Z7128 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),(R Z4818 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1959,Z5543,Z1959,Z1959⟩,⟨(R u57 Z2947 57),(R Z6452 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,Z4095,Z7492,Z334⟩,⟨(R u121 Z1280 121),(R Z4985 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z5736,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3207 126),(R Z6646 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z621,Z4340,(R (R Z7639 u88 88) u108 108),Z621⟩,⟨(R u63 Z1563 63),Z5270,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u126 Z2393 126),Z6000,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3454,Z6809,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z817 1),Z4644,(R (R Z7827 u99 99) u108 108),(R u1 Z817 1)⟩,⟨(R Z1789 u43 43),(R (R Z5378 u90 90) u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2667 56),Z6200,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3675,Z6918,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R Z7005 u108 108),(R u1 Z16 1)⟩,⟨(R u20 Z879 20),(R Z4734 u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1836,Z5423,Z1836,Z1836⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6280 u108 108),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3885,Z7176,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u88 88),(R (R Z4862 u76 76) u114 114),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u7 Z1990 7),(R Z5604 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6510 u88 88),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4216,(R Z7521 u88 88),(R u65 Z418 65)⟩,⟨Z1381,(R Z5193 u90 90),Z1381,Z1381⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R Z5824 u114 114) u117 117),(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3323,Z6719,Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4396,(R (R (R Z7714 u88 88) u99 99) u108 108),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5314 u90 90),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6050,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3563,(R Z6838 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,(R Z7058 u28 28),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R Z4772 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1888,(R Z5469 u117 117),Z1888,Z1888⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6384,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z293,(R Z4002 u76 76),(R (R Z7253 u28 28) u108 108),Z293⟩,⟨(R u71 Z1171 71),(R Z4921 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2047 56),(R Z5641 u114 114),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z3059 121),(R Z6552 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z473,(R Z4269 u90 90),(R (R Z7578 u28 28) u88 88),Z473⟩,⟨(R (R Z1445 u76 76) u84 84),Z5214,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2266 u43 43),Z5890,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3375,Z6752,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),(R Z4448 u114 114),(R Z7743 u28 28),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R (R Z5336 u90 90) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2556 u114 114) u117 117),Z6102,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3608,(R Z6867 u99 99),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,(R Z7100 u99 99),(R u65 Z64 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R (R Z4793 u76 76) u90 90) u114 114),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1931,Z5513,Z1931,Z1931⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z6424 u99 99),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4058 u90 90),(R Z7354 u28 28),(R u71 Z321 71)⟩,⟨Z1235,Z4952,Z1235,Z1235⟩,⟨(R u57 Z2089 57),(R Z5696 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6604 u99 99),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4300 u90 90) u117 117),Z7607,(R u107 Z538 107)⟩,⟨Z1499,(R Z5243 u117 117),Z1499,Z1499⟩,⟨Z2342,Z5978,Z2342,Z2342⟩,⟨Z3425,Z6794,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z794 80),(R Z4568 u114 114),(R Z7798 u99 99),(R u80 Z794 80)⟩,⟨Z1749,(R (R Z5359 u90 90) u117 117),Z1749,Z1749⟩,⟨Z2644,Z6162,Z2644,Z2644⟩,⟨Z3644,Z6892,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R (R Z7133 u28 28) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z4830 u76 76),Z1076,Z1076⟩,⟨Z1963,Z5549,Z1963,Z1963⟩,⟨(R u121 Z2951 121),(R Z6468 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4107 u117 117),Z7499,(R u7 Z340 7)⟩,⟨(R Z1312 u28 28),(R Z4996 u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2151,(R Z5748 u117 117),Z2151,Z2151⟩,⟨(R u63 Z3229 63),(R Z6660 u108 108),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z629,(R Z4346 u114 114),(R Z7649 u28 28),Z629⟩,⟨(R u63 Z1572 63),Z5275,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u63 Z2404 63),Z6008,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3501,Z6815,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z840 65),(R Z4660 u117 117),(R Z7845 u108 108),(R u65 Z840 65)⟩,⟨Z1819,(R (R Z5393 u90 90) u117 117),Z1819,Z1819⟩,⟨(R u56 Z2672 56),Z6216,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3691,Z6923,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,Z7037,(R u65 Z20 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4738 u76 76),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1856,Z5435,Z1856,Z1856⟩,⟨Z2735,Z6352,Z2735,Z2735⟩⟩,⟨⟨Z261,(R Z3976 u76 76),(R Z7204 u88 88),Z261⟩,⟨(R u7 Z1132 7),(R Z4876 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R Z5613 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6518 u88 88) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4230 u114 114),(R Z7526 u28 28),(R u65 Z427 65)⟩,⟨Z1387,(R Z5197 u90 90),Z1387,Z1387⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z5833 u117 117),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3333,Z6732,Z3333,Z3333⟩⟩,⟨⟨Z683,(R Z4406 u117 117),(R (R Z7723 u88 88) u108 108),Z683⟩,⟨(R u80 Z1638 80),(R Z5319 u90 90),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2488,(R Z6060 u88 88),Z2488,Z2488⟩,⟨Z3569,(R Z6843 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3786,(R Z7084 u88 88),(R u1 Z36 1)⟩,⟨(R u20 Z971 20),(R Z4777 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1898,(R Z5484 u117 117),Z1898,Z1898⟩,⟨(R u63 Z2836 63),Z6398,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z297,(R Z4018 u76 76),(R Z7279 u108 108),Z297⟩,⟨(R Z1177 u88 88),(R Z4931 u114 114),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2061,Z5661,Z2061,Z2061⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6564 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4276 u90 90),(R Z7585 u88 88),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5220,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2310,Z5930,Z2310,Z2310⟩,⟨Z3382,Z6756,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4490 u114 114),(R (R (R Z7750 u28 28) u99 99) u108 108),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1704 65),(R Z5342 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2585 u54 54),Z6116,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3613,Z6876,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3831,(R Z7107 u88 88),(R u65 Z68 65)⟩,⟨Z1044,(R Z4803 u76 76),Z1044,Z1044⟩,⟨(R (R Z1949 u46 46) u54 54),Z5519,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2933 57),Z6432,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4067,Z7365,(R u71 Z326 71)⟩,⟨(R u57 Z1245 57),Z4966,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5710,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3199 126),Z6622,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z555,Z4314,(R Z7615 u99 99),Z555⟩,⟨(R u126 Z1541 126),(R Z5252 u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2377 126),(R Z5985 u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3437,(R Z6799 u99 99),Z3437,Z3437⟩⟩,⟨⟨(R u80 Z804 80),Z4582,(R Z7802 u99 99),(R u80 Z804 80)⟩,⟨(R Z1759 u114 114),(R (R Z5367 u90 90) u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2657,Z6178,Z2657,Z2657⟩,⟨Z3651,Z6896,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3873,Z7146,(R u20 Z161 20)⟩,⟨Z1088,(R Z4838 u76 76),Z1088,Z1088⟩,⟨Z1969,(R Z5566 u114 114),Z1969,Z1969⟩,⟨(R u121 Z2955 121),Z6484,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4191 u90 90),Z7504,(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1363 u28 28),Z5013,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2161 u46 46),Z5766,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6674 u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z644,(R Z4356 u117 117),(R (R Z7689 u28 28) u88 88),Z644⟩,⟨Z1582,(R Z5288 u117 117),Z1582,Z1582⟩,⟨(R Z2423 u43 43),(R Z6016 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3510,(R Z6822 u99 99),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z849 65),(R Z4675 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,(R (R Z5399 u90 90) u117 117),Z1823,Z1823⟩,⟨(R u56 Z2677 56),Z6240,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3710,Z6931,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3727,(R Z6972 u28 28),(R u1 Z4 1)⟩,⟨Z859,(R Z4695 u117 117),Z859,Z859⟩,⟨Z1828,(R (R Z5408 u90 90) u117 117),Z1828,Z1828⟩,⟨(R u20 Z2682 20),(R Z6256 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3878,(R Z7155 u99 99),(R (R Z192 u76 76) u84 84)⟩,⟨Z1108,(R Z4847 u76 76),Z1108,Z1108⟩,⟨Z1975,Z5590,Z1975,Z1975⟩,⟨(R u121 Z2960 121),(R (R Z6496 u28 28) u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z387,Z4200,(R Z7514 u88 88),Z387⟩,⟨Z1370,Z5019,Z1370,Z1370⟩,⟨(R Z2185 u108 108),(R Z5777 u114 114),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3306 126),(R Z6694 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z651,Z4379,(R (R Z7694 u28 28) u88 88),Z651⟩,⟨(R Z1602 u127 127),(R Z5298 u114 114),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u107 Z2438 107),Z6026,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3522,(R Z6831 u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3761,(R Z7043 u28 28),(R u65 Z25 65)⟩,⟨(R u20 Z921 20),(R Z4746 u76 76),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5448 u114 114),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6364 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z270,(R (R Z3988 u76 76) u90 90),(R Z7223 u108 108),Z270⟩,⟨(R u7 Z1143 7),(R Z4887 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z5628 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6532 u88 88),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z440,Z4248,(R Z7557 u108 108),Z440⟩,⟨Z1392,(R Z5203 u90 90),Z1392,Z1392⟩,⟨Z2257,(R Z5848 u117 117),Z2257,Z2257⟩,⟨Z3351,Z6739,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z692 80),Z4422,(R Z7732 u88 88),(R u80 Z692 80)⟩,⟨(R Z1654 u88 88),(R Z5327 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2501 u108 108),(R Z6076 u99 99),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3579,(R Z6856 u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3803,Z7090,(R u1 Z41 1)⟩,⟨(R u20 Z980 20),(R (R Z4785 u76 76) u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1920 u117 117),(R Z5494 u114 114),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6409 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4030 u76 76),(R Z7309 u88 88),(R u7 Z310 7)⟩,⟨(R u20 Z1193 20),(R Z4940 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2077 u120 120),Z5680,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3118 u108 108),Z6580,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z514,(R (R Z4290 u90 90) u114 114),(R (R Z7590 u28 28) u99 99),Z514⟩,⟨Z1485,Z5233,Z1485,Z1485⟩,⟨(R (R Z2320 u46 46) u61 61),Z5960,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3390,Z6763,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z745 71),Z4523,(R (R Z7759 u28 28) u108 108),(R u71 Z745 71)⟩,⟨Z1726,(R (R Z5348 u90 90) u117 117),Z1726,Z1726⟩,⟨Z2623,(R Z6128 u88 88),Z2623,Z2623⟩,⟨Z3618,Z6884,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3839,(R Z7122 u88 88),Z88⟩,⟨Z1054,(R Z4811 u76 76),Z1054,Z1054⟩,⟨Z1955,(R Z5536 u114 114),Z1955,Z1955⟩,⟨(R u57 Z2941 57),Z6446,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4083,Z7489,(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z4979,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5728 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3204 126),(R Z6636 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z609,Z4330,(R (R Z7633 u28 28) u88 88),Z609⟩,⟨Z1554,(R Z5264 u117 117),Z1554,Z1554⟩,⟨(R u126 Z2388 126),Z5994,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3446,Z6805,Z3446,Z3446⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z4630,(R (R Z7823 u99 99) u108 108),(R u80 (R Z809 u76 76) 80)⟩,⟨(R Z1764 u114 114),(R Z5375 u90 90),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R Z2664 u99 99),(R Z6192 u88 88),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3665,Z6903,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R (R Z6988 u88 88) u108 108),(R u1 Z12 1)⟩,⟨(R u20 Z875 20),(R Z4714 u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1833,Z5419,Z1833,Z1833⟩,⟨Z2700,Z6269,Z2700,Z2700⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,Z7165,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u88 88),(R Z4857 u76 76),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u7 Z1984 7),Z5596,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2964 121),(R Z6504 u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4208,(R (R Z7518 u88 88) u108 108),(R u1 Z404 1)⟩,⟨Z1376,(R Z5045 u114 114),Z1376,Z1376⟩,⟨(R u107 Z2228 107),(R Z5817 u114 114),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3320,Z6713,Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4390,(R (R Z7705 u88 88) u99 99),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1606,Z5305,Z1606,Z1606⟩,⟨Z2459,Z6040,Z2459,Z2459⟩,⟨Z3530,(R (R Z6835 u88 88) u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3775,Z7052,(R u65 Z29 65)⟩,⟨Z958,(R Z4769 u76 76),Z958,Z958⟩,⟨Z1871,Z5465,Z1871,Z1871⟩,⟨(R u56 Z2826 56),(R Z6376 u99 99),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z290,(R Z3995 u76 76),(R (R Z7244 u88 88) u108 108),Z290⟩,⟨(R u7 Z1149 7),(R (R Z4894 u76 76) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2042 56),Z5636,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6544 u28 28) u99 99),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z459,(R Z4261 u90 90),Z7565,Z459⟩,⟨(R (R Z1442 u84 84) u90 90),Z5209,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2261,(R Z5864 u117 117),Z2261,Z2261⟩,⟨Z3359,Z6747,Z3359,Z3359⟩⟩,⟨⟨Z705,Z4440,(R Z7739 u28 28),Z705⟩,⟨(R u1 Z1672 1),(R Z5333 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z6092,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,Z6862,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3809,(R Z7097 u28 28),(R u1 Z45 1)⟩,⟨(R u20 Z989 20),(R (R Z4789 u76 76) u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1924,(R Z5504 u117 117),Z1924,Z1924⟩,⟨(R u56 Z2885 56),Z6418,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4042 u76 76),(R (R Z7346 u88 88) u99 99),(R u71 Z318 71)⟩,⟨(R u20 Z1199 20),(R Z4947 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2081 u120 120),(R Z5687 u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3123 u108 108),Z6596,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4297 u90 90) u117 117),(R Z7594 u28 28),(R Z519 u43 43)⟩,⟨Z1496,Z5240,Z1496,Z1496⟩,⟨Z2334,Z5968,Z2334,Z2334⟩,⟨Z3420,(R Z6769 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z751 71),Z4560,(R Z7768 u28 28),(R u71 Z751 71)⟩,⟨Z1738,(R Z5355 u90 90),Z1738,Z1738⟩,⟨Z2637,Z6148,Z2637,Z2637⟩,⟨Z3633,Z6889,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R (R Z7130 u28 28) u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z4820 u76 76) u114 114),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1960,Z5544,Z1960,Z1960⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6456 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4098 u114 114),(R Z7494 u99 99),(R u7 Z335 7)⟩,⟨(R Z1282 u90 90),Z4986,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2136,(R (R Z5739 u114 114) u117 117),Z2136,Z2136⟩,⟨(R u126 Z3208 126),(R Z6650 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z623,Z4342,(R Z7641 u88 88),Z623⟩,⟨(R u63 Z1566 63),(R Z5271 u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2394 126),(R Z6002 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3455,(R Z6811 u99 99),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z823 1),(R Z4650 u114 114),(R (R Z7828 u99 99) u108 108),(R u1 Z823 1)⟩,⟨(R Z1790 u43 43),(R Z5380 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2668,(R Z6208 u99 99),Z2668,Z2668⟩,⟨Z3677,Z6919,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3741,(R Z7016 u99 99),(R u1 Z17 1)⟩,⟨Z882,(R (R Z4735 u76 76) u90 90),Z882,Z882⟩,⟨Z1837,(R Z5425 u114 114),Z1837,Z1837⟩,⟨(R (R Z2716 u84 84) u114 114),Z6284,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3886,(R Z7178 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R Z4863 u76 76),Z1127,Z1127⟩,⟨(R u7 Z1992 7),Z5606,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6512 u88 88),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4224,(R Z7522 u28 28),(R u65 Z421 65)⟩,⟨Z1384,(R Z5194 u90 90),Z1384,Z1384⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z5826 u114 114),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3326,(R Z6720 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z679 80),(R Z4397 u114 114),(R (R Z7715 u88 88) u99 99),(R u80 Z679 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5315 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6052,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3564,(R Z6839 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,(R Z7064 u108 108),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R Z4773 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,Z5471,Z1893,Z1893⟩,⟨(R u56 Z2831 56),(R Z6386 u108 108),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z294,(R Z4006 u76 76),(R Z7258 u99 99),Z294⟩,⟨(R u71 Z1172 71),Z4923,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,(R Z5648 u117 117),Z2052,Z2052⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6554 u28 28) u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z484,(R Z4271 u90 90),(R (R Z7581 u88 88) u99 99),Z484⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5215,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2267 u43 43),Z5898,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3376,(R Z6753 u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z722 7),Z4450,(R (R Z7744 u28 28) u108 108),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R Z5338 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z6104,Z2576,Z2576⟩,⟨Z3609,(R Z6868 u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3828,Z7102,(R u65 Z65 65)⟩,⟨Z1023,(R (R Z4794 u76 76) u90 90),Z1023,Z1023⟩,⟨Z1937,(R Z5515 u114 114),Z1937,Z1937⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6426,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4059 u90 90),(R Z7356 u28 28),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),Z4956,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2093 57),(R Z5698 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3195 126),Z6610,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4306 u90 90),(R Z7608 u108 108),(R Z540 u76 76)⟩,⟨(R u126 Z1530 126),Z5245,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2344,Z5980,Z2344,Z2344⟩,⟨Z3427,(R Z6795 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u80 Z798 80),Z4570,(R (R Z7799 u99 99) u108 108),(R u80 Z798 80)⟩,⟨Z1751,(R Z5361 u90 90),Z1751,Z1751⟩,⟨Z2646,Z6164,Z2646,Z2646⟩,⟨Z3645,Z6893,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z3864,(R Z7134 u28 28),Z141⟩,⟨Z1077,(R (R Z4832 u76 76) u114 114),Z1077,Z1077⟩,⟨Z1965,(R Z5560 u114 114),Z1965,Z1965⟩,⟨(R u121 Z2952 121),Z6472,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4114,Z7500,(R u7 Z341 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5000,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2157 u46 46),Z5761,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u63 Z3230 63),Z6664,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z631,Z4350,(R Z7650 u28 28),Z631⟩,⟨Z1574,Z5285,Z1574,Z1574⟩,⟨(R u63 Z2409 63),Z6010,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3505,Z6816,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z843 65),Z4666,Z7848,(R u65 Z843 65)⟩,⟨Z1820,(R Z5395 u90 90),Z1820,Z1820⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6224,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3696,(R Z6925 u99 99),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z7039,(R u65 Z21 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4739 u76 76),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1857,(R Z5437 u114 114),Z1857,Z1857⟩,⟨Z2738,Z6356,Z2738,Z2738⟩⟩,⟨⟨Z264,(R Z3982 u76 76),(R Z7216 u88 88),Z264⟩,⟨(R u7 Z1135 7),(R (R Z4877 u76 76) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z5615,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R (R Z6520 u88 88) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),(R Z4232 u114 114),(R (R Z7527 u28 28) u108 108),(R u65 Z428 65)⟩,⟨Z1388,(R Z5198 u90 90),Z1388,Z1388⟩,⟨Z2253,(R Z5838 u114 114),Z2253,Z2253⟩,⟨Z3335,Z6734,Z3335,Z3335⟩⟩,⟨⟨Z687,(R Z4407 u117 117),(R Z7725 u88 88),Z687⟩,⟨Z1639,(R Z5320 u90 90),Z1639,Z1639⟩,⟨(R u80 Z2489 80),(R Z6062 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3570,(R (R Z6844 u28 28) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3787,(R Z7085 u28 28),(R u1 Z37 1)⟩,⟨(R u20 Z973 20),(R (R Z4778 u76 76) u114 114),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1899,Z5486,Z1899,Z1899⟩,⟨(R u63 Z2839 63),Z6400,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z298,(R Z4020 u76 76),(R Z7283 u108 108),Z298⟩,⟨(R u20 Z1183 20),Z4935,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2067,Z5665,Z2067,Z2067⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6566 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4282 u90 90),(R Z7586 u88 88),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5224,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2313,Z5942,Z2313,Z2313⟩,⟨Z3384,(R Z6757 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4498 u117 117),(R (R Z7753 u28 28) u99 99),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1712,(R Z5344 u90 90),Z1712,Z1712⟩,⟨(R Z2586 u54 54),Z6118,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3614,Z6877,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3832,(R Z7108 u28 28),(R u65 Z69 65)⟩,⟨Z1046,(R Z4805 u76 76),Z1046,Z1046⟩,⟨Z1951,Z5521,Z1951,Z1951⟩,⟨(R u57 Z2935 57),(R Z6434 u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4068,(R Z7366 u108 108),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),Z4969,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),(R Z5711 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3200 126),Z6626,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z561,Z4316,(R Z7623 u108 108),Z561⟩,⟨(R u126 Z1542 126),Z5256,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2380 126),(R Z5986 u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3439,Z6800,Z3439,Z3439⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z4584,(R Z7808 u108 108),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1760,(R Z5368 u90 90),Z1760,Z1760⟩,⟨(R Z2660 u99 99),Z6180,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3653,(R Z6897 u108 108),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z163,Z3874,Z7147,Z163⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4839 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1971,(R Z5568 u117 117),Z1971,Z1971⟩,⟨(R u121 Z2956 121),Z6488,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4192 u90 90),Z7507,(R u71 Z364 71)⟩,⟨(R Z1364 u28 28),Z5014,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2162 u46 46),(R Z5768 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6680,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z646,Z4362,(R (R (R Z7690 u28 28) u88 88) u99 99),Z646⟩,⟨Z1584,Z5290,Z1584,Z1584⟩,⟨(R u107 Z2428 107),Z6018,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3512,Z6824,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z851 65),(R Z4676 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1824,(R Z5401 u90 90),Z1824,Z1824⟩,⟨(R u56 Z2678 56),Z6244,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3712,(R Z6949 u28 28),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,Z6976,(R u1 Z5 1)⟩,⟨Z864,(R Z4696 u117 117),Z864,Z864⟩,⟨Z1829,(R Z5410 u90 90),Z1829,Z1829⟩,⟨(R u56 Z2683 56),Z6260,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z194,Z3879,Z7158,Z194⟩,⟨Z1109,(R Z4849 u76 76),Z1109,Z1109⟩,⟨Z1976,(R Z5592 u114 114),Z1976,Z1976⟩,⟨(R u121 Z2961 121),(R Z6498 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4202,(R (R Z7515 u88 88) u99 99),(R u1 Z389 1)⟩,⟨Z1372,(R Z5030 u114 114),Z1372,Z1372⟩,⟨(R Z2186 u108 108),(R Z5779 u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6698 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z652,Z4382,(R (R Z7695 u28 28) u88 88),Z652⟩,⟨(R Z1603 u127 127),(R (R Z5299 u114 114) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u107 Z2440 107),Z6028,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3524,(R (R Z6832 u88 88) u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3762,Z7044,(R u65 Z26 65)⟩,⟨(R u20 Z926 20),(R (R Z4747 u76 76) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1867 u99 99),Z5452,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u126 Z2818 126),Z6368,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z287,(R Z3990 u76 76),Z7226,Z287⟩,⟨(R u7 Z1145 7),(R (R Z4889 u76 76) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z5630,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6536 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z452,(R Z4254 u90 90),Z7559,Z452⟩,⟨Z1393,(R (R Z5204 u90 90) u117 117),Z1393,Z1393⟩,⟨Z2258,(R (R Z5853 u114 114) u117 117),Z2258,Z2258⟩,⟨Z3352,Z6740,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z693 80),Z4427,(R Z7735 u28 28),(R u80 Z693 80)⟩,⟨Z1659,(R Z5328 u90 90),Z1659,Z1659⟩,⟨Z2507,Z6080,Z2507,Z2507⟩,⟨Z3589,Z6858,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3805,(R Z7091 u108 108),(R u1 Z42 1)⟩,⟨(R u20 Z982 20),(R (R Z4786 u76 76) u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1921 u117 117),(R (R Z5495 u114 114) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6410 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4034 u76 76) u117 117),(R Z7322 u28 28),(R u7 Z315 7)⟩,⟨(R u20 Z1194 20),(R Z4942 u90 90),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2078,(R Z5681 u114 114),Z2078,Z2078⟩,⟨Z3119,Z6582,Z3119,Z3119⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4291 u90 90) u114 114),(R Z7591 u28 28),(R Z515 u43 43)⟩,⟨Z1487,Z5235,Z1487,Z1487⟩,⟨(R Z2321 u61 61),Z5962,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3412,Z6765,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z746 71),Z4528,(R Z7761 u28 28),(R u71 Z746 71)⟩,⟨Z1729,(R Z5350 u90 90),Z1729,Z1729⟩,⟨Z2632,(R Z6130 u28 28),Z2632,Z2632⟩,⟨Z3619,Z6885,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R Z7123 u88 88),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1060,(R Z4813 u76 76),Z1060,Z1060⟩,⟨Z1956,Z5537,Z1956,Z1956⟩,⟨(R u57 Z2945 57),Z6448,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4084,(R Z7490 u88 88),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z4981,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5730,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3205 126),(R Z6642 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z615,Z4332,(R Z7635 u88 88),Z615⟩,⟨(R u63 Z1557 63),Z5266,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2390 126),Z5996,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3447,(R Z6807 u88 88),Z3447,Z3447⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4635 u117 117),(R Z7824 u99 99),(R u80 (R Z810 u76 76) 80)⟩,⟨(R Z1787 u43 43),(R (R Z5376 u90 90) u114 114),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2665 u99 99),(R Z6194 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3668,Z6905,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3737,(R Z6995 u28 28),(R u1 Z14 1)⟩,⟨(R u20 Z877 20),(R Z4715 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1834,Z5420,Z1834,Z1834⟩,⟨(R (R Z2713 u114 114) u120 120),Z6272,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,(R Z7168 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u88 88),(R Z4860 u76 76),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u7 Z1986 7),Z5600,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2965,(R (R Z6506 u88 88) u99 99),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z405 1),Z4212,(R Z7519 u88 88),(R u1 Z405 1)⟩,⟨Z1378,(R Z5047 u117 117),Z1378,Z1378⟩,⟨(R u107 Z2234 107),Z5818,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3321,Z6717,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4391,(R (R Z7708 u88 88) u108 108),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5308 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6046,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3531,(R Z6836 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,Z7055,(R u65 Z30 65)⟩,⟨Z961,(R Z4770 u76 76),Z961,Z961⟩,⟨Z1879,Z5466,Z1879,Z1879⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6380,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z291,(R Z3996 u76 76),(R Z7248 u28 28),Z291⟩,⟨(R u71 Z1167 71),(R Z4896 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2044 56),(R Z5638 u114 114),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z3048 121),(R Z6548 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z462,(R Z4263 u90 90),Z7566,Z462⟩,⟨(R (R Z1443 u76 76) u90 90),Z5211,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2262,Z5874,Z2262,Z2262⟩,⟨Z3372,Z6750,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),Z4443,(R (R Z7741 u28 28) u99 99),(R u7 Z716 7)⟩,⟨(R u1 Z1674 1),(R (R Z5334 u90 90) u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),Z6098,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,(R Z6864 u99 99),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,Z7098,(R u65 Z62 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4791 u76 76) u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1925,Z5509,Z1925,Z1925⟩,⟨(R u56 Z2888 56),Z6420,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4055,(R Z7348 u88 88),(R u71 Z319 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z4948 u90 90) u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2082 u120 120),Z5691,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6600,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4298 u90 90) u117 117),(R Z7595 u28 28),(R u107 Z532 107)⟩,⟨Z1497,(R Z5241 u114 114),Z1497,Z1497⟩,⟨Z2336,Z5974,Z2336,Z2336⟩,⟨Z3422,(R Z6772 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z787 80),Z4562,(R Z7772 u108 108),(R u80 Z787 80)⟩,⟨Z1740,(R Z5356 u90 90),Z1740,Z1740⟩,⟨Z2640,Z6152,Z2640,Z2640⟩,⟨Z3641,(R Z6890 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R Z7131 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1074 u117 117),(R (R Z4822 u76 76) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1961,(R Z5545 u114 114),Z1961,Z1961⟩,⟨(R u121 Z2949 121),Z6460,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4099 u114 114),Z7496,(R u7 Z337 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z4989,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2140,(R Z5741 u114 114),Z2140,Z2140⟩,⟨(R u126 Z3209 126),(R Z6652 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z625,Z4343,(R Z7646 u28 28),Z625⟩,⟨(R u63 Z1568 63),Z5272,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2396,(R Z6004 u99 99),Z2396,Z2396⟩,⟨Z3456,Z6813,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z828 1),(R Z4652 u114 114),(R Z7843 u108 108),(R u1 Z828 1)⟩,⟨(R Z1791 u43 43),(R Z5390 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u20 Z2670 20),Z6212,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3689,Z6920,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3750,Z7024,(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4736 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1838,(R Z5427 u117 117),Z1838,Z1838⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6292,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3914,Z7202,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u88 88),(R (R Z4864 u76 76) u117 117),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u7 Z1993 7),Z5609,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6514 u88 88),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4226,(R Z7523 u28 28),(R u65 Z422 65)⟩,⟨Z1385,(R Z5195 u90 90),Z1385,Z1385⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z5828 u117 117),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3328,(R Z6724 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u80 Z680 80),(R Z4400 u114 114),(R (R Z7719 u88 88) u108 108),(R u80 Z680 80)⟩,⟨Z1633,(R Z5316 u90 90),Z1633,Z1633⟩,⟨Z2482,Z6056,Z2482,Z2482⟩,⟨Z3566,(R Z6840 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3783,Z7082,(R u65 Z34 65)⟩,⟨(R Z968 u84 84),(R Z4774 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1894,Z5481,Z1894,Z1894⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6392,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z295,(R Z4010 u76 76),(R Z7261 u108 108),Z295⟩,⟨(R u71 Z1174 71),Z4926,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2057,Z5653,Z2057,Z2057⟩,⟨Z3071,(R Z6560 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4274 u90 90),(R Z7583 u88 88),(R (R Z487 u76 76) u90 90)⟩,⟨Z1447,(R Z5216 u114 114),Z1447,Z1447⟩,⟨Z2295,Z5918,Z2295,Z2295⟩,⟨Z3378,(R Z6754 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),(R Z4455 u117 117),(R Z7745 u28 28),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R Z5340 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2581 u54 54),Z6108,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3610,(R Z6870 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R Z7103 u108 108),(R u65 Z66 65)⟩,⟨Z1027,(R (R (R Z4795 u76 76) u90 90) u117 117),Z1027,Z1027⟩,⟨(R (R Z1945 u46 46) u54 54),Z5516,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6428,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4060 u90 90),(R Z7357 u28 28),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),(R Z4960 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),Z5700,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3197 126),(R Z6614 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z548,(R Z4307 u90 90),(R Z7613 u99 99),Z548⟩,⟨(R u126 Z1535 126),Z5248,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2345,Z5982,Z2345,Z2345⟩,⟨Z3430,(R Z6796 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z799 80),(R Z4575 u117 117),(R Z7800 u99 99),(R u80 Z799 80)⟩,⟨Z1753,(R Z5363 u90 90),Z1753,Z1753⟩,⟨Z2648,Z6168,Z2648,Z2648⟩,⟨Z3647,(R Z6894 u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3866,(R Z7138 u99 99),(R u20 Z158 20)⟩,⟨Z1079,(R (R Z4834 u76 76) u117 117),Z1079,Z1079⟩,⟨Z1966,Z5561,Z1966,Z1966⟩,⟨(R u121 Z2953 121),Z6476,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4116,(R Z7502 u28 28),(R u7 Z344 7)⟩,⟨Z1341,Z5002,Z1341,Z1341⟩,⟨(R Z2159 u46 46),(R Z5762 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 Z3231 63),Z6672,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z632,(R Z4354 u117 117),Z7659,Z632⟩,⟨Z1580,(R Z5286 u114 114),Z1580,Z1580⟩,⟨(R u63 Z2411 63),Z6012,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3506,Z6817,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z845 65),Z4668,(R Z7851 u108 108),(R u65 Z845 65)⟩,⟨Z1821,(R (R Z5397 u90 90) u114 114),Z1821,Z1821⟩,⟨(R u20 Z2675 20),Z6226,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3707,Z6926,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,Z7040,(R u65 Z22 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4743 u76 76),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1860,(R Z5439 u117 117),Z1860,Z1860⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6358 u88 88),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z267,(R Z3983 u76 76),(R Z7217 u28 28),Z267⟩,⟨(R u7 Z1137 7),(R (R Z4879 u76 76) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z5625,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6524 u88 88),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4239 u117 117),(R Z7528 u28 28),(R u65 Z430 65)⟩,⟨Z1389,(R Z5200 u90 90),Z1389,Z1389⟩,⟨Z2254,(R (R Z5839 u114 114) u117 117),Z2254,Z2254⟩,⟨Z3337,Z6735,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z689 80),(R Z4408 u117 117),(R (R Z7727 u88 88) u108 108),(R u80 Z689 80)⟩,⟨(R u80 Z1642 80),(R (R Z5321 u90 90) u114 114),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2490 80),(R Z6064 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3572,(R Z6846 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,Z7086,(R u1 Z38 1)⟩,⟨(R u20 Z974 20),(R (R Z4780 u76 76) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1902,(R Z5488 u114 114),Z1902,Z1902⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6404,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4022 u76 76),(R Z7289 u108 108),(R u7 Z304 7)⟩,⟨(R u20 Z1187 20),(R Z4937 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2069,(R Z5666 u114 114),Z2069,Z2069⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6568 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4284 u90 90),(R Z7587 u88 88),(R Z491 u90 90)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5227,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5954,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3385,Z6758,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4499 u117 117),(R (R Z7755 u28 28) u108 108),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1717,(R Z5345 u90 90),Z1717,Z1717⟩,⟨Z2613,Z6120,Z2613,Z2613⟩,⟨Z3615,(R Z6879 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R Z7114 u108 108),(R u65 Z70 65)⟩,⟨Z1047,(R Z4806 u76 76),Z1047,Z1047⟩,⟨Z1952,(R Z5526 u114 114),Z1952,Z1952⟩,⟨(R u57 Z2936 57),(R Z6436 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4071,Z7383,(R u71 Z328 71)⟩,⟨(R u57 Z1253 57),Z4971,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2117 121),Z5715,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3201 126),Z6628,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),Z4318,Z7625,(R (R Z567 u16 16) u28 28)⟩,⟨(R u126 Z1546 126),Z5260,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2382 126),(R Z5988 u88 88),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3441,Z6801,Z3441,Z3441⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z4623,Z7810,(R u80 (R Z806 u76 76) 80)⟩,⟨(R Z1761 u114 114),(R (R Z5369 u90 90) u117 117),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2661,Z6184,Z2661,Z2661⟩,⟨Z3658,Z6898,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3875,(R Z7148 u108 108),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4842 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1972,(R Z5575 u114 114),Z1972,Z1972⟩,⟨(R u121 Z2957 121),Z6492,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4196,(R Z7508 u108 108),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1365 u28 28),(R Z5015 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2171,Z5772,Z2171,Z2171⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6682,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z647,Z4364,(R (R Z7691 u28 28) u88 88),Z647⟩,⟨Z1590,(R Z5292 u114 114),Z1590,Z1590⟩,⟨Z2429,Z6020,Z2429,Z2429⟩,⟨Z3515,(R Z6825 u108 108),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4679 u114 114) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,(R (R Z5403 u90 90) u114 114),Z1825,Z1825⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6245,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3713,(R Z6955 u108 108),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3732,(R Z6978 u108 108),(R u1 Z6 1)⟩,⟨(R u20 Z866 20),Z4702,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1830,(R (R Z5413 u90 90) u117 117),Z1830,Z1830⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6264,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,(R Z7159 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,(R Z4852 u76 76),Z1112,Z1112⟩,⟨Z1977,Z5593,Z1977,Z1977⟩,⟨(R u121 Z2962 121),(R Z6500 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4203,(R Z7516 u88 88),(R u1 Z392 1)⟩,⟨Z1373,(R Z5036 u114 114),Z1373,Z1373⟩,⟨Z2187,Z5781,Z2187,Z2187⟩,⟨Z3318,(R Z6700 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z657,Z4383,(R (R Z7696 u28 28) u88 88),Z657⟩,⟨(R Z1604 u127 127),(R Z5301 u114 114),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2451 u127 127),Z6030,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3527,(R Z6833 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,Z7047,(R u65 Z27 65)⟩,⟨Z943,(R Z4749 u76 76),Z943,Z943⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5458 u114 114),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),Z6370,(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩⟩,⟨⟨Z288,(R Z3992 u76 76),(R Z7227 u88 88),Z288⟩,⟨(R u7 Z1146 7),(R (R (R Z4890 u76 76) u114 114) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z5632 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R Z6538 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z453,(R Z4256 u90 90),(R Z7562 u108 108),Z453⟩,⟨Z1427,(R Z5206 u90 90),Z1427,Z1427⟩,⟨Z2259,(R Z5855 u114 114),Z2259,Z2259⟩,⟨Z3353,(R Z6741 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z696,Z4431,(R Z7736 u28 28),Z696⟩,⟨(R u1 Z1663 1),(R Z5330 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6084,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,(R Z6859 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3806,Z7094,(R u1 Z43 1)⟩,⟨(R u20 Z983 20),(R (R Z4787 u76 76) u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1922 u117 117),(R Z5497 u114 114),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6412 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4035 u76 76) u117 117),(R Z7333 u28 28),(R u7 Z316 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z4944 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2079 u120 120),(R Z5683 u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3120 u108 108),Z6584,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4292 u90 90) u114 114),(R Z7592 u28 28),(R Z517 u43 43)⟩,⟨Z1490,Z5237,Z1490,Z1490⟩,⟨Z2323,Z5964,Z2323,Z2323⟩,⟨Z3413,Z6766,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z748 71),(R Z4539 u117 117),(R (R Z7765 u28 28) u108 108),(R u71 Z748 71)⟩,⟨Z1734,(R Z5352 u90 90),Z1734,Z1734⟩,⟨Z2634,(R Z6132 u28 28),Z2634,Z2634⟩,⟨Z3620,Z6887,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R (R Z7124 u88 88) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R Z4816 u76 76),Z1070,Z1070⟩,⟨Z1957,Z5540,Z1957,Z1957⟩,⟨(R u57 Z2946 57),(R Z6450 u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4091,(R Z7491 u28 28),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),Z4983,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),(R Z5732 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),(R Z6644 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z620,Z4338,(R Z7638 u88 88),Z620⟩,⟨(R u63 Z1560 63),Z5269,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2391 126),Z5998,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3451,(R Z6808 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z811,Z4642,(R Z7825 u99 99),Z811⟩,⟨Z1788,(R Z5377 u90 90),Z1788,Z1788⟩,⟨Z2666,(R Z6196 u28 28),Z2666,Z2666⟩,⟨Z3671,(R Z6906 u88 88),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,Z7003,(R u1 Z15 1)⟩,⟨(R u20 Z878 20),(R Z4716 u117 117),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1835,Z5421,Z1835,Z1835⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6276,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3884,(R Z7169 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u88 88),(R Z4861 u76 76),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u7 Z1987 7),(R Z5602 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6508 u88 88) u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4215,(R Z7520 u88 88),(R u65 Z415 65)⟩,⟨Z1379,Z5049,Z1379,Z1379⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),Z5821,(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3322,Z6718,Z3322,Z3322⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4392,(R (R Z7713 u88 88) u99 99),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5313 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6048,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3534,(R Z6837 u88 88),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,(R Z7057 u88 88),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R Z4771 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1885,(R Z5467 u114 114),Z1885,Z1885⟩,⟨(R u56 Z2829 56),Z6382,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z292,(R Z3999 u76 76),(R Z7252 u28 28),Z292⟩,⟨(R u71 Z1169 71),(R (R Z4899 u76 76) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2046 56),(R (R Z5639 u114 114) u117 117),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6550 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z464,(R Z4266 u90 90),(R Z7568 u28 28),Z464⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5212,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2264 u43 43),Z5878,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3373,Z6751,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),(R Z4446 u114 114),(R Z7742 u28 28),(R u7 Z719 7)⟩,⟨(R u1 Z1675 1),(R Z5335 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2548 121),Z6100,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,(R (R Z6865 u99 99) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,Z7099,(R u65 Z63 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z4792 u76 76) u90 90),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1928,Z5511,Z1928,Z1928⟩,⟨(R u56 Z2897 56),(R Z6422 u99 99),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4056,(R (R Z7349 u88 88) u108 108),(R u71 Z320 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z4950 u90 90),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2083,(R (R Z5694 u114 114) u117 117),Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6602 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4299 u90 90) u117 117),(R Z7596 u28 28),(R u107 Z535 107)⟩,⟨Z1498,Z5242,Z1498,Z1498⟩,⟨Z2339,Z5976,Z2339,Z2339⟩,⟨Z3424,Z6793,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z788 80),Z4564,(R Z7787 u108 108),(R u80 Z788 80)⟩,⟨Z1743,(R (R Z5357 u90 90) u114 114),Z1743,Z1743⟩,⟨Z2643,Z6160,Z2643,Z2643⟩,⟨Z3642,(R Z6891 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R Z7132 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1075 u117 117),(R Z4828 u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1962,(R Z5547 u117 117),Z1962,Z1962⟩,⟨(R u121 Z2950 121),Z6464,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4100 u114 114),(R Z7497 u108 108),(R u7 Z338 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4992,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2145,Z5745,Z2145,Z2145⟩,⟨(R u126 Z3210 126),Z6656,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z628,Z4344,(R (R Z7648 u28 28) u108 108),Z628⟩,⟨(R u63 Z1569 63),(R Z5273 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2401,Z6006,Z2401,Z2401⟩,⟨Z3458,(R Z6814 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z830 1),(R Z4659 u117 117),(R Z7844 u108 108),(R u1 Z830 1)⟩,⟨Z1818,(R (R Z5391 u90 90) u114 114),Z1818,Z1818⟩,⟨(R u56 Z2671 56),Z6214,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3690,(R Z6922 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,Z7026,(R u65 Z19 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4737 u76 76),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1844,Z5429,Z1844,Z1844⟩,⟨Z2731,Z6350,Z2731,Z2731⟩⟩,⟨⟨Z247,(R Z3974 u76 76),Z7203,Z247⟩,⟨Z1129,(R Z4866 u76 76),Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R Z5611 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6516 u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4228,(R Z7525 u28 28),(R u65 Z424 65)⟩,⟨Z1386,(R Z5196 u90 90),Z1386,Z1386⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),Z5830,(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3331,Z6731,Z3331,Z3331⟩⟩,⟨⟨(R u80 Z681 80),Z4402,(R Z7721 u88 88),(R u80 Z681 80)⟩,⟨(R u80 Z1635 80),(R Z5317 u90 90),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u80 Z2484 80),(R Z6058 u88 88),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3568,(R (R Z6841 u28 28) u99 99),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z35,Z3784,Z7083,Z35⟩,⟨Z969,(R Z4776 u76 76),Z969,Z969⟩,⟨Z1897,(R Z5482 u114 114),Z1897,Z1897⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6394,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z296,(R Z4012 u76 76),Z7264,Z296⟩,⟨(R u71 Z1175 71),Z4927,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,(R Z5657 u114 114),Z2058,Z2058⟩,⟨(R Z3092 u64 64),(R Z6562 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4275 u90 90),(R (R Z7584 u88 88) u108 108),(R Z488 u76 76)⟩,⟨Z1461,(R Z5218 u117 117),Z1461,Z1461⟩,⟨Z2306,(R Z5926 u99 99),Z2306,Z2306⟩,⟨Z3380,Z6755,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z725 7),Z4462,(R (R Z7749 u28 28) u99 99),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z5341 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u54 54),Z6114,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3611,(R Z6874 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,Z7106,(R u65 Z67 65)⟩,⟨Z1032,(R (R Z4797 u76 76) u90 90),Z1032,Z1032⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5517 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z6430,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4064,(R (R Z7358 u28 28) u108 108),(R u71 Z325 71)⟩,⟨(R u57 Z1244 57),Z4961,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2102 57),(R Z5703 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3198 126),(R Z6616 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z550,(R Z4308 u90 90),(R (R Z7614 u99 99) u108 108),Z550⟩,⟨(R u126 Z1536 126),Z5251,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2346,Z5984,Z2346,Z2346⟩,⟨Z3434,Z6797,Z3434,Z3434⟩⟩,⟨⟨(R u80 Z800 80),(R Z4576 u117 117),(R Z7801 u99 99),(R u80 Z800 80)⟩,⟨Z1756,(R Z5366 u90 90),Z1756,Z1756⟩,⟨Z2652,Z6172,Z2652,Z2652⟩,⟨Z3649,Z6895,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3868,(R Z7141 u108 108),(R u20 Z160 20)⟩,⟨Z1082,(R Z4836 u76 76),Z1082,Z1082⟩,⟨Z1968,(R Z5562 u117 117),Z1968,Z1968⟩,⟨(R u121 Z2954 121),(R Z6480 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4190 u90 90),Z7503,(R u71 Z361 71)⟩,⟨Z1358,Z5007,Z1358,Z1358⟩,⟨Z2160,(R Z5764 u117 117),Z2160,Z2160⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6673 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z635,(R Z4355 u117 117),(R (R Z7688 u28 28) u88 88),Z635⟩,⟨Z1581,Z5287,Z1581,Z1581⟩,⟨(R u63 Z2415 63),(R Z6014 u108 108),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3509,(R Z6818 u88 88),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z847 65),(R Z4674 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z5398 u90 90),Z1822,Z1822⟩,⟨(R u20 Z2676 20),Z6232,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3708,Z6929,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,Z7041,(R u65 Z23 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4744 u76 76),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1863,Z5441,Z1863,Z1863⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6360 u88 88),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z268,(R Z3984 u76 76),Z7218,Z268⟩,⟨(R u7 Z1139 7),(R Z4881 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),(R Z5626 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),(R Z6526 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4240 u117 117),(R Z7529 u28 28),(R u65 Z431 65)⟩,⟨Z1390,(R Z5201 u90 90),Z1390,Z1390⟩,⟨Z2255,(R Z5841 u114 114),Z2255,Z2255⟩,⟨Z3339,(R Z6737 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z690 80),Z4414,(R (R Z7728 u88 88) u108 108),(R u80 Z690 80)⟩,⟨(R u80 Z1644 80),(R (R Z5323 u90 90) u117 117),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2495 80),Z6068,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3574,(R Z6849 u99 99),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3792,Z7087,(R u1 Z39 1)⟩,⟨(R u20 Z976 20),(R Z4782 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1918 u117 117),(R Z5490 u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6406 u88 88),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4026 u76 76) u114 114),Z7307,(R u7 Z306 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z4938 u90 90),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2071,(R Z5668 u117 117),Z2071,Z2071⟩,⟨Z3106,Z6572,Z3106,Z3106⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4286 u90 90),(R Z7588 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5229 u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5956,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3386,Z6759,Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4506,(R Z7756 u28 28),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1723,(R (R Z5346 u90 90) u114 114),Z1723,Z1723⟩,⟨Z2619,Z6124,Z2619,Z2619⟩,⟨Z3616,(R Z6880 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R (R Z7118 u28 28) u88 88),(R u65 Z71 65)⟩,⟨Z1049,(R (R Z4807 u76 76) u114 114),Z1049,Z1049⟩,⟨Z1953,Z5530,Z1953,Z1953⟩,⟨(R u57 Z2939 57),Z6440,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4079,Z7390,(R u71 Z329 71)⟩,⟨(R u57 Z1254 57),(R Z4975 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2119 121),(R Z5726 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),(R Z6632 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4322,(R Z7629 u108 108),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1547 u90 90),Z5261,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 Z2384 126),(R Z5990 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3443,(R Z6802 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z4624,(R Z7812 u108 108),(R u80 (R Z807 u76 76) 80)⟩,⟨(R Z1762 u114 114),(R Z5371 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2662 u99 99),Z6188,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3661,Z6899,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3876,(R Z7153 u99 99),(R Z189 u76 76)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4843 u76 76) u114 114),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1973,(R Z5577 u117 117),Z1973,Z1973⟩,⟨(R u121 Z2958 121),(R (R Z6493 u28 28) u88 88),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4197,(R (R Z7512 u28 28) u88 88),(R u71 Z367 71)⟩,⟨Z1368,Z5016,Z1368,Z1368⟩,⟨Z2180,(R Z5774 u114 114),Z2180,Z2180⟩,⟨(R u126 Z3302 126),Z6686,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z649,Z4371,(R (R Z7692 u28 28) u88 88),Z649⟩,⟨Z1591,(R Z5294 u117 117),Z1591,Z1591⟩,⟨(R u107 Z2432 107),Z6022,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3519,(R (R Z6829 u28 28) u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z854 65),(R Z4686 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1826,(R (R (R Z5404 u90 90) u114 114) u117 117),Z1826,Z1826⟩,⟨Z2680,Z6248,Z2680,Z2680⟩,⟨Z3715,(R Z6961 u28 28),Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35280 ok35280)
