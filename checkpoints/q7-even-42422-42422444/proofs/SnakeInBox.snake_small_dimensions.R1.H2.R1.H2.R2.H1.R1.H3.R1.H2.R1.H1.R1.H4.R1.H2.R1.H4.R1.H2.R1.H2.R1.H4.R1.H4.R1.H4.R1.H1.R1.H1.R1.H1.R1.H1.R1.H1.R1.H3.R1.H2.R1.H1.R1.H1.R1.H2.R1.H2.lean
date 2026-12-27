import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s34664 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342673) (lf 909828290805055524) (lf 90117)) (node (lf 3691372583) (lf 1106006) (lf 3691372583) (lf 3691372583)) (node (lf 128106595147973) (lf 16643981366) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093896) (lf 127555697860712) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 95117487743109) (lf 3416479) (lf 909828291610361904) (lf 95117487743109)) (node (lf 103915460010125) (lf 10469802012) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412361) (lf 1117002666804346952) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859763) (lf 891789696731185164) (lf 1859763) (lf 1859763))) (node (node (lf 46732801122309) (lf 105557411659787) (lf 46732801122309) (lf 46732801122309)) (node (lf 16644571321) (lf 123156845821996) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 119853479051350) (lf 1794139) (lf 1794139)) (node (lf 2105537) (lf 8191291198819703324692) (lf 2105537) (lf 2105537))) (node (node (lf 990878240020267148) (lf 12483387450) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644359235) (lf 1053962166686400564) (lf 6644359235) (lf 6644359235)) (node (lf 6913024035) (lf 1044917585177280534) (lf 6913024035) (lf 6913024035)) (node (lf 3309863) (lf 7453340374375221149722) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3539291) (lf 828755801064947750) (lf 1204359)) (node (lf 401445) (lf 15033171979) (lf 401445) (lf 401445)) (node (lf 99740291179273090748661770) (lf 8634031091878768312378) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458690250) (lf 1103509465343000646) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187975) (lf 85770967105564) (lf 8781560002974881234992) (lf 1187975)) (node (lf 4228243495) (lf 1008900880973873196) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 1053952271081832520) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 909828289194442764) (lf 7986667575) (lf 7986667575))) (node (node (lf 1252047977422446610) (lf 6711312395) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 855787295844221098) (lf 128649974431796) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 990912328639266970) (lf 1053962166686482522) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3547567) (lf 8560027923010472411158) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 109960491614280) (lf 10671579287) (lf 10671579287)) (node (lf 42336097181701) (lf 981886979388424246) (lf 42336097181701) (lf 42336097181701)) (node (lf 107598678076773038304280644) (lf 101166076616740) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375413) (lf 765703198936973344) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3359079) (lf 1044936279760633894) (lf 4630618117)) (node (lf 129205167038635) (lf 16643981323) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 8043681241621995257920) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493627121710) (lf 5682263784414951669772) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 2214731789) (lf 85767678558219) (lf 1044943977549987910) (lf 2214731789)) (node (lf 4362477613) (lf 900814489246040108) (lf 4362477613) (lf 4362477613)) (node (lf 1531287650685304852) (lf 1053962166686400588) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 9445854497302812229816) (lf 5682272796012252938260) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85232590831888008332066826) (lf 9060401206) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211743) (lf 12885426228) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913148743045081579550) (lf 1117021358502264932) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260687) (lf 8560181045397803286550) (lf 3260687) (lf 3260687))) (node (node (lf 2885984291) (lf 123154631229516) (lf 2885984291) (lf 2885984291)) (node (lf 47834058006599) (lf 1053952271081603126) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608643271) (lf 1103490771497566246) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211583) (lf 114361557975072) (lf 3211583) (lf 3211583)))) (node (node (node (lf 145140366835716) (lf 3424627) (lf 999917875672891430) (lf 145140366835716)) (node (lf 59926672416781) (lf 105563585773596) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731143) (lf 12885606464) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 5682272791614206427148) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 94563100622859) (lf 972886384317087812) (lf 1812127763)) (node (lf 12550824083) (lf 954857685714108460) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 1117009263874195540) (lf 47834326425623) (lf 47834326425623)) (node (lf 1810621) (lf 7305658332095684329492) (lf 1810621) (lf 1810621))) (node (node (lf 18143888236565) (lf 864793392096739386) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028256) (lf 622644) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025179345) (lf 1103478675124649996) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293467) (lf 7453232287984164061210) (lf 3293467) (lf 3293467))) (node (node (lf 1351717) (lf 116557561495636) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278150) (lf 128649974693942) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870067985174806694) (lf 909823889604427824) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 7010510435711887654948) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3473749) (lf 8560145024297365651492) (lf 155659)) (node (lf 10847144912193109418018) (lf 119855827943514) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 119311039013061) (lf 864793389747929146) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030076604459) (lf 1103496270666399806) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 702640716170477700) (lf 3539325) (lf 1044936280431722544) (lf 702640716170477700)) (node (lf 8707655931444491223180) (lf 136349911810076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396576851988690042896) (lf 116561655005256) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 991349) (lf 7010501415318493364236) (lf 991349) (lf 991349))) (node (node (lf 14295408787) (lf 9060319284) (lf 14295408787) (lf 14295408787)) (node (lf 11585104751532957909034) (lf 128654404042796) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844703002698) (lf 15033172054) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162371) (lf 828747003898052630) (lf 3162371) (lf 3162371))) (node (node (lf 990895282651824268) (lf 954868679756480523) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15235326147) (lf 1053965465221333044) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 134701985955872) (lf 15504007363) (lf 15504007363)) (node (lf 3162411) (lf 972886381498515482) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3375457) (lf 7453277330577507614758) (lf 1335435)) (node (lf 1333122667527847972) (lf 819211) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 129207314800843) (lf 8486484160886587736122) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071985919098699946) (lf 134704671621200) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302667) (lf 837755301926486044) (lf 8781587024572645507120) (lf 1302667)) (node (lf 11879702695) (lf 1116987273641377836) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 128656283091016) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 7453340366678639755276) (lf 2039929) (lf 2039929))) (node (node (lf 12416376981) (lf 1105972) (lf 12416376981) (lf 12416376981)) (node (lf 855786745484361882) (lf 954865381221548084) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832853149) (lf 9150639022727563657306) (lf 14832853149) (lf 14832853149)) (node (lf 3227913) (lf 7453250300183650320406) (lf 3227913) (lf 3227913))) (node (node (lf 14966579351) (lf 109960223293512) (lf 14966579351) (lf 14966579351)) (node (lf 97926090784102505085681668) (lf 900825483422728246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304034852) (lf 909817292937314340) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3506485) (lf 909818389160312864) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 3391851) (lf 7453367402570055188518) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 8633850931400998748188) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531386380) (lf 954868679756578880) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040943823) (lf 6272559594774731063308) (lf 16040943823) (lf 16040943823))) (node (node (lf 401425) (lf 1008892084880637963) (lf 1071967774337515594) (lf 401425)) (node (lf 105564995961004) (lf 8486403088396713525292) (lf 105564995961004) (lf 105564995961004)) (node (lf 119311307530389) (lf 1053965465221333068) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007675) (lf 7010456383720266088468) (lf 1007675) (lf 1007675))) (node (node (lf 120407194837147) (lf 119852807667723) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732412989545260630046) (lf 981894675969933364) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321423) (lf 136355146301546) (lf 15101321423) (lf 15101321423)) (node (lf 3195157) (lf 747682203089240090) (lf 3195157) (lf 3195157))) (node (node (lf 6644129827) (lf 1138764) (lf 6644129827) (lf 6644129827)) (node (lf 56630687883331) (lf 6711509046) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777063) (lf 134704671277094) (lf 131407277777063) (lf 131407277777063)) (node (lf 3350935) (lf 936853181466918944) (lf 3350935) (lf 3350935)))) (node (node (node (lf 352267) (lf 3252619) (lf 855785095679164458) (lf 352267)) (node (lf 11068532859376786243596) (lf 9150485866255372320796) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966989007) (lf 1008911876358930496) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 6272586616372495335436) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 981879282806915083) (lf 999917877686157380) (lf 12013707411)) (node (lf 1387172460461703188) (lf 1008900880974135340) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12618104422856248672278) (lf 9150566961834990714964) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248805055) (lf 7453277320681902964756) (lf 17248805055) (lf 17248805055))) (node (node (lf 1279039888305635348) (lf 102259682131979) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115557171377) (lf 1035944469373550644) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345441489) (lf 1103473178103300116) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440925) (lf 7010528444612839030810) (lf 3440925) (lf 3440925))) (node (node (lf 6778363941) (lf 14228185172) (lf 6778363941) (lf 6778363941)) (node (lf 57729259987013) (lf 14630469686) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274597) (lf 134704671359024) (lf 7047274597) (lf 7047274597)) (node (lf 3162443) (lf 8191102056431446442020) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548883) (lf 3408215) (lf 972886382169604132) (lf 548883)) (node (lf 126455045701766) (lf 1053962168901124186) (lf 126455045701766) (lf 126455045701766)) (node (lf 972891882211819716) (lf 102260353368122) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 109412288167125515646877738) (lf 1044939575409836094) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 253969) (lf 102263641554955) (lf 972885283463266352) (lf 253969)) (node (lf 1433647) (lf 954857684640104492) (lf 1433647) (lf 1433647)) (node (lf 123159329751240) (lf 981894676641169480) (lf 123159329751240) (lf 123159329751240)) (node (lf 2040053) (lf 6272640659568023879692) (lf 2040053) (lf 2040053))) (node (node (lf 14295408773) (lf 116553870114827) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559979) (lf 109955995058228) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350219) (lf 136347495727190) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260675) (lf 747680004065984534) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 981890277923356683) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 136347495727156) (lf 14161633475) (lf 14161633475)) (node (lf 1053968771877191842) (lf 134703462531104) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3309867) (lf 747687700647411744) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3514795) (lf 8560081975002093977638) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 15435874315) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173398212746) (lf 12483067962) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7315742765) (lf 134705074339934) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433735) (lf 900805692213133323) (lf 909834889216999492) (lf 1433735)) (node (lf 12819226795) (lf 7822284272944942678060) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 116554944118860) (lf 14295916739) (lf 14295916739)) (node (lf 206716307144808) (lf 7453376395475658784780) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 12349259924) (lf 102263641554998) (lf 12349259924) (lf 12349259924)) (node (lf 12953559213) (lf 1053944574500094004) (lf 12953559213) (lf 12953559213)) (node (lf 1008927827197329564) (lf 1117015860944076896) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3195149) (lf 855785094336987158) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293649) (lf 13422911560) (lf 53330676293649) (lf 53330676293649)) (node (lf 116561655931074) (lf 105559827677238) (lf 116561655931074) (lf 116561655931074)) (node (lf 57731273252903) (lf 1044925281758674980) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506487) (lf 891806189405683744) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221666949) (lf 3211631) (lf 8560181054193896308774) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 10469408796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 105559827775552) (lf 5436465227) (lf 5436465227)) (node (lf 1076488969238724782) (lf 7231790286609372577804) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5436219409) (lf 1053928081825431563) (lf 1071971072872398928) (lf 5436219409)) (node (lf 1466419) (lf 954857684640301100) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 819276) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105581) (lf 765693303332274196) (lf 2105581) (lf 2105581))) (node (node (lf 120409073901723) (lf 9328951350) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575599) (lf 1053952271081603124) (lf 12953575599) (lf 12953575599)) (node (lf 1008928926708908190) (lf 1103463281961631756) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 909811792090497050) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 116557561380948) (lf 12013838499) (lf 12013838499)) (node (lf 12027736550504854519879) (lf 136347495530550) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 131407143526599) (lf 1044926381270302758) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506497) (lf 118760543928352) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1400971) (lf 3449251) (lf 1044936280029069354) (lf 1400971)) (node (lf 103915460059301) (lf 116558702215196) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714443) (lf 12885721152) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 7305604284502109274124) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 1053936880133685292) (lf 8781587036667273412678) (lf 14161207443)) (node (lf 34638307581975) (lf 1116987273641639980) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762026697) (lf 1035944469373681748) (lf 136903762026697) (lf 136903762026697)) (node (lf 16040845503) (lf 7674728321559367811092) (lf 16040845503) (lf 16040845503))) (node (node (lf 86322065875085) (lf 102263641784378) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231151792) (lf 119852807929908) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564942032) (lf 1103478675795738646) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211553) (lf 8191120065332397817882) (lf 3211553) (lf 3211553))) (node (node (lf 94569074278532) (lf 119855827861590) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047028807) (lf 1117015860944044086) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738633) (lf 134703329247300) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342667) (lf 7453250307880231714852) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 8560226089090658467876) (lf 1204357)) (node (lf 319525) (lf 1117012563415990362) (lf 319525) (lf 319525)) (node (lf 1044953874766045380) (lf 1053944574500241466) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 131407411962059) (lf 1103509465208782916) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385035) (lf 774704907143184412) (lf 972886382974910512) (lf 385035)) (node (lf 7449485359) (lf 1053936877918650412) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322158224) (lf 8486511190180933402696) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147479) (lf 7453250294686092181516) (lf 8121147479) (lf 8121147479))) (node (node (lf 47830836371475) (lf 119855827861556) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015911276715) (lf 119852807667764) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 1117021358502264918) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 6272631657866327261206) (lf 3326211) (lf 3326211))) (node (node (lf 6375596059) (lf 12885426187) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150531) (lf 16643981364) (lf 55530505150531) (lf 55530505150531)) (node (lf 55531981545509) (lf 134705744511008) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440941) (lf 891802890870751264) (lf 3440941) (lf 3440941)))) (node (node (node (lf 303109) (lf 3424613) (lf 909828290939273254) (lf 303109)) (node (lf 102816082665643) (lf 15704342539) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921869) (lf 9150639005135377612858) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726061) (lf 1103509466953613406) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695919) (lf 85771235721244) (lf 909835988728627270) (lf 1695919)) (node (lf 16040583343) (lf 864785693166534700) (lf 16040583343) (lf 16040583343)) (node (lf 981901281160872082) (lf 128649974693964) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 141303956185273) (lf 7674755338759085572108) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14497022100) (lf 109960223064118) (lf 14497022100) (lf 14497022100)) (node (lf 1564735) (lf 954868679756480564) (lf 1564735) (lf 1564735)) (node (lf 53332690001999) (lf 9150639026026098540640) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326221) (lf 1044936278686892054) (lf 3326221) (lf 3326221))) (node (node (lf 10625756967207516225552) (lf 9060401228) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 116561454579844) (lf 109956934729782) (lf 116561454579844) (lf 116561454579844)) (node (lf 108203214782563847118798886) (lf 134702523793446) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440955) (lf 936845484885409824) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3342703) (lf 8781559997477323096102) (lf 1368199)) (node (lf 24741897609229) (lf 1116978477548355612) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 8043735284817523802176) (lf 5302214727) (lf 5302214727)) (node (lf 958547) (lf 972858892767887372) (lf 958547) (lf 958547))) (node (node (lf 114361021636748) (lf 1116978478555529244) (lf 7674737351848366751806) (lf 114361021636748)) (node (lf 3959873587) (lf 94564711497772) (lf 3959873587) (lf 3959873587)) (node (lf 9002984002601856041108) (lf 1117021358502264908) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007261) (lf 7453223277486374420500) (lf 2007261) (lf 2007261))) (node (node (lf 8043618172539944263818) (lf 1105974) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299262110) (lf 5771984948) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 193520556818464) (lf 738667312957390860) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162395) (lf 7231862351899992031258) (lf 3162395) (lf 3162395))) (node (node (lf 15235080355) (lf 1008922871206674443) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 1117009263874179126) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266394278) (lf 1044928580293558314) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227973) (lf 118761215098912) (lf 3227973) (lf 3227973)))) (node (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 972886382572257322) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 8634058096983858167836) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125297862) (lf 981894675969966152) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023651) (lf 8781343810401557757964) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 3624304651) (lf 8781695128555888640080) (lf 1220629)) (node (lf 11437512780695877238806) (lf 119858310889516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272265) (lf 126458065109076) (lf 15101272265) (lf 15101272265)) (node (lf 140753462083774) (lf 972886381095862292) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 121506572230797) (lf 102261292744715) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033730115) (lf 136347495612468) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 1103496267982045206) (lf 6913040483) (lf 6913040483)) (node (lf 3359011) (lf 882806692369694746) (lf 3359011) (lf 3359011))) (node (node (lf 94569074278532) (lf 9060515926) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047094345) (lf 15435874358) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 14497022075) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178833) (lf 7453277329477995986980) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 936849888569327652) (lf 155653)) (node (lf 6912663591) (lf 1138774) (lf 6912663591) (lf 6912663591)) (node (lf 119311039013063) (lf 864793388137316410) (lf 119311039013063) (lf 119311039013063)) (node (lf 136355080093896) (lf 134706147819630) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 95118293082253) (lf 3441021) (lf 936849889374634032) (lf 95118293082253)) (node (lf 130303739076749) (lf 126454307012636) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 954873077937373256) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 909804095509102604) (lf 1728691) (lf 1728691))) (node (node (lf 10182836931262867980292) (lf 109960223064116) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1531963) (lf 1053936877919043628) (lf 1531963) (lf 1531963)) (node (lf 52232909905995) (lf 1053962166686400598) (lf 52232909905995) (lf 52232909905995)) (node (lf 17249018081) (lf 8560226080294565445652) (lf 17249018081) (lf 17249018081))) (node (node (lf 990895282651873428) (lf 1116994971229945914) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13356277955) (lf 14630469684) (lf 13356277955) (lf 13356277955)) (node (lf 7181459523) (lf 765696606900404250) (lf 7181459523) (lf 7181459523)) (node (lf 3408169) (lf 8191210137324945391642) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1335431) (lf 3162463) (lf 7453250308979743342630) (lf 1335431)) (node (lf 7046832165) (lf 126452897726564) (lf 7046832165) (lf 7046832165)) (node (lf 99740291233317385788735498) (lf 116560715481146) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071986469458690218) (lf 1044943973456347206) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1302673) (lf 85765531074571) (lf 972891880533131312) (lf 1302673)) (node (lf 7449468967) (lf 94564711317548) (lf 7449468967) (lf 7449468967)) (node (lf 5704933443) (lf 13422592072) (lf 5704933443) (lf 5704933443)) (node (lf 2040055) (lf 936849886958714892) (lf 2040055) (lf 2040055))) (node (node (lf 1252047979033116695) (lf 126452897726516) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 855787295844221082) (lf 442420) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999919527894007962) (lf 14630551642) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3383707) (lf 828753600967917590) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 981894678989979720) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 102261292744758) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280612) (lf 1103489671851704356) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391797) (lf 792724797103849504) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3408231) (lf 1071957877524906022) (lf 2483200005)) (node (lf 129204361715875) (lf 16644137080) (lf 129204361715875) (lf 129204361715875)) (node (lf 59928820162573) (lf 900825485301841984) (lf 59928820162573) (lf 59928820162573)) (node (lf 1648378493358686254) (lf 666609712812425228) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3288473613) (lf 85771235803164) (lf 1071965575314260038) (lf 3288473613)) (node (lf 106114751783085) (lf 8043681230626878980140) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308434414017740820) (lf 14630469708) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445854496202495295672) (lf 7231799298206673846292) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85232590957989897477251082) (lf 5771804683) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96111964126363120197550110) (lf 109956263641140) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195727) (lf 16643981412) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293455) (lf 7674755344256643710998) (lf 3293455) (lf 3293455))) (node (node (lf 2886000675) (lf 128649974611979) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 13422362678) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608643239) (lf 909818392046288934) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244351) (lf 127555697704992) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1138699) (lf 3473779) (lf 1044953871946678310) (lf 1138699)) (node (lf 59926403915789) (lf 900805693153017884) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449862223) (lf 1116998268757917760) (lf 7449862223) (lf 7449862223)) (node (lf 1007715) (lf 7453160222693544607756) (lf 1007715) (lf 1007715))) (node (node (lf 5570256915) (lf 954857688062918700) (lf 8560181070686570725444) (lf 5570256915)) (node (lf 102266595197074) (lf 8486457131592242069548) (lf 102266595197074) (lf 102266595197074)) (node (lf 52232641372183) (lf 981901273710936148) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153055660864929980) (lf 7453232284685629177876) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 18143888236557) (lf 864793387331960843) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 136347495530548) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490649) (lf 909804098797781004) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326235) (lf 8191102050933888303130) (lf 3326235) (lf 3326235))) (node (node (lf 29140078338083) (lf 1035944471588290644) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035941177349128326) (lf 704566) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908841) (lf 1103492971191943216) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 7453232293481722200100) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3490133) (lf 972885282657959972) (lf 286731)) (node (lf 127005338427555) (lf 119853479051275) (lf 127005338427555) (lf 127005338427555)) (node (lf 128107132035269) (lf 105565599039546) (lf 128107132035269) (lf 128107132035269)) (node (lf 58830516477995) (lf 134704671473726) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 774698310208405636) (lf 3383707) (lf 7453340386469849055280) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 94561624293420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396644407632502259728) (lf 9150539933640156676168) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958565) (lf 7231862344203410636812) (lf 958565) (lf 958565))) (node (node (lf 117108525670547) (lf 5100699659) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104751532957909018) (lf 9150638997438796218412) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696389844703002650) (lf 1117015860944044118) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3187075) (lf 7010456384819777716246) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 105562176667712) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 15033172020) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 96765278027808) (lf 15504007331) (lf 15504007331)) (node (lf 3195179) (lf 7674755346455666966554) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3408225) (lf 7674638259462424887334) (lf 1597579)) (node (lf 1400875) (lf 1138788) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 8634058113476532584506) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941613) (lf 1103509466014089296) (lf 1941613) (lf 1941613))) (node (node (lf 1433739) (lf 864776899422322716) (lf 999917876343980080) (lf 1433739)) (node (lf 12819243183) (lf 8633913990591875072044) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 9150639012831959007304) (lf 5839151123) (lf 5839151123)) (node (lf 1693419988264583272) (lf 7674728317161321299980) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14563860629) (lf 425995) (lf 14563860629) (lf 14563860629)) (node (lf 12953559227) (lf 102260353220660) (lf 12953559227) (lf 12953559227)) (node (lf 15101305045) (lf 136354072559706) (lf 15101305045) (lf 15101305045)) (node (lf 3260681) (lf 7305703369191469744150) (lf 3260681) (lf 3260681))) (node (node (lf 14966841503) (lf 109957874253835) (lf 14966841503) (lf 14966841503)) (node (lf 97926681079912863791333380) (lf 105558217064502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1103496268921569316) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 936839987327189024) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 3441003) (lf 7453376409769309945894) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 94568469331996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124496039062568972) (lf 105558888251456) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040943791) (lf 6493920523659648335884) (lf 16040943791) (lf 16040943791))) (node (node (lf 663569) (lf 85770967482396) (lf 118761215950928) (lf 663569)) (node (lf 97318457409680) (lf 8633977040986658373676) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510330785989) (lf 15033172044) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007725) (lf 7453178241490100633620) (lf 1007725) (lf 1007725))) (node (node (lf 102814874558611) (lf 119856096297014) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 1008916274136809524) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321375) (lf 134701181263908) (lf 15101321375) (lf 15101321375)) (node (lf 3227925) (lf 765696601867157530) (lf 3227925) (lf 3227925))) (node (node (lf 87650737709102135901454371) (lf 136348502523980) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 56630687948871) (lf 126450682921014) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288199) (lf 118758396878886) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375425) (lf 891820483057057824) (lf 3375425) (lf 3375425)))) (node (node (node (lf 614411) (lf 3375481) (lf 909828291207708714) (lf 614411)) (node (lf 97318390292645) (lf 1053928081825824796) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 123158187999296) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 6493947545257412608012) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 981879286095626284) (lf 1044953873959944260) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 94564711579692) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709622493385) (lf 8634085149367948017748) (lf 123709622493385) (lf 123709622493385)) (node (lf 16577847519) (lf 7674638249566820237332) (lf 16577847519) (lf 16577847519))) (node (node (lf 1279039888305635340) (lf 954865384644313146) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197695665) (lf 1053958868151468084) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005191888) (lf 1103475377126588436) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3490077) (lf 7305676349792728727578) (lf 3490077) (lf 3490077))) (node (node (lf 6778429477) (lf 14227767307) (lf 6778429477) (lf 6778429477)) (node (lf 4899528773) (lf 1117012562409111606) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755017) (lf 118759067967536) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195211) (lf 8560036937906308562980) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 9518817198302440800260) (lf 3424599) (lf 7674755351953225105444) (lf 9518817198302440800260)) (node (lf 126455515504774) (lf 14630838362) (lf 126455515504774) (lf 126455515504774)) (node (lf 1044949476249747652) (lf 981886979388571706) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407546245323) (lf 1103490773510832196) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 385041) (lf 9060401163) (lf 8560172052492199690288) (lf 385041)) (node (lf 3288719403) (lf 94563771777068) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322158224) (lf 8634058121173113978952) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007253) (lf 828753600296828940) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670533) (lf 116557561364532) (lf 117108525670533) (lf 117108525670533)) (node (lf 105016045559963) (lf 5100716084) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350171) (lf 15435874390) (lf 122610379350171) (lf 122610379350171)) (node (lf 3285391) (lf 891795194289324054) (lf 3285391) (lf 3285391))) (node (node (lf 6375612447) (lf 1008911878976176192) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 15435874356) (lf 15235375299) (lf 15235375299)) (node (lf 57731139264581) (lf 134704133701664) (lf 57731139264581) (lf 57731139264581)) (node (lf 3326251) (lf 765702099425329184) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 855785095410728998) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 15436177510) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173196812426) (lf 1116994970223149114) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315693645) (lf 122060287205470) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695879) (lf 900805696709787676) (lf 936856486981271620) (lf 1695879)) (node (lf 16040452267) (lf 864785692227010604) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 1053958868151468108) (lf 14295916691) (lf 14295916691)) (node (lf 141303956299961) (lf 7674737324360576057356) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14496743572) (lf 102258474139659) (lf 14496743572) (lf 14496743572)) (node (lf 12953559197) (lf 12482723892) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 126458870415456) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 882806692101259286) (lf 3244301) (lf 3244301))) (node (node (lf 10625612834976808796176) (lf 1117002667811340360) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 954873085387358340) (lf 12885426230) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 56631493189671) (lf 1103512761596231716) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522871) (lf 909820588183601184) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 7674755353052736733222) (lf 13221798021)) (node (lf 1417261) (lf 85768618295324) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1035933474257207360) (lf 5436465223) (lf 5436465223)) (node (lf 974965) (lf 7305577262904345001996) (lf 974965) (lf 974965))) (node (node (lf 11879456909) (lf 10470088732) (lf 1044957171689521246) (lf 11879456909)) (node (lf 3691421747) (lf 94563771973676) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 136347495727180) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105565) (lf 855765297221861396) (lf 2105565) (lf 2105565))) (node (node (lf 120409073868947) (lf 126452897726518) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575583) (lf 13422362676) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 666609718919331852) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 118757590827034) (lf 3227927) (lf 3227927))) (node (node (lf 15235063971) (lf 981901276059746388) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504854511682) (lf 116554944118838) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 135805726941383) (lf 1103478677137915946) (lf 135805726941383) (lf 135805726941383)) (node (lf 3522881) (lf 936859778536783904) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1663115) (lf 3473785) (lf 7453340383171314171946) (lf 1663115)) (node (lf 95119232770189) (lf 85768618557468) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 126456722931776) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 7453178237092054122508) (lf 2007267) (lf 2007267))) (node (node (lf 12013756563) (lf 11543085067) (lf 1044953874094161990) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 8265123224305089069100) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564368585) (lf 1053958868151599188) (lf 14564368585) (lf 14564368585)) (node (lf 140753999085790) (lf 972885281584218132) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 103914386186389) (lf 102260353220619) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620096901296) (lf 123151745466420) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1153045214564909264) (lf 134702523662358) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244321) (lf 8781415875692177211418) (lf 3244321) (lf 3244321))) (node (node (lf 11544076450) (lf 119852807929867) (lf 11544076450) (lf 11544076450)) (node (lf 57729796874309) (lf 126450683117622) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032805) (lf 134703463465030) (lf 8121032805) (lf 8121032805)) (node (lf 3391821) (lf 8191120070829955956772) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1044953871812460580) (lf 1335429)) (node (lf 401447) (lf 123152013983755) (lf 401447) (lf 401447)) (node (lf 1663051) (lf 12482871354) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 1103496271203270726) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647215) (lf 85770967089180) (lf 7674755358550294872112) (lf 647215)) (node (lf 3154468903) (lf 11543150636) (lf 3154468903) (lf 3154468903)) (node (lf 123159329702032) (lf 123158724870216) (lf 123159329702032) (lf 123159329702032)) (node (lf 8121147447) (lf 7453277316283856453644) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832446984211) (lf 119852807651339) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015911276699) (lf 123151745204276) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867210) (lf 16643981398) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3350935) (lf 6493992586751244533782) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 1116998269764829248) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021443) (lf 102259682132022) (lf 55531042021443) (lf 55531042021443)) (node (lf 59930430971973) (lf 1103473179177041956) (lf 59930430971973) (lf 59930430971973)) (node (lf 3457325) (lf 909817289648668704) (lf 3457325) (lf 3457325)))) (node (node (node (lf 565253) (lf 3457381) (lf 936849888703545382) (lf 565253)) (node (lf 129204361732267) (lf 15704612970) (lf 129204361732267) (lf 129204361732267)) (node (lf 59928551710789) (lf 136351925076026) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906717868) (lf 1103512766159634536) (lf 15906717868) (lf 15906717868))) (node (node (lf 7600842271574581133446) (lf 954848888546885643) (lf 936857586492899398) (lf 7600842271574581133446)) (node (lf 1450033) (lf 105564659515436) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 704588) (lf 1744981) (lf 1744981)) (node (lf 136904835801273) (lf 8191264172823892541452) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 5100716043) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 105558888153140) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690001951) (lf 136354475212896) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162383) (lf 8191210135125922136086) (lf 3162383) (lf 3162383))) (node (node (lf 10625756967207516209168) (lf 9328836684) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 116561655931012) (lf 981894675969933366) (lf 116561655931012) (lf 116561655931012)) (node (lf 108203214755541699262988326) (lf 101166210834470) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3506491) (lf 107764488110112) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 3482023) (lf 972891879862042662) (lf 1630343)) (node (lf 59926403964941) (lf 837755299309240348) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989323) (lf 954868680830386240) (lf 6375989323) (lf 6375989323)) (node (lf 1007735) (lf 8191020978444014092300) (lf 1007735) (lf 1007735))) (node (node (lf 1204243) (lf 94561490010123) (lf 972891881472655422) (lf 1204243)) (node (lf 3691405347) (lf 1053936877918847020) (lf 3691405347) (lf 3691405347)) (node (lf 9003002017000365523092) (lf 16643981388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007229) (lf 7674584206371291693076) (lf 2007229) (lf 2007229))) (node (node (lf 8043618171440365453450) (lf 442379) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 119852807847988) (lf 1581121) (lf 1581121)) (node (lf 1585320401457250336) (lf 1103473177566429196) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195163) (lf 7453223280784909303834) (lf 3195163) (lf 3195163))) (node (node (lf 12013887651) (lf 1008922874092453972) (lf 12013887651) (lf 12013887651)) (node (lf 927851487757353094) (lf 119852807929910) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8781695141208057757862) (lf 134702523875376) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162439) (lf 6272640672762163413028) (lf 3162439) (lf 3162439)))) (node (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 7674755355251759988778) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 9150566931048665137180) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 109957874286664) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 747674506507845644) (lf 2023635) (lf 2023635))) (node (node (lf 29139004465171) (lf 102263641554996) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503480342) (lf 9150566939844758159404) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711950553) (lf 128657088397396) (lf 16711950553) (lf 16711950553)) (node (lf 135255903944894) (lf 8191246162823429537812) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 103914386137229) (lf 1035930177937129530) (lf 103914386137229) (lf 103914386137229)) (node (lf 5570601027) (lf 1008926169741606964) (lf 5570601027) (lf 5570601027)) (node (lf 7181475939) (lf 134704671146006) (lf 7181475939) (lf 7181475939)) (node (lf 3211559) (lf 909828290133966874) (lf 3211559) (lf 3211559))) (node (node (lf 11544076420) (lf 9328951382) (lf 11544076420) (lf 11544076420)) (node (lf 12101532530700077023300) (lf 1117019159478976566) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136355080093896) (lf 134705074077790) (lf 136355080093896) (lf 136355080093896)) (node (lf 3211601) (lf 7674638258362913259556) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 1044936279626416164) (lf 286725)) (node (lf 56628540137507) (lf 136348502523990) (lf 56628540137507) (lf 56628540137507)) (node (lf 128107132035271) (lf 7822284280641524072506) (lf 128107132035271) (lf 128107132035271)) (node (lf 16644907208) (lf 1103489673596534846) (lf 16644907208) (lf 16644907208))) (node (node (lf 95118293049477) (lf 3473789) (lf 118759605272624) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 128653330300956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750395921) (lf 954873078876897352) (lf 53331750395921) (lf 53331750395921)) (node (lf 1108019663920054450) (lf 118756651302924) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10182981046450943836164) (lf 109955995041803) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638576050203) (lf 11543543852) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905947) (lf 14630469718) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249018049) (lf 693636808134836246) (lf 17249018049) (lf 17249018049))) (node (node (lf 990895282651873420) (lf 900825487650652224) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13624713411) (lf 1117012562409111604) (lf 13624713411) (lf 13624713411)) (node (lf 7181459491) (lf 909811795379175450) (lf 7181459491) (lf 7181459491)) (node (lf 3457321) (lf 8560172040397571784730) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597575) (lf 3318163) (lf 972870989140803622) (lf 1597575)) (node (lf 860197) (lf 128649974808587) (lf 860197) (lf 860197)) (node (lf 120410416439491) (lf 102261292974138) (lf 120410416439491) (lf 120410416439491)) (node (lf 1071986469458493610) (lf 1103509465611436106) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1433745) (lf 85771235541020) (lf 8191291214212866113584) (lf 1433745)) (node (lf 7449600047) (lf 1053936877918666796) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 1117002666804543560) (lf 5704933395) (lf 5704933395)) (node (lf 16712130791) (lf 999900281742016524) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256777044239291965458) (lf 128651921014836) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 855787295844155546) (lf 136347495350324) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101305051) (lf 126458467762266) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 7305658333195195957270) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 981894675969933323) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 12482723894) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678058756990325784612) (lf 1103490771363348516) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3424565) (lf 101166210138144) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 7453340380972290916390) (lf 4630683653)) (node (lf 129205167055019) (lf 774704901304713244) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249124497688531386436) (lf 8486403099391829803072) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13503516619794991923246) (lf 6051198665889813790732) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435957261) (lf 981870489734168604) (lf 936859785516154954) (lf 5435957261)) (node (lf 106114751766673) (lf 8265042159511796252716) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531287650685190164) (lf 1117012562409111628) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1007723) (lf 6125012668180596998164) (lf 1007723) (lf 1007723))) (node (node (lf 85232590957989897410068490) (lf 9328836662) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 954873077803057204) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321435) (lf 128658296356966) (lf 15101321435) (lf 15101321435)) (node (lf 3326223) (lf 972891878788300822) (lf 3326223) (lf 3326223))) (node (node (lf 3422871587) (lf 1105996) (lf 3422871587) (lf 3422871587)) (node (lf 47834057990211) (lf 116553870311478) (lf 47834057990211) (lf 47834057990211)) (node (lf 135805726957799) (lf 909818392448942118) (lf 135805726957799) (lf 135805726957799)) (node (lf 3277119) (lf 891817184522125344) (lf 3277119) (lf 3277119)))) (node (node (node (lf 106507) (lf 3506547) (lf 8560289140584953397286) (lf 106507)) (node (lf 11068262641749675245580) (lf 8486403079600620503068) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448523) (lf 981890278594658368) (lf 14027448523) (lf 14027448523)) (node (lf 1007699) (lf 6051225687487578062860) (lf 1007699) (lf 1007699))) (node (node (lf 10134659219) (lf 954857684640038923) (lf 972891881875308612) (lf 10134659219)) (node (lf 1387137825643986964) (lf 8634031084182186917932) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 65426780905495) (lf 8634058127770183745620) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248936159) (lf 7674593213570546450452) (lf 17248936159) (lf 17248936159))) (node (node (lf 15944730714125) (lf 900822189115768890) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421881) (lf 981901273039798324) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345490641) (lf 1103509461450686476) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375389) (lf 6494019610548032061466) (lf 3375389) (lf 3375389))) (node (node (lf 55528894275619) (lf 1053958868151468043) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 136347495612470) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 909823890007081008) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408201) (lf 7674593222366639472676) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 548875) (lf 3539285) (lf 8560172045895129923620) (lf 548875)) (node (lf 95668720124038) (lf 1035947770123173978) (lf 95668720124038) (lf 95668720124038)) (node (lf 128107668906181) (lf 109963645616186) (lf 128107668906181) (lf 128107668906181)) (node (lf 109412288176133265261609034) (lf 118760007491646) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 774704907479523466) (lf 85770966892555) (lf 7305793455477668479024) (lf 774704907479523466)) (node (lf 8707709974640019669132) (lf 864785690750517292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573321) (lf 1053952271081717832) (lf 123709085573321) (lf 123709085573321)) (node (lf 958549) (lf 7453223273088327909388) (lf 958549) (lf 958549))) (node (node (lf 10537312389) (lf 9328754740) (lf 10537312389) (lf 10537312389)) (node (lf 11585104749883086422042) (lf 136350985551916) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12765696389844702937114) (lf 128649974808662) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195139) (lf 7453178242589612261398) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 105562445103168) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 128649974808628) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 16443179040) (lf 15772442819) (lf 15772442819)) (node (lf 3244331) (lf 972888580521803802) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335443) (lf 3440993) (lf 972874287675736102) (lf 1335443)) (node (lf 32438747504683) (lf 136348502524004) (lf 32438747504683) (lf 32438747504683)) (node (lf 981897982089117834) (lf 123157785346106) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742821) (lf 1044949471014486096) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695883) (lf 864776894657298443) (lf 891817192172601406) (lf 1695883)) (node (lf 16040468655) (lf 7379562415175108132908) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 136352864600136) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264583272) (lf 972885281047347212) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14564139159) (lf 1138740) (lf 14564139159) (lf 14564139159)) (node (lf 12685107373) (lf 981886979388424244) (lf 12685107373) (lf 12685107373)) (node (lf 15101304989) (lf 1053965465221365856) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 7453277321781414592534) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293663) (lf 13422878792) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111478853827) (lf 105558888153142) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616135) (lf 134704671260708) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359031) (lf 118758396182560) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3457387) (lf 7674737338654227218470) (lf 13221601413)) (node (lf 8633913991695816810634) (lf 954848888547082268) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12249124497688531337228) (lf 981890277923455040) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040911055) (lf 828743704692031500) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 1035913685262712860) (lf 999913478834339920) (lf 3288604689)) (node (lf 105564995960976) (lf 109962706092076) (lf 105564995960976) (lf 105564995960976)) (node (lf 121510330785941) (lf 1117015860944044108) (lf 121510330785941) (lf 121510330785941)) (node (lf 208915397509228) (lf 972862191839690772) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 120407060603027) (lf 123151745204235) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405471) (lf 109957874253876) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967070927) (lf 134705744666728) (lf 14967070927) (lf 14967070927)) (node (lf 3277077) (lf 855768595756744730) (lf 3277077) (lf 3277077))) (node (node (lf 11208532131) (lf 116557292945492) (lf 11208532131) (lf 11208532131)) (node (lf 12027664488512367419458) (lf 128649974612022) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 135805324288167) (lf 999890384996515878) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408193) (lf 1044942872669356064) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155211) (lf 3408249) (lf 936849888971980842) (lf 1155211)) (node (lf 97318390292621) (lf 10469605404) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 1035933474257403968) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 828747003226963980) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 1008900880973791243) (lf 972891882009526342) (lf 10403111059)) (node (lf 1387172460461588500) (lf 1053936877918928940) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 136904298930389) (lf 123159530176596) (lf 136904298930389) (lf 136904298930389)) (node (lf 16577847487) (lf 936849887495585812) (lf 16577847487) (lf 16577847487))) (node (node (lf 1279038238836817932) (lf 954865381221548043) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9445602264933595545776) (lf 14227767348) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1013431976714764496) (lf 1103490770289606676) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522845) (lf 7453250302382673575962) (lf 3522845) (lf 3522845))) (node (node (lf 29140078338053) (lf 14228217940) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874311) (lf 1053965465221333046) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121032807) (lf 1103509463866605616) (lf 8121032807) (lf 8121032807)) (node (lf 3244363) (lf 6494019616045590200356) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 8560199067492894195748) (lf 1106053)) (node (lf 1035923583015338118) (lf 14630469643) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874296258756) (lf 102261292892218) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 131407546245291) (lf 1103496271069052996) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 647185) (lf 136348502523915) (lf 7453376415266868084784) (lf 647185)) (node (lf 3288719399) (lf 981879282806980652) (lf 3288719399) (lf 3288719399)) (node (lf 114912791167120) (lf 119860189937736) (lf 114912791167120) (lf 114912791167120)) (node (lf 2023543) (lf 7453232280287582666764) (lf 2023543) (lf 2023543))) (node (node (lf 954848892909928580) (lf 9060401204) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648923) (lf 116553870131252) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066955) (lf 1117019159478976598) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 909809593067241494) (lf 3293443) (lf 3293443))) (node (node (lf 2080595991) (lf 105562176782400) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 15704342580) (lf 1613893) (lf 1613893)) (node (lf 59930162520133) (lf 16443441184) (lf 59930162520133) (lf 59930162520133)) (node (lf 3375405) (lf 792723697592205344) (lf 3375405) (lf 3375405)))) (node (node (node (lf 106501) (lf 3375461) (lf 882806693175001126) (lf 106501)) (node (lf 90068884532267570048622602) (lf 1117019160485757030) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634058124478159274122) (lf 126456320278586) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315693613) (lf 134705745428584) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433759) (lf 85770967285788) (lf 999906881764573252) (lf 1433759)) (node (lf 12819226791) (lf 8043645201829859950636) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 14227767372) (lf 14698569923) (lf 14698569923)) (node (lf 136905775456473) (lf 972886380558991372) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 118759605059732) (lf 105562176487478) (lf 118759605059732) (lf 118759605059732)) (node (lf 12684992669) (lf 900825483422728244) (lf 12684992669) (lf 12684992669)) (node (lf 53332690034775) (lf 9150621011627589025888) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260685) (lf 891813891356016662) (lf 3260685) (lf 3260685))) (node (node (lf 10625756950164884652048) (lf 116553870311435) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 109964384813188) (lf 1116998268757737526) (lf 109964384813188) (lf 109964384813188)) (node (lf 61029808136231) (lf 1103478676869480486) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359035) (lf 891809487940616224) (lf 3359035) (lf 3359035)))) (node (node (node (lf 882795696851353733) (lf 3285391) (lf 972888581327110182) (lf 882795696851353733)) (node (lf 26941055131685) (lf 1053928081825644572) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 12885524544) (lf 6376005711) (lf 6376005711)) (node (lf 1007733) (lf 7453151215494289850380) (lf 1007733) (lf 1007733))) (node (node (lf 14026940557) (lf 10469212171) (lf 1071984267011932264) (lf 14026940557)) (node (lf 3959857203) (lf 981879282807177260) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406084) (lf 15435874380) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105533) (lf 909808493555613716) (lf 2105533) (lf 2105533))) (node (node (lf 6862900449933387776138) (lf 128651921014838) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 1117002666804314164) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 134699569905676) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277079) (lf 6272631660065350516762) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 981901273039798283) (lf 11476983971) (lf 11476983971)) (node (lf 113812943986883) (lf 1053958868151468086) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143297191) (lf 101166479269930) (lf 131407143297191) (lf 131407143297191)) (node (lf 3547567) (lf 999910174259494944) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3506553) (lf 7453367404769078444074) (lf 1155085)) (node (lf 130303739125925) (lf 10469687324) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714439) (lf 128655746220096) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 972862191302819852) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 11543863340) (lf 972891882277961802) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 981879283478380588) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885013) (lf 14227898452) (lf 16711885013) (lf 16711885013)) (node (lf 140753999085758) (lf 8560172037099036901396) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 121506572230805) (lf 981886982408585274) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 6711590964) (lf 1597507) (lf 1597507)) (node (lf 1153045214430691536) (lf 101165137092630) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3277089) (lf 7453277323980437848090) (lf 3277089) (lf 3277089))) (node (node (lf 94569074278532) (lf 119856096297046) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436416069) (lf 128649974808630) (lf 5436416069) (lf 5436416069)) (node (lf 7047258185) (lf 108864000188486) (lf 7047258185) (lf 7047258185)) (node (lf 3457357) (lf 828759099465662500) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 8560289139485441769508) (lf 1597573)) (node (lf 7046832167) (lf 1053965465221333003) (lf 7046832167) (lf 7046832167)) (node (lf 58829979623499) (lf 8043735281518988918842) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411765419) (lf 134704671539270) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9961593105864873607178) (lf 85765396856843) (lf 972888581998198832) (lf 9961593105864873607178)) (node (lf 4228243499) (lf 94563100704812) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 9150593976835685220424) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 882806691430170636) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447049751) (lf 119856096297012) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911211163) (lf 6711328820) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867162) (lf 8634085152666482901082) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3449251) (lf 7453223278585886048278) (lf 3449251) (lf 3449251))) (node (node (lf 6375596055) (lf 954873081494143048) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 954865381221548086) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 1103478676735262756) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506477) (lf 936838887815544864) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409392645) (lf 3506533) (lf 118759605190694) (lf 1409392645)) (node (lf 102815948431523) (lf 1117021359509012586) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 900825483691229248) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1071984262918291560) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 954848892238331932) (lf 118760544862278) (lf 1187857)) (node (lf 35737416622125) (lf 900814488574951468) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 136347495612492) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302812360920) (lf 8781559983183671934988) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 50031738724379) (lf 116557292929078) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244527) (lf 981890277923356724) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909938767) (lf 15435874404) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211535) (lf 7674737329858134196246) (lf 3211535) (lf 3211535))) (node (node (lf 1335331) (lf 119852807847947) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1008916274136809526) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118569510) (lf 1103489671985922086) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3522875) (lf 108863999754272) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598021) (lf 3359091) (lf 8560226090190170095654) (lf 598021)) (node (lf 26941055082509) (lf 102265050841116) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 116561118134336) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 8559955859918876213260) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 94561624227851) (lf 999917877283504190) (lf 1543675923)) (node (lf 3691405331) (lf 11543347244) (lf 3691405331) (lf 3691405331)) (node (lf 9003002018649834291348) (lf 1053958868151484500) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1941725) (lf 8560027921910960783380) (lf 1941725) (lf 1941725))) (node (node (lf 8043618172539877081226) (lf 1138742) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356162593) (lf 6711509044) (lf 35738356162593) (lf 35738356162593)) (node (lf 193520556703776) (lf 1103475376589717516) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244315) (lf 6272640667264605274138) (lf 3244315) (lf 3244315))) (node (node (lf 15235113123) (lf 116557293060180) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 6711590966) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076843046387410583718) (lf 1103489672657010736) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211591) (lf 6494001601647080685604) (lf 3211591) (lf 3211591)))) (node (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 972888581595545642) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 123155772080156) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523156041) (lf 1035937872303718472) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023603) (lf 765688905285763084) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122323) (lf 102263909990452) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730988573316399126) (lf 1008900881242652716) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711885001) (lf 9150639019429028773972) (lf 16711885001) (lf 16711885001)) (node (lf 2105593) (lf 7674755343157132083220) (lf 2105593) (lf 2105593))) (node (node (lf 121506572181645) (lf 12483354682) (lf 121506572181645) (lf 121506572181645)) (node (lf 6644342851) (lf 119853479051316) (lf 6644342851) (lf 6644342851)) (node (lf 7181492323) (lf 118757323137046) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 936849887898239002) (lf 3227943) (lf 3227943))) (node (node (lf 1368103) (lf 126452897726550) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 15704342582) (lf 114912455614661) (lf 114912455614661)) (node (lf 16644907238) (lf 122058139721822) (lf 16644907238) (lf 16644907238)) (node (lf 3244369) (lf 972874287541518372) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 7453340379872779288612) (lf 548869)) (node (lf 56628540203047) (lf 1008926169741606923) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107668906183) (lf 8043645209526441345082) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925227) (lf 1103490773108179006) (lf 1925227) (lf 1925227))) (node (node (lf 6346382602072256233604) (lf 3506557) (lf 999900284157935664) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 9150638988642703196188) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553310987325458780586000) (lf 8634031099575349706824) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007157) (lf 6272631652368769122316) (lf 2007157) (lf 2007157))) (node (node (lf 10537312403) (lf 109960491499572) (lf 10537312403) (lf 10537312403)) (node (lf 32439015923739) (lf 1116987273641754668) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 1117012562409111638) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248821441) (lf 6125012669280108625942) (lf 17248821441) (lf 17248821441))) (node (node (lf 8117414155484147122316) (lf 954868683179196480) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161584323) (lf 123152013983796) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 1103509462390210586) (lf 15772475619) (lf 15772475619)) (node (lf 3522857) (lf 7453376403172240179226) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1204363) (lf 3342687) (lf 828759099599880230) (lf 1204363)) (node (lf 860209) (lf 1106020) (lf 860209) (lf 860209)) (node (lf 129206509461699) (lf 981886980059775034) (lf 129206509461699) (lf 129206509461699)) (node (lf 1062978719843958954) (lf 1044946172479602762) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695889) (lf 837755296490422283) (lf 8560226095687728234544) (lf 1695889)) (node (lf 11879702699) (lf 11543167020) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 126457259802696) (lf 6107619411) (lf 6107619411)) (node (lf 2023655) (lf 1044936278015803404) (lf 2023655) (lf 2023655))) (node (node (lf 86871553228934) (lf 128652189450292) (lf 86871553228934) (lf 86871553228934)) (node (lf 846779546229620890) (lf 102259682132020) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832853205) (lf 128657491050586) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 7453232285785140805654) (lf 3211529) (lf 3211529))) (node (node (lf 12819095703) (lf 1008916277022687304) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021381) (lf 1116994970222805046) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076771388835266596) (lf 1103492970386636836) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473717) (lf 891803990382395424) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 7305793449980110340134) (lf 4630814725)) (node (lf 129205167022243) (lf 774704904525938716) (lf 129205167022243) (lf 129205167022243)) (node (lf 12248998395249496195084) (lf 109964048269376) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040943847) (lf 6124985642184786214924) (lf 16040943847) (lf 16040943847))) (node (node (lf 270353) (lf 981870486713761803) (lf 1044946176573243466) (lf 270353)) (node (lf 864788446912544912) (lf 900814490185564204) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311307530437) (lf 123152013983820) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007707) (lf 6272586620770541846548) (lf 1007707) (lf 1007707))) (node (node (lf 102815008792731) (lf 119855827861558) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732417495893667069982) (lf 109956934729780) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025195679) (lf 136354877866086) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178773) (lf 999917874599149590) (lf 3178773) (lf 3178773))) (node (node (lf 6644097059) (lf 622603) (lf 6644097059) (lf 6644097059)) (node (lf 56630151012419) (lf 5771984950) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407277777095) (lf 1103496269055787046) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309887) (lf 909831583300042784) (lf 3309887) (lf 3309887)))) (node (node (node (lf 221195) (lf 3539315) (lf 7453277332776530870314) (lf 221195)) (node (lf 11068532857727317475340) (lf 109961632350236) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448519) (lf 8634058116775067467840) (lf 14027448519) (lf 14027448519)) (node (lf 1007667) (lf 6125012663782550487052) (lf 1007667) (lf 1007667))) (node (node (lf 10403094675) (lf 94567328825388) (lf 8560226106682844512324) (lf 10403094675)) (node (lf 1387172460461703204) (lf 116559775957036) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12618104422856248672326) (lf 119860995244116) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248936127) (lf 7453250299084138692628) (lf 17248936127) (lf 17248936127))) (node (node (lf 18143888187405) (lf 900822184887795723) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 116554944118836) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709890961617) (lf 1044912087619141644) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391773) (lf 828755800259641370) (lf 3391773) (lf 3391773))) (node (node (lf 3557138469) (lf 1053958870366240852) (lf 3557138469) (lf 3557138469)) (node (lf 44535120453701) (lf 119853479051318) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498697) (lf 1103496269726875696) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457353) (lf 972868789983297572) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 7674737337554715590692) (lf 286739)) (node (lf 1035923583015338118) (lf 1053962166686400523) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668971721) (lf 954865381221695546) (lf 128107668971721) (lf 128107668971721)) (node (lf 109412288176133265261609002) (lf 1103509464806129726) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 774704907278172292) (lf 9060122635) (lf 7453367408067613327408) (lf 774704907278172292)) (node (lf 8707709976289488437388) (lf 94563100688428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085524113) (lf 13422477384) (lf 123709085524113) (lf 123709085524113)) (node (lf 958517) (lf 8560027917512914272268) (lf 958517) (lf 958517))) (node (node (lf 14295474325) (lf 116557292929076) (lf 14295474325) (lf 14295474325)) (node (lf 105016045559987) (lf 102258474139700) (lf 105016045559987) (lf 105016045559987)) (node (lf 12765696388194831515674) (lf 819286) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227907) (lf 8191048005539336503318) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 981890280943468608) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 819252) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 134703328296992) (lf 15772442787) (lf 15772442787)) (node (lf 3260715) (lf 8560199061995336056858) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597587) (lf 3490145) (lf 8191147093527231856678) (lf 1597587)) (node (lf 58827831877675) (lf 15436144742) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053955576127045770) (lf 1053944574500438074) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742797) (lf 1103512764549021776) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302663) (lf 864776899690758172) (lf 891820490707484740) (lf 1302663)) (node (lf 11745452199) (lf 864785691555921964) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 981901273039798348) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161204) (lf 8560172032700990390284) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14564139157) (lf 136348502523956) (lf 14564139157) (lf 14564139157)) (node (lf 12685107357) (lf 102261292744756) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 15033204832) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 7674638250666331865110) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293661) (lf 13422362635) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853765) (lf 1008911876090232886) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616103) (lf 1103509463061299236) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408183) (lf 1044926379994693664) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074183301) (lf 3162479) (lf 972886382303821862) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 85768618278940) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 1008911876090331200) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 7010429357724455305228) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436088337) (lf 1035913685531148316) (lf 1044949475108126800) (lf 5436088337)) (node (lf 105564995944592) (lf 9150485875051465343020) (lf 105564995944592) (lf 105564995944592)) (node (lf 117112149942421) (lf 128649974808652) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105589) (lf 747678904554356756) (lf 2105589) (lf 2105589))) (node (node (lf 120409073885339) (lf 9060515894) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575611) (lf 1035937872303685684) (lf 12953575611) (lf 12953575611)) (node (lf 14967070879) (lf 666609718516678668) (lf 14967070879) (lf 14967070879)) (node (lf 3162391) (lf 891797393312579610) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 116554004594699) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106405347394) (lf 622646) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 128108608413863) (lf 1103509463195516966) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440961) (lf 936857579513495584) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1269899) (lf 3424633) (lf 999900283755282474) (lf 1269899)) (node (lf 130304007577771) (lf 8634031075386093895708) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972619) (lf 1053947873035321408) (lf 14966972619) (lf 14966972619)) (node (lf 111830139851395718072385586) (lf 7010456379322219577356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013723795) (lf 1008900883859898412) (lf 8560226107782356140102) (lf 12013723795)) (node (lf 34638307680279) (lf 11543429164) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101272277) (lf 9150593983432754987092) (lf 15101272277) (lf 15101272277)) (node (lf 16577716415) (lf 7305793440084505690132) (lf 16577716415) (lf 16577716415))) (node (node (lf 1279039888305586188) (lf 954865384912748602) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1153027620231151800) (lf 1117009263874179124) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942040) (lf 1103496267847827476) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178785) (lf 7674611231267590848538) (lf 3178785) (lf 3178785))) (node (node (lf 55528894341157) (lf 1117009264881107028) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416071) (lf 15033172022) (lf 5436416071) (lf 5436416071)) (node (lf 7047274569) (lf 1103512762401538096) (lf 7047274569) (lf 7047274569)) (node (lf 3293515) (lf 7010528450110397169700) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 972891879727824932) (lf 1138821)) (node (lf 3288653861) (lf 14630871130) (lf 3288653861) (lf 3288653861)) (node (lf 1044953874766045382) (lf 1035930175722324026) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 130307900137643) (lf 134704671522884) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 253963) (lf 774704906874748956) (lf 7674737344151785357360) (lf 253963)) (node (lf 4228259887) (lf 1008900880973856812) (lf 4228259887) (lf 4228259887)) (node (lf 123159329751184) (lf 1008916274405441608) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121147495) (lf 972868788372684812) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 5771788299) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 5771804724) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066907) (lf 15704342614) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 118757322391574) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 12886007872) (lf 4228112411) (lf 4228112411)) (node (lf 42336097181763) (lf 1117021358502264884) (lf 42336097181763) (lf 42336097181763)) (node (lf 59930162520101) (lf 14496522272) (lf 59930162520101) (lf 59930162520101)) (node (lf 3391789) (lf 882795691481792544) (lf 3391789) (lf 3391789)))) (node (node (node (lf 172037) (lf 3391845) (lf 891813892429758502) (lf 172037)) (node (lf 90068884532267569981440010) (lf 15704580202) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 128655343566906) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315497005) (lf 134706148081774) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695903) (lf 85767007469579) (lf 1071964475802632260) (lf 1695903)) (node (lf 16040452263) (lf 8265006130714777223212) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1117009263874179148) (lf 14698569875) (lf 14698569875)) (node (lf 136905775456441) (lf 8560181039900245147660) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14497022102) (lf 105557411676171) (lf 14497022102) (lf 14497022102)) (node (lf 864795044787617948) (lf 105558217064500) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690034767) (lf 128657893703776) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293453) (lf 936849887629803542) (lf 3293453) (lf 3293453))) (node (node (lf 10625756967207516225564) (lf 116557561364556) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 954873085387358340) (lf 109956263641142) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108203214782563847118798918) (lf 101166210785318) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391803) (lf 909823886718533664) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3309935) (lf 8560199068592405823526) (lf 1237127)) (node (lf 26941055131661) (lf 10469425180) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 954868679890862144) (lf 7449747535) (lf 7449747535)) (node (lf 958563) (lf 7674512144379207122956) (lf 958563) (lf 958563))) (node (node (lf 14027202705) (lf 10470121500) (lf 7305793463174249873470) (lf 14027202705)) (node (lf 3557187603) (lf 1008900880974053420) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834406036) (lf 15704342604) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007277) (lf 118757188173844) (lf 2007277) (lf 2007277))) (node (node (lf 8043492070650799079562) (lf 128652189450294) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 116553870311476) (lf 12819325087) (lf 12819325087)) (node (lf 193520556818512) (lf 1103472078054785036) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293463) (lf 6493992588950267789338) (lf 3293463) (lf 3293463))) (node (node (lf 12013854883) (lf 981901276328181844) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 14227767350) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266394310) (lf 1103509463463952426) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195205) (lf 1071967769371164704) (lf 3195205) (lf 3195205)))) (node (node (node (lf 42334217805837) (lf 3539321) (lf 972885283060613162) (lf 42334217805837)) (node (lf 130303739125901) (lf 1116978477548617756) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 136352327729216) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 8559982881516640485388) (lf 2007219) (lf 2007219))) (node (node (lf 7748434236364146507923) (lf 9060139060) (lf 1044953874765250640) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 8634058105779951190060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930377) (lf 1117009263874310228) (lf 136904298930377) (lf 136904298930377)) (node (lf 140753998954686) (lf 7674737328758622568468) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 103914386186381) (lf 981886979388424203) (lf 103914386186381) (lf 103914386186381)) (node (lf 4765294659) (lf 704564) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 1103490770423824406) (lf 1859683) (lf 1859683)) (node (lf 3326241) (lf 855785094605422618) (lf 3326241) (lf 3326241))) (node (node (lf 11074289796) (lf 123154631229526) (lf 11074289796) (lf 11074289796)) (node (lf 7047028805) (lf 819254) (lf 7047028805) (lf 7047028805)) (node (lf 8121032777) (lf 134704134553680) (lf 8121032777) (lf 8121032777)) (node (lf 3490125) (lf 7010555471708161441828) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 6494019617145101828134) (lf 1138823)) (node (lf 860199) (lf 15033491552) (lf 860199) (lf 860199)) (node (lf 99739700883462732043010058) (lf 954865382295502906) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207851638955) (lf 118760544362566) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187979) (lf 85771235524636) (lf 8560199074089963962416) (lf 1187979)) (node (lf 7449468971) (lf 94563771793452) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 1035937872303915080) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 891813890684928012) (lf 7986798647) (lf 7986798647))) (node (node (lf 1252030385236402194) (lf 9060515892) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 102816351084699) (lf 126450682740788) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253801626) (lf 123159932829786) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3514795) (lf 7674584207470803320854) (lf 3514795) (lf 3514795))) (node (node (lf 6375858207) (lf 109960223178824) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 102260353220662) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930162274341) (lf 134702523777060) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522861) (lf 1044925280483049504) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483134469) (lf 3539301) (lf 999900283486847014) (lf 2483134469)) (node (lf 129204227498147) (lf 16644104312) (lf 129204227498147) (lf 129204227498147)) (node (lf 59928820162629) (lf 7822320312737077985344) (lf 59928820162629) (lf 59928820162629)) (node (lf 61030076833839) (lf 5534689831825006821388) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 139277) (lf 85770967367708) (lf 999907981276201030) (lf 139277)) (node (lf 4362477615) (lf 7822320301741961707564) (lf 4362477615) (lf 4362477615)) (node (lf 1531287650685304900) (lf 119853479051340) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 9445854497302812360888) (lf 972891878117212172) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85231410240267290920763402) (lf 116553870131211) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211759) (lf 105559827677236) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913153249393756454942) (lf 15704342628) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244303) (lf 972886381230080022) (lf 3244303) (lf 3244303))) (node (node (lf 2617548835) (lf 119856096297036) (lf 2617548835) (lf 2617548835)) (node (lf 43435608825923) (lf 109957874253878) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407277777123) (lf 882796794684669990) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162431) (lf 111063023042592) (lf 3162431) (lf 3162431)))) (node (node (node (lf 598033) (lf 3391859) (lf 8781587019075087368230) (lf 598033)) (node (lf 59926672416805) (lf 864776897073512476) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989319) (lf 105559827857472) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 8781316788803793485836) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 837764092583575563) (lf 7674737355146901635140) (lf 1812111379)) (node (lf 12550824099) (lf 8043735273822407524396) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470487) (lf 14227783764) (lf 52232641470487) (lf 52232641470487)) (node (lf 1941693) (lf 828753600833699860) (lf 1941693) (lf 1941693))) (node (node (lf 1286173) (lf 136348502523958) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 126450682921012) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025212113) (lf 765688910721662988) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277083) (lf 828753601236353050) (lf 3277083) (lf 3277083))) (node (node (lf 8338730055520019054755) (lf 116554944118795) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035937878814244998) (lf 126450683002934) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266164902) (lf 1103490772168654896) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227975) (lf 828753601907441700) (lf 3227975) (lf 3227975)))) (node (node (node (lf 86321394720901) (lf 3391869) (lf 972891880130478122) (lf 86321394720901)) (node (lf 130304007577741) (lf 1053928081826021404) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412365) (lf 13422395464) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859795) (lf 855760899175350284) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 105562176487476) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 8634085127377715462188) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867454554312) (lf 136353669906516) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2105569) (lf 972891878654083092) (lf 2105569) (lf 2105569))) (node (node (lf 846763051944411276) (lf 12482723851) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033746499) (lf 1035947767908483124) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 1103509462121775126) (lf 6913024067) (lf 6913024067)) (node (lf 3260711) (lf 999900282681540634) (lf 3260711) (lf 3260711))) (node (node (lf 3691307043) (lf 126453166162006) (lf 3691307043) (lf 3691307043)) (node (lf 119310502125765) (lf 1117021358502264886) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638249672) (lf 134705745166440) (lf 15638249672) (lf 15638249672)) (node (lf 3260753) (lf 8560081973902582349860) (lf 3260753) (lf 3260753)))))))
set_option maxRecDepth 524288 in
private def p34664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49f629e809ca117411410d908aa4f73d8493cc21b1ee949de8fb8236a4eb0cb419251f7a3ee1d7a939c2f104363cb23e3c8250f8d1fc63e487f08eb321e43ac420d80b200b4106527181ba047a937c28d24db034c166526b805e0ee28cdc059233549a60e682b72361475e8eb8236a22301c488847418e820272933c4f90ae9499606b84670175498e06b8469017549868e2807ca4bf0ab4166474d90aa1d3239dc35d03651c2e04e870b0e7549763ed87248e3701ac38d923aa4b746b43ee525980b210142e783e0a4af102c24a5255814a1252917c37f245d494e3ee87eb90f61faa928c071054e02ea8dcc09d23720482927c061000e0f3221ac0730869493602c82a90175492e1fa8486a493029c923c0b90595491611b800f027d490e3509114a48300d403e523f904a215c321523d814e0b3291dc45106fe48e61f783cea46f471403c47158072070438a8236a46b001c03047458e8a0272919c253059548c605180b5059548be3048422a45b02d4057820ca4571ca43fe52298e76027242fc88110be19ba913c8690ea64802912c4030931488e1c184d10765488601d83f700c1487e2aa848a8f8b21543e2519f813a467c0dc521d84a60b1a90dc27b059d469e009809d234e1c3290cc8250f2146ae03891aaa42f02e424c51258aaa115489247d990d21f6290ac1cf05151f8e3e487e2a4270d9c16651c5a38a0272908c04b241f09cc906c1cf03e1482e39e809ca35302748d4813ea24b027424591250e751d2601b80c702c201843a48102a413034c1635207a3a206ca902c0bf00f20184901c7290e654806070811e84630c1411851ff894e14d428551e180b247828fac0b523e947f60348230a3f70b041b147b791021eda8fcc0c7031e06cc08f91bb0ee547de42a878ea3eb028c16651f381a647a239cc8010f921ce21edc05b08ce0e0c1ed51f18f22209439b51ef81a609ec16351ed85520b328e4c06d01a609ec8e451eb90de1f3a38ac7910026209438a51e984f60b2a8f3c2a904191ab635691e58d9a21b4440887ea3c71e9c3c2c85b0f091c7e38f880aa3c30aa48cd449b8936156240cc8811031477e202849490df21c443747438e860272402c88110091ed634782d505d11c8e1af87230f69477616a82e68e931d2443d8726a3b711ac05d51d98466475e04e91a70f151e2643c8788a3ab070c2da8208a3a721a43be51d18ee61ca64348728a39f02748dc8124a39b222c3da443180e610c28e5c68f05ce4634356473190f61cc288ac66f0d9a445442e51c98096021a8e3c87b0f15471639d88790e5d1c6e3f1809d0e361d1239fc73f0139470e04e83cf0e7e1f7e43487dea3830dfc27183d2a37f01cc23280baa37b46e404e47138e2602728ddc8690ea546e63a988690e7d1c4e3898740a36f001c1e7474f90f21d3a8dac1eb153546ce15a91b180b208323aac8550ebd1c4e3898755023d02260368088a35f065408f51ad90f61d6a8d5c1cf04a11f6e43c87daa3531d6c8d3c87b0e7946963b781b4a33f467c3b7415980de05628d1c0a3058d1dfe3aa88550efd46863a788790e4944c643d874883f701c40fd478180e644c238bc7170f012126440884883f70ac412641f383e6006c0fd415d80de03b40ae519f90f21cea8cec059056a466e0e6820ca333016c1c183dea32f007401881f090fb21f4366519580de05723d9c4730ad51c8639087b2a2f745ec3da519383ae076434251918d2213c42fc86bc85cb03e40f082e48e3f1c7c43a518f81f204ca8b7d16f0f69463643687a391021e8a38ec86f0e3a1f3c1af518b85760d7a385c70b0ff212228c4c82f0e3e1f441b047cba26a00ca391c7230f95461e02581f4a30b1f2c3d6c88b0f59460e2ab9181900a2204415517f835e0d828bec10f03051e963d283610e3a1f3a8bdc88b0f4145e617491378d9a44dc3d246af8d121aba8bbc2d304060bd2430c8610cdd201e4388806902f205c4458764a2eb1a8c37a5173809e07d28b8c88b102d45be445886aa2db19bc40d887110c145ae2738803101f222c407516986460c9416f824aa2cf21c43d24591805a00bc2c8516583ba0acc125516386661b8a8b0c2b10491457e355915d8aae126e43788711059124624880a70935456e37e86bea2b31a3424f84bea2af006401783b29d5b3ab412e9090a2ab07440e78326a2a70c8c1938071039e0ac41255151869e0c8a890c38b2241453e1968326a29b028c05385508f7f21e43df514b8e02452619886e2a28f016c1ed51458fc2450e42a8754a2830f7489fc5c10b961a1289ec1a9024d44ee05680b3006544e63668839226f21c4441513583a2074c342513380b611b41ed513188de10d2897c05b0d7a1a941f1512d88ee02ea895c0eb09711b0e38286c2904721e441151298d221a8c360512788d21262892c8790ff1448e35186a70bf54486039846d085915962b2855f0dc5447e039838508ca10b288ec6cd06be21fc44087cca2371b1c20e862f2233142488bc6cd102e4456445887ca2271854888c2b30499443e0ea8248a21b1a2435685a3221721b441bc881106d4426366879b10b62212883c6c7083a143a246c48d091e02ea882c0f502ad440e344869b0d5d440625884b3006543fe36482d906760c2210ac1d5055e085287ec6c70a6a129c28450fb840608a2355c6890d55) (ReplayFast.packedGroup 6 0x1c24227845308ae0dd484a90a124ef171c1f14de39bc60f941fa83ef211e425484e86bb0c0249dc2e584c7226a07da954cee9025e4272953c1210efe0822952c40f21394a8e8a18710a543119c24952018d7618120e4d20104360722140c28305021b8a94fd1cd10f94a761f28494a5370e0c8a3529980620ed294bc12f1f1907260e48f60a52b138c09251a590624692949c6730c4d4a460d58550a5034a041ac528f8e9a1c42946c21b03914a2e1c183e2a513008c0f8528786060d628fbc5ab07c53f5e09f91f7046d3f567e9845708aa3f5c3788fd4a50b44d40fc52838e321e82940c2b90de549fe1bb83cea4f7119c1f1527981720d62144c639050d0a1614486df050949de1c18401076d49c63fc8486a0ab012c04541c99f52089c82b82211fc6033414981c90a7b094c0f941c9a07249c493b9039031a37146e1806901be415409686bb1e4e49e493d874f0eb21e2441891af10c2489c0a082330d420f0429e84a7060e072493ec4e7102a217293dd03924f20f9401b80df031a1d1c3b78105036a12ec2a984fea4f300dc0c680610e561dd40d9835b060149de81c816124e149ce06a8088a4e33b8c0979054a4cb0354045522387ca0fbc82a9223209549861c183b6a4b312040da524b8c720a2a920c03f038247c603c91f1046548e636687d306c148be1c483870d0948a602582830115487e22b8488a2531bf4894520585ea1eb43d0488b82ca222a8e0c87f105e155a8a0c445227b1fdc43f512f8d76180a445c0df0eb51cf60ce873c91130194930488780b6450238ac0690e291c6e22c871a8eb70a743ad423180d208c2442c0cb2495220e22a921e910301ac917487b88b647023a4c0df0e9121e6032920490e31a448974869831e49c2433c05b24c921860c7812090b7114c91c485980ca490242bc0572279184636286108c1f1b14307460d8d8a1832286c6c70a19142636385088b4b1a2c2d245a78d16169a09fc067027d01f6032807c846701a4119414180ce05020a2c067028901e60328078884301ac210414380ce050a20fc06b083d01ee032807a85d71a3c17542e98d1e0ba2176c68f05d9131634684c489871a3426144c18d1a1302173c68f05cd08de0348236884701ac21143098d920c22287c6c70a1d142e363850a861b1b24186430b8d920c2a358c6890d6112fe34684be8b531a2c2d445a18d1616822d1c68b0b4521564388860902721c4409483990e220e2427c88110cd1fce44087f28f2f22043cb476791021d9a387c8690e1d1d2e434874a906321e4914470990f21c223f4c879109d1f5643c87e88fa71f543e947bd8faa1ef23d5c7d50f551e7e3ea879e8f0f1f543c3476d8faa1db2417c831105d207e418881e902b20c440a480b9062202a3fbc8310fed1dae418876a909b216c426484590b621123fac85b0fe91f9e42d87e69077216c41d471991161c620e5c88b0395211e44588469083222c42047c98f922162413c7c9104d20063e48800904b209442b477590aa1dd2386c87b0e191f5e43d87d68d9b2224366487f910e1b32433c87f0d99219644286cc90c7220c366466f90ce19ba42ec8650cdd1de6431866e8e33217433741cb8ef2072a009c71900251c4638880128e1f1c3c009470d8e1a004a384c709002546be07091aea48b14bc8be5227831a489a8ffc46724b1479e02c91e6a3bb1a3c8ee51918d8e47fa8b2c6a5232145860389164a2b701c48b051338d22456a361c6910d8510b6039842c811f01b4047408b80da022a217c073085d10ce039843284230164108420f80b2083a109c059042509460388250849301c4124424b80e2092a126c0710499443e038910e849f01c412746bd8d221af226bc69309ad444e038911287bb016c1ee412780ae049a043c06d010d0236036808c89bb1a4c26e44d98d26136226ac69309a9136e34984da8d7f1a4435f46c18d221b02882c06f2209055e037815682ab01bc0aa415b80de056a1efc05b07bd0f8602d83e0a1170e2c899421580b208523c8c6ff0dc51df615c91da813b027484547618ee606ca04ec09d0efa3dd4814906700ce065c18282a1038608dc3c888250ec242047db922702523ba2913c06701be058409f477d8efa480610d90228f831634019479b8f4e1e2e42d879a8efb027410d82971ec23ea40648197060a0d743be8ee3025240e23bec16103031d4c0d9417f83021b840bf475f8ebe058c0b08e548ebf3a0c0b28ed48eb701a40cb830524ee04fa3a9c0690eea1dc442a887b0f1e1d6c9224345832e0bc4900409d813a422a11ac3830769027604e877d2052408c7b08f27052e01a4182819701c21d7c09f8fa906ba058477182350f1621ec3e08344846b01240348297046e08d40de81c104a607c47f1473d8f1a1e2c434887b0ea61cf493e81208ebf0c1403482970ebe21543c78237046a06f40e08253230e3f8a3bed27324f20a84033819724fe086c833409da1160274939902920463d8474a829700d20c14064803504ae08d43c888250e6e01e41e3c1631f51027693d908b00ce065c04e902920463c9c74a8297060a095c11a92270f1902760cb80670542086c8338f2d1d360c140e180e1017e00d411b878d0f1621a443d870f0efa1cf40098209013a0dd41e385ab089e42541f1c05b07c549fe18281c3046e1e2c43d87c10691)) (q (ReplayFast.packedGroup 6 0x39cc01a821f1f1e3dec1b38f8b00c21c943c48f269d73035c16647bf8e2a0aac10c8f5b1ef60d9c8f747158f7e06347df87bf031a065410c8eb905560a6c0e183671d061c547d44eb99f7e0d9c15591ef1f351efe14d81c300d21efc10c821f1d723a8480090c7006a3e0405380d71f7e43140b18f431e5a42c4129805303ea00c47fc873f0e5201841f283b49ff3115c22990c92172171c7f1c40107b93f560b181b29f030aac7df816324663cb275cceb906ce0aac034874324323c9e7c082329d73428406b836705563ae479381631f533cb47c0c25305911206240847d211d3c9e06b8fd49d733ae422b84551d7a1bc475d4f0d88aa20c2765c0a306b13aa602b81a701751efe06982ab043249b41b391e92001038e0718f811f52038c04e80051d5239cc01a8f810536070c10f8f8f1ef63d4479380a51f160184392872b0f121efc3ba823304a60b241ad81b3068e059c1788ecb02523c327c5c3e524023e32793c2191eb639cc01a829b03863c9c03087250f1214f41194f279ef64a5c7a88e73006a0a6c0e180691d96059c79682531e4e0f943b8876f0e6220c403d844f08fa12547c54fa983223d42754c0d304323b647ad418186d21b8a071c005013a060406980d701c63aa47e3816303860a6c79682531ff207cc8034f43806a0fd422080610ebf480c03d40e381c60a6c0e18069060a08dc3c6878f238e1ca48dd87550eea482c1a28715225a000c06f80610ebe3d0c0948fbf24b243127a1cf1524b23d0a3afced524b23bf238ac75f0e2a398c0b18f148303038c0c04f1d9002122a0c0c00504320a6c0e1809d03023c748038ea91f8e058c29e8f2c9e3b0274002821903020a6c0e18069060a08dc3c6878f238e486439491bb0eaa1dd49058737068a113c78e8fa90e2a44b4001806107ca04a47508fbf00f606d424185530926431238ac1290e2a3a827d4c44f1cc63c5401a8163036a01842a9848107ca124c7a14f1d8ebe44b400180df00c2395476a83e500f606d4241855309263bf20c0c181200e3b6613d905483030a6c0e18069060a08dc3c6878f238e1ca48dd87550eea482c1a28f1d1f5244b400180df00c23b640c0835b24360f942278f9b036a154c24084992025060618281811dc704a47df4ed99daa3b640d9827b1dc53ea60af91c920023e6c0b081291db13c7678e91c904f6057c78a8f2783663b8e1ad82ce9b8b014c1dc4dc3a30a0d7a445c04901151c560b18fbe878f069c155836706b10efe15682c6845b0ab416540e3832e06347e34005813a370c7b08dc52046001474a8035017e1c5415583c71f52063444583bf053e416416680a701ae414c771806110f21c94395825b045a1d643ba813f028606d4071855522313b8e1f283f907ea0fbc82b904920960e0c2e383dc877f02747b09023000a3a547d4818d078e02fc01a80671ff23f8c1df80d720a63b8c03087250e4e1cac41887310eea01ec23f81b49dc70f941fa83ef2092412c0298234877f02741df871491170d9c81c475381ae12523a3c29f0e7d1c560028e95017e00d48118f61013a411414e8305032e1c547fc92410ea63f8c397872500f201ec030825307ca1d1c771888b20a6035c7d48181036a0d6c2a99217058d222e02783f5244641223a3d2410e8e037c4458105037a0e740f8805320911c567b08005078e3a52002c09d01a600141dfc2ab242640e2002c3bf20463d8482280051ec2408c7d49045053a0efc063830503020d6c0c68753036a4904392809d01a6019c030871524363f8a38ac3e50aa6070411b91c72416113c240849920a50efe04e80d32072428404e80d302be3d847d481611dc601240438253018e06348e48fe3207200e481181c100ce411414e830504621e348e38729241601841df80e102523c9a1dfc3e5089e408c38a8375077e451c825475b83560d62002c003000a1d6a920c305053a1d643c4912d001e08da896c305032e04fa850c36705560b321a6c34d0175427e15581ab24c53ede0d58fb6a103161c3134181831a06026f0c3770799027604e8de12101425607281268efb069c02b877ca11f06d403d87310ee1378604e8de120d5419e91783b6a05311cc1f14fb7857244b26f2c47307c1378604e928d1ef50f169158486839311cc8a3409d813a0f140e490291eea419c74d8fb725520a6c0e181631e5a096c01a80c11ff206340338de51bc20ce406f8fd7060e4abc384883106ea113c847806107ca0efc959508f81821cac3ba911d03653fe612c92409e5b00d405f91f09dd30b541844de3888201ea414d1711052155a1e2c09d067201b40e490291eea419c0e1829b00ce3edc0c680c71bc6426c06a8219043e3fe484f908f078a3cb402b81a702523ba406f81611fae0c1c95788310e12113c1ba80bb057242842309095080a451a847c04b0076423c20583b5213b00c40fb43c581c2031c0c68067254a427403087250e9e20c43848121089e0dd41e292b3a28e425284ec067031a038495280c7067242740978ee902c23f5c18392af10621c241ba92b1077e4252958c467228d4abe3a3876f020606cc955c2e70f461f341af4de3818e06346f18f2d025a42726f1c0670536070c0708219043e3fe484f804b1bc64aac01d908f03e607dc12980310466471c905844f08a64254956c401228d4aae03087251062) (q (ReplayFast.packedGroup 6 0x1c47638e7d02c605947684e7d9d8e01b40388e4902c239f27c9c06d00e23a1c0b18f92a6ab285c46b806d00e201bc09e80771cca39ac12a8e68a64b094c9934913866601b4037817f030a03e4087852912261ed43d487ab10164c944db9351137d4c96364868926a9244e3648689121a244c48e863726493fbe20e860c9fc301c40f38e651e320c147f0821b1fed3c667f78f1905e23f6a9aac6370d994d4e20e8508a6a31284260534f80e601bc2939344a69b15ec117841d0c214d2e260934985d24d1e3d5880c9eaf39a412e8f649ccb01b4038806f1cca3d5412b8f56a68b12bc2904f05802e00a40f84ec19b060bc47608f0502ce39829a1c0a9004e049a94fc5bf0d09360e036806f1e923b140b38e66861b1b24038806f061a360c94f5341866201b400b807100524cfe0fb828ca67b219441d85a09d8f01b4038806f1cd23d2c0b38ec6a6770a2c99cc0ab013e0b3299bc017005207da99ad0c90c1d4cce99886aaa63f1b244274f4d947618c447a4ec9945618b451d4e7f80da01bc73f8ec89da71a6c9994e7fa63e3b4c0b28e7e9d933b247a653218f564c82999c2f70d5e4cc63908876a65f009c00b811492a318d44a8532d85aa45e2901c03500c2480c42c532b80da01bc2968184a6531c7c26048fd81fe23f2993c0ab013e0b2a992c4a123df47bc4315323a56612fa990c8770d553b2676481671cdd4c7e0b081631c9d3a160b28e84a63b0aa4989531b809a022a131c68f0f46213c13182eca633076c0ee8684a62f1a140ee8326a62b01a41498742a62707341075311a4ca0cd404452538146125a1e9c45906fe0f4c9298422a61f035c24b4fe387063f8a986c0e123714c2e035845b10614c261139040a60f0a840cf873ea60b0e341f1530381a609b4045530183460c740aa52ff88ea0f8297ec2a705954bee2338494860f1b24183885e994f17c465352f98bd61794651510ba2161aaa97bc57b0b4d4bd68f291029e533ca41e642fb885a18a2179c2f30cc20bea979c035087201ea978c507083d1cd63aa873500f54bbe0ca80e1027d4bb61558358a5d720bc43f52e980e20ac405d52e781ba038472052e581e64652971c05303ed4b860298032a5bf1bfc37952dd83424b6e0768126877711b41dd51bd831e46f409152d983460c741588358859f09fc069808a85930b3c05282c8a5af459c3e752d58ade15c427c8494a5a72e64968c5f3171d4b369668372a59f43f421b8556a59b427c2ba52cb8af2168a964c49f09814b1e4208834a58b14b42b752c38e0a1b8a960c52b09a94afe0738154a57b1d9c41552bb895e135295cc4ed255d4ade06a849687770e2c1ee43b1876200741dd52b585a61eac17352b3901621fa957c527095e135a954c62d20ad4a9640288370b4219a425f5297874a112a946c4af09b54966432884d0c2149064238794a4671ee48b387b4a44709048a7521b8a52485e0a7851ca427202c8f8c8750d5d47be40384c0a3d721b435751e9895e146a8ebc32d0dc547168f58360a30b043c26b512d81fe05b2864c84d10c9431e8e68764a17309043115091825e060a847c6cd0cb61aba83ec87d05aa4734186507b84820c8283ac7f5103941ce16a830ca0b3073c125505780d601a48035053a3ca1aba824c6ef064541160338065204706bc0b55013a322206c43786aea00f15ec30850018942143a7fcc06b08ba20c27ebc06d03093f4e1c183ff228d3e0e2dc88450ef13cee026808886930c141a44f0f809e07da785cf0b032a3cea785cf0f1e1606747c14f0f8336065c0cf8f0e9e7706640cb8f3a9f8f138c43d914502493efe3a7872e9f67059c03c4fa98b0e18827c5c0c3087a01044444f818a5a06227a8c03b07d60f3c794d25d00c13c9e84c83eb21213af675e85b51d613c561568ee788d61942771c517220915ce27c856d8ae61b4c2b64ed985560b2a76ac19b05e2047a3e0c29b038647c23dfc0c50082110403e478982aa056407a851a8ea70b2c05c84948ea3035c16545d38b1e1f022e8c5010aa114f62d9885e88fb00bc07480eb07c60e3e2e885d30d0908de29786e281c70e3c1c68684813b01a414e830523ad00160718005018e3eca002c0e3018e3d4407180bf018e3a0c07180cb018e027429e847d01c6031c00281c301263f1c18282370f1a46ec1a28ee31e2911f6071809d08fa032c063853d9fa63efc240c2ab06ce3ae223ec0e3018e00140e18091012602747e38ed5060a037c7eb815f239208647cd43c78172125a100c27f0115038e002809d01c611f483582ab1eda0d9c10c8ff123de3ae474c907b006a0804773804f1db23d0c83a81f303ee094c018887907ca0edc268907c84030d9c15582191fe247bc74c80351d7241ec7b6816504023ca41e3875d235a1d547d987290ee21cd40c68061036a120c03d420184323fc41b382ab23de3a6475c907b1eda05943c48067032a46bc1008fb30a7a12021e3c3c71f660c0c913447d81c641ac0718f6d20e6065c00282a100ce027410c8ff10e2a3a643df8ed908fa0d140948f2888fb00d43a891430e621cac3a0807b00c2113c1f2847d0ea641ea76cc1631f651efe7f887151d323db477381650f120d14794812d20f9120601a887900f212048e24789806a1d44398853d00f11c560698ed881c7001404e81c30536038c15587150f7e) (ReplayFast.packedGroup 6 0x39b62838144824b0654070812494770e4c3424a2b8142027c1c280510065285e28c912094230a6c1044a0381e2049a4ffc335030a3e04073919493f731cc3238c7493ef11c430c8393085d27d634c869b17c5279e432884d0c192786426881c8b271a2c3d087ab0e3221dc2c986aa93b7015c09949d790da20dc2d04817902e05aa4e8c32b0dc526ee35386f2936f1a5c35549b18c6e11124a2c6331289269e38391489343105493d841893030e8c4aec57b0b41254632f86612695252e2968570928b0e7c2f885a0921b1b7c368837091eb19a425e85a691171b7c36e81851116060a478c63700ee23be43287f50899239e00c926a918718d40f482c104d122e627792ae8d8701cc038908085fb1b0c4c0800506ca0bf445c48418d1e252a35fd03507d640da17ec7050d9201cc038895d14660b64101869f14561a2c17e85790c721a8c31286bf0d8218f42ff84f11f06280c24f89ec85fb28ac5198ec905fa20d47ab92ca85fb28cc51d857d015a02ac3288a2b0d161a7c10187050f5a210438c85bb22ea0ce417e84e1140522e62fe86c3015600a48d8836512ba28cc10190408d8722e42f18365146617b42f78a43136213f436148b98d4e178c1b286bf12ae290a44cc6a50d7f1c1435f450390c6459c173425b8e0a13d4360400593020d94002870704b60c3635184fb0d81096e4a28a42845f1a7c2be9114800b25145218899000a3f8419986c911ce27444a8806d00de08bc25088b913e908be346806d00de21fc405817f01f21302002c00511320d94117934f04b6230a117c89911862264117425b815a02a403789f50aa2269a117c36500da00ac00b86a311ce274448689a1137601dc1ce83b31d39001644c8365015a027c036802b002e14cc002934f0d46267447389f71186274448683b3092626ec4d08077073a120c755400591320d9412d822f13ea23bc039806f00e20014283806d1cda239c7c988c2845f27d4473807100de08bc461813d1ecd096e1b288ef12ba4d0c4db852f0a063d3412d8a1711ea0b640398071045e41ac11785070619096e055807300da01c4014806f11e2279c50880050d1a141c12d45bf8c5e4d32281c9b70dba0d94382889911de2574039807100de181c3128627000a1a8c35f85bf11ce254428149b786661c1444c86a30a661a444ae86e30c5626dc4eb86f30c8e140e16c86c913ea27fc4fd85030d3e15e4345911493af1c1434889c18c761b8a4dbc6910dc623bc039807100de0014303863a933b01cc03785290a3d22f614d88309133226419983650e0a02b4054809f0d4622f42a886f3045a0dca45ec33300da01bc45cc52903092266351870506ca1b0427a8365015a02a445c855100de226445e89db133a275a4d3c13d1efd22661b288b91132243438280ad0152154424f89b7134e14d450b49b780da3a9404f807120de095c843822d0de523be05588eb805246c244cc0ad0152154403788ef113223ac4cec13d0a6a3dfa45cc365269e1a8c47a87050d8202b404f806d0056005c4868493076622e445e89db136e267403b84831d560e7c4f048b992a21b2445c49a7934e1a34364895113820e74991490d8e0a13f436048b98d1a4acc45c490785c61a1245cc49f259212fc27e890701fe22e41ce88b2920f24341ce89069e134bac2ac425b85b21b247b38e6d1e12096c36687bd06160bc48d88f5e90bb21747f6c80b097d3f861998fdb80da01bc29781849f2701dc4dd4ec78aa21be24a2c8f50d121b244a2869b0d5e21b442789518c6a28aa4a2c68912a2213c43686af0d32251246bc5251d8d0d969a182ff14860d944c088d711e93c6607f8e7d923a0ba246bcf05015600a48d888d712b924763d588770d5d235e1b388d7066201b4038802914563c3c78c828c91af01b4037817f11ae39f473f830512393c6634d862b0c7228ec78c8f5783d624b278cc57b0be64432782c06d00e24cdc1424ec18b463a2641d87a69cdf0b4c174436586ca2602735c3332655398607c8186937f20943a1491389d615421b2c2ff14864d0c48983650052094c00b81f1137e02ac01491b100e23f6c730821b1fd9398603780711eaa02ac01491b106ce39aa4dfc0ab005246c4129809f00e2086411082cb203d255e2f98a2a86cb02ac129809f05960d92493ce611cce0bc4737491d80da01bc7608e7e86cb0d9417f8a430052094c00b891d0da61b844898371045e1b74129807300e201bc78289270c4a189c378867f0a4626fa4a5d13723b90d969a182ff1486244c1b2894b12ae235c73e813d265e4d3c50b4e6b9e323e4c452495784a602ac04f8f0512ae0b2c7354957845e249e4ab81e7124d39ae73589bfa6aa22e409e89be9cd701cc038806f0a42147c33f86290e021bc41b8495792ae1a6c35789271ccb21b43d191dc9297094c00b802912964c9448ec91d03e239924a5c0ab04a6027c036807100de39a47828f5504ba0b2c7b2436580da01c403783691fc20d947ab891d80da01bc12c82551cd50d961b28369129604f448e8e891cf93f861b283691296094c00b802903e2399409e8f93123a3a261828e7e9297094c00b802903e202ac8d8806d00e2229444f81e71cca3c641828e8904ae3fda48ec253002e00a40f8836906ca02ac8d8932f269e252c7f0891c9da315ec2d14ec780e601bc2a2851e9cfb)))) (q (q (ReplayFast.packedGroup 6 0x2c405780a10042057c7a78155060621647e2819b05420bc476a875704321f1c7cc834306b60b1c129826b0e6e3ec242cc021015e055418180b10142016c1b393011f62487439bc05900b63e9c0e1829b017e01941f28025002a47f43c692190e1e1cdc42c8397076a3f2a759ce9f00b6016410d8fa69d3f016c02c805727263a7c7598eb7031e3c9410d8f2a9d6f016c02c8eb7038e031c01b83e500b6016402b83f526ce06d43b9874b1e7a086c7928f01208d3cf602d8057211a3cac780d35f01ba12ec0824eb3a17a3cf49b383f907ea3a7c0e380c7006e0f9402d8025002a3cfc06e818f1d660d9c0da87730e96041425d83b30602438427d8a1e9d670f940e38e9f1e7a0fd41fc8eb31e7e03749a1900e9d67016c1f280591d663c0279fc05b00ae3cfc9008f40a01f031c01b805b031e47e40d982f10ee6435c3a5810509764d7a79ece9f2726071c02d805900ae42ec8268f3d01ba4c941ad836721b247e2759d20120a13a7e9c981c700b601640af81671d3e4134759909723920864807509780b6016475bd04d0436425a74fc1c702be0fe40b3805b07ca4dc474f8eb724023ad285fc69909ce20548f850bd838e3bce07c805702613bbe39880789d870054944489382ce030403d436b807a059408241c791260fd41b583e51d863bcc02d81c71ded3b0e44983f5217a0f9405980a100b612549ba489380b642f41b590af112604bc77745df90e61ac21b5c3eb0bbe42f444990bf00ae3ccc0978ec283030dac0c050bd87ca4266012801507693bce09788928e3f1c7c3584ee58f560bb2449c89307ca009401080151dca14b429583b3022a3bca77cc6990d5d3b9677290989de7016c77c83eb1de5426602d8023217a42648a48f00a133016401183ef26f1224e449939321d2016c780821b213143a602c83ef21b7416c10d90a2a1971aac8c682e8a17b016c77c83ef1dfd224e1f28893038e016c85e83ef2195224e2ef889306d64c9285fc4e31401420687083f721e53d161f583f121d5224e299856f264a0f948408367217e117c02c805707de3f6482d8f4521b6031c2718893237942fe1f2908100b63bec17f86049db70fbc1f890f68bbf0f9476d85df217e4e541f783eb272e4e3c874855f21c94e5e2ef90bf272d4e6e31a81ef05da4e6674485a8a72f1bfc9c98574a72b3b6c2ef90bf0dfe4e4c02d83e521da0fd4870938f0ae94e4e1f281c686d30da475c53918d461af29c7c025002a134c1d9538d8162028416553898c7210ba85fc5df1db64e241f583f5072a016c9c68561217d4e3602d812f26e94e262ef8edb07ca016c9c48561025e13bc9af936121654e2e48e87b4a17f04bc85f538987ca13bc9af812f21694e1e10c90028bbf177c50f53658cc20ba286cc2f121b14526787821920213c0602d8059209d3bee87683f921e53b6e1f2805b004a005476d8efb1dee0ed49b24efb80b63b6c77d8057270e3b961f290809db70f94780908107de3b948a48eda9dcb016410c8ee49e030f941f583ef004a005478093891de23bfc27783b6a713015c9c3c56102653c0678081c78166028424a41c5838e071438c53858e3e1aaa2efc5530bbd4e0e3f087df22861cfc0048120a6fb15ec31685a2a6ef23640d7899a8bbf177c9be812f26ed4e063f5877aa6ff15e42d0537d8bbe4d9c1f280b301420164011849926f3416c7878219202d177e9b383e5016602849bc85df07e21264781537b8f460bb22efd36707ca02cc050805b26f5176e2ef86790bb54dee24c8ef6a6f30f9444486049e93063c7a45377a6ce0f9405980a126ee1264776537780ae04dc1f2888909fe134405980a107ca016c9b3849926eb42ec9b9c3eb21654dc6050801501113d3e9b88f4f02ca3a029b8c16702c239c28dec2f1054246f29b7c37f083d4c360ca930ca6db0454098536b90da4da63d182e6a6b707bc31a85a8a2671a8c89949a983d626a299fc32f267d2226444935b09fa287c4d69367890627129b2c05b07de0fd4777536187de0fd4857535f804a00541db535ba2520bfc05880a100b2005401181f726be3f9c110935aa6bf02c4050821904360b347fe535585fe44a2955c2d325553d461bb8f50929f253c1018a22911322249aa8015004607dc9b0821926bd4d8e74482e6a6c302840598059092e416a9afd017043602c400a80231d724d760fb8ffca6b70b34816535993c6080c49e53578fae0ea29aac2ff111244a29a6c9fd040625029a1c35b26494cfe294814f03054cbe174916710594c9605880a1059949ee1958370a4d714a4371524fa68e1ed2843c21f1fc93cde10d82191fe9222627e84f51e6e22248434f3789fa02cc05880a100b21aec17f8f3709320b3482e822720553cde05980b10142005401181f709320b3410c9019044e3fea444c0b3015e154437e86910142493c24c805b2176015c79b80b10142009400a821b0432420c80182cd059609ac13d8253066209f48368ea30dc60a6c01a80bf0a22144c1d990c51efa42cc22c843d032a2222927c0b30142016424c903aa293005401181f6a10f4334840c0b301421262837c6db267d41ae39587e107de493a80fc67f0d06077a7fbc32d06453e4e29481889eff14bc26a4f67a2760f727abc47507b93d362e793129d930e1421640c38532030c39f4eab8a2e4652752d1932361) (ReplayFast.packedGroup 6 0x1ed417482d317454b0e19892c2a7e7212c41c895ca7e31a243458b90a38b0cec8e253ef8dfa4be24d9c1c7136526160e38984a7db1a24347892ea7d71a6482953e9854e09429f3c0f905d14f9624f8854a7c70b4c17553e18d221c0c37150078c5a401a9efc3950bc625729eec65d0d554f6e37f89baa7b31c0437953d3893e3412996c6c90d1e4cb29cbc80b1079196623882b327a518469cb86570cb218444f0850ea72f21f492c9171272d4f5e88b9000a7ab1a9c2f053d384a200c421a53d182c20d829e7c1a101da055a9e6c6af248321b43d1880524814f2e9a384c0a7934dac3585371869e4dc29e3c86d0d614d96427886310da459c9b286aaa78b06bc0b753c3a566130a9e0c7a105cd4efe2be9258a77b4a9443653bb803a07da9dcc6710dc54ede8718136a76b008c0588250a7670b1414753718e024dc2961c691258508be169822ea76341cc8bd91dca75f03fc96453ad8bc217642fc9146a7571eac73751c5a38a440a9d4ca8901fe33fa9d3d16705d14e96344868d16dd4e8e8b38e6ea4b31b1492c539f838e240a9cac86d0d554e4634591e482d306bc0b453718df21bdc35390dea62310142f085fca5f31a8c37b52f781ce0452944ca850c5a2a0271ccd991c72155471551e58d8a18b48f252418982485e33682e8a0fb1b2483e51e58af649628ead1e50d6128de51b862d144d2cc636486c5166138c66ca85551c61461e5c7862d172945d60d78f1293ff14b44ff409d832e02727a0c5e51e813a060668e80a0df1b5c837506b819641aa061c065018542f606381b49f8f06747e34349853a0d2223ec47508f91c6e065871aa11b18b485e508188f642327e2c6391f890dae06f836a9e8b3d148404e6d833239b24c0c62d1301329e2f28ca69bc703146f1516181ae4bea7d9c03d1f653d0e0628f4284630a741184883819e220a440c4591101454614f91d490f300d443c510f8a524e5282bc527251141460eb8210a01f014c8284ff388a2403a7e5c2a91f953fc60d28ec2912700f44494f558c5a4bda12dc2ff04b53b8e06a9310840303541004eab865645426d4c1a51d55358e37e93909abf06947714a1d8c36458250dc6fd22e92766157910e91db485c032806911da286c9208a1c935f4dc49cf808a82d724ac347862b00d6019403490570c7223cc51481ef04ce1e7c4ec816b1ac61b320b5c9d920ae28a449589c700ca01ac31580690c7223cc0f782670f3a1fdc225839f135e0e944f58795239a4dd44bf91710c0e019c6af8f6d1fe205ac0258533011e14340a78a149abf276482b8a2912560194035862b00d218e447981ef04ce1e548e6937512fe1e7c3478247230e36a436649d9a0ae28a449580650c5601a431c88f303de099c3cf868f0c2e27646af86cc93b3415c30b8a291256271c032806b0c5601a431c88f303de099c3ce87f708960e7c4d783a513d61e548e6937512fe45c430386df00ce05ac299850d142a14647aa9155230d05ae03580650c56271c03488f304ce1e743fb844908f61e548e6937512fe1dac3cf868f25f227640b59393142a1b1c366416b80ce019403488d5011e05ac02585551fe54e86218842f095e0e1426d521791da07bc50d424f886210bc0188391242e093a9cfc01b003a092c05c842ea73b1b7436886f30df219ec18e851ca72f19a42875395829e147a9c9c6df0dba4e3e0a793798a3a1a0c193537580ce01a483952f98dba1b4497c5371814a029c1258031085d415e51c905712554d9e23b82b30175415e3479056a19311cc7e950578d8a18ac51490c920ad4d7e33e8320a68707bc13349d9938e1b74315806b00ca01a450e863911da286c0f782670f321e543ce916722e21fdc2258395074a27649a184db01f20bb29a1c06700d61274257850f140d4be6275856aa5d721bc3555289829e411a920c2672482415a906c34f0de947e62f481e90c6a4b2a8f8c2a9042546f641b8782a34300b400c81f6a2a7073410851498d021772874d1a100c1438e84a8138a1bf11c4159861d0ca128460e18a10a1b31bfc37b50d7809e045285ec3a525ed3d4e7428d3f0c66335a742c62f0c5a334273ace751d0a3d4a84bc52b09ad42361f78e129df70c9c13591529db73b6c77d4c9f994a4be464f4eab81ea3aaa828c26b2419411e257851ca01f0de421b841e9eaf171c7ab41f580a607d41388275068612427e7c1a325b53f2e2e48212948f011c1f9859d075529167e58a4503d6291a7e5c1e703d2293a7e2c241050d3ed61998fb18e020dba7ccc06701c206548d34f4f8c6616827a0c6970af2275c3554f3f85a6445279ec49708213a060b38e809e57028400a808a9e4b128425f4f13a5d61572780c5610ba13b0e28c81568acf12641a1c5670ad21b8a0e3d3930686071c85e83e524020fc41f783eb07ca42648734eb7922a0f0c4914e7582ce058473a41c7838e03e44ed4eb386c6157441787d09d3f067427181209d03097403c4e139c260fd41fb90ee9c27437c1fc90e290b309e4761473787ee384a1a1c1c700b6016474f8fbd1f4e3acc7da8343271a09ec42c434380b601647d380371d0202fc1a187370e6601e41298ec310b308647cc47378686016c02b8f1301ba01647d3803707ca1d2c8dd81051daa12ec7e2935f09023f2c1fa8fce8687016c74080571e26037402c8fa7006e)) (q (ReplayFast.packedGroup 6 0x5074346822f29ca2e52117c4a10d1a1b1ca6286fd1ac6178ca0e950d2a221074117884f22361f3429992f9285a0ce41aa865106c211ac2aa90f4845f1a34a898bb1045e31b2a89c68d273a2aeaa88d41d15ba4e744318bc92a1f459ca46550d8d8e2d845c7950b8d1a0e94a27524385a6129c921550998b62ce455895078d164e72a82cc51155e4e7459b550381c60f8a9fcc68b27f153ae8b8884729d544e689c908c849f14a40a7824f0a3d51163629444a0271a648095501816e124a5b8c4fd169253845b8481d90362074437884d0d56197430754ff88ee1542763c7011d8d53f635386f4a9f711bc21854f9a2e2142a8c1d1831e4953de40d88071e4953d689990911ac553cea468acca9e314cca77c33927dd53b60268186a9d71074883850d0cd214cc30694e98c7a50b2a65cad3291a2f1a829ccc120a6324c3e6882b0906155c29993ef0672532aa73c41d0d1e1b1443e884710fe207c36687ab0afa4efc306863d285a286c29983390a124474336825505cd539636687ab161252345fe5493805a00c425c5169a2d2053ca49537996d62c5436292f4a2d30d3c8b449af909e20ac0a78529065e155c299818526f226bc28f54e388de10ba9c2c699270a4562a70c39d22b1537e0a78529065e4e9c07c81828e2333ec3888bd6a9bb53049f58b70a9b74bd459154d98c7a1bcaa6bd2f51641529e16991788b0b073ca5345838a661bda09fc68f0d8e218c8b3942500860b4c43f881f1e7e1614363911b10aa441c0cc858301be04faa5ac509296a143aa6ac4a1083a534e1ce8483097e11143fac7f510111c46362948a86d71a3c36687ab22f20b9c0f182590c22037c947836a827f04fc3aa8710a2bb457435754d18942142aa67c4a1220d533600d80310765414e402884f0d8e199436294cd097d347636386c51a39198684787ab05ce199c3309052a99b33041ce8c9299cb1b1c3628ce4a9970b041af54c9a9620c82a63c10f09ea491496e8132a9271a8c1a794a1143611dc2a880a9292520a68c885351051531621894c388de11c4a1654b5827652d2a60c6c70d8a2e02a5fc69b0d322c5aa5ec69b0d5952ee2f68b92a9731a248ea54b786460c9403894b0a96b14cca0354b380de01c419249ad838e26b2a58c2df05c200caa57c06f00da061aa56c6af175b1a6c34c8baca2d30c9419180710cfa45a28bcc68f22f1501ea0394a0a9570d3c1b754a98d8e1b14694508f90ee423aa53c2a70495524e0d29492a2d31c041a79169064a529615986f4a9471b4437a54a18e020d3c37b4e618a5e39828bec13b22f9507e29a882921f95076a0e941ea93f120c64a549da83e18bc661549b8a5e043c27984dca933043c0c4548f893a19b4a47549783ce0b9aa4ac475228d524e05a81ab22d1524607c8e7ca91f4f9c26d547d83c2472a730c4f528f91e2e347886310ca459c3c582eb04ce01d4730548d83ce5092a45c69b27fd51063639440a8f31f341b1416f835e51e40b74cd989ea3362a44c25d05d9521e2738813103550b637e942ca87334fc2f88ca8a6e30cac9b887012871521634c93fea74f4e9c32d86671cf94da6886886d0cd64da2a41c66126c552060248086a8ff18cc43f542183de5082a3ec10f09b951ee07c84f5255d51e634787690eda459c366866705d151ce31a9472a8ef129c284546783de519aa3ac10f09b551ce0f79454a8e3162c342546f864e0c8c158824aa74f1a249d3546d8d12414aa35c4830aad4966192822b24b11ab634486aca8d31a04190449b89361abaa33c86328b7459c41c82eb28b6169aa32c1e927f1518e29384af09aa4abc1c2946180a20ed2a2fc0f91cdd517603b9022a74f4ffc4318661274d516e1ca80f909b5516627984d6a8af149c2578053009e136aa2ac68f284133c63478cf1273a2b8aa24d1672849442e570862d28911c7638e86aa92bb18b4885895c99c3129c6704fed92ba20f67f6883ca8a71284683c49f1a0d51460bc828ca89f44e44ae543d8f5650f2a26c3a3097d512e3469116a89315eca23c1eb0b455116318887ea88704ec1158326a883128499151eb85a6217c8f5543f874a4a92a1ec66105cd50ee2f1939d83de4fe29c9c6710ce6175a281c68f0a05093e36e9393049e11c49ce5439869e4d7a262d349098916de1e185eb0b6d50de0a883570a3a19ec37b53cb893e4f2a2dbc6af10e621142db543585a61a7c38c4b1f8d2e2c7a8c5c339231550ce74482eca8634f2c73753238d1a4c8aa17c1ef26d74dac8815423865e053ca11542d8d461bcaa15d3630b4d50a631e860ca84f07bca12c2d305cd4e3e294832f271d28ee1c88a3a9dcb3b94366541d8c5a5072a11c51d0cea1b8aa10d2b50d99507ea0f86350c662b6aa0fcb030c6e333aa0ec6310c5e2b62a0dc67b0a39506643f87f70895505e07f93cca82b06bc91c5411907a20fc3d5880b28220baaa09c2bb050d26de2f289b6a79b25449e654118cda130aa07c62f0c5a334aa06c7ad05e9502e25b81530a3950260f592caa80f19f4755540588ca10baa01c7a90f56202c366866509854eae07f93aaa80318cc7a05217a42e130a9ffc68f20a54efe31793bea5674acc26253fd871611b4217535fa6be1bda88ac2d3094e44529fdc30102614fe6362857b0c5a4fde89c85a2a6d70b4c9b549e78d8a15ec31689e6a7eb) (q (ReplayFast.packedGroup 6 0x1c4631a862d161518c65e687110c622c0c362868917aa2baa318cbcd0e2218c25ead41d27d518c669f86890d8a18c497a8b1d290a2f725e6c7111783004c6a14bbf8e72121a5ddc68b0cc2213ca20859d278d2ede31a868b29ba2ea60f7866097032e64a138c0096fb1f5439745df9076177a5bcc64d08f12dc69f9860e8b271a2c169871910ba164c43582e70b3a1aaa5b5c69b23d50e86a54868b16c615ec1d08d2896c7218c43f8855103e46445f54aff95fe50bc5f64711a83a1a2c3888b6316d619840f789b127d62bba5b5c71116c61a2c00994c125a647525b1d4df172a1b1456dc68b29b51c460098d4900261c445b1868b0d8a15ec431916710722dac0f78af115b62aa25b5c0130e224234a128bd096c72de45cb849f0d8a4c8c5acc3a516c51c460098cff283a1a2c388937886d72ffc5548be506d62faa5a8d4f90f412cf61d283a318fd2cee1ce91590fea113259acb35160112b62568d62955b41d4222413f8d8a0b4c8bc84a70d4204fa009c0131a5e004c69b8013155a2c042bd86c5166b1a2c5f78d1f171634240f782d3094e1a84941942495eb1bf497c824f0aa11e2e0f782d30f15215616986a110a92b6e16986a127c92b6609d818295970e542d34ac1821e13d426b460f8af6183a4f3c1eb13cd2afe98b946e957b1b14a27479f83de4d6c133879f107d279ea128e891da126c636386c515ed26be9b18ed093571b1c3628d268fef1b1c3628d2088930acc50d43a1a22e46421cbc2030b710dae8c8881f2889093e37e8a1b08ee4be2117c46f0aa107b64f0860c80270cbc8b4801283c753dca684013845e507400981e303da2e346678b0317ea3284679848305a614bc2a086c71a42053c25790570a4214cc2a693a10aae03e499741ed83c6004c117832f0d221b144d5941d0dfa093c34789b109060dac0f6941d135e338a1b5c68f0d8a120c43f87f710fa1074a7584450892019c1ca83a1072e39843628ae117a60b4c1b549b18d1e507456c424f8d8a26ac5b3852f1362093c5be49b196ba120c20e941f16e926aea0e8b4d158e2efc2a0c68f16a112b617385e31d81093e0a784af0a4213d4a3141e3802608bca0e86910dfa1aa419781e3049e12b44d885410cc6199c4d5839f13ce2ab637e8691065e2cf24f3caf7138307bca1549ab99663304297814f095e148466c94628a831a2c43f88630fee459c41c854109060e7c222841b13562bdc4138ae493631bf43488ac0895b1a2c36384ad10fa218c8b8916710721504241839f11de01d44d58ae50a5e043c5768187027646424d5c1ef26b650942f1898117a9150656d9427179912b6a638b6a849f1a2c1978c87159614bc36386e31926093c0a784af08ff1534290810f2741078e3458013045e507436281e30a8212b4241839f1356218c41c8f5503de26bc23f8ade9357120c362868b10c620e44d7847f16c9209e297814f26891506117801303c61b14345941d065e218c8b388390a82209c0a7852908fe53d4a1d8abe904f2eeca138ac28a831b143458863107211fc5a241e38d8a1a2ca0e81e3095a120c1cf841d228112b6362868b10c6459c41c847f16ae2f14a138ad088ff13d473093df1ac5078e0f186c50d1650740af830310fa218c423916725522af420e94eb23ca279c31e829f285a14cc88d84ad109e20ac2ab8f09019e11fc0d691a883c7507419781e3104e15024c0c4f51ac5209e362868b283a21fc43187f722ce209c241839f083a1112413caaf284e2eaa2a0c6fd0d222ce40f6c52f1381078e2bd86c50d160cbc61f8b35187a2ab45d4852f03de0b4c4318c6d0d06516a009c22f283a1a4437e832f1302004c6678ca1073a510459e8d208027260459d868d283a1a4437e832f02be0c0c36289ab16b22dc459e868d10c6459c43f880b0fee213c4158a0b17ce2bd465f82d3284a120c1ce82e903da078c7898557264626c48ac80fd035a116c2a084a3104e004a5b8d41d16fa2d7424189ae96b350745a68ac716a22efa4d5c6c50d1a12844d594d516ba2b665e48ad916a3543c43149ab8d8a2d3463d89ab177e1074169911b10fa45e42998847027e50b432e942896771a34a0e8c6f21ea310c36289af18c92606a0e86910dfa0cbc5db8b3b13022cf4346905315ed2b061978b3d170126065db868d0d8a2b045a884831302218c4d78839211a07bc57c498196a2120c362868d10fe218c4d7880b10722dc44c085e31ac52d461d186c50d1a218c9919167093e532c5ac4ac18d8a1a34431916710722af484683a52646127c5a381ef15812cee348941d176e1bf41978b3b18ce2cf629489c096771a343628bc107462d4459d910b065e2ad40a7852929ea31045594b3b865e2cf40a7852929ea2cec620c5e3093e3fb25a8c32f2a0a2d446264bc1865e2cd45568c41273a2d460a785290bc653d2565cbc1159650845a84bb7a2721b1c346886322ce2af41d29440957b2af45db9427168544e61d194409887314462194d518dd442e0f79138a1eb3144678c483188531b6345841d0d8e21f48f2944329d508be19791690d221bf419784fd1ac6178c2fc863b0dc614bc294822f1a4e31b45b28adf2a0e338a636c68d283a1b1463695111a461b14a854c6d96fa519454a422f9ac6178c1178cfb0d8e5074a848b6d0d1e33c4a88886329ce20e4885422f8d8e) (ReplayFast.packedGroup 6 0x4aec1ca891ea8cb1a24436886b10ea201441791590ab200ec06380610e4a1c2416d85810e313e9e47b86a70406248a770c05b00b204bc7708fa701fe0404a27c0c70366474403050e787d6439aa24c6a3147d51162979162a88702cc050805b092e105a4e8c0af00422744371833302a9247ea00891ea6534ca4355543b89c62182a17c2d906760bd2a15c1e104560a1aa14c86d100a456283dc32d20f542e6740824128d13a0631c90b899c317546704349807a3a020cbc19706914d16380934495d318b45744aed8a522bb2560c52f1581183e316860ea8431c1c4a546598c3a19627e2c32d1f89503e20291609f6703047d952f98dfa4be20a6c52902994aee29392baa7e31a3c9f841f5881607d279fc68f1e7d41ae0c7910a9e530fd401d806090c341ac1f7914310c200440018f2884c7503c130c6cb04c2098ca3c540f909e218c3e6916729120d8a959c68d25654fce16282c301754d8e37f852526c54f962c49146a5f31a8c37982b925f14f7e353864f0de94f4e78a86f8a78f03fc3da430d8dfe0c329d9c05107654e962a585708c631bd41598631064a03cc0ab509789de425a9cec35306a202ea486c6ff06a21bd4156890ca6f313bc2b753638a8a15c29a2c32b29554cbe0d78558a62f503c6a4530d81064eca97ac06f00e61482954c67b0cfa03da941d1ad0e4d490e1998f80a3d712bc25991949e2714bc7898032a0c700cc0a594b6a037406c10c9062a3cb043c277856f02fe36a426b51d584aa0d7a8d4c06f00e20c9a8d1c6d5031144f60868054888b120ca6984450cca44f288ac07322292e360d58322829b05345c6517d854e0ab43115169814654028a0c0b52345378e0208de2a273068c8ca50aba0c2086c8555115870a00ca885c0dd0241441e1588250a1eb1824119508d872210b2844c4ef09b9421629794748f4b1e94173507da10a086c81e45058f6e217c282830aa0a71a3c9d2502f856a083a7aac4e32619341e29484b7029a341ca7185209a0f14a45f3851d085e053489d4ce98e22341c6744f3782921472789c10b065e052c0c14ed1806e018263dcc7b1e6e3f7a756c1e7045135060f391dc9a6b01349324c7b844231ea694c21f044e40ba670c2b7041d3366241855c9927422410d9040990f1a3c83e4c7b9e6e409a636c2e3245d319e29693e0988703a40758684988313f435e4c3f8a5e06225ffc227043e409a5f3c5290a352f861c28bcd88e210b25e0c6bb21652ede1018d349753020c0c24b978176020c4ff4b8d896e14725c4c10703052dee19d92aa8f232d842418b52869b14b43c8434b86960d325b9c14706492cd631c852d134d2c8619a8083058a0a2a58dc4b5085d2c2e15686f495ff11cc20b4af389422a7a578d39905cd2bb60a7852095d315ec30645e78bce351a56dc4a127a52b2e34c86ac93c30e944f04abfa68e3c92554c54524352a9658681ef17312a86756900a953f53e443e4a998d4a1c0c27b8a938bf21af24f0c3a3190123b63d4880b22b11c462508ce08c630d54a52832086d714bc26b413f93c2441a009c013027e0dac6a08b0317ea2e3423fc1e726d50daea0e836b0d8a04fc68783a18d124faa1b5cbc1027f004c1d0813f17122bfc69c413f86d62bb423f862d07420c0c476863115422bcc09f8ae88c6350bc5f7436b86d60e84576847f05a22c6c34d8b7b0af61b1434586af10da217c2538b7288ff004c69d83a186d62a4c318847f07421c44168941d0d16423c3d582e703de26c455247118a5e0b44341814f243614842378abf01f239f434c869b17c10e8623f8a9300262c2c1b587110c6214bc3418aed29520e8223fca9306d62a6431a8013172e2c8431886830d1611fca6092f4952718c42978aed155215ec31686c506d60b443418a9315962cd454f4a938c622bb4554832f15b62a4c54a4adb95da2aa456d8bb695d718344f0850c9553004c575857b0c5a1b141b5868b17522aa457886a1179a445457d4bcd8c6214bc168868320ae053c290854d157e03e48bc4ba995d618c4297857b0c5a1b141b582d10d062cd6345946695db0dac341863108ff14bc82b814f08fd2afe29793a086d70dac55f8d3695af520c2d1413f82be04fc56b4abf8af61b143188be706d62cd22c9c69b0b250dae5ff8bcd157e2bb41b54aa5a9162a92576c6c717522bb4a0e948497531a2c31a8ba897ff2f3455f836b0c5a2a7c3168bec953f1b1ca42948b153d2fb63458ba897d72b648c84bcd957e0dac3458bcd153218d436394d6979b2afc56d836a952714bc5498b81a2fa404a56dc62d0d8e2b6a2efc5df0b452afe55f863106d62f9ca4e8aca96c74d8c7aa4acb97b62edc4d893fe957f18c45f38b8287431a2c0f783a110c51e2e29994d8874320e48b382ed05ce03e43358acb09b50dae55f801315d60dac09d878a86d71b1c28087110d160e841b581ef15e2129c5b143a18e2219a42bd83a11a310dae36385010e221a2c431944906d51e2e0098abf15d61b1c318852f0e221a2c197832704561e2c2bd8b8103de2aa49218af08f171c44585878b17fd2e0657586c700261c44345886322ce2e04a128aa897031a2c431916717012afe55f814f17992afe3188013157e34aa5f3c14f157f0cbc1918693095e415c3778abe97b71a6434d8bda97ab45c42864bcd802634aa575c0131731))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c0e38689128214e449c88a10e9a486c3058931127a223c36482d51b9a477419e9073093e03f4080873f0382217c2bf870e82d3137c0b489288e9b1a9c4a941698d2a287c35788770fa60d8c43a882f0aba03441b08297033e115433d853310da1d9c3db85b910621c9428e813b038e1d34469902302d200f4030474d8d2a1abc43b87d306c214cc33d921b12b20cec4be45b9a08a22322adc05b00ae3cc427190ac89bf287c34a86af10ea20bc2dc932f140221ac407886d0f46071c354805709be4e7c49c82d3284a39f407c84ab0ab61d3425d84ff0265156e43b87d310ea20bc0d8855b01a20d8a255c0dd095613a23a6c043038e04143a6872b00c1137e50f86950d5e21d441785b9265e28044368805010e19ec471889b09be26e448744df8d52137a471ca1f0d2a28042dc867b010e1abc43a882f265e182c44788cd81f21aa444bc05727f5223e357886d100a4b2473e82d31279182e02b84f305e6228409982d3292116e650080870d2a015c47f8935130a0b4c2dc898709e6463c73e45b98d521abc436880509bf015c964838181f24fea179c52f2309071630e842e810f0e0417994490ce2287c05980af0e02021c2a886ef038a137c2dc86950d5e21d441780a1002a02242ac895905a639f430588d28b73144c4e844df8dbe1c0404386ef28920bcc05780b30aa207141b884df0c724e3226fc6df0dba19f433d80b3016202bc0128021004610bc29081550642092c1378370838b19c419987010a521b8c34a86af10da1e8c33e867b038a2bb44be862b0d124c7a0e2c529066602cc0508025002a1464755897d0f6a03e40c393890115021e34a9449143e0bcc35386af10da1edc38083810ce219ec26f8087038a14a45f3851d13a204ec44786f9067237344be41c5810e19ec05780a1004200540aa851d0a461b74370852701121a5435386af10da20140e2894111f6228478c893c838b0b4c0108015022a1c0402b936b1cfa078409881e7038a0a3c146836721be1be20e2c8e301fe225a043c6950d5e21b440c80a1002a16e41988333010e07144a0894712622284462c13d232107160e386950d5e21d441785590aae033c0578021232a21ac407835b05a64dac73e8043038a0ce40c8860b118a22fc25384e905e22422305c05900ae05840b38926838b1a5435386af10d61eb443a882f10da23342ab80cf038916e634a86a70d5e21d4417886b0f5a21b434485b906721bb42ab8559019e23340e286c710321edc34a8679128224c425390fd05aa3ba442f841b0c1608ac3148954838b1b1c40787ad10321edc3d1868905a60bd417b820313fa25ec25390fd23221ed48ee8ee909ce07141bf845900860a6c7cc48cd928e45dc50645b9815e00848ca80571e161c0434a86a70d5e21d4417886d100a1e8c1ad85b90aae156406781c7140223344bd893112d6080c9648101121123360e386950d921ed48ee946d00862424466859f129d242602c8f6300c2058490345b980ae1abc43687a306de071c2dc813309e625944d491dc919b4d348ac93588b73016402b80f9025e1ed48308f4721ba0bc449844df8e021a9c195834f26be1be41a7832b0e0202cc05880a106e208b4120865087030bcc50f944912120e0434a86a70d5e21b440287a309be14d429986890b72254c50688cd12f6282436491dd13c62dac8ac85991445233635389530cf6249490d8527119a278c481c0ff1cdd16e634a86af10e6211443684df09c614d4380819d0a661a242dc89031346282449e896b05a61b2442f857913b9282633d80af00ae0084293851d02aa043c09984db09e642624d1c6951d6e1b2416a885f0af22822481c1c70cf602bc01094071206055c4d189d3137314bc087945892071c041a786f90c7a1a9c34a89250a4e4d6448149258cf622469b8851a8b73201496480ff0b722492446c88d26ea486c44849258ce219ec4a388a10a52486c19986e3126218ac49245b9838e0d6c02d80591de6080c770904e87031c0435386950cf627f44a082d30d5e21b4439886b0f46201442287ad133e27340e3894113fa0674299934d0bda0bd419c86f90c7a16f42dc845f0cd20e0426083cd228a442a4cfc1c7133e13cc4dc8fa728be13627d3c395280227e275bc9710a6a25d26e6c2d50615249636483a0924713cc957490985e6512434a86a7121225044fe82d3269a17b499982f892131a9c17994490d2a24244a982d31df221b443587a30f5a0be410c82e69213512417986950d5e21ac3d6895905a6080c17c48fb8e0219c433d866705aa24c4195921b11420e8431586e30a4e4ebc49e488f816602c4309865085e7245444794490a661c0434a86af10e621ac42287ad11f63e9c47b86a712461a5417c82f30cd60ce437c863d0bda16e247dc6950d4e248c47b853309c6080c357886b0f5a21cc422890906720d3c47d891f85b20bd2484c7010df218f4481c5ed0b79223ea2489150d2a016c02c8fa7111e413c9cf8ef909e621ac487880f093e139a447d4491f4e23dc48a86950d5e21ac3d6888f0cda138417c488f8d2a512450f89150d4e248c47b8eb712061abc435880f07923e9c380888f0cf219f4050805909d2046c484890f28ca1b243628dcd11f6249437586ef06560c8474092fd06e12426a2486a712463e9c05980af00b213cc83085511212) (ReplayFast.packedGroup 6 0x5966c1896f02c2059473d45ef919e17bc4595467815602a40028358a29319f48a4546582c606d2a2fc07100de496a93ac07100de49d292dc32b064921ee43d925b1cd944be3538587225d51661668284a89300c401782e2a82718bc362868f094e107442a884b0c195006362862f109d279e31689e6a76b1a9ca3853af851a0a3c9da9250a73f17c434c895ca13317cc84c52b5866a4ad29cac241065a3f1416bc28d01a6022207dc2d701f60ba29c4d3891c552d665ac8b6ea71b11c428d538987de38829bbc6770db600a4038801700da46a48378004a6d3032c0648de6a6b349342ec509d88de11dc3104f1d8d364c84a124b879e3a1cb254bcb8703d22a5a1dbc053213a0eda57ec1eb03ce2bf29a9c66b05cd4d361b88300a6671a4430252b5a7e60dc292ed25d0b654a9606a899ea2d718d48b552a38af24cf294cc0cb1e512af63168abca52b33d42f28cf8a507062454448ef8c6623ba903c5f31a1d478e3ab82f10f8e0d1a575c62f083a2baa8cfc6390b0e188a1cbc69f072d3ab68f18eaca327161c3238622a3230cec87f835f0456504a8c7c6c9223946363498335046d46161c88515086945ae0f7890897832f04872515fa54a4e528a2c23d229d44be32385d6a217006c94c50e38d921ab286ec2b51d4942660f58908a0e7191ca16506188ee11bc7d44b8d834a2e32818c6a70c8e176248fc203123d3ffe818821b04323ffa818cfeb044240c27dcc0cb018e3ee2827c0c905261d02824c6dd0dbe0612823c0310052008c00d832f2991408e0e68f0e9f7f1a4c29386e29f4f50b484f8a1a9f331a6429a915e80f3059c01e80c100f218dc4494f638dba1b841454f478096499279ac05109a93c668ac849f22d53c5e25393529e1718e4120832506421a040798ff10c4d3ba607380eb0a393b8629784da9daf064406787449d9f194423b86f69d9b0acc1284ec58d3e080ca174723a1fe0cec3914eb78e024e7437b4e7d873e3d3a649c68d109d25be6498e4691fb23f44b74d979cb23b340b18ed699273b140b18ece97ff31b45ff4aa383ce07a45c84a8b95162c740f38aa2951707ac0f48a8a98db17b42f98d3c97ff350c2f48d4696d717d46a148eb91d602ea5b1c03900c12bb62ba80d70ade11a424a4ad7806a01e251ac0e1024128b689a8f0e944703840a04a0d86660612504d3190491280623785191d9127f634c85f70d564634a4b49f988de3b224f1c18f289d2746280815693674c648ad49a98d5218124d1c1370352438a4cfc4650929266e14b919e87b70ff41ed499586fe11641e7498f806a01824c5c69b0d322ee24c3c0a3016e12524c2c7070a5613bc2b7813309ae06a450149658a5625924bec02f00320ed2185c2d9061525ee0d2815492cb13bc2ba496180d2019c7344955806200bc63649538e0615d24a7c1d5055e46c249cc46d07160f8a49ac40d225d249e95188aa924b14942a2851c92470adc10949099212197456b4909a6d21aaa47fc5350ab123ee3478b6a91c7114424448d380a607e2466c67f0a3a14841c994e291570bd417c819b02412286237842c913710ac28d489785b2408c19d8765239a0c2a44ac0532229223e29994ef06c122365ff8c929113141c7af48698b6a16bc860485da3260842337c5cf1fc5182e01b80df02c2031c0a0928300c116e61f18031042116ce22c837f0799093606f818d02810776126824903ba18822c1c0ed1fe1156e0ce92948a7b224c7df886889bf158489343cb81aa1194044801d08590f262939046870313f48944207a7961ed2102c3390b05078e0f58b62838f031c434803721d105a62c38e80810f1a0c1914047810e05a426f888927da24bc2dc8381111219ec34a8a1f038e1a9c51a89b312be0b4c29e89ef093e0f241e588950ab64ddc0d681b10c161ebc408882b0aae22340f184e90236011a0f1c88912be225434a867d285e0bd44c18339067e0cbc3a6883106462864392813b1e52078a023c2d3040e08142d991a70cde217402392b48e9b19f433d874c911b19f433d86c70d9228644c1874d829e486c19790488c170b4c02b87a3100a5094174915901f204c4099860b109e1b1c3648a19130614a40a7832f2121182e2cf8a2c8ab7156441588330f461f4ca12822106c514f64448a1f00b2015c27982f326ee3c5c2ac8fad1b2e138429e882a870305a426f8889010e26cc33d855b02d2137c444892f12be0b4c04385b90d2a015c4f7849f09ce20443d1838105d116e60b484df1112281226fc16909be1a8c50244df8d4605a404386a7146a19ec18084de8ab7287c02d84f305e64ddc7e844df92be287c29a8a190a6602c4057805b00b2015c26f8f35206e0bc42ad835924364ddc7de44df80b2015c27182031e45071e351899a82d3021c0b488ff09be14cc34a867b038e262c49a89850d5e21b440282d326d639f407c85b91246261a2dcc0ff22b222ac90d89610d920e842cf8994838f287c4c78535131505a626f8a1f0d2a19ec49486af10da1e8c40286a702d21b1c29a93ff128227f4a12899f139a3c942cf89f882d305a449486950d52021c4a382d31cfa03e444b4169810e05a429385290d52008400a8115112d05a650f84df12521a54043867b0a66147409d8169032606c40d781c705a6233473e41c7943e19ec29986950d5e21b43b387b70b72)) (q (ReplayFast.packedGroup 6 0x43a476a43c583b2391c1e287c7843e39721e2ce430246395c06581971ca6076472380b70f8e397c2e38fe31ca2532c150829b1c9e39240d590df1cb63ca477e8555078953564008486a99702dc0cb8e530f8e397c2e38fe31ca2048c72b80cb0316527639f92ad8e523ca23e3c1231cae032c0cb8e5303b2391c0c580b705461cfc3948f291ca2069e1c192ac832f048c72b81d91c8e062c22987c71c7e069c0d081a91c9e390472d8e430542019c2aa80cf0e7e1d0441887df0f8a1fe41f78487293a3964a658e5f29aa16ac2d88e5d081a394477e90df0406065aa6ac3cf043e0ddc72e840d1ca1532e0918e5707de076472387c71c7e390c067845303423904033818b034e393c150873f0e521f7c2da91b7a36e0182a4ec1d91c8e396410f8e4d24023972973c3e71bc11f1e0918e5708a60764723818b1c86033c3e384e31cb606ac0d28e4f1c824b9c15082f129391f1e0918e571c86159e22980cf10c1048e0ec8e470246393c726848106d3086c7254123a99639740ec8e47031602dc05180b50542048c71f81a10352390472d8e4300ce031c2b38e4b0f8e53543b78368a9ab062c98588311caa118c22f8e5f1ca610141c58f568f8f0d6c75c456783b2126610d8e4686d306e42a98499081e3962091c1d91c8e0bc40c580b7014602d46a887c7068a048c72081a50436396c10c8e4b09c63934722875106d23964729827d0806159a3e3c1d91c8e0bc4150818b016a1d5c3e3821b1c963ae41ad8346a9a73f4c72854d1a6320942a65c1d9043e391aa52c4031cb148b62308e5e83b3028c05a91b1039a39141108e4b059a39341108e4b06ce076472144c78806422a0cbc1971c9107669168e5d018e393c0c580b51aa2466c8d8894f0426391400d803103b2075c72485ab0b9e17342e486851ca6397c23094191ea21ca47288b6307ca396426383b2a93b019c389548984d60b2a916d22d044a0734722411983aa392403481cd1c8a38fca4482b509c6396c0d581bd0b563544a4e94a52996395408c8e5701ae088472554cb814e07540eb858b00624ed48c2c51505f64612a52ce451c7e138c72d81bd0052008c05d846908de395c72a811986fe00e491d871b0fba0464386549d839a3914a5280311cea5274729548983aa39240e68e45006200a4011829f1cbe52247db8e5b09c6394ca63c5d51ce9522614f8e5f0526392ca529488a983069c09354b788de396aa55c45106f2108298ac009023d4a9e2d582af1c920aa472582b71cbe0a4491f93148017002400592a6824b08243bf8124a94b1724a3a549d89c652463788e5aa913035c72b94910432391c05294891ca6527410754899c86063c03480d71cae02f41f7886109c62d8c72d87250e5220c4a0c829f2912393aa4ec031014e0f8aa48c45108a6395449c8e52a9131bc472f548584d60b22a41c191052e20c2a0cc069053a1cfa970d22f25c1214e2e88ff2833306740cc941887a707540e6832d051a18e436e81d7229e0a14724820b0b5600c4016802900b206240ab850110a6395c06b9263280a23ac72d8e5508d6049c72f8e3f0c12138c1e9485383aa00b472182531c920c0c0de8453019e520c72f829f10a5520e0ea81cd050a39147e59475844a39726a7c3671c99214e03491fd238e482c0c787e9824e38fa320c0d1091514ee10d8e47039a03443f487f910a61f7c23083ef091614ec2d582108a770fbc230885b24760f443208e550a76353c72d54719c924b647205419a8e238fa6a7c4532832214c3ef83cf06ee353c72854198532114c3214d4f93f2146472081950e1751d471f4641801a0a6406884530e8a1c2c3e48d4f0c81354e1108e449a9f0dfc1bb8d4f1aa618bca0c54799c9a04b472c54759c860634a38d2dd1c8151be9198dcca53f09ec69a45c58b8a4a7a91ac4011ead480e19a8083031145be26b82f3257d45261f583ef21c930ae3628c2a92df0cb44b74337866e1b8a79bc5291e6d402625381ec98571b1c3648c2a9dfb402477e843d1cad402622084371ca9338623a8ce10baa00c41f14fffa46a216a7eec0bf24053e8602481149cff10dc47186090ff61fac2104e7b80a20452471c43711c539d623a83e29c271a441808dfe9b2f46e49c1801180220f326c1cd83200a08648204d83843e08947ef4a4389f61af24b7d14f03460c824abcf211fd60bc480448fd843e3e42467c0f302a922ce4678ffe84cf18dc13343f387e643b200fc957003d0ca6039807100de0c9419486e10d061482457c0ff22f122a6881916f21fd229673a8d96913f01b4038924a83db107431781ed0a11226633f8626803f290c056802b003e451c361c5e30bdf13f46b1444d8c721b0a163c02b07c507c633e86810bad059603b844c800b0cc419580048153178c1f88e12803f290c73d88990bc6087c11382251ac6059405580a906b2007c056809f11d601b403784f5025e05fc0f888af115222945bd889e83e301b403788b31cfe360c4b7830511f9059637e85e31ac61a8c10f8e7b003e02a4056809f015623ac44c806d00e201bc620812f02fe07c48a7914902ca17ba0f8c0ab013e005c01482c703e2233a73dc01f015202b404f80ab11d622642f180ab013e0b3444648998bc639ec1b2889905f939ee1a7945e919f087c11382251fb922ce036807100de3d7474881631f41) (q (ReplayFast.packedGroup 6 0x66c953419d824a390404a8e530a0214644408e54804f00840138123017a032c05d84691cad002e0058e471cda392c06494791c7e06740168211254e46c2005d4791c7e002c17883cd1c9d002e10d8e4b012a394c1888e5f0b6a0da4a3c8e3f033a138c04c80db0ec6002c8e743cd9c86086c72580951ca6049472094791c7e026406d8e4d06ce4b647248069018e067427191b886d3025472994791c7e036c15382ab1c92393c178877f0ab50c4610d8e4b28f238fc0ce80951ca6138c04c80db055a0c448dc8145824a3904017802d00d201ac72481451ca906fe30e8ecc828b11c430e825102a610d2092c125028a392a092c1251cbe06fc72394791c7e065403380951ca6026406d8021004e048c156831106d202ec06b8e5708a63d5438987571cb50da60928e5f28f238fc0ca8067012a394c04c844f08e211dc23587451caa396c72b87e306fe138c1f783cc828b06fc24c4125837e391ca3c8e3f06d2049472580c90e1e0bc44438e4e824b0da405c80951ca606fc72394791c7e065406d8123054e0aac7248e4f03860c14178812522a21c3c72d8e590ef6032c8d68e571e0205121b4c0951ca606fc72385b528f238fc06d8021004e048c1b480bd019603243b180bb1cae392c178846908ca393c7268e5b1caa0d9c943887a86d306fc723836928f238fc0df8e470e1e39341788e4f012a394c23081950132019c3a287e30e86209490591ad0b6a036c017812306ce0d641818645028a181c28082cd1d72029c72b84351dab48ec72a470f812a1c3c7294763812a394ca3c8e3f01b600840138123017a032c05d8e5708d2119472d8fc71ca906fe0df85c3805a08420f8c4690ac215420dfc02d236616ac72781bf1cba170c2e481f08e1f1184a3c8e3f00ce06541fec0db01321c4a0f8c0951ca6397c23094791c7e0654033809901b600bc0168e6d1c9603248d8894f24161d0c05c8e49235a209418281450a020bec21a870e837f51e404a813b0bc606fc15b820c837f4aa40f885d70cfe03da04ad4791c7e5364a3c8e3f012a1d8c7238e4d05e2393c0df83fd0b56026401780190042009c0918d51110e086c725886706ce395c1ac80cb0d4e52c410f82191cba39142e085c70d0a397c07a8e4100ce1d0c41286450c0e0b241968efa910f0aac1b4476387fa00b42e791e71cba1c5e1138e4a837f0254a3c8e3f0e2e395c22b84551cbe396c0df8e470eaf0bc43788e4e8e2f00bc22794a5228d19bea3c8e3f0042009c091866e87fb00bc1fe83e28cdf427c06b8e4f249a0bc472343fd88ce395c06594791c7e113c2398e5b033a02642368e5500d620c4392802f07be39641ff90e8812b02542398e5b28f238fc227819d08ce395c06580db013211b472a806b0e25025601791470eae450c39580951c8e1c5c72580c907fa395c0648f29044e39443378e5c87fb10141fe8e5d244239420dfc457037e397a38bc02d02461c5c1548ff6812b1d5c8a1872b04361d8c72580950e2d1d8e10f8e5d080a10048748e568eaf47dca3c8e3f01b6047a38bd4791c7e026406d802f110e0ab415482ab054e397c7238e4f1c92066c03487630e7e032c72b9147080a39742d78a110e2e1d5c76a477f8efe2842443d4791c7e026406d802f0042009c0918d510176219c05e8e571c86063c08f87132286019c000872b1c82018407980f507ca0fe44438e5ca3ef51e4a6c8e3e9fef534c72f85d5041d39b6154820c8ec7474c8fb8a108e1f1f0c72a43118042009c09180bd019602ec2358e56849709447fb824a81330a4401691b1013106fe01794c6813300bc00c8021004e391c15082950536393c7258e49013252c418e8311037e3bec10c8e44837f391c1508e4f0546397ca488e47053639241518e5f0c3a395430382a11c9e026418e8e410606390c04d80db005e141c736875d0ec61ca43f88423000e0dfc729949507ca1f1204cce47052a392c0918027052202641508e4f004202ec14d8e49005a456c16283588133391c1518e5f08e2395423a8e5306fe11dc72d829b1c920a5472582a11c9e026414880db005a1924125825104d60c0c18e8e451c8206fc736875d00721c3aa6ec6ed0c361a12a4ec6f30cf21882a3ac455019652723e3c03107be1f1c72394dd039a51d472247c7a9ba1f1a892c193224953762038e58a9b7101495854d9831e390aa6bc5fd17fe3972092c2a309c616d409254d388ae118422e8e571ca639540398866a997032c6a88f291ca248bc03083e507de0fe47298e5d0b9e0f7a9c1c457054a1cfa98ace4900d21c9441891db9c9e064472150f5855a476a3e2c0c700c10d1e0cc8461053e01a43e290f50b6a0d1a87ac069053e118406587450fc620c439283ef1ffd1f1606587450fc620c439283ef0b563ffa3e1c6090c890f1614f90f4813b16ac04e8347a3e2391a04ec5ab08a6032c09185b51cbe11dc15686510de2181c72781d924a202ec724806f0386027472041d98542015c71f819b05e24c941ad83470f861f148dd93150e81065e9c183cc824707640918e57032e394c05b83f529a639620ecc1231cae032c0cb8e5303b2391c1e2845708aa114472f8e5b1caa06a40d581a5071638fc7278e4105e246bc10f91431cba1cac91a90e99e5239421e2c1231cae032c0ec8e47078a019c00080091c8206840d18e3f1c9e) (ReplayFast.packedGroup 6 0x35c72b809d1c8e0bc410f82191cba0024722409d80aa392c7278095a3c2391401c800b23e251e471f80d71cae066c05e822523ce253c72e81d71c921734a0c872929950156110821b00aa39140e68e4680ab002c052821b2362391a007c1cd25c1002600488310e7e1c4c39291d30006003c7948061041239441f785ab1fc6394a004c00b01ae395ca3c8e3f017a01a40048e49023e403c8a18e510e563ca2013c0271cb5002e00584990016015414882b71cbe027472b8457012a394c1108e450a7606042d58642812b067404a85cf0bfd025604a800a833b002c02a8291055e392404e8e5700d2089c72e820d1ca606740ec420d8b9e1d5c0ff8e5a83b339440058e4d00aa0884722809d1cae0ef41bb841122a616ac42d812d0fbe083471f409d8016025404e91ff1ca506761108e4503330734971409d813a060600591531aa5027602a82b71cbe0abc7248069056a393c14880b90016082c92b8e5106ee16ac23080c90442391472692e31ca20fac1e78e590fbe04b439f819b1c7d02561138e5c80ab0254005ce4b0cde39740c0800b1c8e173c8f8400b813a395c725818100b6048c0cc800b08ae114472f8e55055a01cc05d400b83323934725818100b6048c0058e5f055a497c05d836506ce517a005ce4b00aa0674724829b013a395c06581d900d21cfc8e98a110332060402d800b02460b1c72a807301760aac1b48e4e858f392c02a819d1c920a6c04e8e570196076403487450f921f0a0ecce4d1c9642848ed4199833a39240e1829b013a395c0658e4b030202e4227847308da11d472d8e551cbe0664034874324320ff20cec2190c3d027604e8e4a830319bc0ce81811ca601540918e5703b239541a38e4900e249449268e47058e015c71f94d90e360a841e643479ca6015472b81d91caa0f141e98e4705360d1c385871a87a706040918059055223aa1e2c1d91caa394c72b83c523da391a1e2c05524761f748e381c305361c6c92f8e5f23b60f14155921c83b3394c72b845301960604005812300e6493472381d9058e3924166925f0556397c72791db2832474c8a8836985e21fa2163c123264a49420ecc181024601cc9268e471ca6114c0658055058e397c15680bb0046015c71f83471c921874128834f03b2393a1a3c453019639341b38e4f23b60bc4a0c91d314210b1e22983ef0196015415182191c8a39341b38e431c9e06442e18e49262a50643ef91b68303394c05c8181059a491c22780550cde0b1c7238e43018e067472b83471cbe11dc23883691cb639543ef806b260e0f366a78e4e868f0a8c10c8e451c9a09ac1b38e4923b60d1c38d83cc86d306742388ed51cad0b1e92386e10dba08b64a791e10519060672980b90596113c05c800b0246094c0c086df059a09bc13e8e491c8a01a40e082191c8e39341b38e430312393c0638191053a1d0c8f891e724320f4c1188368830302e41668d510302393204ec66f033901563378e5d00aa497c72f870f1c8e16d472985ab0bfe1c3c723866f1cba015492f8e5f054610142008e571ca20274091805b24a239242d589391cae115c0658e551dfa0de43048421255a1fb204ec47308da396c72a806b0ead01563878e470b5619bc72e8055045a0b2c72f80b905220aac15385b51c92394c7f18e51007602741ee83bb06ea3954163940f1cad0b1e22e80cb07ea39fa04ec66f1cba0f942028e570196115c98a87c51c8501563878e470b5619bc72e81230586067472b8717013a394c02d80551c9201a414d87571cb611cc16380ba8eaf1004728819928e901563378e5d0802016c005812304d6494402a83d50f8e44ea04ec66f033a395c2d5809d0eae535a38bc66f0586067472b85ab1cba180c38b8e53013a1d5e6a793ee8e2f19bc72e85ab0c06048c38b847329d211d472f471780b602ec01583dc8e1f16ac8f8466f843e089472391e11c89187e7258e450b870a9ca44455b85321cfa1fec2cb04a60f121e6d4b71ca90da60aa8e408623114c1f3927e841b032c15a82af056e393c7248e5f033601a49c141ff9cb237942038e5d23e21c5a0cece5d1c9a39642079200828b0e0c91a41258c720a3a08bc1932615036e08b81328133035c87a4027804e026472580591c8e02c4050844f1aa2086472282cb10b209f42b28496804f036c0918027055a498a06dc00b0052005c0158073003e395472e84591ca6171c2028f668133016424c40279c96086c7238027012b466c6a94027856e1262005c02f012a394c0928e410016113c22f84591cb6395428c842c80170834723800b1cb6025472981231cb2026406580c9004e395c72580b90ac219bc15682a70aa2397c72485b514224e040ce4099a8f238fca6c820d1c8e036c7278887013205141e68e5e8133083472383111c9a036c72781251c820264091920b238e07fc10d8e4b06ce4b641ac8e49060647f412982c886230da41fe8e5f028a0c4206dd4791c7e0834723809901b60bc41b483fd1cbe051438943fda8f238fc04c80db0e260f3604a8e53041a391c2da863d0016396c0928e41005e01a40358a311c9239542378519086a187c9ea4369841a391c0058e5b024a390404a8e53005e02e4188806900d6392472a82b30a3210d472f861f0b6a4f545184311a8f20ff471f420d841a170c1548e4b019251e471f82b51c9e)))) (q (q (ReplayFast.packedGroup 6 0x13cc8a380ad0212422c23983df292a13d4277867d0d060ef49ec86fb1376187c36886d30daa3ea426d8395009a082464d8d3b1a5e34249cf8d36841323c410483fb0d32129c29a84e7102a204c43a882d0d5651ac2f88cd087f732ec2418d0f0be20fec3f287e7106e21cc72a42099ea61b1c1048d11197a318c345848322ea062453b420999b6352429a8483041123c66568f530d8e1a24431886f0742440c5dc45e780b613cc8a380ad021211cc1ef9495211619f437d89bb0da23ea4279908b228e11cc7c880b701720f7ca4a867d0d060ef49ec89bb0da21b4c36a84db072a179a30fc0b7017202b4a5883588213042408880328bcf13d427984ef076a014c026835906320c6c5c2828d030a347c30f85e714f62bec66294a911e1179e30f8bdb0bce1abc43987e707f6413e2f88d229cdb06347364c798b0e31e2818c633287d182e0c6860a9e170cb4785501d80d2413a683c02d1a0d4056199930ca01f086c9844ff788b24dba7f6c437295539262958e489fd31c1c6a94fe38e0e4b127e3c45325cd0efe06b83be9f73161c8184fa381923ee27cfc0bf131d3e5623292b6849b058412648258dfe20927c8c52723d12586032896082bb06840ae4f6781aa3cea282c6c90a093d5629590889e534c4430241f5839e07d2318c3550c61111634684449e431a349f546118d8e1842786c32f20c526be31689ae8cc31a3c3304bbb8d8e2eea780c689211d3bf634694029df718b47f645b78d3216da76ec6a52759341e00c8d069dab14b48f24c3f821e30fa42ac68f10a91e7e31a879e9d9b18d49a14b718c5a2dc2759c54f286d3aae29494229d1f0e0c1c684da9cff07cc0fb81cf1ec52e16344868f170908de28c82368f97013c3e54e6d8182519251ac1951469397e12b8ad69cbb013472dc3850769208e159861d20b114fe29f88230edd35468a48d5121c139669b090ba8ad714ac27687030ad50ad615a82129caf0e948af49458d12218c35688390cba251272ad3dd12891426250887f2882207c3ab85089ca720dc34489450c66198c4274e51a77a1ac2407c1af1d651d86341867b2942145c75544ab8d3e247a24dc49f0d321abc24d886d10d621d4402880f105e4b248ac84e90956155c022818f0206033c3a587609c9f1ab4355866313ad393620c928b082d392e25789b89c9313b426b4e479406425426b420d8e0e14b419992cd04190eb61d684d49c8b13bc1794e43827a2a7a720c52d0ae92b6607c8ad89c7f15e41cb4d538a564de26a8c3f521d9353ea2b9284994f1b4c36886270c4a19fc372851a993f324405d854f1d6d32462a6864927b109a603b910904d132160f381e9171d31e63238fa90c5218e44ec4be18d161a346424b498b0e162c1284b4380d24762579d44901c51836a1992ca860b40841829032827f107409f860c84b71a8c12d4af18d1a47ba561c1eb11f92ab636482d910bd2846229848891fb1a3c43286cd10761eac2d148eb8c6a07bc41b87a30b474d4c2d148878a5e06240bf832f23d514f676e8f9f1d1e3c8480a9019087214f2440c40f092121ee0c781b490c30b5457848598b92248a412c6a70a92193437947e98bca1a5c8e5415b82aa056c0d2851a8fbb038c8a347c9856a1d6a3e3cb4d0f872d0c1d28b448f371a9c37b477fa5021bda3bdd12108221d8e232842c8eaf10dc21d91c08e87116c9784735816e494a38dc1850092060a38bc04f0096061a389c8630cc61682387c0e702ad1c2e02492728cdf0124044464381c60f7a30fd49f198517ae5f086268bcf31e45618c91169218dc5f6405580aa179c2f885eb1a79179e2f38d428bab151c79b45cd83d60d1c176455b8ab6088410c8fa28ab73e5410d8f908083010406081630e6a050229dc31d1b51126631c8241065a0a321fec68f22390f761ee822511fa0ff42aa908687fb087c7f443dd87ba3e7c80e855520310f761ee82191f5e155483243dd843241720f1c3a503c50f4e1d28f4e879b198c88643c58cbe196c8f74369866a060a1a3ce890b490b1e8de937c855f330c3198d22846f0694117420d8e0e0ccc1b742098c5e10745568f16801f016400741ff84ca1e6c17341d9893e0e9425f41a78c720904313419d865e1a4c11b41818d8e1a345794123819a156a08cc33306e1027636991a2812b033c7864055993e329c6564027818e50ea005c0d304da4bf2004c3010d7604ca001c0030012391c14a82a1053608647258e4f1c923914726836729090026001809b0012393c14b80951c950026001809b00a9000e0058e4b0436391c0058e4b000600246a9400b8006009c729800b014e029409180d729a6395c72f8451013a3954723838b043e49dc72e409d804e394c22a84571cb6397c2ea81fe804f114c230845f1cae009c72f4009839a002c052820f0012392c1138e5d1e9a17249168e528013002c052812301ae534c72b8e5f08a6175472940038012000c7238055a8f238fc00580bd014a46c4109919d1c8a08841128e4b1cba035c2e78e571c86394c08c886080070024a3c8e3f001602f4053821b043e392c72e8e4d01ae0d9c72b8e43031e0274418873f0e4a1f7c79480551ca2001c00187130406216c0d38e52813b01a4033947080ab002c05e80a71e52018472883ef1cb23f4c7294009a8f238fc00580bd014e393c0cd80551c96) (ReplayFast.packedGroup 6 0x243c47b8919220621b443a8805105e4d4448a90130a6a23fc0b0849a804302cc050805b09e6276c2698f3c802b06ec50f8057002a27bc50c80210f421ea48b8880b105e008c07c89cb02664aa47928535259d008e9a889ee804302c400a81bb008e02cc05780210f6a008c4c14021802a02c44af89ef120600844158811143212840dd8a1f07ca0d6c02b80f9020204cc95486a10a6a23fc4f184e8804300544e58a190d8e27bc0dd93ed143e015c4028819004203e409992a91e4a43f429a8756804320149648a04802b06ec0ad86d30db24fb4010801480471544a504021808e02c40128021004614cc37b94a10972250419c82e30d5e1a14436857700b21b1c49882d50a0901664a389d313e225d424f8aac802b284c058815b037614c400a80470db21b8436986dd016602bc02c80250042008c36385510972250437b94a10d5e0ce41b382e310da42ac69486850f6e04bc2bb919b1e5624c416a830928563992498c96b126225c424f88fa802b056c00a80b1015e015c9db8131268a13cc07c928c939b127c07f9430802b4a2c27980b112821abc436880500ae005409893450a5203e4940890f271625aa45fc9cd122a505c45f49c588a63d420adc1bb13ba27a44e2805709e6289c2fe9273146e04cc01280b324e610bc0588701008e1a4c057802101f2043c2678a3f0aa2056c1a786f50b8a0b4449491790cb61b148658a3c947f02c4010802329424f6417185c4944f06ec4e284f30166028402d8f3c93bb27140dd89dc93d327140dd85e313bb13cca21493d927a243c9b581eb13b9005602b8021002a4db2242c485234d271651f81bb12821abc43680b30142016c0128015092e0ee420985e313d2289c81889c4a51b24bc4f78a05040e260a4acc6390c4506ee9468958836f1b1c3564091837602440db528d89f2276c07c8a3f251a21b43d18e6f12514a3634d86ab0be6289a940d35125014756293928ca1ff0cec8ea90fea56f060c771817ea4ff17f445940b1816226b2517c6c710c5265e0878132910f13cc44382f2816302c415d89591de6265c02c8057002a008c95b927f0bf200240fb80f9125228bc1698e6f0ab61a7c10187a106ba503295bd2b71ac649fa95bcef309fa0c02058cef301620284166830109fa016400a8023205a08649ae52a989fa2812943c6ff29f9395e3198e56a4ff0c04779cef3255249fc4e68ef910da1e8c02b813101f2243c737893ca4ff26b402b84f3026d3bce93f92871de624ba956c33b06c13bce779928712293bce24f8ef910da201477984c0a50f015c94380f902614aa693f8a3ea54f064c0da5287a4fe4a1a945c057026d4a1e9e68a05259220343d58e6f12bd4a0696489f0a4ff0e044d650ab80b242aa939c05b00b249c62c392578c8e4f52929c247064d493e02894eca49b18e41209223064a19dc34086e30dce3a02882c4af22092826342831f1411250634c869b1281491e2a683c8a1cf4e747d85081a102439c87750fb8c42189c1598a0890270ac440950f3981a120c60d50c19fea1aec7fe4efd9dfa0ba4333866d27853e162f490fa988714bc26e4afd8d26310c26787ca923f0cec48f9331210d009e86990c108be43047e190cf004e3ce254bcafd152d3bd67e68f8502c23bd26cbd4391a911f1e3e38b67073a2d725b5c5250a5612e22fbcb6b0be617dc6514b6b96d632b21f9d3d906b10fa61f483f2832f43ac87983e721ed00366cb800d032d3f260c7819b1f9139ce032806b1ce5423628a846f2119471e2aa91c6a4770cb419052399a7e343c6918f1719a148d669f8d2319ea533c668522d85822c3239cc4510872121c39c807ca43b440426d48ef874a23ba8e1c461238547f68fe8550a24b033c8925201896e480290cc52d06d1480625a8032a3ff300463b833b187547f637f86f4a3ef115c24551ef899e44aa8f6c6ff0add47a60d384711d01479602581f6a3b7028c052854506b21be27a4d3c719e9321e3198c869e23311c53381af193508ce0e1829b04653c1e783818d032a3c42783cf491e0d476631c858f047e188a8e9c32d0482492a0e2c4710389473e0389366a38f1144067811724e1233e0d1831b119d46f62c6858f0211399673286aaa3730d3c4abc32b064114f64ab853ca36f16342158628a34711847a8517ba2f605fa8cdc17f031214a489c517b9f2605728bac06905261cfa8afc6dd0da215d28a8c701069e04628a4c6350c662b7288ec335151144363ee85e0a2131eb476250f5a68e4d42876c6c70d922cb26e1c33b1b863b1255ec68b157943a6737917b17b542863449364a13f14cc997508f8c8e3ea24a2c5f10c662512843c6970bda1aaa38fc5f10e3e5132832c57d072d04d61808134a0c701b414247b38dc21b5423387b2a0b300bc00e81149cab306c3198c3096a304f45a887b49a3f455c73d4cc5a49e4d42631c6c9067648e25edc33b06152e1616a89af83d626ba57dc1af1e1129ee9d1876894ef31c43168c7491e30a8414e9020905b4d1c175481595022e3c67a94171a85204e33e87e78cee1a0ca6847e581de530230fc64705f5139e16f80ad0d06016c08494b109ce13622f3c4391fb9056e0ad852089cf0b840568051075e451c05b83fb824e04ca056c05b09e6451ca4a8473015a006c33e93d90c3e1bea104c4a7290e3c5a056c5e700b6)) (q (ReplayFast.packedGroup 6 0x1c0400580d323720b2c33e853093df3f8c487854b125d0c262a28308921f14b448749e99e1253c4a0a478783d247e4160883f0f0e3e1200ac01515f9278600a921c93bb00548e749db802a439a3e5c0150f95042600a8108841b005410649d7802a327a4e9c015237d225600a88948133005404c49cd802a4ad24e5c0151d6d270600a8fa6936f0054a6449ad802a4fca4c1c015273925d600a8f0c92e30054789496b802a44521a5c0150695257e00a8b96928f0054a584941802a494249ec01525d124c600a8fb6925f005493140bb802a02ea246c015091900ce00a8032925300548804919804e3a0248ac63318fd243e37f857491ef15144928b1b0a3d23663c4851e91970054a108099004922fe4c3894a853b32246518be1001a31fc14e8863100e0764647489b802a1a9c4128eb68cbf0e9472b865d0cbe20f47a7481183d615e416994352781195627d89528b37167c2cd93c88ba700547d8835327e60dca282c49f1df513a68978fb9224231e2273c33106e5126e2c386470c510c5e35386472946423a171c0d509290a763198ca284b30cb49264245848251a40d341c1a2fa4822006c00d09d102c6197926a801b003464480b1038107e633280ff102102c60068c89093602c45a9832f0a52053c9268c8f159a328c63f8bc3284e4d1c0ec41c18cce19945338b5301fe4d2a0a8cc8b13c23292088c0152402226c019408f8a4a151433f86790a36186445a4077a21e3aac30b938e801b126c2578527001a136c1ca934f0d260b8c058808f022201dc0e08151048a09641da838519464cfc7c8852103f22994299813b188a31f499792bd28b9096656381f91591091600a86a70b0e191c34282df05c252c488a91b7063e14820a8c0b109361a4c29384af001a136c047807703824abc27a8151159d070631c824123ae396c65341518936003495784f516aa126c00692af09ea3294257852709b60e5433386cb0cc6270203bc08f0936003495784f5095e149c26d80b128ae013424c815119022d546528acf03de356403b8a69065e053c9224151893612bc293800d09b60134058808f28ae12643658151158e2d340f3866082a3126c04784af0a4e003426d839502a207e45a78587038107e63658663136e17944eb41c182a202c424d801d011e0034257852709b60e549a786930d96198c353868509ce2c4489791030bc6275a0a8c49b095e149c00684db009a02c4047945709321b2c5f68acc8223023c006849b095e425c95784f50a4e136c05886cb193a325c0889457009a2d2c24c8bed15890446006849b095e425c5de8015001a126c2579097192e4abc27a8c9d011e149c26d8395269e1a4c05886cb0caa440c7a0886d10de326441b87130d4e161c2f18685225e3a3ca58408f801a126c95784f50d8a32ac6468ef90d8a328424d84af0a4e003426d83950d961954436886f106e365c389400d893602c400684e9002a1a8c37e84f50a4e12bc35e934f0d2646f4a3186850a420c6c2828a1a804f00542e9400d8936003429385450dfe4de2006c0f90936149c25788bf004e00340478520804f005424d934f01f222fc8de8527095e02c436f80270a420c5c3134027802a02c424d85270daa3acc36f934f01f222fc8de8111095e1a4c845842b021252c49da82470d0a188c3758491212a126c891946300aa04bc013408f802a126c9a780f9117e46f408880b102a2053c25786930d8a00347c881a70a9a091434282df06360c7c84a8ca70c5212442988647011e07e402a85fb017636047168db11bb2359c7088e27017a066c22881c1053a09645a14245802a126c0068f910a9a4d3c8de8111016205440a9867d0d4e1bbc375909507c20c843108245048e08540b5912300aa02ec0198e3d1ba238446c08e23017a0dd4152819b0b6a470a006c01509364d3c08880b108560424a588247064200340979462917f1b143658b95274e32aa006c8bf01620d5c19c849b0cb61b2c6fc8cad1e021abc3e987ab10da0d7c1b08805119623dc6fe800d09fe14949b1940b024e35d446c84e31bea422c95884b50a3523665dc8b4714c6240c641400d9bfa064c06680b106ae126c171852728160f247c8812725b2422c6ba8dd51bea2364149845f001923de45f83390d963c043e9836109360b8c2a28f1091b337f47c884e3211637d2465c0b10cce199499f80f905d213040878b44917f0b8c62341698c8e05a245ac54525bd22461e9939703b120462609181265d1d5e0d78d8a8a630d5432586f48a0b191c2ff42e38d8e3254058934505fe32b400a82e30a9e1534058834f28be0cac38086cb1e021eac1b893f3178653cc5a944e98d8a32a2171c0b109360c24058834f0e024fbc37c879b25fe501c96e832b26be085417184ff1c6638346e58e1f1afa138c1788bb889371b1c64a4309a94219ec292889085c74dc47c841bb8c8e26ea0adc54523d902ce31c86e281631b2460640afa3121572050c015271e486c11e920080b7161c32386230da226ea02cc6c722310056058801505fe3bca02bc65b0cca4ca2023c633145d0096383833306e5005600a89ac804711ec8ae40218c5e3fba00ac15b002a149c294802112be24bc4f788d9139a2812010c941117e24f4357886d100a127c25f8929282e22d41d288ca802b06ec058815b143e0d6c0108015125e) (q (ReplayFast.packedGroup 6 0x52f433188270ca639f487348279696209c3fb50e7872a42fea4d800c98eb0bdc63a50b9835e4ab2855c07100da0a3284acc15184a309c6be8f1685bb0b7416d928e8207201434d8689093e4b2442f82dd020540c6a60900990ae1bda654c4a71de50d068c394b885ef38b48048ca8823b0d0408e82f6a0131b1431694b89fdf0e548ea4fb78a8a4f6a7d3c6d5065e284a7c9c69b0d8a1ab2581d48d1605359e6b38cf29f2333cc7c2c1eb28493d3e1608aee9e7b0a349f4828e951b07ac0f48a8c9db3509c76c4a6f94de29fa79ace2d1a42197c66047938fc61e4a795c62f179d3c4e04180ba97530f7c1c684d48a8f14942a348178dfe205a534c34f14d102864ce80a0923f0cc45d440d181a247da34bc697123d397e05f8e5e879b196c1e6439188de0e42720c7071c8119562968654848b0cb41224f11870e47ba683c02f1a0d39ce0338e7290270c6440942638d1e098a721c6c91c851c4e36293348bd717ac31146538d161c4a1e2c6530789290e3818a428c6302d43184445873a111209fc62f027d0f3636583cc9e1b0334a414095832602521c8c39123093c268f5916e9e0318e49ca4ef38d1e50d2420c6c9108126dea5989b69db343fc6174d01873a53847928d00944f19ec5134a6f9c5a29ac72b8a6e9dab38b461594b89d6f48bc755c0510771303e1d1839f181d2e361ab8b8d0f352f7634488630d5a20e432e86990d3616845ee4ea18e023a761a788349d1f14b492180e71419179661a85e518610da6087852f06d132a66548b8e98ff028c63f4e5b8da21b541434e3d821e2612716d2071c5a1b14719cf530741039609b80e5298138b62f98d3e9c4f13e438385748b27127c2c94e2386162cba70fc701069e1e6a708c6c51a7d38368e08b8a9bfb4f4c1b84df98be62fda6fac46908d60fca6ecd48b17ed2b6e56d84be9bab0b4c2624dd18d321a6c5ee4db18bda2fe26cbd105229d039609c80e5026d2e961698ba4875b13cc26b84f3075a04226c5c69b0d2e2fca6c0d1dd284a2e8a6becc270a6a30926bac41708320f5c1dc4d678c6632ca09ac0f902692c7e34d8b1e97bf1a5c5ef4d5987b215426a7c4f3257534a62f98bd297bf1a6434d8bde898b03fc2624cd98dbe457c69a8f80995725541d94ca98d361b1474293fe994f04bc1b74ca5894e42fa555c6c90d8a2aaa651ce7520521bca650c0d30cdd327e4d6833106e13276025804f0311326e62a863715753266296870722c5325e5b08b95083a2e0a1e3c0a5078d151e2a38570992b18bc5ca4c8d835e3362578c0ff15e1322e2bd9008991314943714c838032022a5a5c6c916953206199949898ff0ccc294814918fb1c6c0458a0c988f07743124c4586663e4a606c04d03112fb634986848b17146c36c86848b13162c33f85890212135a2edc5db0bb211cc9f24be1850e47941454bc39e6a135a5a6c4af16992ef623387dc977306ac05d4887821e221a134c63704d12e5e27c86ff102e1236246857482b714940ad4b558a9612322a1c6ff0a5a13e44878817091910962a1851b284210942149404969f193c32680ba969b1a4c6a74b4b8d8a30ba416c49f01fe20b42604b478d5220525a2c32d21712c6e169947c962303e47704a67885618824f0c70702310836735820d1fc5262e4be89e0922b1a4ca2248178a9615ba14ec8170a1d003614e800d04b6262a41acecf0de9136e41a88470c1d003626d898b1ac6178c0068ca316a6245456149e98a56056a26dcc47053a328c4c5891509da136c345800d14ce3c444f48c9a94cf136c5334a63a2a20d3ca2f8b11141a14c60a389ac89b7298c26d8333053a14bc34987010dc62c6c31d94990a62454258dc4db14c60ccc14e852f0d261c043719499162309fc8a84afd9db20dba567cacf15fa10e421b8e9c95fb42c42208ea0959f3a8c862843d216529a6a338982920f152c32886f889b70a7453184db066614bc34987010dc618ec08783330a5e1a4c38086e30312241c33d86791dc2442c0268e5d26360b3c052811904921bb431449078a5e0ccc0c18701120e12bc2598a68920f14bc1998189295e1a4c770910b12fa0134013890689b70a7408784da94d344e46d486f689b7298c199829d0a5e1a4c38086e309b619ec77083690312021413f8e5d076a0dc401786ef1f2244e226dca6306660a74297869309b612bc7708189010a29a226dca6306660a7429786930e021b8c1b4818904fe0dc41a9913923d600bc26d4acda32a2832564c5490a962b1e1a8895e9583152c4d64a63853a298c4c586fd033a18ac0068ca30d162b045668bc310c6459ca138b5295830a74531898b0dfa328c3458c8f033a18ac006863919522d4c2bd886315822f0c24e8854958b480c05d48278a5e053c413924704b24e82532c10f0a5e1bfc277856f0aea480c2a4849494c70a74297898b09ea2b040878e611ac612c41ca85e314c62b346068ca316a618d40f7886094c70cd45328da914c529a64aa83b494cb1a8c37e93ef14321dfa4c5c98b1945298e92783b4931732b4006898b122a51b251fc6472221136e087852f09b60cd461f804d076928f69378286946f51243ee4a278cfe1a0c8864a1f929602ec06a8f809433068c0c14a138a5e3b54722810f09de310c2ba856f009a36a495b4a05869e1c04a5094ff0de927c633e91b88a63) (ReplayFast.packedGroup 6 0x1262888c65b25d5443e20684fea21b097475a4cf381b2158420a489f847e17aa055c09f01560b3444f46018b0e016c342424380e201b404f80ab28b1077633f864709d2016c30289d919e630749ea82430da244840ee4197876218040cb800c80b7016c846849aa2030f1c75c50ff88d611a437c4e8d888210dc74650f7a45a31da80dc5e31f7231b273ac601203534e649c8d3889b7136c9be496f92de055a69cce750c4934c689087631a1702a4677c413001933363258649017514166778d311a72342c6668504983b1a9c32381bb0dea307494842fb8a9219e437789e100160b3c00e82fa9ab31a9c4dd86f50bae06ac6ac50eb909e1ebc76250e78e020d449ef50e1a18612ac83650c399aa18cc69e5081983630c432f8c229a07191c4a7919f1a0541b65fd8bf69a2b2a9c31b8bce8a231a9c31c86470a22423a63cc7010d4e18e4323908f03761bd423783530aa11446288914a983b191c2c383d908de31e49ea4c138c6632d25fdc633179d2f966098be50d3a2fea609c69f0d4234521e9c6ab0d5a21b436386630d92332441b8c1d07a6304a7fec929212d144628893d89fdf0d4c0aa49078e0202d405b8353120d333667783a519992b460c48ad103053e4637f8647233e06ec943823b1f212bfe6818fb882a32bfc72640fb81f6054265cccb919b53f9e20e8610980f1b1c3648c069f23152c1ac4c398d921b1461c41fba22207ec37a4f458a5219ec97a8679069a15145f381110c2e077a79bc8a10de533ce124915b016a02e432591fd0df5185630a8cf29e6b44e48ca81a50df13b661d791d49da7188c312858d085939660ac81a3034a1bda719c54f1e6d37f62138d678c921882690cf0100921262665cd2f0c66332a68ec6eb1142188220ac4151e8a0032533ca6b00e2009c53380329a1b0e549bf4ccf8cba333a681c5870c8e1a9c4ec805b0c461f24a5145e58d8e1b2432d8cc9183a179472b8c1299e726cc37a4ad1809a2b42675c2d906763b4a672c68b254517562ea80ba99630c840d1832698eb31d458647b38f660f82570c65b1c9d2b460c4808b0146465247ac14f0a5212d4215852090cb32c46a143e990ca4acc991883b11e9065e1f4819687db2b84319863515a10fa61f490e507da4382669c0b7276d32c63198cda85af0b5c14340fb81f6334c67b4ae195c218dc6584cdda52a33fa669c39d0746334a07dc39f074632da02bc05701f5333e34593f699931b1c3648c26998333d49a88d2299730e9467f4cb3a2922c1431b8cd098eb18d46a14c21850a0a3c31c94d097bb0e7c1d18ad097770ec45244b9d85523a925cdc21920b52c0e04e919b06e1270e4e183f507ee43da57bc47527b12b964c18dfc8ab315640064aab8a56269a53cca790b5e16c48614a79a06e16b48214a6fa06e0fbc81d42b385660922535c6230c4a01cc0134a49815200324e1d0eb07f243924d8d1e723660dc247fc8ff0432086c7fe48ffa05a08847f348f789c6159a413cbdf0d590396072836e8b97172c3ee47538c760d0a329c4411fb9161613585848c13038c89d87dc800700dc01a80028b43031c0dc40a9815242022cbc4690add164e06b87528ab339649b093728a734344862860920d912166f292ff28590f1629288f68737120c66d4399855a194217bc02f02a90796540813d1a4503ee1e286ac8087010c07d8bfc823b2e745d1865f173503ee02186c51e5638b4a5c40438d3631d471686ab10da1e8c07d82f7172a0b4c78e90cb01f2010c08e81e514fe240c67984ef0a5622e426e87f7072a50745ee41e585a638b434d90cb01f21aac43687a30d1245ac524890315ca13bc29588b9212e13744d8849d072a217c2cb8bdc823b04741698e2d0d36432c07c86ab10da1e8c437933f160638b4344916b15ee5074517404385ee03ec5ca8c75283a04740098042823b50747168f1d0d361aac43b87d310da1edc3d18ed91c5a2aaca5e410380e201b499d40fb82060bdc07d869b1c5a1aac43687a3172a29bc4818f9081f703ec34d8e2d0d5621b43d182f7172a39bc07c84ef0a5622e426e83950d3638b4355886d106e21bc7a98e2d17ba194c3fb40fb82060bdc63a8f5300871a6c71686ab10da1e8c5ca8e6f1e3a010c43587ad05a621dc3e98875105e20dc437839b14de03ec48189e519d633cc66e81af22fe194c0f2811d0ab2157419f8539073232ca1cdc69b1c5a1aac43687a3172a39bc07c8875105e20dc437839b14d633246678cb9035e194c47f839523aa33021cdc69b1c5a1aac4378689145e21b43d18b951cde03e443a882f106e52f4331839b090a4754957839509e616840068c8d1a59121634d8e2d0d5621b43d180fb297a21bc3448a2f1cde3c74021886b0f5a0b4c43b87d310ea20bc41b8d031a3a3484507811d035e45fc997865303ca157419f853907330e64242439b94fe29e47f7865285bb19a42614103904e1a6c71686ab10da20140af82f70d1230844e18ccf1972127c8ac83a707362eec36585950b26040c16e885e97771a6c71686ab10da201496480f9172a333ca458bbb0d923cd499f8c189843209c34d8e2d0d5621b440282f71cae343496480f91c662d2c99f87f6904f0bdc4138cdd1ace2e5434d8e2d0d5621b43d18e6f074203e43648ce5267e3082413c2f719ae3d4c087869b1c5a1aac436883710de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21cc43588450f5a0bec2f2946d17be18f484083cd17ee34f416c82031fd60be482e8faf0b7a00e42b383c3289d0bee719867b13ad07762a1854b117d065e31c89150e02046416289070dea1be433886790d4e467c31085fd224227e4237849708262eea0a8c573068232cc0a8819705f607741a78ed483bb1c0408c9327055a48c404c82cb01a60774009861485f7054432381970ae632cc9268cb3171e2c7c54a41dd866639046539242832f05442b983410e0231fc29481970c7624548cf867526ee07741a886f10a3611c417d862883bb1c042b98119055a0b2c0698c4501f232cc9d39148832f15cc1a081510d52191c0ee85fd237e0d9c0cb42fb866615bc465812f143d077632389230d5217f4325864918fe0ccc2b9870102324c9c04c82cb01a631141b7812f1c9a39d20a8c573068205440ee863b05f60d3c30ac63b122a30ac65985730c2a1a6c08e92472291185665983d285f70ccc38081190dea48c49248671069a3b1a0eec6a90ae60d040a882fb12a21bbc486834f06a61c042a8924908de473c0ee861492a315cc1a0815105f61c040dd93d90d2a0ad435485fd0ae60d3c4a88acd03d640141b388b2959b15cc6598a9492a332cc66486ac921b0d3ca33835106a62b3448694211c7a150c30284e91bca2eea486c0d524ca31f400c913885f70ccc38081190dea1be491892490ce215444868acd05f60d320a8c57306821c040a8863b122a467c33888b50c5332cc4a8909924391856847849b0dae18520cbc5fd238505462b9834102a2065c1a783330c521bbc598925124392cc62948b308c530d3ca33852906661c040dd93d9029a0ad433d867d0ce219e428d919f0c2e10a40ef8a69022201fc0868188832f0d3c19c8573171e3744355886d0f461edc9fa80f90a520ccc0c1813b1b9a30c20a8c6a90ae60d047a287010232492498787010dea1a9c2fe86790df23ed4314810f025e05446f281968c5314a41998c450306002c11b86289e8b14a463f83330e0239ac2a288b503761be40a6867b0cfa19c415a8351084a3d140868a1e96631a4c2578e4b23de42124a8c013283a3d223f4d41b27b115ce38086a91c5a2ffc80d86a70c8e161c4a786f500b6188c36b90dc879b3d4c6a68e550c8e07ac16a87e921850d06937857312a20d040f583cd16622fec47e4b31a4de15cc4a88341158307ac78e4341964649bc2b9895115820d045988d4d29792b061a0926f0ae625441988701297e18e46a686890d5621b4560917f1f7e43b43564ac18d1221b432f8c8886831c049378331069e49cc7a9857312a24264937870106620d3c9398b950d8a0d024a8c95115823d4c7a4cb4b1e912b061988b8f12a2490438086391f7e33245608f499ba21ab2560c3310e0218e45c7895124823efc6658e55055e07948098d0e92a30cc4380834f24e63d4c5fb8f931a7d15ce4a88573158227d4355886d03d61e8c8ee8e5521312b064a88d4d0ae62b04598918099134c7c5934ac18d5225446a68ac10ae649bc19887010c722aac32385fd297e32226a6c63316c12b069378573297e2b047a98b310d592b06483833906621c0431c8aab23b246cc56086a71f52161c92b88b522412b06a5f86ab10d61eb435485fd1582322635683d31a9a3222560d0e11ca9241e94382fd251515ce93783310e021aa41a78c1f24e60b0c4838ac10bfa3b3c3288f150dd611d47f4857317752b061a7945f158125469378b8f25023744355886d12a22aac7a98b4b0d5925463d186891e924c7c4a8528b86621c0437c85490a9626b41b8528186621c041a78c1f28be0c24483863d24e633445fb8d0f1a4634fca09857d1a7a2b064128ac11c3d49ce1208f0b26bd241e1a7945f0e022d1494386f9120e15244d6526fa2c632cc84c8a9b24c707a466752519966493684c9162952b333c35681e90d8e2a528b1cdd1171e32cc8b18b04a48f52f45458840983f0d3c195870106e1254652d8951183d177e2bd862d0bbd47a60f588409a2f34dc68b90131a4d0d2e31c8fc50932405403680850a620d2c8f48681004e052c91145d59cd614b421285d49a43090478091151a42006400e91d5248a1a044b79222a48b069c8f4842ca4832a04a0b8cf49e9339547a48a8095571a4c555522d99ae197c67d45318482091492d8b4508e214c290ecb610cbe2db2555c6391555333e1e68ccf0d5948265af83a516d1481e2f98b049d133a249ad5201874a2d828fbc3a50b5147be4aa8c0d0769473e15a927ea3870ad46c151bf9166253c1088923056a006c01681190da229aa8ded449147546de03780730a3d467e199926aa337079c7fa513d810a44f2773c6ff0de63b9c4a54739818a1ce2606c10d1819165e2cb857489d713ac2464e8f8a5e044c0c44c818a5e3202641cc83159931f6296833318f92b362968e8f15994626199810f16054616197834c92e3091c4b84c99a30a28bc5c14c97866a05fc1368370921b3264486918893e32db464b8b83094252d2486ce6b0a5a45445cb890d054e27c28c4c52d0e0e0ccc1a7915115da329c921800b01a646e4165867d121924563808914a30b2a6c31b8b6092a303fc4a892410d554606a5f86aca2ff4c7c594516fa8022e528b1c6ab10da1e8ca4b86670d5945265ca8f93164517ae12085eaa277152c05d51198dc20a3a88acf01009a) (ReplayFast.packedGroup 6 0x27c60f086b10bbe21b441b87a313de4dec8ee80f91caa490c2d4827b181e273427c800c93df35345ca85a9259618e48c9920893d300c49dd49cd9cd63f8c4f0815b22a22b224bac7b515b23732484c90912e926fe63e8c83232925460f9803e928b464c4a78fb8925f08ac8c945b78af216da486c5791de5242612389b691df191c2c38d5891973e1452a487583c22424439cf1d17f5207634d8b1b026917962f985e5026a078478e813503c22fec48445e596c204d42f281e10c6619822f2d2d10c6604d40f08cce84470b545d241658a2231e209ac5e519a217941118165121a04d41d041659196088c2f28165103a04d44399241274e3be407c8875255e20bc279800d191a34ba0b2c03f0bca010c40e813514be317c59f8c6907423be4a0b86c70d924e9c4368c5b18ca302407c87f30a4e12bc69084d723aa2ae4279839519e2059240ec1350bca00fc465881d11de3764486c6c71a4523be37f80430d5215140dd8bfe903b179409a881d297a1b1c69181351196174c07c88b911dd232e2f28b8e903b17945fb42238bca343a09ac8cb007e010c4778135103a17946e8890d04461abc43688770f461edc3e98bf70c2a39bc618833b27a22f6a111ca4f14a629cc52d8ef926d60cec43b87d304460d7a486c5e51ba21aac43588770f5a1f4c4868bf7199642e472a490d9ba2293c5298a5b1e3a0ceca1782170e3904d6477803f1196010c40e85e50a5600fc354861517ee395427789e9102e0794723813521d1241e1d784dc91df17945a348cb807e179463848738bca2a02261c3a50985212634487cd0f9e4444427481d9a4232ca408d07b23163f122cfc0ff05da167c90b45e5909220442f9803f008621cc34d86ab10da21dc3d187d31f0a232c2f284991f8a034c15d925f103a0d7a2f2c5f3151e179493148cb8d121854644487396262fec84c48698a024482424c811007e2eac34d85f3166e4c847c248118c6617cc32e839f074a0e546679099001a212440894bc90a305a47c84849807e010c5458b151a422c3c3649180903b0ce45a248118d8e48746a78b828cbb1a24727865d0cb64cf23b0c1b716b5191664a8b5c8c530e7c430461f8c6625141cf8ae080af03fc02b46159a9a2e3a307c3a32709180679d84108bcb18d43198a8e8ba7428432d8667219516f65b492091ca1163635386008a8f1bfc9d2453d8bd238fa226c58d1bf9109e3838546872319fc1c8409f813e327a1e9c6dd14c50d0634688ee85ef39ac4f742d98d1e2042088d1b70221077637f91da832f161c30f4041831a01020a8cbdd1e8102a617b9404807f15cc1a08151015200fc0cb82c503ba191c32685e483bb0544054834f032e00fc1b382c506a60bf466682d8832f02a401f834f02a215cc1a083330e023c140ee864d1306174c0418427188a0a1409780f7929e23fa01fc57306820ccc0a880a9069e065c07b87010a7a00fc1a989bb089a3d4c2de83d28bcb0d3c1a98333130601bc0369049275d113631c844d20c226b201fc7010ae60d040a880a9069e065c07b836706a20d4c0af86a90bfa0ad417e900520823f0c4d6803f05b114f6297918d04fe10540c242d99ea615cc35485fd1c0252e201fc44f21aa0a8c12986070c720b64237892f08e61894867886904da033c3228ea710a200fc77742d98c0e113c86a82a321a652740c9912108ca21a48678a310c8a033c4df40f78ae60d040a880a9069e065c1a982d90ae60d040a880a9069e065c07b8f530a7a16f634d94bf1ba247a408e453d8ae60d040a880a9069e065c07b8f5307a50b662978c81021e0da404291391e1247ac01784f3076a3b8207bc6a91e0a0d3c213898301ee0b6463c85fc884f0ccc80a80830dba412420ac18901ce44e207bc3331e0a1c0431c9015122a0a3c4c18085084e11bc23986210cfe1a04339858d004e452c1dc817902fa0dcc07b812d0829109e0428639122a1c04a4e8427077234c216ccb350a9219c49ec419781520d3c1a8835302a215cc1a083330e021aa429481971a0e049c16c82c50a7a26ec2a6898300de3f5a29ec36704a6057c2fe82b505fa3f0c6ff90052082435479c89ad233e0a8c0c7844f04de09fc8388ea700d200fc060923685b315cc1a0852901520d3c1a8815106661c0478281dd0d4e26ec2a68983202a247c04186d71b5230820eec0a9056a1aa493f41978a5218e480a914b268219c44eb40a982a215cc1a0870102320b14161819705b207740548c2b1ea615cca5c40a98d5215cc1a081510e02046416282c3032e0b640ee80a90c7a14f43cd864d0aa2051c92d8369192e08ac07c89f50d5621b440288491982183c916453d8d5215cc1a081510e02046416282c3032e0b640ee80a90c7a3d4c19985fd124619447678f1508e211dc338940726be04ec96e822b04da09bc68b8915229605d440e853d13e207ac91a41dd8e0207741e6879b0c9a153c4e683651f690f363288ecf08e211dc17dc67b17cd077629487010ec2053c90d8eb313ba496a054c70102320b0c73589ef09f213bc0ee800d0c0a0ec44e6809908ea02a216cc5730682065c0a882d91ea652e48a490990fed0b6638086f50cf61be4294854f0a9a4bd44e6419782a21aa42b983410e02046416182c502be0d6c1a58639122a065c32486470bfa248c17e8ccd03162f7c0ee84970d56)) (q (ReplayFast.packedGroup 6 0xaf603c903b08aa01f415e87fd0ff61ca43ec87eb0842409c0698f9f1d25108614c82932612410c03e80792076178c0a29035007610dc1bc8fed0756088426d42bd80fa01e481d80bd090e10e474980d30c82409a0fac079207640fc22a81f51d26034c81382bd1f4a01e481d807d017a0d263fe87f90e5202540008060857b01f403c8641207507d67d2806500f240ec81f809500fa02f4392898e80fb01f481e41f19dbe039c81c407d80fa029c0f88fd3206907c603c83f5207501f65378079817a36e406b80d5204e3a4c7d28065006a01f48218079044201847ef83e50b06403c83e81f1206e1afc70081f50e621814810899f052640e422c920a83e301f482180d7204e03547498079201e00d405e806107ca308203cc07d20863e9406a8e9301ae409c23d80bd014e029439287d503e20f942c1903d00f23b7c15e903f06920f6c81a83f72082171c7ab83bb0ca20dd481c8607087a116c210434987ca37f435f42bda07a158415e903707e2220482042bda07a0f94864903518420fdc82041f183e240f2073c15f02c63d7c0738ec283e33e9403e90430b0602f423d80d7204e035474980791dbe07c4201800c80f31cac3ba87270e621c946db8dbb02ce0d247d98079036a06cc72f8fdf04a60af481088232382045c81c45838326064481f82578de240ca0f8d0370e561dd403e90431f4a035474980d7204e02f40f88459161e40e42b086f1046e40cc7af835d1fa907c639280651e1a40cc378903f02bb0044061c12b1e4501f606a8e93006a02f46ec815d0d7e01840ae903708c2030c81f80d7204e0a6406a8e9300ca3e9405e872500fa20c40c68f5e82bb40f4061903f1bb240d406b90270532035474980a70146100c6f2914703e2422c2d583750a0240e422e843d083e48fc3f740c39f4a064c06a8e9308c6035c8138299207a376481a80c30e52089c820840f1f3e1afc63d94db211640e47c58253232d01f639387310e4a376481a80d7204e0a6406a8e93006a01947d280bd1c7e3c344189033031e3c8c076807d087a40e428c858302ba057c72f831d204101f603e807b04ae057c98090209c7f118422e9037142e40e26ecd03d07b640dc23080d7204e0a6406a8e9300ca3e9405e84091bb2482c3988c7b1c03014c1da919704a63ecc76f8dfd89a20ec26eccfa5031a063c7af8d59a5ba3c8a3adc6fd0d4650b43ad86f484b3053c12c4a4f8c720cd41478289010a293a6a7c93d13ba47f26a6d3a9173134c611c86509a2f1b4c9014d078d1a3bf267ec2451e164dc2678c4a710a90bae17594110f52169c16ec80b05b92fae43f881f17d528ae347931e933f447c4cf849122160ec44be8a2b2571332e06391a48ad715ac6b18c2107622c1a15bc5c9056e4c4a5beca5901fe2f62450c51911411d0e1bc843d0e862df403d4cc188d22ee23a3c0690e8d32b6600816517ed327e0f98daf15472a945514b079aa20032551caa3160d3256863912c99271b34a1e86ac841b0bfc27d820c991352341608eac8b3f20143d1859f1925320e4f4924498ff0fbc0014c7d95c231c2001c00300c131a6067848a98cb01ac22c873e98871ccc3ef83110b5617f2508c80114212ae65468b3f03ce2ae25b4c85916d12b466388a81035e34ba1b5c52f255e0dac62184b315a131860b280428a630cb4380834f0a6249ca0d3d2230d02069a62fc14f24d619dc8a74a37946e451a62dc68f1dc931160878fa71f0116ee0879088850717a42bc85ba8097012c7718f4705061592135c26b03e530ae0528eca9843171c97f4c0f816e028c20784949813114421b888494230f9c50848bd86364b9222fc069117900463a787db09c6117c0088e9e97f700ec0309299018e3eaa5eed49322692eee0718ca295b31f745de8ad8974b3d3c6304b89a0f20fac83b4b6994361f24a164b5b817248f259aca3b280910b651d842c9663270c6a886b70c852c7e1558a1a96370ad44918a1a962b379497f86f2899313247888410961f40dc22f903e95c30b045824ad988e615c22aec1af0ab9180623a860083cb07946184a63a26a298a275c52b09d52b362be81ec8a2b14542a84a87950e03fc67e4ac983d64fe21f4c68b07d12a561608a9a83d307a48da4a8b8da21b7c1b94a7382263b6241ec3a316ad199624883b109fe29ca1f4c3e90cc6199441e85a694e703ec872839b9a760e6c6564a63a6320b5a52fc4d9260a104252dc54d017529567d3932a949f08fc08849f9847a411a44fc6392936392c4dc83af0cfe227c49449f5810a3a3a4f8c06f00e201b4824828c93df4fe45ca49cd80e2418a2d4c5a50b5215e486149758a5a499a439c7a30f6e25d22ecc14b064d0446294814d022115ce2f084070bb105962b98164884b19ec21247cb82962e222efc47308ea1be22dec54d0c9a26ea2d1c9e90f9514c629891d282cb179401f895123421c044e685a302ca1a4c2978915050209f48c445a38e020ccc1a7811904d646e49af83250cfa06940a78a0482cb1ac443687a3007e07840b2883710e6168a0b2c6b110da20dc01f81e10bbe273438089510bca0ccc6a68b9513de4b2c31c823f04e616f40fb81650376423c02786d9046e061a4e6c701007e1794199852d193a07dc0e881cf2372284c2f28951007e14b41998c9d03ee07440e791b913e10bde4e682c305ed) (q (ReplayFast.packedGroup 6 0x58c749826d2901067e7d2812b1e46063c81d80cf01860f946db84530ace138c270903f038a01442069041003e07d47af8067000e1ccc3ae873f0492409c0cf8e93006a058c03d844314464bcc02c42498082048c14b9043126240ca0cfcfa502563c8c0c7903b019e030c2b384e3207e0714028840d03ea3d7c033845307ca001c39f8291033d001e82083bd0fbe1ca47cf80611d26001c4468d8310b629e415691f283eb410406183e5046e069481c81f50e523e7c749888d1b0605c48e441f5803e114c02087fd18ca0a4405d84772086487c3a382990872408481393031d2507160958f231f4a40ec22983bd019e030c1f280411b6e36ec81a841300764a641bb8f510bc61c94393872d0e521d3c400838f1d2607147af81710cdd07162b384e109ca063c067806701c246bc38682db0b02217c7c187af27060bd20dcc041088219bc749419fa3e6360a061c0c3206a124481d80eb87ea0032061c0c3092229bc006407981d603a41c18db900f1030e061814380a24982061d03d09e6134481a80c3207612ec0a19037211640e4079c3f500764a6421b837901e5050e2689035018640ec25d804107ce0ddc087866f1d2600ec94c844101e74d5c39340c3808203cc0a192a1224e40dc81f903d0d7e323c27180c2828713cc81e411b8082119424b40f389a240f2073ca351ebd034692e8f9e815b0f6c81b407da66e168a03cd13f07bd01060688e9301a6409c056903f1f4a01e481d807d01ce4084020827318f5039e03486408083034474980d3204e02b481f8fa5032601e481d855508aa0104340867d0d0602f40528db903b6092450483191ebe40cc033835d13350346056903f1f4a064c03c903b0aaa115403e80bd01e6121c3ff8775036a039c76f8fa501a2028c0af8163038903ce03c903b088203cc81a40e780f240ec056903f1f4a155422a807d017a00f40b380e7206a03cc5df807a81e7034403c903b014e10e4764903881a3140406880f31ebe046c74981631f49046e05680410a0203cc1e48f5f01a2057c7d281611dbe03a47d040f381a2057c03c903b015a40fc22a8041014603cc467815520660c7c0cf902102363a4c06990271f4a40742aa835d0eea168208dc04101a2057c467903301e6028c0aa831f204202b481f819f00f240ec22a80bd03ea5062068c0d11f49039e2208bbf1bc50346056903f032601e481d8555017a06d4056903f032601e481d855508aa14fa056c04100fa01e481d80bd1f4a145c0a1903517f600ec39287270e561d643988775057a3d7c0568de3289e06d4749855301a64534813850106ba050481980e1084102b60a1903500fa01e45fd872d10021cac3ba80411f4a145c81d80bd01ce3a4c0699027015a45342a980d10372410c1ae8256815b039c7498fa5057a3d7c0b08edf008203a40a19035023601f403c8bfb0e4a1f542e5903b0a023fcc81c838b1f4202b495d42bd828640d403e807917f61c943ea85cb008240ec05180f302ae3fc415e40e7828640d403e807917f61c943ea85cb1f4a010481d80a302c6039c7af903901e6055c2808ff28b97172c7af815f028640d40208fa50a2e01f403c903b017a2fec01d8f430e4a1caca278e930eb21dd406981b5204e154c1ae914d206614043f2814101c23c8a2e5c15f028640d40208fa50a2e1a0433e868300fa01e481d80bd014a36e45fd8f430e523a4c069811b0106409c5048a17204240e422891748a2f06440c7903308431f9479141438842050c09b40e782ce039a244c60b1ebd050e7d290c9206e050c069804d008231ec0e881f68843010405180ef024d0eae0279284857b14047f990388083010481e40e781ce3b7a0e2c70f1ebd01060e28041206e0af47d281439d2600d403c903b08a601f405e81f501b21ccc3ae87730fda1ff415d8f9f0e4a0e3c81a8143090e39b421c81f19ebe280481c414380ca01e481d8453017a36dc2a9914d0a0207c421c8443207214647af8163031a06cc0a18831067a463a0f8c0bd0146224c03d8ff703e10e3e229844109110af60e28041023640d4069888d00fa1034006411ba06e01f405e803b00c21c943968729100201e481d8fa501a6409c229807d017a238c24590390aa608dc7af8067031a3c3409190330de2410a020c1c5014e36e415e80411d26034c44640419b72029c0e282bd219240d403e8079207602f42208fa50756487c82180410dd6540a020d03500f240ec2209041038a01f405e80a31b720e3c846903908a2121c2a9914d2266191c28085171c5a3d7c65e8a0317a2010408d8f22875707d43fe42bd880e172c6f241c580f240ec81f81c50aaa3e920e2d03f038a108474941f580fa1ca47cf41c5838a40dc81f807d00f240ec06990271f4a07d481c806b057a410c14c9124857b40e41bf8fa501a6409c03c903b207e01f431e83ab057a40d21d5c03b181210dc3fe87fb238e089c11087d90fd60a4c1d584db1fd90af681c806b1f4a034c8138079207601f415e90210c830a4c89242bd809a034c9078c7a83eb034c81380792076115403e86411f4a01e481d807d017a0d240699027014e36e414b8299052640cc82190210c3a10bc3768a3a838b40fc0fa82bd20720e2c3f78e9301a607123f7c421207d071681382990526410c0e29020884301e481d845500fa02f45c3807d1f3d) (ReplayFast.packedGroup 6 0x238a062c041017e40ec86480eb206902fe23985612449026e01a8edf207a3e9404d8e9302ce00f4263809b1d263e9401a8edf02ce00f4068903c81373e94062903501ba40ec06780bf08da11bc81b903f02360f9c0c98555036a057c04d40bf8246037481d8fa5006a3b7c08280bf206e448450b8501091102fe06e903b08a6031481a8377020a048c2998fa5019e00d476f8045083636dc6dd92991ea21c943ed87591f8e1a7405f8553046e3d7c03380df031a05843a48141244e1c24a3b84a705aa16048b640bf81ba40ec062903525321cac3ba845302463e94067903d00e600d476f8041017e02ec14881431ebe08dc28c88a10ac610c4017801d0726333479a8e810115050e033818d02c2332a091cfa501ba40ec06780c5206a40fc0c98555023606d40af83f50135046e06281c520690416062903507ca0f9c845903681bb3e9481e84c701a1031601a8edf018a3a4c06e803d02ce3e9206ed03d0286048a062c385207a013472e84f30771030e6668918809700d476f81a109123e9201ec0351dbe00f406e8f2301be012a01ed03d02ba40ec06280351dbe00f408d903908724bcc061873307ca1d2c08284bb0761046e0ae903b018a00d476f803d00ea050c81b8a6f18fe1c943938759226204147d2903b006a3b7c01e80c3088605741ca811b033e40fc2a98237288209347af41b9890600320aed03b1e8640d20a1c3ff2115048e0688fa4823700d476f81670aaa067a068c0d1206e00d476f80c702361c9439587750246057c0b38e9307963d9c28c86bf207e00446ac412388ca010424b85530ac206d40c9903e8237031c01a8edf006e1194020929d00c1034601a8edf1ebe037c0b0818d006e031c06887730ee21ca48d680610282046c35f40d1a06e031c01a8edf006e3d7c0c6816108ca11ec20d8041036a154c24983e50812018430590350e4a1ca4a0f87db0e9e034451a8de11e4606a458740d18082274c23280351dbe1d7491380d1204e2504155830481a300d476f80df031a1d740a085010082274c06890430246448481b4123831a019c230812281a30ab415c902701a240ca08dc501223d0346066873a817f00d476f81a9034a3c8c7d28f5f02c221ea04ad2992456302203cd2c120b1012e96e8f5e806b40f40ae811b006a40d42688142806b01e4020809503723a4c01a80bf00ca05742a980d1207615842338fa5207e064c0fa903908b60de421e82011ebe01bc12b85a100961fb43f8872904921d12025c35b2072012c20f85010e1e068c819835d2282409a12bc0bf006a08047af806f032601043b9876f0e524c2c124d2210522410460780ba8403058c3a141f582ba046c84540d1823603aa03cc1b91d26057412981f5207601e41f283ff1fba110481a407980f240e4845815c80f307d481d8253012a012c0dc8e93006a05742a984510e7203441f283f9206a410426880791cf507d6020815d08ce100c24a41b98082012c337415da06e046c0ae903b14de114c068903509a2034481a80cb009602542a980411e764ecc74983851f3e40e4396843929a9057608d804b02ba40d42688d1e82bb02547d28561207e031c81b83eb007601840ae8724823713e404a40d1809602542a981b9253248ac442404b812a154c0af80d11d2605c47d28f5f031a012c81a811b2076033c0da81c58ee61ca494c411b809640d40688e931f4a05c47af818d012a057c2a980410076031c0da87730e5201841f292fb0d7d012e0688e931f4a05c47af818d02f601240af809502360f6c2a98db9018e06d43ba804b1fbe0884813903d04020d0a025cd351b724a7c139804b204e4084587901c823703447498fa502e23d7c0c6815f012a154c81d80cf036a1ddc400811b206e114c537848a823703447498fa502e23d7c0c680950aa6057c81d80cf036a1dcc394817b0a5a010408d8b631fbe48a49f08715111a1004302411b87060f940e240d1812a057c2a980d1206a3e9408d903b033e0f945378383038b40f426893b2833f02fc7cf819f0e5640fc3ba92a68237034481a903d09a210241d840d1817e02540688f23072a057c2a980411e8640ec7d2887b0ee61ca47cf922101cf1afc820846723bd030e7cf80bf0ebd025604a811b01860346095903c8187025406180d1081e40f2068cf23207240f404a80c307ca100c81b81c501a216cc74987e1111a360c8a180e72391071604a80c3080640dc27181c5207d07c6234803b206e007c02080c7031e278c9108f510e4a29e43ac88310de20a4481980bb067a06949778f5e838b02542348041092d039e0b880e6812b025481e419f819e3e7c393872b0e621dd49798e6d03e1026e4418193019e1ff43ff83490e521dd47cf8b630b423a4c15f8fdf2392409a04ad03b01860f940958fa51e46067c81b83ff080e40d482092990e4a1f540e2903f01363d7c04a888c838b4a6439688010e561dd4067855508aa21ec442815f0371026e2398237034a214c81c4095a5321c9c3eb87250e9e007c01d9037031e033c0208db91b6e36ec03380e1146a46bc350809b012a20c481f845708a2410c81c893108fa0e2c81982ef038a1c340de8033009e04347ef81b9148d07161bd837d24f9026e94c87250e9e46bc396880100760104148809b038a40cc6348555207e11cc5dc41c580820cfc47889e302be)))) (q (q (ReplayFast.packedGroup 6 0x1dc33a8683166901de02285450dfe06ec3cd815b0d4e009449281a30efe2aa40a0404581524d8c0ad84f9130e01dc01280450cf6249496e93fa808b149403b80250a8a1bfc37b804506b2502c09393fa80ef4d8c047846b02b613ec12b808f00ee4d8c0ee870b0a4a15140128ee902b61bfc27784f925aa347c08a90d7130e035c00d813511b206fc2fd805501f6184c1428e19066d095e0ee808f00ee4d8c3858525004a056c46b86ff1d6602648e984fb017d023e2a2802503ba023c37f942d116a1be433d892525b2256405f41dd80ee4d8c12b88b508d6077212bd36302b61514292867b0a3605060a0940483bb011432888b4828313bc82c407782b64d8c01285450a4a01dc33d86710d461d3428d892508ca05cc0a084f904ae077424a4257a6c614942a2867b0a36119437f86ed24aa0f320a0c0250dfe149405980be824738841f58e1880ef1bfc02285450dee00947738077185614942a288b526c611ac37f92d4815314942a284fb23d900960a082570a8a1bfc0ad9363004a3edc37c8a6906a2123c06b8272804b00949b181410612151437f852504b2028c09181bb01520f12091c259014a4d8c247812302b6095c139c4fb0bf6084c0f988b284b315140a086ff0a4a4b52091d36304ae0ab43a84025a6c6151437f802513c2436437c82ad01ae048a012c33326c6056c0a082570a8a235c37f835314d20d4450f80d70049050612b854506121bfc29280b9014e02dc9b1846521fe11ac0a088d884af151418486ff0a4a096412b82730a360a2c2329362851714942a286ff0612096412b82730a36235c198828b016619c402288b513ae1874162936301aa492a12bc2590dfe0cc42a2830911ae0bdca10814904ae0d441498a1f135a00960978024852714942128df4851714942a286ff06120964139851b066210bc01781550146109c44d8ae484e719ec25b8fef0ded09662a286ff0a4a249428f87e90cea12d42388249085d095e37f89e121fe26b2126c79b079a1be2124c331016508d62398af684030f1c24b80b71bea43fa0fac95528c107c629e92c726fd07164a7919d050d06d638186a3130e1dfa054c0a90f1106ce07f8d0683431bdc3f28684833f13e44d1418d96fa2c920b3caa31b3d05765228a97035e2ae20a1c2e3030905061f989bf024719ec2ea411f84062c8a08dc11b16da2e3c5bb8ef910da20140ec8b608237046c2f28b8e82372e3c5bb8b6102360e541cf90be82373be4436886f0d322d84344811b023e394c5a9411f925a392c44f8c9882372e54716895c820b080c00340ed810a0a2a073c6391acd037e294825881bb4b2c41f87ab05ce199c47e40bf817e02b48b180bf015a07a406e8a9b1e3a2a9a06ec0ad017e07a431a8cce818b14b409a40bf815a4fc40f9920725a60c046fc80bf0c6a509c0f787ab1b421b3205fc2c918fa466a056c2c921ee07cc55183011fe9026e47e89ee812750a477c404b8cce12b2022c545116a0ae486c404184261a9c752403d8e02483201bc6df0da22bf45454035a0ba43e42da90ee803f417c2d890f0802302941569358800f001c7d2400b863a441a003c041000e064c005903b007a033c2aa8e93002240d479d815f036a1dcc01a800b007a3a4c0089035009a007c11a4035801629bc394800b2076033c01a8ed11dbd007e003800b2076155404d9039003e025481a401f87ca002c01e8e93000e40ec2aa8193006a3b7c02080bf01b9004604d9039000e002c81d85550129002e0038193013640e401a8edf001640d40228011207a03141f28403206e031c632872900c1004604980351dbe002c81a8045013640e4003845b018a0f940308725015a40dc7a88011207a3c8c207803700964104813801f013229e2062c00b206a010400683f701cd012e04d90390342222402540ad880640f201bc041052e0a4c14c90332042410c038877c8017001c0c980351dbe03140058f23015a41ac8dd8773006e0a4404980de815b138c056400b820a3d7c0058037813640e401b83e5018a001c22d819300d6332c2a98490801703b40d0806f006a010414880bb08d6410c14c82a5053e409c81990211d720c749808333001645ea082c0c7006a3b7c062809b2072001c22d819300d6141c12687550eb21d043b7829101bf06cc1ad82bf1d72409a01bc0c501be3d7c03781050342026c81c800708b6064c01a8edf008200dc06380610e4a1cac3ed87d5022e1dd414881b5017611ac2339043206e0dfc2d989950a6a18fc2114105800e00d476f8f23006e031c0308725002202b206fc007013640e401a8edf0a0e182a06ec03701a31f148e890bc818b00d476f815f02ce3d9c74940bf82be3cea003d03d207e02fc0628a6f207e001c02084de818b031481f403d806a3b7c0b3803c818b0034003c0c507ca026c81c80bf206e0dfc22c806b006a3b7c0208409081a40ec82080cf006e018400f80070e4a1d743ed874f079e29e4498903303223c34a0c902113ba06940d48f5f1e46037c0b0922713c61c8c08f40c587ca026c81c80bf206e116403580351dbe010481a80c508d2103c82080c71ea2488400f8a790e4a160c4188291017606940d48f5f1e4605840f840c5a06a026c81c80bf206e40ec06784372532284439640bf813640e402090c9206a02fc81d80cf018a0f9494c872d1002) (ReplayFast.packedGroup 6 0x123c44586df1f02499400c852d0e0615bc0d283fa82e70e8427b852d0e06319c26f856f02f605cc0d292db026505ee296870309ee15bc1978a9909ca05ec932801910ae04ca272ca3100ce01940348e691ce6276486f8e671cf216d42d78e71080a39da26fc52d12a50e861d0892a888f2f6c47c43a189f60c14381806500d20cbc50984df074225b44b384470d4a1af44bc85e307461e7a26fc06700d6239446f93750f76207c800802511d1111e197896712e6019c0328a310f660f0c75a81771f110e86033806903ce4ec2049c09304be2902182c16b18cd069ea2590008127288404981a714810a663fa8446848b48cc9ba41a7a6aa0bfc27e84f5034e246c4f989a513aa4d144bb93750f72201ca7089bc834f4d5427a84fd05320bfc9aa84fd09ea069c41087bd26ea4d141224299834e206c4038917120a2444253944d124109160d3881b100e25b44b384a1289a25e20d3c06700d6400487e89ce81272904495816b0d221c048cf88d504b6019c03281a702da024c3b441a781fe27aa049c80722ce39bc174866d098224fa013c1a709be2b742f280450a5e1a4c0498c61066a0cf47ed811d210a25f48858245004e0032122c2451cba225424c4245848218e412286e70c49009e2f28045060a1794049804502ca318419a8fdb023a4214885897d0c7225ac01386210c4e18f411582990b6e0e842728c1711522f2a272cc610c72423a1d0c64718a50a666258c1111522f1a08ec4b3095e12c4243830500650116022856701260034022811d18c2179426f85f10e3e0e8c35886690942394443688770c5620dc3db87d30b4a07845e78cc315ba037c19a9191183501160d38bc5220621b45e2804516ad069e0d385f10c3d069e049800c823b024c0b28c5d02ca159c61e84e51895024e0b2811d0532160c5d684df295a21b41d08093155e145c5584093903231842f281650d1214946248bab093e024c0d38c03155a16642ca8841166d069e06f81a71899149640c8c610bca059431985170a4a301406f81a718b114965158b3887430a642c1811d02ca313c28b8cec8533059408e8c5502ca047463085e509be0a6455b8993113d0a662f2852f0b060474630816509be0e8419782990a4a2e0455a45258a4a17920d3d013034e43f21d0c6330bca160c08e81650742392c603458382ca047463085e509be2acc625898d113e315c2b3c5f30cbd0a661978fdb053114961978fdb113e318208ec5e5023a3184292856382ca151635480be8a4b0cd47ed889e823b17cc08e45178d32484c0ec411d98c2179426f811d0c6619746678849074a0784a5c86c70a4a15142e980f90a2e4cfc56f45178cb6145a2a2ca9101be2d92292c6330cba0e9484c85248a7f293c11d80830a9e296a292d4bf21c62ca208ecc610d6221b443587ad0a4a14fc31c811d16262c9c76288a9125e2d7a08ec52515821ac44368805178a2f1c08e915914560b542cd453f8f46137c29f45258d6221dc3e9886d0f46137c292853f953a3e14547452598c2179435480df02d20ae429286150ec1149663085e510ea145e1208639065e3f1424c881121560aec069808505c21c74061833916e5069e09d841b034d044619a8529149e327408844e58be2183a14cca7311ea053c14c8947064d137e0b284d18d52094c05f437d86fa2e2a263c38328c1124e00b8492896f34cc1018bee895b485414744878062121a249c02908b1122e36686ad0f5636c4a1294ba890f18e42c7848688a301c422844898c7207dc0e98487847e114223ec6dd05ae1b7479e8251014a3cea234c033128e4512212d1a9084a00ca22dc6051a15116636e81f7215511463118bcd0c4d07a60f48b04887b27e4009443780a61042218cc430f7d109e0e691e4884b07440e7896f22a90e3e1c7800c8847124458343f387e60722210c213017216e2204c94f23e20a1a1fcc6910d462eea1f9c473205217e443843e783ce07ac58243df8d8e32a21edce89284d0f360f585e90c19047e08f8b92879718cc5fb43c7842a414415a923a85d707ac31983a505d50f160f5809a8727161c2e391210c410e3e76d919913850e2ea598364870b27a46e289a086db041415a91f106d90dfe0f0825702350df63da8c2c86f7171c0e4942c86ef0ab458f4349866a1b74a28434385a64814737433f8d4a2a4a19ec33501650cde2bc8f8503d617a476042dd81fe07ac17685cd05ba1ea218fc63315850c4e0d48132861b43d473743098cea289a076c33501d90c1619a89f485df0cbc3e54273816e09ca04fc707013d06560ca8a2285b714bc2dd42bd866a27c215ccbdf17c90a9608d8b98853f068c45e429980e225c214bc6791a390a4e1998b02851718e42f54273817237d204fc0a3013d081607f84a1027a2d44102946e84bf0bfc186425d873a003212cc25d04be05ba12bc6891925077616f8be0837f2edc5f8415b9cca30b2010c57d00410506323919302d208ec3ad40a99f0a350a047ceed0d763bfa03bc39f0c6617d40f593991f0901163d18f84804b01dc05485450dfe01143cd81bb104a1a9c0128525078a068c3bf940b29824fea03bc5250a8a3ba40228fb70c9e1bfc0dd879b02b62094353802511ae13bc9b180770a3e146c0d192d90cea02ec3bf809901aa053c18990d7050a1d4a03bc04526c6151437f81bb0d4e)) (q (ReplayFast.packedGroup 6 0x22e4005416b81420b04032806904ca1e743b590450f2a45c4520800100ce01ac5c58703004a246c800816d02e22442068c2d300ca01a416081e703fd02c6000806b016205ac0688173118e232444e88c10d1e14d487e84a7103620848b387bd26ea229c45188b7284a446c0f08d2111a105ce52080d102d602c4049817302ee281c4c89045035e1da43b591670fa22524737836101f20ce427a93ef06262bd20bbc093133205ac5208a2100ce01ac82281af0eca1dac8b887d1111e14320b9c06700d6019448d89011716245c0d784a7053905ae52086fd01621a44000806700d605ac068852b09da475c8f6853302e62084286891b12ee05c4122417382d6034452086fd0d2214ac8eb80b10002024c033876d0f7a05cc0bb9375088d05de0338065114e05c40b640d180ce01ac06887690eca459c8b8817701620004463891b13aa03fc737894881a3000406888d482ef400428784a7139d03464f5806700ca03420b8c0f900150346896892a816302c452080010126009444e890102f62e2a058c0b11482024c033806501a205dc37e817912c60cb40b88989225a03fc53d417981a205e4520817ba08a06bc3b6876b10661f4407ac361067203d20bcca41004a05dc068806700ca05e43d4876b225a33b4a3d816c82f30094737890328f633b20bbc025129a290437e80b10d2205ac0bb852723ae24ca0bbc0d1012624dc49f904501fe1da440392c9128503460588a410002229c37e832d02e20344451417182d63efa068c001004a232452080b1114e1a3c0358065117605ac45b88c101a213f445894e1073a120c14c40d1800222dc0498a410dfa01ac0688141067e3d4c222800c81a301ac0348a31078e4efc10188d104824092058c0a1148203440588025171651ec12240b181a2019c0328025171602c467640d181a2019c0329045112e1d948e6937511f103d684f93ee81a32904000809300ce0194456890126ea1eec3b5912d02da51ec4c440b1992a4dd2050c00111a9025e3818a20801714ac4b284ef1eaa425c7b3911f0ade357c73940019482024c00080a1142a025c37e800b00ce01ac363816b033a03d434780d111ba24ec058893e81eb1b1c033806b11b6242c4888637034d034604b86fd001605ac0ce86c701a223944da86370a810346033806b2002206c8b3948d11e502c631b93d68143025c19780b0812f002c03380690d461bf404b80a101a250b407a8f711e96258403380691f2a3dbc2aa8a2081eb18740fd40d18142025c00586a30d22034407a8a1b02ee01a40338f6912c2184c30c81c102e23d2a0bbd1bd29c505c67b2835d133103d6050800b012e034407a86f10356530c35185510a5223341c886910d0a01a40338f7328921f247ae8edd146224e42da8f6a81eb025c00580a101a21bc403480671ee603d40b5862281eb019c03485870b1e28c449c8f6b0b6a40bc7ae40d1a9861bf4351869103f6187450d81ab0a2a26ca050c097046e4fbc97c81a306b1025e37e800b0d22028404b80d100161bf4351806700d601a47b681fb056203d40b58c4681eb01ac03380691eda002c068915b03b627647b08a3f1ef63e3451886fd0d461a44033806b17761aec7c385b11f1d034600580a10dfa1a8c033806b00d2286c0688f6d13b207ec1599113143a3d840e781c11eb6085c7ba40d18016028437e8691012f05dc0bc809681431bf4351869100d601940348e991ce607ec05093ef143636a48898a1d21f5028637e86a300ca01ac0348e9903f639cc348915b1366076c29d8ebb20e62eec7e78eb10592398c2718ba51d35002e348806b00ca01a405080d1001605c40bd8e991ce64fbca1692f922720a7c01680f529ba09420bdd4c302e20344050869102f6258435193ef053e10b20bdc00b01a21964a16817180160344050806700ca01a40b881a5035639cc7348659143505c6068800b014208bc35186911ce646549728da9005a1a142a8806500d601a474c80b908ee11cc5a4817b1461002e050806500d605c40348e99047a0904739800b028e034457a4171841e09040688170841f0344050896104ee083c0b8c171138d09de14f94c30d221a8c216420f89322d144fb8c8282f73af41078e9481a30cd4058c6910dfa02c2050c3350d221bf405080b182d649aa050c0a10dfa034419a869100ce01ac03480b102f614bc8c680b304ee53147b6417b80ce01a41d0817b137a25dc643891a82f7019c03586c702f640021d0c06700d226d44b68c87122105ee345881f02f651fc485417b90421ef440f868b26ea51fc4b440b181421bf4033806b12f2282c490937502d61eec8c6881f2002277a050c0630d22034437e80a1066a0214041830500ce01ac0348f5302f6282c3088a248143020c04283350a523acc05880a104ee15341928355017505ee0318335010a020c18286fd00ce01ac03494c51eda09dc8c6817a860b488c12082e1064a0d5c061417b8d16019c03580691ea653146c2887d272245c44f29001141d05ce4b193751201034637e80d082e3019c035806914722854317861081a305e419a8691012f05ac371400180020cd418240018caa05cc1d0848f09ee2a6429687030aa6057c2b7888b02f605c41f280010a322284018806500d253ec30b91731d0e084410c8e908003000404b806b00ca0344741417b89ee) (q (ReplayFast.packedGroup 6 0x5946c5810b8216054e30a936b01bf0f2c5e4405782ca0abc0a9813b0792037c716813503c23c745fa8a5317a63cac02b4153855e03441338165169638b414f867b0d2a1a9c355886d02a604d40f082b10d59054e3db87010a5226746188dcd0672054c0ad8118853f0abc068826702ca1c0437b8339053e0ae44ce82b285732d2c71685bd1ea6209a159c529067205940688983240603e4a378c30853f38b409a829f03c20ac678e8f2b17e90abe0b280d1169619147168acb16e9099e068816516961a243808267066614a406f813b283a18ec9dc86f70d9a0ce43de829f1c462c7214fcb4b0d121b343de8e2d297a37345d140df8a5214743f4851f096a11c421740d182ca037c068811a81bf0d3c19480df2942153c2a68701135a49ea00fc01f0b5e16b4826429d9a8e06fc1018bb5035e296214cc6a905721aac43587ad10da1e8c8ee82991f32344c8bb8b9e85332e848bb8c2882db0a6429a816c8533344c59584ab162d0a2ea4692d723f509de197890884cf07cc09a425784ae196c33391ca80030004665426580024692128c001270509360008ed68493000449342458002469a117c0010e7908760008830842f43cc616420f8ad20a0493241ff8a92353a0fdc3a503d618cc175866b0cda169c9cb84c283b7454c20441c1a3261b5c2c641a7a66e0af20cec5fd00ce17fa0c6c31d22f505ee3e18179873e20f20bbc63511f905ce0d181a527dd05c6351854b0ada1aec521416d96322dfc2558b2c813302644e040779a462e0c0aa8be900ee330a0aac155170634ac006816d153213dc6928d230af205ca0b6cd2302da349c31689ab170613f46b185e3078905b65c181711a4a15e40b684f102e7358c2f181eb00960c7c661404b8d96012a0b8c6fd0bf223ba0b6cd051a4a15e467384fd1ac6178c4488cc282ab2e0c15790991a45044e5c18af922d6348a082c0a5014e257a058c4f905ed011e1a7804719f902a6196927280cf13f49aa40418d1e1a9c3518d470d2a19e4338867d0cf6300468d820305a6019c1808105056a253c8f891530082248c108923b12b2396c05a80b90df200b401891ff187635244bd812707c60bd47bb90690afa3cc485687af09c20c1a033c6a318020b4c3538d4704061a54033833905ea1ebc3d180a880cf0cc435186a71a8e300468d80671a561b1c25382d91a85019e38086710162037c0898067049233f429386a3054a1a8c67f8a890d46346c04bc0ff040e4b245d393ab1019019e35182a50d4e1a8c012816d0a4e1c0403390ff0bbe05c427f80970bfa104a04bc6a70d46009405880df022605b4293870100ce43fc33d854d0df211c42918fb102e22ffc1b886710172010405b867d126a025c4ab858507ba141204bd053262e30e40aa802d003211f40f09137012d05c633d80670a9a1c0437c84710a464b742ef90ff02da149c05881130d46037c012813325ee0144208866482d73544208800c80cf02c435380670e0205aa0b6c0b10d4e019c380867b02a605ae1b8815b8e020b0c16286510176153c37c41538a9a4e3437c41138d4e019c38086710cf604642948e33058602cc4d6854d0499037e01f81e101bd042e344866109161b2459740df8d460a940b2936b17ed02c6058803f03c21a8c152936b1a2a1982068cbf708fe2c12058c6a70d46351c5cc8b0d180252343d3883b23f2350a04bd425031a0bb2049c15b171501ae9e582ec80cf517c17e406580ce30eca108e6b066614b43838e3d054a019407c8183028e01a2033ce3d00cd01a61a786f90132307a033c2a51fc65084199852d0e0e33fc03280f91f02060c09d84f91a36003403393b900d237343dc880729c2336a034c33921b1019e03a847b0c562cec66d406599fe019461d8cc5004a34aa032ccff1fc6508419980651a560c346004065829e14b40c2851f09f24a92031d4a928a64c8a023c34f06661c04298824126be2d140418325034a3332005c5e928110006058800b0002011c43690871462018c0b4811b11e603444ad406392fe01a4005895b00021c8c023886d0d361aac3d7821d285d011e02380970001011e49587b726ea25fc04988190f461e5c033806b01be054c02381e105da0b9c07c866d23aa018c0b5850f1379018e033806b0a1e23a2023c15301be0004049886f10321e8c3cb868900ca01a409a852f291e018c0b68ecd11c2011c4744063865e02c403191d5029e23d4089810b128e494c019415381be1fcc3cb806b00ca01a41ca8a291d9a2384319844a81bf02c43d1809300020cb431c806302e2037c7df813503c2515c17382d1244641ec0a986e7123105c60058001012621dc3e987a3016205c40f08811026a1a0c168868105d20a2c58841718f4621bc40c82e7284a19b40b689c700021a243198a2f129105b6033806b0a1e282a049c093136a024c0b6806b00ce206480087b70ece02c403289bd12164dd4896896901be22da0b6ca290f2e002c03288c311c1024e0498a2882d701940348266812721bc3f980010c66024c02280010d12009451789d48163000400580a186b6010a04bd10312b5002e0058998812701ac0328633252d002e0008165145100060498999000202c447940018002079c495400185820284520800100ce019403482650f321e748b3876b208a05ac89680d105da253449f80f9012e) (ReplayFast.packedGroup 6 0x7848c88c3081b30cd4144853f0249015601180c501b20cd499580550dfe14b4088833d10a21aa408985fb1c25044e089811080ab044401188510d520154089c6390a5a00945cb80b90c9608ec76940d981b20544012811282a30094827815481b31b1c06c8151023632cc7908be328e62bba0a8cdd1196651b206cccdf0d3233d401280d91a52046ca398ae681b31a2435580d910d9039e011854481b320dc1f6884f0d8e198c67181551cfa32ba062c5e5168d024e59f8b1d11522cba031c6a3054a024c03180e70dfe1a5433880c501b204142f2813503c224746c040c58126031407380250d46414c34a8cb30cc21abc436880510de32cc0a888630d8e32fc680815482a31abc436880502a2167456d415183de395c7288ad315aa2a742cc849f0d8e23ea031c0e702221a8c98b8025018a350c65c80628223008c02140c581ce009435186a7018a351c6748b6f17b2027c67b41058a5a0cf2062c0e70dfe009435190530d2a19c401180430d5e21b443787a3020a2f4c5b38ce3284a0314517410580461a54357886d0086039c37f86a70ce21794082852d067a00341f685f1022223ac0bc865c82230544571410581ce1bfc01180430bca14b4338833d07da009434a83e5020a06dc0aa40c583c20fb4062833d0269041635386a319b9039e0738105008a33d2082c0e7008a044407386a3008a04143538d23102a34f45fb874d0d2e30c2088c02318e1041625086950d5e21b44028819097e34bc08d86c70d2a4ffc6878cd1087643f206cc6790cfa0362073c6a301260a9206cd07b0dda3a02049c0930d46350a049c0930d461a9c6a3809f01b2127c19b8633196d03663518d1a813f0b64365833681271a8c60040698d8e2a7a01ac19d2265007e6a3839b0922180c00f803480af19242268f3701cd008e380805701260d4c0b28dd1023202dc0518069004625441338735007e170c4f4827d19023714357886d1032027c06c879b0a6648e206cc19d07c6342a04fc9e918f234e40ce8d0a8127254402b833300461c0404f80930c7204141a880d90cf24ee4376862109261d8c4e98465135a00740418e7f202903660498105069e0d4431c809f00ae008c1398487268226b405d803f041e3c3c0418292812738b404f847b00d2015c011803f03c2044419c834f01b21a5435386ab012621ac8ae82990f5a05b206cc057013e04441a7803f01b2082436e820082231c0487f8111023108261a8827323562c844c1420180ae1c041078023232a027c034891f0401027e04f805706661aa438080d9023226b42ef827b04ce00fc4f48209187e371213dc6f708ee1bd2104c6a70bfa342a082c05700461c0431c80d9023226b4324844d0dea0a5c37c409f869e0ce4034816500ae0ccc011870101b2027c08282091ba21abc4368819023621cc6169095185d0826053833d199a19c4339829e820b015c082808501b2027c01186dd0412083c13d429f8de611bc073420980ae14bc36c816501b2027c0828085004600fc4f481f708660a7c6e886af041221b214fc6ed17b908260f08f531c5a015c29786d902ca01a41a780231ba22f7404986ef023611e451583bd184e30bc60a8d7d0412309213dc487053d099e13d803e820b015c06c809f069e0d440b2833300460414297826702fe083c1578367007e27a40f0804f1d5612247168433159e2f2478e8b5c855f1b747b1828f095a46ac027829f889a00ca133c023069e44e4107d1a1007d0416199841514190366199806f0052005c03684590309027e02b89ad1306020c06c406980ae0ccc01187011cd6254404f8069284215244d68c1f158e0dc2034c05712a2027c17b8e6b00461c042b08069020a083c37b82731395083e02b8e6b12a20bdc2b0809f00461c0403489ff010a14b4338820f007d027e29680a3016e151c058849480af04d40f087010046099c04f8057053e30740b283e502aa1b1c35486891b162ffc24586151e3a037a14fc05704ce008c27c813503e62aac31c89e91b8a1dec847819d0709015e09a8e2d013e07840b28056813f2544380832b069e49cc011829f0d4e387c04f8a05183e0694192858502690a7e380832b069e49cc01182b084cf0abc0118267053e0cc4380834f24e60ac6158867d237204d42c28c1e85631c043188e9c80af1ac443687a300ae046a157c02302ca099c3548055026a0784664815329710a7e0b2800d0d5232b4582811b05a627f468742678d4e26a4380826713761bd42ed919d0269027e41290e7069e387ca2f809f2275099e011864702ca1fdc7168f5306fe04d2068c9ad058a03420d3d4c121ae04c2068c54b1395008e01180d102ca374409a81e10d121abc0a9886d0cc24c7c5974057a3ba4dac5d1402380ae153c2a6802312a204460d389ac80471c0402b81111c5a05946e886ab10da1e8c29483330a9a14cc068802502320dcc1b2898312a2480c04180f906fa008c06c41118a520ccc02b854f0a9a04444a887010c724d049dc8ccd046f260c37a4111822218e44a8415b846e060c07c93f50235044602b8701022204643788529004a467c3398621046e247c4a84111858a254202bc05702b6099c14f8951014626741998639135a020c2568110853f099c4ce87011306272c37c867b1c663332133c42905f632420adc70100ae06ec09a80d103c2))))) (q (q (q (ReplayFast.packedGroup 6 0x38a46e48e0b1c3a02f606582a108a6093410e87e30e4a3ffa04dc693008a02f4348809b1a8502f60008367002219c436785c70de9026e00086730ce21a442f0809b15460b145a7409b80020d9c00885e30ce21b3c348927104f64c5c0a08d4b0135025e33886cf02a5015e36c86cf09f2067c2b7400180020aa434886db0dae02fc936822c800736547148e3703220942000c3e500ae1b645cb801100021a4418080070432367a000c693008a3ae434885e30cee1b6c36786d703c21c540f991a104d6094c2fe82cd038202f498b8001229a000c1908c5f0602069a001c6910d0e30e4366809b0f562e448ee8c3280034684348800300020c046fd40038d220c046fb40018d221a4c0008e310aaa443c6aa86531b1d000622a8693171633b40008d551fba110c0b640018326000c00088791ab60a6c6ae40038d26057c07f90d71ad235ac001845f0e49015e15686710ce647d400886910bfa15cc18093b680230f9404b81790022035c069841300ae19cc33886db0d221b5c7098113045a02b62ee8bfe80af0e5434980d301ae029c0518691058a050463a8aa30216355c6a58da51b5633fc5ff8f9f08a616ac39287db079e0f44254932280230044056815b02f2025c33986710d9e1b5c08580d102a2052c02b40d1821619cc36b917d135a062c1ad86710d9e260c89786f71c1e084c0d281a9036d02b60ad8179012e0f9433986710db61b3c008810b1c42094c05689ad036616ac2ee89b1129e00c40de8dd713061bdc2a78e0f034a10d46c38e2504621e4c4ca40ad82f2042c1618097015a084c3269392815b05e408582c3012e388436c86730ce21b3c34885dd1b9e351c2da827b172e3a7471d86f1037e09cc71c4011812e1a445ff93930c9a025c3488bff0ce219cc2ee815b02f20044969869319fe0f9436c86770db61b3c4d691e713b603444c18b8d0dee153c00d815518760694102820121224c3c6ba40978d26011433986d702ce45f404b91f516b602ec43383e501a61b5c05680f5127209ac8c940f59c2603d41128d9e815b1a4443280ac81eb1a4418040978dae059c3488097128a2ffa04bc16702f20d6c1f286770d221a4c08580f51a2233dc5c88e3507fe37fc70c83670076383c83d8d990322025ca2740f582f2059c33986d722fa1b6436d86910d26346c1528cff195a03d46ff8e3505a636bc416812f23e64a0a0bcc6930089059e349804502ce1b640bc8011058608245cb81ee841319c411a41ef82ce05e400882c307ca1b6433886770db61b3c3488693017606cc1eb81ef25a633fc4ed89cb171a06942a78c3b02aa0814100871b21224c3c1dc841884031a4454441ef8176062c1ad86710d9e260c4e586f51c1e06a40d28ce1036f35fc6c38dcf068a0a848f141b38ce21b3c1cc8236802319cc338869124624924165810b00222ffa0bcc6910146029c06b80d3058a05045518dab1aae4ff40bc84391b4d059e1f2815b01ae034c9fe8691262e02b63498691015a094c0b392d319fe05e43488d4303d60e941f441798d22336a0b6c8791fba11040d941679c5638942f38d6482b72d6c8fa86710d9e02ec0a9c2ab1615054633986d72139052e33986710cee19d4214858a82834cdc4d681f2824b1a440f9816682271a44180869303e6367c0228aa282171a4464f40f58d2207ac15240ed8b560db206fc7911715036631c814080d733ec035800d0bea0e8c54282dd172901ae06c8cfb008a2e545438d1903d601aa06cc06719f603640228d4881b32a145ca80d9001a0e8c6ea8bfc81b31b0c06c8045262e03643658b95251229dc69b859f035e1f3441580f481b32e5434580d90f4e1eac41d86cd0cc6511a06ccb9501b203fc46540d9972a07ac17640c59e3a037c12b4045808a0312061c2df24a5011601180450a8a024e19781110c0e057c01186a904a618e4120816900aa474c146931d0bfa31b4037c30120e23a9c003829b03863cb202ac32f00da020c04283050296051c061404581ce0cd402a80451ba2044431c811300de053429491b700aa011401180630d5e21b43d18093085604948c980ed0216078414680d9010602147ca8ccd077200cc7198939203e3f2c685410b808a042a076c639029a1bec3118a6b0cfe03b471992ec824b18e40a685290c3a08ec11f86fb14ce0d640d1871a8127044431c8529236e008c28f8be7029219fc3bf86210c4e33341158093024a4fd2037c055008a044c2948dd10d5e21b43d180e7066a056c0b681510dca044c294811100de054a0b6c1110c72039a0a9d2930dc501be02a8045022614a40118dd10d5e21b43d1806f0456024c9fa80f92406039a0a8c06300aa0114089852900463744357886d0f4601bc61580a50222054437a822b0da21b54049815b27ea311c092c0f91a2d01be02a8113004615342a78529022204940a88ccd00de01b403992f520922262092c071024a02ea0a8c055008a044c6e886af10da1e8c294811101ce0cd431c815b0c4904960228dd10d5e21b4115823b012632cc5158c30822701540228111199204942f1811328da13a46c5411380aa01140118c7100aa0114089886d22062fda089c1250bc6039c02a81110c72044c3e7886f220613a46d84113808a044a092c0e700aa01146648023022218e4a5c86b110da21dc3e98c710227037c3db833502a6) (ReplayFast.packedGroup 6 0x50b2066c0cd28c101e6a168549090a0dec2e7929b061201e20d9d3550822239c09381a99cf60022010c4ed0a5600948f680770a660084566884b093a19b48b393e71c91069e0128076800300041d541a1800232aa082c0010209067e0009184833b0004531419980022bca0cbc00103e90656000833c832700040d0419180022ef20bcc00115b105b60008b3082cf000451b407d800201f2059c0010165056e000919e82ab0004288415380023ada0a8c0010c85052e000913e828300045ce413780021822096c0010699049600087dc801f0004007412380021712090c0011459044e00089548217000486e40f580022172072c00120cd038e000950281c300048eb40db8002269a068c00101c5033e0008280819b000491740cb800244d2056c0010ac9026e00086e2812f000434240958002422c0e4838d227e0c6424d4043808a024c2f2810f0126009c2f28023008614b42778e45188a0b6c7d3932b14ca336433f8e5d009a34d40c186271ffa15b41238da88127008c6388bf70046010c303800d00221a6c0af809501260cec35788a919d64714436886b10ee063c3db87ad0fa60c2ca17835f01c20a540e18233019a1e343c78b4323761d540ca8121045e0f046524093812a008c0088c3101262c1204ac02309a101c61968424802f105c20c8e4d07aa0ee2008c0010086004463685e3008a1a9c3238fb9225e005c36886dd0c7206ec37a813515fe11cc1ab9197039a2d34469819722e60c6426e89130fb9005e00885e3008625146364011903a046a001c47524ed000600b8011000601c400089e90d22089c10d8dc71b9e18146e785ab012a36f494c87250fb60c446e084071b9102563498dc480030254000801100e227a400b80030d221a4c6f38dd31b6a4da410f8ded0c0a025c6e28ddc812f16ac000803b012e27146ef409787ca468400085c71bde115c030872508be062c0938d71031e362204ac003000202540f981cf2422094c0fb80530136379c6b080971bb9026e04a81cf03ee014c0f9825324220044001821b1b8e356c6de809788820fd47ee4095802201c603882210436366a038c0011b3a08646da40178022000434885fd17fe37b410d8dce8023000434880110bfa2ffc10a8ded002e000436d86d7039a025202bc3e705490046008809b019601c402b80ad012d032e001869107ca18149c440ad8d2202fc0f980ad0b9200fc08540ad801a07cc33986710bae10341108dac812f026c03881f300ae00442d580030196172405680971c35032e9c48cee815b000400193690b5602b41108db2815b115c1108da51ea2368a04dc0570022173c110809b1b5d01c602b80710442026c6d2407180ae004400180710b924e2400684130332005a038c5ab000601c404b84530002000c9b485ab015a3d446f840ad80021b6c36786910dae0c040e28370812f00049b48e2f23463852038c0010db61b5c0cc80ce80af004400180010db61b5c6f68de70b9e377c02b80cf0002000c0088ded0b9e377c6f380570196367202bc0010d22066421381f31bba358412984308023000436d86d7012e000411382251b39000e00880570d2217dc00180010db61b5c2018071015a033e4a78286815b015c00180010d221a4c0228aa3044e3672038c0570bc619cc33886910159015e0388011081e000c00080568023000c0088dac81971a44551803f017d01c600180010d22181402bcded002f08846d74011800208846f44003802e000c3488bff000600440008057080637a4113800280af178c02b40038022000c20284031c69000e00180708137000436d86d7012f07344a7809597c207ca038c05700e2454c6e740718002086c6f640578ce619c49c992690bb9000e0088691081e17f402b800301b607cc99b80010db219cc33886db0d9e1a4436b90231e1e1784256846b01aa125c96a89312699015e0018011081e35ec8d080010db61b3c348830129820dc2008c00d2666004423389e9228d000e0018df1002f014c34989e90771000e00086911bb6000c6ff86050bfa10142d58df3002e086c00340178002376c06482b72346380a001c001044e376a000c017000245840018001002e422c00686910d260ec44e184ff0aa617dc7128e2b012a386200bc001001a1a4c99983b10023048c1f8873680074ccc000c001002e01c4014806d20de4c9a000c011000607f400085e30ce61b5c4a78fcb0c46015c04d8096817b0b1c114409b85761a4434986871a360a946568cff1a9207ac35082d3093e1b142bd82290f0a1de204bc6911a86015e00191e1007e0002001c0030002067400840038006000402b82c512a2049202bc09b0006025c02b86db00021b3c1b780110b5602f4754844f07b203943488693221e36346f88df71be6033c7a840bd8db61b3c1b786730ce204dc20385730de236346fb8df31ae623dc6fd409b8db60004367800306de004433986710d22035c2078f290efa04da001c0970db22e5c00083670022026c20284010b8e101c70b8e291c16032c94c87290005026e008809b031602dc051800106ce16ac068849707ca1b6c3678411194e04b405e8d931b8e38246b780f51af102f605e8d8f1b22032c4e240bd817a35b46bb8dc11c0e03d617881c6817b033c22980f5017a3d446de40f59ea23812068c3e50d221a4c887840b1b2a)) (q (ReplayFast.packedGroup 6 0x43da0b2c01123fd056e008911c82af0044388414d8022346a0a2c01118ed04d60088cb6823b00445e8411b802232f2088c01119b503ee0088a8881ef00446a440f1802234ea074c01117e1039e0088c3a81b7004452c40c5802233fa055c52d0dfe0cbc055835706aa2b12055d35f0df21e6c698409380224c5a022c0111801010e0088b0c804f053403b4023895e01da008c0e7002201140118111066a02ac44f80428023008c008811b0126009c5f981350bda078406240d785822eca049c0e7022218e401380930b0e008c02286a70c8e25140b48d0324e215cc20092bb0725033e25784b10cfe18e4228811c804f009c3199099023502868ea8076804f009c0b28c54804f17942b180a10c720cd4096802681834cdc12140bd82b601da058c51b00ed02b61e48076814b18cc8fb409789ee4d52048c20d1c7a02c40488095808603ea048c0b11c7a0ec4383820d0a5a154c129815f06b617dc3028fcd0122036c3b88731012a3abc0608ad6812b033c13f900d0442424a01fc1e1007e350c0f58b58810313cc646800c80b7016c131816e80fb0d3c92d4079805a262a02dc261278a1da43b591670fa20bb412c8362805f18ec096402ba67e01da012c68f10f9008602a8498801342d485885071ef1000e27d86a30e064d548948d63004a000c01783870712016c010852d0a56157c73d8193001100866b1802500b6102c00180310056008438188170b2e026424a80a5236223fa02dc003005e44a49aa802502e2049c32a8d630e0625940d4400380f244a4001805b0caa05c4078405b8006009402d854b00fa25f4093407d804a000ca30813280b700940018d6322524d54351870321b206d46a9835722ae4ecc09380088007000c02d4079804a358c0a2838301d250b2038ca9b01fe2b9a012c003004a016e381833f00422c6c014d355059223fa012c0211ac64d5400180250052286c1df885911fd00a60128d63005230842338d6300061a8c381942d162a06440b38095061e18ec0564029804a44a4240802101ee00340128d6322521204010802900e23c9c2f1935500061a8c47f810b1636016c63e8b091536279c55340719e4e00846b1912926aa1a8c03880d5038647b404b807917120954805407987d62e2412a901080e33c9c55083eb221a4042014c029236623fa012cd63225205c40db865502d603a4610802f00f20fea010c1f300071c0c04084fb26aa44a46b18003004201b40e180ce8043000c04080250e060084a16855f13d201c431c80b304e21d8c3124071804250b450d81ab010213ec8948d632342049c99b802500061524299919d0bc64d540f080770d461c0c06b833f16aa3d4c1aa800913fe03e403e849d00e202f417687a70f4220ec8b8850b03ca4df49658d44817b2e5408f80bd171d01c604084fb2252358c8d08021285a286c0d5802500064cdc351919d0a6615244f480e9024e1e0406b8b5506aa27fc9aa800900fa127407c87031cb20a441f2807702ae06cc03841578192086c78381570e4a3e7c74b4157843a3fe4230904a81af035c027813281af07dc06583090bfd008606b86f10006157c2a5853309f6358c040863d0bc60094351870313d2008400685ff0c8e06f401291a102ae27a499b807700e205b4452849d00f906f619a89ff0136327413a89b682db078403b815700e2229402784691ea605b47a98b951a7e30dc3148cd682db05b46688c1b170a2d820b6c1ed083a195c02c407194da2a0453a8c8b1509008606b854b010213ec8d0800313d24cdc299863d004a1a8c381833f16aa192c0b680f9009e01f424e86832256221c03881b314da2a0c5288021150906ce01280771ea6020427d8d630bc6078436381b318b62cca0d9c13d16a2142c5ca881b10724df45c7416d810213ec06b854b23420fea06bc4fb1ac6000c235808122524d54351870321b24be42b784810dba1b8425681031e1e035c2478ea90011035e27d87030ade000c6b191290d464364240808113d246847b185ff20e6204c5b581228007035c27d80811ac627a40748003285903a638183f281af020427d816b00a627a44a9852b0771020627d808101d2034c06b80a701461a8c38191291ac6243c4a9915f0dc214ac146816d067e06f465181b2837b14ac017905907f505b68af80f1090a4a6c0df40f1801a254c2958d5122ae347c1fd40e981020ddc27d93550599025e012854b03fd020627d808101ee0a12040c4fb1ac644a49aa81bd0dba1b84143852d139a070c0b88081038a1524a168601036d020627d9355225227340de8d63038605c436e852b0dc20a1c29681c1004a1a8c052808101d205b450d81c7279e049c01680ef01e2092c30d8096838f27340de86dd0dc214b4295828709f607049aa91291ac6070c04080e9026505b60e3813281d315b489481711ac61a8c7d0905901d240a40b641c7a25205c46b186a30e061f941fc816d83660034072816c838b02ec49e8448838714b435180d50e16157c86c942d0efa00220e0ca99104a0ec417181bf953200344128d63004a1a8c6a885c7072617042e78a1b0612204c04b41bd89f627348f6854b0a9206fc05281bd03822a6424a865483832c6c47f41bd939a009435191ed0a9615240df8d6326aa1c0c0de832d0c6106fe05d80d512a506f65b488fe83771b7488c41b78ad6) (q (ReplayFast.packedGroup 6 0x20a2004c0d501d60022007c103001e07541058a3c808b01140db94a680e7529c022406f84a23bda032c02d05be45540e78cb113a10036859800d217500be0d380f90a5a00bc07b809300de10747d38c451c8a0b6c0c18075093a0e5409d844b20ea143a017c0f90a5a004c01780c51f4e311472282db09de060c0678da91a6a15b2017c0130a5a0194250807300ee01f403f86d5005e04ec043897504ba4c8a043c0f902fe01d423d8341002100be250850b0a6615bc27c802e80ff03e42968189030604ec2858533025a1b444a5856f24ca13e400c88bf047501f619a8639025901ce03980778c5605c419a812c80e71a34032911680df004c07b8093018a03e4346806501ce21f40889171108e533c09d9219008616fc00840658d8e069a02bc0bf02e2010c0f3801100ae025a031c7010de619344e540598a5e0314296852f040a0444829805901e21b1c28440598a5a08140788535029900be12e94408027018c02c82a5005e007c00980110c6a015e022833703da06d2019c1a90bee00ca017c01f065e00bc05f81ed00c900ce302849100ae07cc80c4027803e0cbc09680130066053c10280c3013601bc03b80730e36009a03bc205029e0cbc06982330dd2021a037c209045e08ca019c01f02e2007c363803280c7007c05f40338022011415281ab28a9009e13b80330dd2009a02cc01f008500fe2bc868f0d8e21f402283df0299009613d85d0803f007c1b4806300b214cc008806f0af618b436282a50d1604ec0a7803f0236009420e8bd4803f007c02c835706aa01bc197807d029e0814107818500db01b47894063803e016437486ef06ae0d54197852d0a92018c99580bb0106480c0c2831b02a601dc2b085430a5a05e422d40778a9202ec041852d0dd21bbc2468aed02f218146794063803e0d541ab80590dd229540e0405980b21bfc6a980590dfe018c379863d0a5a0cbc99591ed033e069c00f8355002201bc2bd86070a86252c0ab82ef012a0ec423594c1028602ac09d831b025e04fc0c890af216a3ccc271811a80b301bc197805900fa053c102807701a6009c104807308d21c5c927913c80fb0044362868b0c5a21fc40581931e4a031202cc01100de15ec31682a50d1606fc0a6803f8d8a129c01f841d10c6016442a853501d100fe08e86a11e7d007e0378607065e022c3808091087a307c4d8801f29424d7c031826f1229007e3809345183e0b140378607012210f493a801f135a125c1e98147122a01f403f81b3192e18f4097810d002e178c115803e803f09ec23b84730cf61a9c031801f0a5e0eb2045c01100de18b404e822b030e09b411b80b90a660684045813b029e06047f3813481170cbc04e818704da0044037857b0c5a1a2c131808b24b1098e1028184834301bc1528011065e14bc0d0814f030908de04e832f00de0a9433e83230386053a05cc0b90df5061e04e8239045649d403782a500220cbc05c81c3029e0814191868305a219f403b82330dea083c116841b0da202ec803808310960a3c0c3916705c9070e008822b034107062758a64834315ec31686c50d16218c9c8841d023a33c408d40b9802201bc316857b013a08ac31e868b0e250276008806f0af618b41978325064204ec0a3814f0d0619f404e80b90da2070205cc6f70dea09ec299863d15d6060409a8e450ba1027619783210cfa0c940a7813b002201bc2bd809d0da21bdc37a85330c7a068204ec32f025a0c8433e8683064a053c0a381c301720c049368a3d024202748048130817302e415685d10df501be129832f02be03dc31c81690042090402a8bff03b617f499b804700dd0686575811081ab098c86240d3829e081411b40979082039a045c41d02210196008816f036a01941e682a480ff018c37a406584ce019412f81b680cb03e403f80910e0e14b419992430ae203547f1803701163d1c00d8065012e1aec2c989b111650196032807f800603e4921827101a601fc053826b0ac214b41338e2700c6307c0d0816708b509c607c826b04ce490c13984f90122415404886050bee015c98d827084e709ac2b0865484e30254806426ba4863904296833303060694048926500320fea01bc3730136034c13f803684cf03e44c24263a19a141c7be424f8dfa4fbc1278835016a1742130c0f121fa0532058c20101610966011820109ad095e1f283a880c30f94030400d87d6003212ac3ef0019017602e800c80bf017c006425187e20032126c5f50019091e1fb800c84870f0c006423f8a0212e20acc50102b108ee280919480ef147403b42378a3e01da119c52100ed08c629180768293052403b422f885601da116c54f00ed083e2a68076841b144c03b414f829e01da104c4b500ed081629480768403149c03b41ff8bf20dea0a1c6df028507d625784c883e31a7c8bb4005800a0e2a0e1c32f038507be3638bea82871b740a1415582aa31e20f6c6470d4e00f20f2c1af05150776006839f07b507367de86bb1fa1071e4c085ef076107162f481f083870b842ec41c1865a077200bcd75002d00fe00884db007e2dc20dfd05700ed016e0d7805a802300446a141bd80220a7200fc011003d0106008804080cb004403241b7802235320dac0111a8d06ce00886648357004455241a980220e6a0c9c011197105c60088c7482df0044432416d8022) (ReplayFast.packedGroup 6 0x4c40c68348807f0014022870506660dcc02092490b260ec401f86a5268a059c2ac403f808a01041d8803e80af0114020801907664d1400286a3022500262ac80570776002200cc00500321c14199836f021a530409840579bca33042ac4053800a1c1405e4049800a019c002825f17160bfc02083b100921e4424890b2809301040bd87c6808f09345c7404580ce0012021cabd1729010612d8004807f0f842ac4033a99a46c2014c0050d4a034411f814a803b00146b180052252001400e803f0da60cfc35b8033099600a2019c0050d6e00fc00e86d3067e00cc02084cd005303d4014404180821362014c00503e600a201dd0c1000900ce00286b70a5e4d5400e803f03e632cc16486d3067e0804363852b097602d405180b70e6a084c046816b10d2038c1f182d106ea05cc01980430076140c528403b80763a2c0b18f588077031c01d80610e4e1f5c12b8e8d1ff6086c7f240439f3a3e5c0798f9a806707cc0ae855a804b1dfc01292790ba1007600286d3007e0cfc297852b0066007425984cb099a04cc09380b70e6a297a019c0050da61b0433d803309a604e201fc03f0a5e14ac2488045003a12c426584cd0085011600286d322461b02021c16b228e02dc020ca03026500fe01f852b1a5e010429780430a561244582800503724d5416482c12145010e5368b61179e079456e4041800a14ac248935518d631540029355059206e463e90a2807f00142f182010d8e14bc295935503e6124401f8a8d00822adc5c58c4f03ba2eba020c00526aa405c0dc8c54807f124465981f30d16010401f8a4511fa037c80b404199662e2c54b88fc807f0014a0a833927de14cc57d401d803a00fc00281f70d46032a01fc005003a00cc29584d30da600fc10086e10dba0b5c0218f3b1ece028c05380410265010e002801d00661b4c36e86e105ae14ac269803f04024d541478133220247d45ad80418ba2049c4be833f1c9a1adc5f685910c3650b201fc0050dc21b749aa867d033a07dc09980ef024e028c8fa8089037500ce00284d50dc21b7496084d91efe4d54019870b220212b4787828e8067001489480050066136426a86d3008200fc01e4041800a136420c803f8d6e0482019c00509aa1b4c01986bd0d4a10641c74033800a00cc01f86a50d6e05ac66983e0807f00cc0b5803f0296054201fc005006613540b58c21211600747bf86e10dba0b5c34086211026286a019c00509aa1b747bf801d0dc20b5c10084d90da64b0419f803f0cde028c053816b00660f8a01fc00509aa1b4c19f86dd1efe007437082d704024b049aa81bb23ea2d6c0b583e3000a0cfc019d3b70d6e03440cc8f010632093a00ec00526aa00745e186dd0da61b84019833f075e1364027804903760a341538eb916b60f8c0b54033800a2f0c29586e10dba00749aa803f09b2013c024803303760a348a382a7247900fe5e1852b092200145e186dd00a61b84026828d0376080429586d326aa00f401f91f516b6174400286d327de41cc4dd8813024500fe5e186d30bfe00f600286bd0d4a0e3a019c051084500be0f58c30804f000c002401f8d0632c48828326802713cc25889290212241a008c0650046032a002c027000a044415280c505aa004c07b81e30021004e0a68027018a127c15280050d9205bc0098af101f5004e0b78013004e414c0a68005003e1c041528057032a081406286c9022214d42844027829a007c3808027190200bc08780a10a5e0ccc0c18149004626e448a8c0d059e04641a8803d0026154c019403d804601b472e820f016100be013852f021e007c19981831fc2320448a870100260014181802f010a09fc08c8a1923d608ec4dc8078805f14bc0878333030604ec2a9836b09e601d2013c027094e004c29a8005054a1a3c0b78e4301f5009e15282010046009c00f87010662004405980f70af6001416a868f0d9205bc43181eb28b5009e02180050d9205bc152868f10c6459c6a0401f800a1b240b78111054a1a3c4318807003e03140a681d90021007e00f80130aa60a94002816f0d920b548bc80f90d1e0964013853309e606a48e04027803e0a94002816f0d920c0c347887d239a02b409d81651b99007e0098553054a00140b786c905aa45e407c868f10fa45c4088814d04c2231420e80fb01ee016402b815b03dd004e0a682a50d1e0014364816f226e004c02182a51a820012009c0f1034e129c37f8005054a0b5434781110d92004c08280f7002210742bd801f0f6a1e9c3d0884d22e21c645748f170d2a1e2a00fc0f1002600bc088401381e2069c2538005054a1a3c0b780fb027a4cb40db84ef0a5647b42998068800b001407381110026007c0b782a5004e1b1402b80f6804f010c34781e704d2150406d401f8576307c0b64005804e039c07b82a5003e00fc60f82c3000a01047504005854a4d1460f82c5069e00143538063007a2d3c0d2822d0386496a01fc0f7007e0a94362816f00e500fe01f80f701f2007c152868f0d8a05bc43f881f105e044402280fb01e205140408259083a0982022c0f9003e069c20e8011272208ac29584ef212e205c3418d96807f03dc0b7801f054a1b140224027804e039c1528169036a05bc01f8010804f069c31c80e7004e0cb40b481db17fe17f40238301000e06f47e140478c724d0402340758352)))) (q (q (ReplayFast.packedGroup 6 0x1dfa049cc41000902467308004811f50b4002408da7de0012045cd630009022600489fa810f4594002408594360012040c4fd000901fe27d800480fb1ae4002407b8dfa001203cc6b7000901de351800480eb13c40024073801231ba038c00918b901be0048c5480db0024628406980122982033c00918e1019600482cc80c7002459f4061801231ca02fc5f90009014e0048bb080a300245d9404180120b2201cc6bb0009005e0048aba801f0024635400d8012302a001c059000e000c007800d0072010413e801704f200140278f0f13d2468499b81d3022a04bc00e841901361acc00a4017800e04bc00b404180a63f9410f9018802f043c20c8051002d00e600482c9001b0034007902b0006087c853400f8006003402c8039000a00248f891e70d4a00b40eb8c4109fa1b4436a82c9001e106201cd0a7044a408c7fd4003801a01640018005000e1aec094905b000a17e400386b723e2408c10a885901ea0ad41098ffb1e5e3e8c854829100723f240308725043a3fe4231909b07224292001c003000a17e408f4003800a00242fc800318e6080c5d94003800a0164006821926f61f342fc82ed0f4e20ec02f80051466001c5fc8129000634cc1b1835f16f606bc19c82f1186a2a0c78f810d1e1e27a402081f280bf017c10c85e3040641b4965405f800a17e469e820317ed003610d8059001a017c002902309e2416a02fc00d00b2089c11090191fca00142fc80070d6e03d421081f4801b01640318051001a00c41dc400d800a017c1138221203200347f24063800a017c27e841902d617e411084211fc9017e02c8005000e089c02f902320ba1adc78781d102a5017e003805f025e106202fc005000e1aec811905a80b3001404780050bde016202ec5ef000901660028059011e3c0a02cc059048e3bc202cc06f044e3bac0048b5b2535015e00c8a7080a70864112905c80670064526400d8bf20842003c005070200140198007217611cc23a942c800f0014003804d09ea0ef41db800c80670014003804d09ea0edc4f491470ab1001e80180070442420a003c0052006013427a8225270e433c00385ff0b9e0aa4019800c809b44a40024049803a0cb405984d709ba1a0c25884b322160ed402681890266007c96e94c10472092a022c0310083251c11e923a807f13d40024037803a46645d4403580122d040028037007e000c06f8009000a000c5c581af015e203c19c8a9527de03642998b950d8a00d201fc0050dfa459201bcb93001200dc5a0401380260eb201bc00500062e2c27a8d630bc606bc5c78615006e0ce400286fd0d461bd431e86150af21a2c0018b8b035e2c8c5b08787072e318c54d8843166602a48b740378d160074a0a83610d8e1f3401188371a1a135201ad18715f61a2c5c7402980122d0200ccbd716da002400282d3004e006462e8ced035e17bc2f18cf5051626bc0f5806b0f4a0ce419d93ef18463c2c57340198012009c6768c5d035e2f5c67a8009000a31745b6828b15ce0b4c0f5824d0f4a279c19c833b00d64fbc7858c228013001417f8005008a01048998003001200d400c9059276607fc24885588033001401f81f3008a00640149133006e023c80180490082079c0384035806a001200cc019037201240148041196a03fc9a28c1b040e32ea01fc01900a601140dc803e80a72724002803706621a8c3828fb106a6014c5e784e7135a03b4a618235041e2de466a405380ae01249a2822300a64d249a84057808232d2029c0490052010407f8cb4807f00fc00286a306620104024802901fe27b47d8835317ae00dc9a280090e0a139c4d680ed298608d47e08cf916f2058410781591ef900fe0028037066200a49a2913300121c14273836f06a6023c7e092bf1efa058c6508ea2806f0014899800311024d52014c0052266178c9a28009005229743648045150200140208a71093e000c0248b3d1df645640358809100620ec9ad8a4b02aa295c4868a828053002453a4019800a002400c800314f900660028049000601049a28c2d19da03fc9e387a91016130424f8d088013011400c84910012006612f80048013001402283330e0a0dcc004801900ba017c38a8ea31f820dbc155815f00ae1564859908b00522b3c8628f4d184201ec1bc800721a21cbc151845d0faa087408b841f0316433423985d08033015c00283330e0a0dcc0048715008a0dbc155815f26aa00a400c812b25ba05fa014d133000900662ac908b1e9a3084003801913d2072200cc05f01d63eec8588f33216e42d422e818f054615541324009800a011401f809109220ccc3828373058a0af41b782ab0082002401b817d02623aa400c86a3046a156200cd157298100260028045007e0ccc382837306de010402c80f9020e0064031826f258605d41d8800506661c141b9803f04de014c022809109220b1415e836f055601049aa855922660024610908b0d6a00a47d487e680c70014022803f0122124415e83330e0a0dcc1b7833900920104146863920920ec409d81a3135a1564a37847508da085c56785391831006600283330e0a0dbc01f8059020e011404884910082006414690490762053c18d8559226600a42ff4019800a00fc1a5804126aa0ccc382836f00b2041c00c8045012212444a78813047a360c35a80e5026e156202cc18902fe) (ReplayFast.packedGroup 6 0x1ebc3d8880510be20bc792857f0b0210fc12285370aad000e7a98e8504a63344101800b0072370c8168c31015a026412080550006110c74b401f801600e42d58bf7040602ac7d6401d800233d200cc00100f6002c2f1815f0032001c07f801b002a2fdc34f820312060d0c3d3833906762114042863d20ca34fc0548c3080370054003800b0bc6006c00e82031912019a00ec01517ed006e5828015800e005400081eb0bd2304c06e40158bd200542bc800b0072001c0f5804b0111005600385790bd207ac03e809f093e128c252820303d617a434f82d30af20e9c25e93e326f61e843c187af108608a40f888ab05f2092429e8283019246ec0cd81cb08c21d1a004c5ff0015001e5c78007008207cc0148a950012002a003c0010016005402f80ab0036001c01c85e3157a2e5431c811f16462e4c30a8ce5038a1b1c3648dbf0c7a00f459984010816239c88a8241086e29aa00dd20100022db200ac00102f6002c2ff85e30176010a009c05f00150046037863300cd002e02e8005800a1b1c0058b2317ee0934044400b80020014005802700222e2c5b68b8f0a6a2cf406f91828023000400286c7002233d4126831f19690046008825d167a3342008c0050016009c05e85350d423c9478c880d077a090c3d58f851a7a51048978f52801700040028cdf1a1e2ddc5f18b3d157e3e12002c027092200140638d0a800b022c02d807b00ee0274845803502ce049401582d1002a233c0028315062e14cc106809b0c56002c00880010066009c005801300362cf426280df1c19006e0008033115e213c06f8b8b00c620ac2ae40158002022c02d8077013a00d40b3802b0066451c1c6908b004e08c411985330dba25147a9800b0022004c00a825d00da2cf457d8cc6802b027401a8077024a0b440458fd300b613140238ef480270004019802714fa01648e040118002009c3628b9500d601cc53f81f91a59002e0008056800b023403d80770636030c04a4001800202e2001cebf20b61f0483f400180720074005800300020304009801b005a0114a608997001600e400e800300f2000406080130036011419c823d05be01ec070862b065a02cc04383c70bc6004400f81df09aa135c2bb839501f2013c00282bb0b9a3844a5383fd00a5001601c88fe800700e400e8001001601ec024810f01f20cb40598079004e124400180df00b2003c0118005010206bc06682d10029008e01c84c7006d005624880390bc6001405889af1a6d003e026800e801701dc011801500ea007400080c1002600b40058133021e013a00ac077007e007400a80a3014e391c0b380250141005601180150122013a00ac0650002030405c85ff007e00742c480b700ee044c4be800b0266005447f402380ee008c017803f12fa002c012c1970265008e017802700ee01ec01f80b9003a135401b8023010245a4012402f80ee01ec0438075003a00040608013005a00c40058ca301420e5409980f900ee024c2f18223015e0ba40f5802f011e1e845fb910900cd02be11182e70f4e1e8441d87ad0b522fdc61880671a7a0cec0f840a1803a009c03b807b09aa05ac01187350049023e0f58d3c81130c7c5e7407d868e5092003c07d000d01e603c800680b704bc00340398072001a01ec205032900160028fd88077198c02540358c9a11cc047400b80f640c2000c03f00020bcc01186c70016014400b802901421502005c001017e010405c81f3001302bc01d4001809e000401f80270172178c004800f17de34bc64482d3135e0f6c0fe84b71a6e0e54938805f006d00260038009025203e405c8001007e010401a805b00a20b4c0f382ed0f4e20ec2f1802700ee019c05089af00164e6c0448061072a023c02f84910079016e160875700b500d60f385e3008201a452b82c119124aac17881f31e35002600080350012294201ac001006a00260f380b9007e007426e81f3072a178c020803b00120f6c05a40018082005c54d8a4b004e02e458085e3035e00043638add063e2c12000c0b900ee00fc12c80230002156c0858859010902fe01f82f300461b1c1608a950172178c56e831f01690206003816b0072292203fcf53032a32ca026c1b900dd001e0268081000e01fc026803f19da2e2c05ecbef1a5e02fc6844007817a01fc026803f0922001c0dc8cbb179e334406f8cb5017f2cf44768f84817b0204026407f80fe0132057cc8503d10196062806480b329f40dc8a6c80671a343478032800b0954002404f806a294201ec01d02d6135423986830249000e003800300b204bc03d803d00f2013c87283b1099e048480b82210432428c0a0905a809f000c0038059025e01ec01e839502d6013c01bc01d09aa00dc25880bc809f0164003812f000601ec01e83b102d6013c86d85cf0155013e1d8816b013a010406280bf0bc6171c2e780af009e2e6c065406d967a0974036404f865a013c4f491a104fa435c23481750135032e00390190072405a004c00901ad00960048024800b073400240c7838e0012062c3770009030600480c0818705cc002409981320012025c04b000902fe0049338817b07fc00240bb800a002406c40b99302001205bc00500122da205ac00918f902c60048ad0815f00243ad8004815b00248fa40ab96360012050c009193502762428004812f2f0400240958012)) (q (ReplayFast.packedGroup 3 0x33ea007c00115cd0036001800d0016017c030400d800201ec0338071000e2cf4007800b002201bc2f1803903d60b740fd8861014a01a407c800d107e14b4028832f0f5615d42cb9427031212540418016801f00041d8806700e22cf4005800f0922025a001c01500ce009c00c801515020054697807b003600542d5800b0072000c36386c90d8a00f46178bf5078e080c6e54003800201ec00580790072006c060801519ea006400385ab0d1e007c5fb82030156000ca2a86cd21d607843908c3103e2008419c835d106a0314816400380f6334434f82d3036206b4347807f040a0c34250810101fa000c15f835d03e2) (q (ReplayFast.packedGroup 2 0x2400585e3000e003400080051ea62b0a002c00b000e178c56180bb196500060138005001600e400084911a5e334412e81b921c90036004800b0072001c006800f1c2202ec57080411bd5003e33181eb009500160048007003a00142f1803903d600ec56481eb02ee004405d800e800300041d840118002) (ReplayFast.packedGroup 0 0x40098003000e34f400585e30072003c18f8cd48003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34664 : (runProg 6 (evenMask 217) (s34664,get4 s34664 0) p34664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 51] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h44 h46 h56 h64 h68 h76 h80 h84 h90 h91 h102 h107 h114 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34664 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R Z7525 u28 28),(R u1 Z4 1)⟩,⟨(R u20 Z922 20),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1847,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1847,Z1847⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6563 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z285,Z3875,(R Z7691 u28 28),Z285⟩,⟨Z1119,(R (R (R Z5044 u56 56) u114 114) u120 120),Z1119,Z1119⟩,⟨Z2035,(R Z5661 u102 102),Z2035,Z2035⟩,⟨(R u121 Z2962 121),(R Z6939 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z460,(R Z4263 u90 90),Z460,Z460⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5295 u56 56) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2295,(R (R Z5790 u107 107) u114 114),Z2295,Z2295⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7164,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4412 u56 56) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u1 Z1675 1),(R Z5393 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2522 57),Z6227,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3505,Z7364,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,(R Z7568 u28 28),(R u65 Z25 65)⟩,⟨(R u20 (R u4 Z982 4) 20),(R (R Z4663 u56 56) u120 120),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1894,Z5547,Z1894,Z1894⟩,⟨(R Z2766 u125 125),Z6646,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4062 u91 91),Z7722,(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R Z5215 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z5694 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z6995 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4291 u90 90) u114 114),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1495 u125 125),(R (R Z5323 u90 90) u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2346 u125 125),(R Z5824 u114 114),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3339,Z7213,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z742 71),(R Z4480 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1725,(R Z5423 u91 91),Z1725,Z1725⟩,⟨Z2581,(R Z6363 u28 28),Z2581,Z2581⟩,⟨Z3563,(R Z7411 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,(R Z7595 u28 28),(R u1 Z42 1)⟩,⟨Z1058,(R (R Z4723 u56 56) u120 120),Z1058,Z1058⟩,⟨Z1937,Z5590,Z1937,Z1937⟩,⟨(R (R Z2849 u56 56) u63 63),Z6885,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4087 u107 107),(R Z7752 u28 28),(R u7 Z336 7)⟩,⟨(R u20 Z1193 20),(R Z5249 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5728 u102 102),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3120,Z7037,Z3120,Z3120⟩⟩,⟨⟨Z621,(R (R Z4334 u91 91) u107 107),Z621,Z621⟩,⟨Z1559,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1559,Z1559⟩,⟨(R Z2427 u63 63),(R Z5858 u114 114),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3386,Z7276,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z817 1),(R Z4528 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1770,(R Z5450 u91 91),Z1770,Z1770⟩,⟨Z2642,Z6422,Z2642,Z2642⟩,⟨Z3608,(R (R Z7448 u28 28) u80 80),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z3837,(R Z7627 u44 44),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨Z1092,(R (R Z4988 u56 56) u120 120),Z1092,Z1092⟩,⟨(R u7 Z1996 7),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),Z6901,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4211 u102 102),(R Z7799 u44 44),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5271 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2204,(R Z5759 u107 107),Z2204,Z2204⟩,⟨(R u126 Z3209 126),Z7100,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z653,Z4370,Z653,Z653⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2485,Z6058,Z2485,Z2485⟩,⟨Z3447,Z7326,Z3447,Z3447⟩⟩,⟨⟨Z864,(R Z4568 u114 114),Z864,Z864⟩,⟨(R Z1816 u107 107),(R (R Z5477 u91 91) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2665,Z6509,Z2665,Z2665⟩,⟨Z3647,Z7492,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3712,Z7537,(R u1 Z12 1)⟩,⟨(R Z943 u3 3),(R Z4626 u114 114),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1855,(R Z5515 u114 114),Z1855,Z1855⟩,⟨Z2735,Z6582,Z2735,Z2735⟩⟩,⟨⟨(R Z295 u102 102),Z3879,(R Z7695 u28 28),(R Z295 u102 102)⟩,⟨Z1125,(R (R Z5054 u56 56) u120 120),Z1125,Z1125⟩,⟨(R Z2053 u56 56),(R (R Z5669 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6950,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4270 u90 90) u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1469 u30 30),(R (R Z5307 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2316 u46 46),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3317,(R Z7178 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z704 u80 80),Z4431,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1695 65),(R Z5399 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),(R Z6306 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3517,(R Z7379 u44 44),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,Z7582,(R u65 Z29 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R Z4683 u56 56) u114 114) u120 120),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1911,Z5561,Z1911,Z1911⟩,⟨(R Z2771 u125 125),(R Z6674 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4068,Z7726,(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R Z5220 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),(R (R Z5702 u56 56) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,Z7003,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1499 u125 125),(R Z5330 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2384 126),Z5833,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3353,Z7232,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z749 71),(R Z4490 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1734,(R Z5431 u91 91),Z1734,Z1734⟩,⟨Z2586,Z6379,Z2586,Z2586⟩,⟨Z3569,(R Z7417 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,Z7606,(R u65 Z66 65)⟩,⟨Z1070,Z4933,Z1070,Z1070⟩,⟨(R Z1948 u46 46),(R Z5598 u102 102),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u127 Z2865 127),Z6889,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4095,(R Z7758 u28 28),(R u7 (R u4 Z340 4) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5253,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2166,(R Z5734 u102 102),Z2166,Z2166⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7059,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z629,(R Z4339 u91 91),Z629,Z629⟩,⟨(R Z1579 u63 63),(R Z5355 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2435 127),(R (R Z5869 u56 56) u120 120),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3413,(R Z7294 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4544 u56 56) u102 102) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1779,(R (R (R Z5458 u91 91) u102 102) u114 114),Z1779,Z1779⟩,⟨Z2646,(R Z6434 u44 44),Z2646,Z2646⟩,⟨Z3613,(R Z7456 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,(R Z7643 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1102 u30 30),Z5000,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2012 71),(R Z5632 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2945 57),Z6920,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4223,(R Z7812 u44 44),(R u65 Z421 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5278 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2212 u44 44),Z5766,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3247 127),Z7122,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4379 u102 102),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1643,(R Z5377 u90 90),Z1643,Z1643⟩,⟨Z2497,Z6118,Z2497,Z2497⟩,⟨Z3454,Z7334,Z3454,Z3454⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4578 u56 56) u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1821,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1821,Z1821⟩,⟨(R u20 Z2670 20),(R Z6518 u44 44),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3661,Z7498,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R Z7548 u44 44),(R u1 Z16 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z4636,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1866 u68 68),(R (R Z5533 u102 102) u107 107),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2744,Z6595,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z304 7),Z3919,(R Z7708 u44 44),(R u7 Z304 7)⟩,⟨Z1129,(R Z5198 u90 90),Z1129,Z1129⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5681 u114 114),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6959,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4275 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1475,(R (R Z5315 u90 90) u91 91),Z1475,Z1475⟩,⟨Z2323,(R (R Z5805 u107 107) u114 114),Z2323,Z2323⟩,⟨Z3323,(R Z7189 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z713 7),Z4439,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R (R Z5406 u90 90) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u114 114),(R Z6322 u80 80),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3524,(R Z7398 u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,Z7586,(R u65 Z33 65)⟩,⟨Z1044,(R (R Z4699 u56 56) u120 120),Z1044,Z1044⟩,⟨(R Z1921 u102 102),(R (R (R Z5574 u56 56) u114 114) u120 120),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u62 Z2781 62),(R Z6690 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4075,(R Z7742 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),Z5237,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R (R Z5711 u102 102) u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7016,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R Z4314 u91 91),(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨(R u126 Z1541 126),(R Z5336 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2396 u102 102),(R Z5841 u114 114),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3373,(R Z7248 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z778,(R (R Z4504 u56 56) u120 120),Z778,Z778⟩,⟨(R (R Z1759 u102 102) u114 114),(R (R Z5437 u91 91) u114 114),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2623,Z6395,Z2623,Z2623⟩,⟨Z3578,(R Z7427 u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,Z7616,(R u65 Z70 65)⟩,⟨Z1075,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1075,Z1075⟩,⟨(R u7 Z1981 7),(R (R Z5602 u102 102) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2874 u120 120),Z6893,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4107,(R Z7762 u28 28),(R u7 Z344 7)⟩,⟨Z1235,(R Z5258 u102 102),Z1235,Z1235⟩,⟨Z2177,(R (R (R (R Z5740 u56 56) u102 102) u114 114) u120 120),Z2177,Z2177⟩,⟨(R u126 Z3201 126),(R Z7070 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z641,(R (R Z4348 u91 91) u114 114),Z641,Z641⟩,⟨(R u127 Z1588 127),(R Z5359 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2449 u107 107),Z6030,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3424,(R Z7301 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),(R Z4556 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1790 u3 3),(R (R Z5462 u91 91) u102 102),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2651,Z6443,Z2651,Z2651⟩,⟨Z3618,(R (R Z7470 u44 44) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R Z7650 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1107,(R (R Z5018 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u71 Z2019 71),(R (R (R Z5640 u56 56) u114 114) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),Z6925,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4240,Z7826,(R u65 Z428 65)⟩,⟨Z1358,(R Z5283 u107 107),Z1358,Z1358⟩,⟨Z2282,(R Z5774 u114 114),Z2282,Z2282⟩,⟨(R u127 Z3257 127),Z7147,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z683,(R Z4386 u107 107),Z683,Z683⟩,⟨(R Z1656 u80 80),(R (R Z5382 u90 90) u107 107),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2504 u80 80),Z6190,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3470,Z7340,Z3470,Z3470⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4590 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u4 Z1828 4),(R Z5492 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2680,(R Z6538 u28 28),Z2680,Z2680⟩,⟨Z3670,Z7506,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7559,(R u65 Z21 65)⟩,⟨(R u20 (R u4 Z973 4) 20),Z4642,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R Z1870 u68 68),(R Z5538 u102 102),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2757,Z6622,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z309 7),Z4056,(R Z7714 u44 44),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R Z5204 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2081 u120 120),Z5688,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3021 57),Z6976,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z506,(R Z4282 u90 90),Z506,Z506⟩,⟨Z1484,(R (R Z5319 u90 90) u91 91),Z1484,Z1484⟩,⟨Z2336,(R Z5812 u107 107),Z2336,Z2336⟩,⟨Z3327,Z7203,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4459 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1718,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1718,Z1718⟩,⟨Z2570,(R Z6342 u80 80),Z2570,Z2570⟩,⟨Z3530,(R Z7404 u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3778,(R Z7591 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1051,(R (R Z4711 u56 56) u120 120),Z1051,Z1051⟩,⟨Z1928,Z5582,Z1928,Z1928⟩,⟨(R u126 Z2807 126),Z6702,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4080 u102 102),(R Z7748 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R Z5241 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u107 107),(R (R Z5721 u102 102) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3115,Z7022,Z3115,Z3115⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),(R Z4322 u91 91),(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨Z1553,(R Z5342 u90 90),Z1553,Z1553⟩,⟨Z2406,Z5848,Z2406,Z2406⟩,⟨Z3380,(R Z7255 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4518 u102 102) u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5445 u91 91) u107 107),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2635,(R Z6410 u28 28),Z2635,Z2635⟩,⟨Z3593,(R Z7439 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,Z7622,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R Z4964 u91 91),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z5609,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2936 57),(R Z6897 u44 44),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z4114,Z7777,(R (R Z386 u68 68) u80 80)⟩,⟨(R u57 Z1248 57),(R (R Z5262 u102 102) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2186,(R Z5748 u102 102),Z2186,Z2186⟩,⟨(R u126 Z3205 126),Z7089,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z649,(R (R (R Z4358 u56 56) u91 91) u120 120),Z649,Z649⟩,⟨(R Z1600 u91 91),(R (R (R Z5364 u90 90) u102 102) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6047,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3441,Z7312,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z853 65),Z4563,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,(R Z5471 u91 91),Z1797,Z1797⟩,⟨Z2661,Z6487,Z2661,Z2661⟩,⟨Z3635,(R (R Z7479 u44 44) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z268,Z3866,(R Z7669 u44 44),Z268⟩,⟨Z1113,Z5032,Z1113,Z1113⟩,⟨Z2024,(R Z5655 u102 102),Z2024,Z2024⟩,⟨(R u121 Z2955 121),Z6931,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,(R (R Z4255 u90 90) u91 91),Z7848,Z440⟩,⟨(R Z1365 u28 28),(R (R Z5289 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2286 76),(R (R Z5780 u56 56) u120 120),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7154 u44 44),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z687,(R Z4399 u114 114),Z687,Z687⟩,⟨(R u1 Z1666 1),(R (R Z5388 u90 90) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z6214,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3477,(R Z7354 u28 28),Z3477,Z3477⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z4598 u107 107) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u4 Z1837 4),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2700,(R (R Z6555 u28 28) u44 44),Z2700,Z2700⟩,⟨Z3689,Z7516,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R Z7526 u28 28),(R u1 Z5 1)⟩,⟨(R u20 Z926 20),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1849,(R Z5510 u102 102),Z1849,Z1849⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6566 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z287,Z3876,(R Z7692 u28 28),Z287⟩,⟨Z1121,(R (R Z5048 u56 56) u120 120),Z1121,Z1121⟩,⟨Z2041,(R Z5663 u107 107),Z2041,Z2041⟩,⟨(R u121 Z2963 121),(R Z6940 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4266 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1447,(R Z5299 u114 114),Z1447,Z1447⟩,⟨Z2306,(R Z5792 u107 107),Z2306,Z2306⟩,⟨(R u126 Z3302 126),Z7165,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z701 u80 80),Z4414,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1689 65),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2524 57),Z6245,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3509,Z7367,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3750,Z7572,(R u65 Z26 65)⟩,⟨(R u20 Z983 20),(R Z4674 u114 114),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1897,(R (R Z5548 u56 56) u120 120),Z1897,Z1897⟩,⟨(R Z2767 u125 125),Z6647,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4063 u91 91),(R Z7723 u44 44),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R Z5216 u91 91) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2091 57),(R (R (R Z5695 u56 56) u114 114) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6996 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R Z4294 u90 90),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R Z1496 u125 125),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2347 u125 125),(R (R (R Z5825 u56 56) u114 114) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3341,(R Z7217 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z745 71),Z4482,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,(R (R Z5425 u91 91) u114 114),Z1726,Z1726⟩,⟨Z2582,Z6370,Z2582,Z2582⟩,⟨Z3564,(R Z7412 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3786,(R Z7596 u28 28),(R u1 Z43 1)⟩,⟨Z1062,(R (R Z4724 u56 56) u120 120),Z1062,Z1062⟩,⟨Z1940,(R Z5592 u114 114),Z1940,Z1940⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6886 u80 80),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4088 u107 107),(R Z7753 u28 28),(R u7 Z337 7)⟩,⟨Z1210,Z5250,Z1210,Z1210⟩,⟨(R Z2161 u46 46),(R (R (R Z5729 u56 56) u102 102) u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3123,Z7045,Z3123,Z3123⟩⟩,⟨⟨Z623,(R (R Z4335 u91 91) u107 107),Z623,Z623⟩,⟨Z1574,(R (R Z5352 u90 90) u102 102),Z1574,Z1574⟩,⟨Z2429,(R (R (R Z5860 u56 56) u114 114) u120 120),Z2429,Z2429⟩,⟨Z3388,Z7278,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z823 1),(R Z4539 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1773,Z1773⟩,⟨Z2643,Z6425,Z2643,Z2643⟩,⟨Z3609,(R (R Z7451 u28 28) u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z194,Z3839,(R Z7628 u44 44),Z194⟩,⟨Z1095,(R Z4993 u107 107),Z1095,Z1095⟩,⟨(R u7 Z1997 7),(R Z5623 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2942 57),Z6911,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4214,Z7801,(R u1 Z405 1)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5272,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2207,(R Z5762 u114 114),Z2207,Z2207⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7101,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z654,Z4371,Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5371 u90 90) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2486,Z6079,Z2486,Z2486⟩,⟨Z3449,Z7329,Z3449,Z3449⟩⟩,⟨⟨Z869,Z4570,Z869,Z869⟩,⟨(R Z1817 u107 107),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2666,Z6510,Z2666,Z2666⟩,⟨Z3651,Z7495,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,(R Z7542 u44 44),(R u1 Z13 1)⟩,⟨Z956,(R Z4627 u114 114),Z956,Z956⟩,⟨Z1856,(R (R Z5518 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2738,(R Z6586 u44 44),Z2738,Z2738⟩⟩,⟨⟨(R Z296 u102 102),Z3881,Z7699,(R Z296 u102 102)⟩,⟨Z1126,(R (R Z5193 u90 90) u91 91),Z1126,Z1126⟩,⟨(R Z2055 u56 56),Z5670,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6951,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z473,(R (R Z4271 u90 90) u102 102),Z473,Z473⟩,⟨(R Z1470 u30 30),Z5308,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2318 u46 46),(R Z5800 u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3318,Z7179,Z3318,Z3318⟩⟩,⟨⟨Z705,(R Z4434 u107 107),Z705,Z705⟩,⟨(R u65 Z1698 65),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),(R Z6307 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3519,Z7383,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,Z7583,(R u65 Z30 65)⟩,⟨Z1023,(R (R (R Z4684 u56 56) u114 114) u120 120),Z1023,Z1023⟩,⟨Z1914,Z5562,Z1914,Z1914⟩,⟨Z2772,Z6682,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z325 71),Z4070,(R Z7727 u44 44),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),Z5231,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),Z5703,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7011,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1530 126),(R (R Z5331 u90 90) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2386 126),(R (R Z5835 u56 56) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3355,Z7241,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z751 71),(R Z4491 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1735,(R (R Z5432 u91 91) u102 102),Z1735,Z1735⟩,⟨Z2613,Z6382,Z2613,Z2613⟩,⟨Z3570,(R Z7418 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,Z7612,(R u65 Z67 65)⟩,⟨Z1072,(R (R Z4934 u56 56) u120 120),Z1072,Z1072⟩,⟨(R Z1949 u46 46),(R (R Z5599 u102 102) u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u127 Z2866 127),Z6890,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4098 u114 114),(R (R Z7759 u28 28) u44 44),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5254,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2167,(R (R (R Z5735 u56 56) u102 102) u120 120),Z2167,Z2167⟩,⟨(R u62 Z3181 62),Z7062,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z631,(R Z4340 u91 91),Z631,Z631⟩,⟨Z1581,(R Z5356 u90 90),Z1581,Z1581⟩,⟨(R u127 Z2437 127),Z5899,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3415,(R Z7295 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z833,(R Z4546 u102 102),Z833,Z833⟩,⟨Z1782,(R (R Z5459 u91 91) u102 102),Z1782,Z1782⟩,⟨Z2647,(R Z6435 u44 44),Z2647,Z2647⟩,⟨Z3614,(R Z7461 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,(R Z7646 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5008 u102 102),Z1103,Z1103⟩,⟨(R u71 Z2013 71),(R (R Z5635 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),Z6921,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4224,(R Z7813 u44 44),(R u65 Z422 65)⟩,⟨(R Z1312 u28 28),(R (R Z5279 u107 107) u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2279,Z5770,Z2279,Z2279⟩,⟨(R u127 Z3254 127),Z7123,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4382,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1650,(R Z5378 u90 90),Z1650,Z1650⟩,⟨Z2501,Z6122,Z2501,Z2501⟩,⟨Z3456,Z7336,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z4579 u56 56) u120 120),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u4 Z1822 4),(R Z5486 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2674,(R Z6519 u44 44),Z2674,Z2674⟩,⟨Z3663,Z7499,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3719,Z7552,(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4638 u56 56) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1867 u68 68),(R Z5534 u102 102),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2748,Z6602,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z305 7),(R Z3939 u107 107),Z7710,(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R Z5199 u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2078 u102 102),Z5683,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z484,(R Z4276 u90 90),Z484,Z484⟩,⟨Z1476,(R (R (R Z5316 u90 90) u91 91) u102 102),Z1476,Z1476⟩,⟨Z2325,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2325,Z2325⟩,⟨Z3324,(R Z7195 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z714 7),Z4444,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2563,(R Z6330 u80 80),Z2563,Z2563⟩,⟨Z3525,(R Z7399 u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R Z7588 u28 28),(R u65 Z34 65)⟩,⟨Z1046,(R (R Z4700 u56 56) u120 120),Z1046,Z1046⟩,⟨(R Z1922 u102 102),(R Z5575 u114 114),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u62 Z2789 62),(R Z6691 u44 44),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4076,(R Z7743 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R Z5238 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z5713 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3104,Z7017,Z3104,Z3104⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R Z4315 u91 91),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨(R u126 Z1542 126),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2401,(R (R Z5844 u56 56) u120 120),Z2401,Z2401⟩,⟨Z3375,(R Z7249 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z779 u12 12),Z4506,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1760 u102 102),(R (R (R Z5440 u56 56) u91 91) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2629,Z6398,Z2629,Z2629⟩,⟨Z3579,(R Z7428 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,Z7618,(R u65 Z71 65)⟩,⟨Z1076,(R (R Z4960 u91 91) u114 114),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z5603 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2933 57),Z6894,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4110 u56 56) u120 120),(R Z7766 u28 28),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R (R Z5259 u102 102) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,(R (R Z5741 u102 102) u114 114),Z2180,Z2180⟩,⟨(R u126 Z3202 126),(R Z7073 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z644,(R Z4350 u91 91),Z644,Z644⟩,⟨(R u127 Z1589 127),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2454,Z6031,Z2454,Z2454⟩,⟨Z3425,(R (R Z7303 u44 44) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z847 65),Z4558,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1791 u3 3),(R (R Z5467 u91 91) u114 114),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2656,Z6450,Z2656,Z2656⟩,⟨Z3619,(R Z7474 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3862,Z7654,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R (R Z5023 u107 107) u114 114),Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R (R Z5644 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2951 121),Z6926,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4243 u56 56) u120 120),(R Z7828 u44 44),(R u65 Z430 65)⟩,⟨(R Z1362 u28 28),Z5285,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u76 Z2283 76),(R Z5775 u114 114),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7148 u44 44),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z684,(R Z4387 u107 107),Z684,Z684⟩,⟨(R Z1658 u80 80),(R (R Z5383 u90 90) u107 107),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2505 u80 80),(R Z6194 u28 28),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3471,Z7342,Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4591 u107 107),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1830,(R (R Z5494 u91 91) u114 114),Z1830,Z1830⟩,⟨(R u20 Z2681 20),(R Z6542 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3672,Z7509,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R Z7562 u44 44),(R u65 Z22 65)⟩,⟨(R u20 (R u4 Z976 4) 20),(R Z4651 u114 114),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1871,(R (R (R Z5539 u56 56) u102 102) u120 120),Z1871,Z1871⟩,⟨Z2758,Z6634,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z316 7),(R Z4058 u90 90),Z7718,(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z5690 u56 56) u120 120),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u57 Z3022 57),Z6986,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z509,(R Z4283 u90 90),Z509,Z509⟩,⟨Z1485,(R (R Z5320 u90 90) u91 91),Z1485,Z1485⟩,⟨(R Z2342 u125 125),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3328,Z7204,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z722 7),Z4462,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1720,(R (R Z5420 u91 91) u102 102),Z1720,Z1720⟩,⟨Z2572,Z6350,Z2572,Z2572⟩,⟨Z3531,(R Z7405 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3780,(R Z7592 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1053,(R (R Z4712 u56 56) u120 120),Z1053,Z1053⟩,⟨Z1930,(R (R Z5584 u56 56) u120 120),Z1930,Z1930⟩,⟨(R (R (R Z2821 u102 102) u114 114) u120 120),Z6710,(R (R (R Z2821 u102 102) u114 114) u120 120),(R (R (R Z2821 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4083,(R Z7749 u28 28),(R u71 Z333 71)⟩,⟨Z1182,(R (R Z5244 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2136,(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),Z2136,Z2136⟩,⟨Z3117,Z7024,Z3117,Z3117⟩⟩,⟨⟨Z599,(R (R Z4327 u91 91) u102 102),Z599,Z599⟩,⟨Z1554,(R (R Z5343 u90 90) u107 107),Z1554,Z1554⟩,⟨Z2408,(R (R Z5850 u56 56) u120 120),Z2408,Z2408⟩,⟨Z3382,Z7262,Z3382,Z3382⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4520 u102 102) u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z5446 u91 91),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2637,(R Z6411 u28 28),Z2637,Z2637⟩,⟨Z3595,(R (R Z7445 u28 28) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R Z7623 u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1086,(R Z4973 u114 114),Z1086,Z1086⟩,⟨(R u7 Z1992 7),(R Z5611 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2938 57),Z6898,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z387,(R Z4191 u90 90),(R Z7787 u44 44),Z387⟩,⟨(R u57 Z1250 57),(R Z5264 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2187,(R (R (R Z5750 u56 56) u102 102) u120 120),Z2187,Z2187⟩,⟨(R u126 Z3206 126),Z7090,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z650,(R (R (R Z4359 u56 56) u91 91) u120 120),Z650,Z650⟩,⟨Z1606,(R (R Z5365 u90 90) u102 102),Z1606,Z1606⟩,⟨(R (R Z2479 u44 44) u64 64),Z6050,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3443,Z7314,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z854 65),Z4564,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u107 107),(R (R Z5473 u91 91) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2662,(R Z6494 u28 28),Z2662,Z2662⟩,⟨Z3642,Z7489,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z269,Z3868,Z7673,Z269⟩,⟨Z1114,Z5034,Z1114,Z1114⟩,⟨Z2030,(R (R Z5657 u102 102) u114 114),Z2030,Z2030⟩,⟨(R u121 Z2956 121),(R Z6933 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z446,(R Z4258 u90 90),Z446,Z446⟩,⟨(R Z1366 u28 28),Z5290,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u76 Z2287 76),(R (R Z5783 u56 56) u120 120),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7155,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z695,Z4402,Z695,Z695⟩,⟨(R u1 Z1668 1),(R Z5390 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2512 57),(R Z6218 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3500,(R Z7356 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4600 u107 107) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1839 u44 44),(R Z5501 u91 91),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6558 u28 28),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3690,Z7517,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R Z7529 u28 28),(R u1 Z6 1)⟩,⟨Z932,(R Z4614 u107 107),Z932,Z932⟩,⟨Z1850,Z5511,Z1850,Z1850⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6570,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z290,Z3877,(R (R Z7693 u28 28) u44 44),Z290⟩,⟨Z1123,(R (R Z5051 u56 56) u120 120),Z1123,Z1123⟩,⟨Z2045,(R Z5666 u114 114),Z2045,Z2045⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6942 u44 44) u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4267 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1461,(R (R (R Z5300 u56 56) u114 114) u120 120),Z1461,Z1461⟩,⟨Z2308,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2308,Z2308⟩,⟨(R u126 Z3303 126),(R Z7173 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z702 u80 80),Z4422,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1692 65),(R Z5395 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2525 57),Z6271,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3512,Z7375,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R Z7574 u44 44),(R u65 Z27 65)⟩,⟨(R u20 (R u4 Z986 4) 20),(R Z4679 u114 114),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨Z1908,(R (R Z5553 u107 107) u114 114),Z1908,Z1908⟩,⟨(R Z2769 u125 125),Z6666,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4064 u91 91),Z7724,(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R Z5218 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),(R Z5696 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3046 121),(R Z6998 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4298 u90 90),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1497 u125 125),(R (R Z5325 u90 90) u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2377 126),(R (R Z5829 u56 56) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3351,Z7220,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z746 71),Z4483,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1729,Z1729⟩,⟨Z2584,Z6374,Z2584,Z2584⟩,⟨Z3566,(R (R Z7413 u28 28) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,Z7599,(R u1 Z44 1)⟩,⟨Z1064,(R Z4921 u90 90),Z1064,Z1064⟩,⟨(R Z1945 u46 46),Z5593,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2851 u63 63),Z6887,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4090,(R Z7754 u28 28),(R u7 Z338 7)⟩,⟨Z1222,Z5251,Z1222,Z1222⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5730 u102 102),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7055,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z625,(R (R Z4336 u91 91) u107 107),Z625,Z625⟩,⟨(R Z1577 u63 63),(R Z5353 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2430 127),(R (R Z5863 u56 56) u120 120),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3390,(R Z7283 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4542 u56 56) u102 102) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1776,(R (R Z5454 u91 91) u102 102),Z1776,Z1776⟩,⟨Z2644,Z6427,Z2644,Z2644⟩,⟨Z3610,(R Z7454 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3840,Z7630,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1097 u30 30),Z4997,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2007 71),(R Z5626 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2943 57),Z6918,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4215,(R Z7808 u44 44),(R u65 Z415 65)⟩,⟨(R (R Z1309 u28 28) u30 30),Z5273,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2209,Z5764,Z2209,Z2209⟩,⟨(R u127 Z3245 127),Z7102,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z657,Z4374,Z657,Z657⟩,⟨Z1633,(R Z5374 u90 90),Z1633,Z1633⟩,⟨Z2488,Z6094,Z2488,Z2488⟩,⟨Z3451,Z7332,Z3451,Z3451⟩⟩,⟨⟨Z873,Z4575,Z873,Z873⟩,⟨Z1818,(R (R Z5479 u91 91) u107 107),Z1818,Z1818⟩,⟨Z2668,Z6511,Z2668,Z2668⟩,⟨Z3653,Z7496,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3715,Z7544,(R u1 Z14 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z4630,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1858,(R (R Z5529 u56 56) u120 120),Z1858,Z1858⟩,⟨Z2740,(R Z6587 u44 44),Z2740,Z2740⟩⟩,⟨⟨(R Z297 u102 102),Z3899,Z7705,(R Z297 u102 102)⟩,⟨Z1127,(R Z5195 u90 90),Z1127,Z1127⟩,⟨Z2061,(R Z5676 u107 107),Z2061,Z2061⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6953,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4272 u90 90) u102 102),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1472 u30 30),(R (R Z5310 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2319 u46 46),(R (R Z5803 u107 107) u114 114),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3319,Z7182,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),(R Z4436 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R (R Z5404 u90 90) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),(R (R Z6310 u28 28) u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3521,(R Z7384 u44 44),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R Z7584 u44 44),(R u65 Z31 65)⟩,⟨Z1025,(R Z4686 u114 114),Z1025,Z1025⟩,⟨(R Z1919 u102 102),(R (R Z5569 u56 56) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u62 Z2777 62),Z6683,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4071,(R Z7734 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),Z5235,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),(R (R Z5705 u56 56) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7012 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1535 126),(R Z5332 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2390 126),(R Z5839 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3359,Z7242,Z3359,Z3359⟩⟩,⟨⟨Z768,(R (R Z4502 u56 56) u120 120),Z768,Z768⟩,⟨Z1740,(R (R Z5434 u91 91) u107 107),Z1740,Z1740⟩,⟨Z2619,(R Z6386 u44 44),Z2619,Z2619⟩,⟨Z3572,(R (R Z7419 u44 44) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,Z7613,(R u65 Z68 65)⟩,⟨Z1073,(R Z4942 u90 90),Z1073,Z1073⟩,⟨(R Z1950 u46 46),(R Z5600 u102 102),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u127 Z2868 127),(R Z6891 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4102,(R Z7760 u28 28),(R u7 Z342 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5255 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2169,(R Z5736 u102 102),Z2169,Z2169⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7064 u44 44),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z632,(R Z4343 u91 91),Z632,Z632⟩,⟨Z1582,(R (R Z5357 u90 90) u114 114),Z1582,Z1582⟩,⟨(R u127 Z2441 127),Z5947,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3417,(R Z7298 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z840 65),(R Z4554 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1787 u3 3),(R (R Z5460 u91 91) u102 102),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2648,Z6439,Z2648,Z2648⟩,⟨Z3615,(R Z7466 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,(R Z7647 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R (R (R Z5009 u56 56) u102 102) u120 120),Z1105,Z1105⟩,⟨(R u71 Z2016 71),(R Z5638 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),(R Z6922 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4227,(R Z7823 u44 44),(R u65 Z424 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5281 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2280,(R (R Z5771 u56 56) u120 120),Z2280,Z2280⟩,⟨(R u127 Z3255 127),(R Z7132 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4383,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1654,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1654,Z1654⟩,⟨(R Z2502 u80 80),Z6142,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3458,Z7337,Z3458,Z3458⟩⟩,⟨⟨Z881,(R (R Z4580 u56 56) u120 120),Z881,Z881⟩,⟨Z1824,(R Z5490 u91 91),Z1824,Z1824⟩,⟨(R u20 Z2675 20),Z6526,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3665,Z7501,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,Z7555,(R u65 Z19 65)⟩,⟨(R Z969 u91 91),(R (R Z4639 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1868 u68 68),(R (R Z5536 u102 102) u114 114),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2749,Z6610,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z306 7),Z3967,Z7712,(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5200 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z5684 u56 56) u120 120),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3018,Z6965,Z3018,Z3018⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4278 u90 90) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1479,(R (R Z5317 u90 90) u91 91),Z1479,Z1479⟩,⟨Z2332,(R Z5809 u107 107),Z2332,Z2332⟩,⟨Z3325,(R Z7196 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z716 7),(R Z4446 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1712,Z1712⟩,⟨Z2566,(R (R Z6334 u44 44) u80 80),Z2566,Z2566⟩,⟨Z3527,(R Z7400 u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3775,(R Z7589 u28 28),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1047,Z4702,Z1047,Z1047⟩,⟨Z1923,(R (R Z5578 u56 56) u120 120),Z1923,Z1923⟩,⟨(R u62 Z2790 62),(R Z6694 u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4078 u102 102),(R Z7745 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),Z5239,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R (R (R Z5714 u56 56) u102 102) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3105,(R Z7018 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4318 u91 91),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u126 Z1546 126),(R Z5340 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2402,Z5845,Z2402,Z2402⟩,⟨Z3376,(R Z7250 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z780 u12 12),(R Z4515 u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5441 u91 91),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2632,Z6406,Z2632,Z2632⟩,⟨Z3589,(R Z7437 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3823,(R Z7619 u44 44),(R Z87 u68 68)⟩,⟨Z1077,(R Z4962 u91 91),Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R (R (R Z5605 u56 56) u102 102) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2934 57),Z6895,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4111 u56 56) u120 120),(R Z7768 u28 28),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R Z5260 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2183,(R (R (R Z5744 u56 56) u102 102) u120 120),Z2183,Z2183⟩,⟨(R u126 Z3203 126),(R Z7076 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z646,(R Z4354 u91 91),Z646,Z646⟩,⟨(R u127 Z1594 127),(R Z5361 u90 90),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2463,(R Z6042 u80 80),Z2463,Z2463⟩,⟨Z3427,Z7308,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),Z4559,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1792,(R Z5469 u91 91),Z1792,Z1792⟩,⟨Z2658,(R Z6455 u28 28),Z2658,Z2658⟩,⟨Z3620,(R Z7476 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,Z3863,Z7661,Z247⟩,⟨Z1109,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1109,Z1109⟩,⟨(R u71 Z2022 71),(R (R Z5647 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2952 121),(R Z6928 u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4244 u56 56) u120 120),(R Z7833 u44 44),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z5286 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2284 76),(R (R (R Z5776 u56 56) u114 114) u120 120),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7150,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z685,Z4390,Z685,Z685⟩,⟨Z1659,(R (R (R Z5384 u90 90) u107 107) u114 114),Z1659,Z1659⟩,⟨(R Z2506 u80 80),(R Z6195 u28 28),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3472,Z7347,Z3472,Z3472⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z4592 u107 107),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u4 Z1831 4),(R (R Z5495 u91 91) u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u20 Z2682 20),(R Z6543 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3675,(R Z7512 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,Z7564,(R u65 Z23 65)⟩,⟨(R u20 Z977 20),Z4659,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1879,Z5543,Z1879,Z1879⟩,⟨Z2761,(R Z6638 u44 44),Z2761,Z2761⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4059 u90 90),(R Z7719 u44 44),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5211 u91 91) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z5691,Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z6993 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z512,(R Z4284 u90 90),Z512,Z512⟩,⟨Z1487,(R (R (R Z5321 u90 90) u91 91) u114 114),Z1487,Z1487⟩,⟨(R Z2344 u125 125),Z5819,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3333,Z7209,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z723 7),Z4476,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1723,(R Z5421 u91 91),Z1723,Z1723⟩,⟨Z2576,Z6358,Z2576,Z2576⟩,⟨Z3533,(R Z7406 u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,(R (R Z7593 u28 28) u44 44),(R u1 Z40 1)⟩,⟨Z1054,Z4714,Z1054,Z1054⟩,⟨Z1931,(R Z5587 u102 102),Z1931,Z1931⟩,⟨Z2825,Z6711,Z2825,Z2825⟩⟩,⟨⟨Z334,Z4084,(R (R Z7750 u28 28) u44 44),Z334⟩,⟨Z1184,(R Z5247 u102 102),Z1184,Z1184⟩,⟨Z2145,(R (R Z5723 u102 102) u107 107),Z2145,Z2145⟩,⟨Z3118,Z7026,Z3118,Z3118⟩⟩,⟨⟨Z609,(R Z4330 u91 91),Z609,Z609⟩,⟨Z1555,(R Z5344 u90 90),Z1555,Z1555⟩,⟨Z2412,(R (R (R Z5854 u56 56) u114 114) u120 120),Z2412,Z2412⟩,⟨Z3384,Z7273,Z3384,Z3384⟩⟩,⟨⟨Z811,(R Z4523 u102 102),Z811,Z811⟩,⟨Z1765,(R Z5447 u91 91),Z1765,Z1765⟩,⟨Z2638,Z6418,Z2638,Z2638⟩,⟨Z3596,(R (R Z7446 u28 28) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z157 4) 20),Z3833,Z7625,(R u20 (R u4 Z157 4) 20)⟩,⟨Z1088,(R (R Z4976 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R (R Z5614 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z6899,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4195 u91 91),(R Z7791 u44 44),(R u1 Z389 1)⟩,⟨(R u57 Z1251 57),(R (R (R Z5265 u56 56) u102 102) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2188,(R Z5757 u107 107),Z2188,Z2188⟩,⟨(R u126 Z3207 126),Z7093,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z651,(R (R (R Z4360 u56 56) u91 91) u120 120),Z651,Z651⟩,⟨Z1614,(R (R (R Z5367 u90 90) u102 102) u114 114),Z1614,Z1614⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6054,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3445,Z7320,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z856 65),(R Z4566 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,(R (R (R Z5475 u91 91) u107 107) u114 114),Z1814,Z1814⟩,⟨Z2663,Z6502,Z2663,Z2663⟩,⟨Z3644,Z7490,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z270,Z3873,(R Z7674 u44 44),Z270⟩,⟨Z1115,(R (R Z5039 u56 56) u120 120),Z1115,Z1115⟩,⟨Z2031,(R Z5658 u102 102),Z2031,Z2031⟩,⟨(R u121 Z2957 121),(R Z6934 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z450,(R Z4260 u90 90),Z450,Z450⟩,⟨Z1367,(R Z5292 u114 114),Z1367,Z1367⟩,⟨(R u76 Z2288 76),Z5784,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7158,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z696,(R (R Z4410 u56 56) u120 120),Z696,Z696⟩,⟨(R u1 Z1669 1),(R (R Z5391 u90 90) u114 114),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2518 57),(R Z6219 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,(R Z7357 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z917,(R Z4602 u107 107),Z917,Z917⟩,⟨Z1845,(R (R (R Z5503 u56 56) u91 91) u120 120),Z1845,Z1845⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6559 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3691,(R Z7518 u44 44),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,Z7533,(R u1 Z7 1)⟩,⟨Z935,Z4623,Z935,Z935⟩,⟨Z1852,Z5513,Z1852,Z1852⟩,⟨Z2719,Z6574,Z2719,Z2719⟩⟩,⟨⟨Z294,Z3878,(R Z7694 u28 28),Z294⟩,⟨Z1124,Z5052,Z1124,Z1124⟩,⟨Z2052,Z5668,Z2052,Z2052⟩,⟨Z2965,Z6947,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z467 76),(R Z4268 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1464,(R Z5301 u114 114),Z1464,Z1464⟩,⟨Z2310,(R Z5794 u107 107),Z2310,Z2310⟩,⟨(R u126 Z3306 126),Z7175,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z703,Z4430,Z703,Z703⟩,⟨(R u65 Z1694 65),(R (R Z5397 u90 90) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),Z6286,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3515,Z7377,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,(R Z7578 u28 28),(R u65 Z28 65)⟩,⟨(R u20 (R u4 Z989 4) 20),(R (R (R Z4682 u56 56) u114 114) u120 120),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨Z1909,(R Z5560 u114 114),Z1909,Z1909⟩,⟨(R Z2770 u125 125),Z6667,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4067,Z7725,(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R (R Z5699 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6999 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4300 u90 90),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1498 u125 125),(R (R Z5329 u90 90) u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2380 126),(R (R Z5832 u56 56) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3352,Z7221,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z748 71),Z4488,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1732,(R Z5429 u91 91),Z1732,Z1732⟩,⟨Z2585,Z6378,Z2585,Z2585⟩,⟨Z3568,(R Z7416 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,Z7605,(R u1 Z45 1)⟩,⟨Z1067,(R Z4931 u114 114),Z1067,Z1067⟩,⟨(R Z1946 u46 46),(R (R Z5595 u56 56) u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u127 Z2862 127),Z6888,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4091,(R Z7757 u28 28),(R u7 (R u4 Z339 4) 7)⟩,⟨(R Z1229 u84 84),(R Z5252 u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2164,(R (R Z5732 u102 102) u114 114),Z2164,Z2164⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7056,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z628,(R Z4338 u91 91),Z628,Z628⟩,⟨(R Z1578 u63 63),(R (R Z5354 u90 90) u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2431,(R (R Z5866 u56 56) u120 120),Z2431,Z2431⟩,⟨Z3412,(R Z7287 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4543 u56 56) u102 102) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1777,(R (R (R Z5455 u91 91) u102 102) u107 107),Z1777,Z1777⟩,⟨Z2645,Z6430,Z2645,Z2645⟩,⟨Z3611,(R Z7455 u80 80),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3841,Z7637,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z4999 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2010 71),Z5628,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2944 57),Z6919,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4220 u107 107),Z7810,(R u65 Z418 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5274 u56 56) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2210 u44 44),(R (R Z5765 u56 56) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3246 127),Z7112,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z663,Z4375,Z663,Z663⟩,⟨Z1637,(R (R Z5376 u90 90) u114 114),Z1637,Z1637⟩,⟨Z2491,Z6095,Z2491,Z2491⟩,⟨Z3452,(R Z7333 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u20 Z875 20),Z4576,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1819,(R (R Z5482 u91 91) u114 114),Z1819,Z1819⟩,⟨Z2669,Z6514,Z2669,Z2669⟩,⟨Z3656,(R Z7497 u44 44),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,Z7547,(R u1 Z15 1)⟩,⟨(R Z966 u84 84),Z4635,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1861,(R Z5532 u102 102),Z1861,Z1861⟩,⟨Z2741,Z6594,Z2741,Z2741⟩⟩,⟨⟨(R Z298 u102 102),(R Z3911 u90 90),Z7706,(R Z298 u102 102)⟩,⟨Z1128,(R (R Z5197 u90 90) u102 102),Z1128,Z1128⟩,⟨Z2074,(R (R (R Z5677 u56 56) u107 107) u120 120),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6957,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4274 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1474,(R (R Z5313 u90 90) u91 91),Z1474,Z1474⟩,⟨(R Z2320 u46 46),(R (R (R (R Z5804 u56 56) u107 107) u114 114) u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3321,Z7185,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),Z4438,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),(R Z6318 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3522,Z7386,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,Z7585,(R u65 Z32 65)⟩,⟨Z1032,(R (R Z4698 u56 56) u120 120),Z1032,Z1032⟩,⟨(R Z1920 u102 102),(R Z5573 u114 114),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u62 Z2780 62),Z6686,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4072,(R Z7741 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z5236 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),(R Z5709 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7014,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4306 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1536 126),(R (R Z5334 u90 90) u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2393 126),(R (R (R Z5840 u56 56) u114 114) u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3372,Z7243,Z3372,Z3372⟩⟩,⟨⟨Z774,(R (R Z4503 u56 56) u120 120),Z774,Z774⟩,⟨Z1753,(R Z5436 u91 91),Z1753,Z1753⟩,⟨Z2620,Z6394,Z2620,Z2620⟩,⟨Z3574,(R Z7421 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R Z7614 u44 44),(R u65 Z69 65)⟩,⟨Z1074,(R (R Z4946 u90 90) u114 114),Z1074,Z1074⟩,⟨Z1977,(R Z5601 u102 102),Z1977,Z1977⟩,⟨(R u127 Z2869 127),Z6892,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z343 7),Z4104,(R Z7761 u28 28),(R u7 Z343 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5256,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2171,(R (R Z5739 u102 102) u114 114),Z2171,Z2171⟩,⟨(R u126 Z3200 126),(R Z7069 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z635,(R (R Z4346 u91 91) u114 114),Z635,Z635⟩,⟨(R u127 Z1583 127),(R Z5358 u90 90),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2443 127),Z6029,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3422,(R Z7300 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),(R Z4555 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1788 u3 3),(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2649,Z6442,Z2649,Z2649⟩,⟨Z3616,(R Z7469 u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,(R Z7649 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,Z5017,Z1106,Z1106⟩,⟨(R u71 Z2018 71),(R Z5639 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2948 57),Z6923,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4228,Z7825,(R u65 Z427 65)⟩,⟨Z1353,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1353,Z1353⟩,⟨(R u76 Z2281 76),Z5772,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u127 Z3256 127),Z7145,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4384,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1655 u80 80),(R Z5380 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2503 u80 80),Z6150,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3469,Z7338,Z3469,Z3469⟩⟩,⟨⟨Z882,Z4582,Z882,Z882⟩,⟨(R u4 Z1825 4),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u20 Z2676 20),Z6530,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3668,Z7503,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R Z7557 u44 44),(R u65 Z20 65)⟩,⟨(R u20 Z971 20),(R (R Z4640 u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1869 u68 68),(R Z5537 u102 102),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2755,(R Z6614 u44 44),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z308 7),Z4054,Z7713,(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R Z5201 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5687 u114 114),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u57 Z3020 57),(R Z6967 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,(R (R Z4279 u90 90) u107 107),Z493,Z493⟩,⟨Z1481,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1481,Z1481⟩,⟨Z2334,(R (R (R Z5811 u56 56) u107 107) u120 120),Z2334,Z2334⟩,⟨Z3326,(R (R Z7198 u44 44) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4458 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1713,(R Z5413 u90 90),Z1713,Z1713⟩,⟨Z2567,(R (R Z6335 u44 44) u80 80),Z2567,Z2567⟩,⟨Z3528,(R Z7403 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3776,(R Z7590 u28 28),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1049,(R (R Z4710 u56 56) u120 120),Z1049,Z1049⟩,⟨Z1925,(R (R Z5581 u56 56) u120 120),Z1925,Z1925⟩,⟨(R u62 Z2792 62),(R Z6698 u44 44),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4079 u102 102),(R Z7747 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),Z5240,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z5715 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3106,Z7020,Z3106,Z3106⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R Z4319 u91 91),(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨(R Z1547 u90 90),(R (R Z5341 u90 90) u102 102),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2403,(R (R Z5847 u56 56) u120 120),Z2403,Z2403⟩,⟨Z3378,(R Z7252 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z781 u12 12),(R Z4516 u102 102),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1762 u114 114),(R (R Z5443 u91 91) u102 102),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2634,(R Z6409 u28 28),Z2634,Z2634⟩,⟨Z3591,(R Z7438 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,Z7621,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R (R (R Z4963 u56 56) u91 91) u120 120),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z5608 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2935 57),Z6896,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4112 u56 56) u120 120),Z7769,(R u71 Z370 71)⟩,⟨(R u57 Z1245 57),(R Z5261 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2185,(R (R (R Z5747 u56 56) u102 102) u120 120),Z2185,Z2185⟩,⟨(R u126 Z3204 126),(R (R Z7078 u44 44) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z647,(R Z4356 u91 91),Z647,Z647⟩,⟨(R u127 Z1595 127),(R (R Z5363 u90 90) u102 102),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6046,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3428,Z7309,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z851 65),Z4560,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1794,Z1794⟩,⟨Z2660,Z6486,Z2660,Z2660⟩,⟨Z3633,(R Z7478 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z267,Z3864,(R Z7663 u44 44),Z267⟩,⟨Z1112,(R Z5027 u107 107),Z1112,Z1112⟩,⟨(R u71 Z2023 71),(R (R Z5650 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),Z6930,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z436,(R (R Z4254 u90 90) u91 91),(R Z7844 u44 44),Z436⟩,⟨(R Z1364 u28 28),Z5288,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2285,(R Z5777 u114 114),Z2285,Z2285⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7153,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z686,Z4391,Z686,Z686⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z6206,Z2507,Z2507⟩,⟨Z3475,(R Z7353 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4596 u107 107),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u4 Z1834 4),(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u20 Z2686 20),(R Z6550 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3677,Z7513,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,Z7567,(R u65 Z24 65)⟩,⟨(R u20 (R u4 Z980 4) 20),(R (R Z4662 u56 56) u120 120),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z1893,(R Z5545 u114 114),Z1893,Z1893⟩,⟨Z2764,(R Z6639 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z318 71),(R Z4060 u90 90),Z7721,(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R Z5213 u91 91) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R Z5693 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R Z6994 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4290 u90 90) u114 114),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1490,(R (R Z5322 u90 90) u91 91),Z1490,Z1490⟩,⟨(R Z2345 u125 125),(R (R Z5820 u56 56) u120 120),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3337,Z7210,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z725 7),(R Z4478 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,(R (R Z5422 u91 91) u107 107),Z1724,Z1724⟩,⟨Z2579,(R Z6362 u28 28),Z2579,Z2579⟩,⟨Z3534,(R Z7409 u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,(R Z7594 u28 28),(R u1 Z41 1)⟩,⟨Z1056,(R (R Z4722 u56 56) u120 120),Z1056,Z1056⟩,⟨Z1936,Z5588,Z1936,Z1936⟩,⟨Z2838,Z6884,Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4086 u107 107),(R Z7751 u28 28),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u20 Z1187 20),Z5248,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5726 u102 102) u114 114),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3119,(R Z7027 u44 44),Z3119,Z3119⟩⟩,⟨⟨Z620,(R Z4331 u91 91),Z620,Z620⟩,⟨Z1558,(R (R Z5346 u90 90) u114 114),Z1558,Z1558⟩,⟨(R Z2425 u63 63),(R (R (R Z5857 u56 56) u114 114) u120 120),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3385,(R Z7274 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z814 1),(R Z4524 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1766,(R (R Z5448 u91 91) u114 114),Z1766,Z1766⟩,⟨Z2640,Z6419,Z2640,Z2640⟩,⟨Z3606,(R (R Z7447 u28 28) u80 80),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z3835,Z7626,(R u20 (R u4 Z160 4) 20)⟩,⟨Z1089,(R Z4985 u114 114),Z1089,Z1089⟩,⟨(R u7 Z1995 7),(R (R Z5619 u107 107) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z6900,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4199,Z7798,(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5269,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2202,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2202,Z2202⟩,⟨(R u126 Z3208 126),(R Z7097 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z652,(R Z4362 u91 91),Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5368 u90 90) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2482,Z6055,Z2482,Z2482⟩,⟨Z3446,(R Z7322 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z859,(R Z4567 u114 114),Z859,Z859⟩,⟨(R Z1815 u107 107),(R (R Z5476 u91 91) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2664,Z6506,Z2664,Z2664⟩,⟨Z3645,(R Z7491 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z284,Z3874,(R Z7678 u44 44),Z284⟩,⟨Z1118,(R Z5043 u114 114),Z1118,Z1118⟩,⟨Z2032,(R (R (R Z5660 u56 56) u102 102) u120 120),Z2032,Z2032⟩,⟨(R u121 Z2961 121),(R Z6937 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z459,(R Z4262 u90 90),Z459,Z459⟩,⟨(R u76 Z1439 76),Z5294,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2289 u107 107),(R (R Z5786 u56 56) u120 120),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7163 u44 44),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4411 u56 56) u120 120),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u1 Z1672 1),(R Z5392 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),Z6226,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3503,(R Z7359 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u20 Z919 20),(R Z4604 u107 107),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1846,(R Z5504 u91 91),Z1846,Z1846⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6562 u28 28),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3692,Z7520,Z3692,Z3692⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34664 ok34664)
